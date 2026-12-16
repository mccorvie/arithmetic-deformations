module

public import Masullo.GeneralBases.Sec5
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Classical

/-! GB 5.2.1, p. 28, and Complete I.3.5.4.1, p. 106.
Tensor presentations over a zero PD base. The operators allow a simultaneous
change of the smooth algebra, the presentation and the set of vertices. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_id completeMap_val)
open scoped PiTensorProduct Simplicial

variable {K : Type} [CommRing K]
local notation "Z₀" => botDPRing K

/-- A smooth presentation over a fixed ring with zero divided powers. -/
structure Presentation (K : Type) [CommRing K] where
  base : CrisBase (botDPRing K)
  [finite : Algebra.FiniteType (botDPRing K) base.R]
  P : Type
  [ring : CommRing P]
  [alg : Algebra (botDPRing K) P]
  [smooth : Algebra.Smooth (botDPRing K) P]
  π : P →ₐ[botDPRing K] base.R
  onto : Function.Surjective π

namespace Presentation
attribute [instance] finite ring alg smooth

variable (U V W : Presentation K)

/-- A commuting square of presentations. Neither arrow has to be injective. -/
structure Change where
  ambient : U.P →ₐ[Z₀] V.P
  closed : U.base.R →ₐ[Z₀] V.base.R
  comm : V.π.comp ambient = closed.comp U.π

@[expose] def refl : U.Change U := ⟨AlgHom.id _ _, AlgHom.id _ _, rfl⟩

variable {U V W}

@[expose] def Change.trans (f : U.Change V) (g : V.Change W) : U.Change W where
  ambient := g.ambient.comp f.ambient
  closed := g.closed.comp f.closed
  comm := by rw [← AlgHom.comp_assoc, g.comm, AlgHom.comp_assoc, f.comm, ← AlgHom.comp_assoc]

variable (U)
local notation "T(" U "," n ")" => PiTensorProduct (botDPRing K) (fun _ : Fin (n+1) => Presentation.P U)
local notation "ε(" U "," n ")" => AffineCris.tensorAugmentation (Presentation.base U) (Presentation.π U) n

/-- Paper: GB Proposition 5.2.1, p. 28. The compatible envelope in the GB
nerve, before taking any factorial quotient. -/
@[expose] def envelope (n : ℕ) :=
  compatibleEnvelope Z₀ (algebraMap Z₀ T(U,n)) (RingHom.ker ε(U,n).toRingHom)

/-- A single factor inside the PD envelope. -/
@[expose] def vertex {n : ℕ} (j : Fin (n+1)) : U.P →+* (U.envelope n).object :=
  (U.envelope n).map.comp
    (PiTensorProduct.singleAlgHom (R := Z₀) (A := fun _ : Fin (n+1) => U.P) j).toRingHom

theorem vertex_base {n : ℕ} (j : Fin (n+1)) (x : Z₀) :
    U.vertex j (algebraMap Z₀ U.P x) = (U.envelope n).map (algebraMap Z₀ T(U,n) x) :=
  congrArg (U.envelope n).map ((PiTensorProduct.singleAlgHom j).commutes x)

section

private theorem compatible (D : DividedPowerRing.{0}) (f : Z₀ →+* D) :
    Crystalline.DividedPowerRing.IsCompatible Z₀ D f := by
  have he : D.ideal + (Z₀).ideal.map f = D.ideal := by
    change D.ideal + (⊥ : Ideal (Z₀)).map f = _
    rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  change ∃ δ : DividedPowers (D.ideal + (Z₀).ideal.map f), _
  rw [he]
  refine ⟨D.dividedPowers, ?_, (DividedPowers.DPMorphism.id _).isDPMorphism⟩
  exact DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
    (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim)

/-- The product of the images of the factors induces the tensor algebra map. -/
theorem tensorLift {B : Type} [CommRing B] [Algebra Z₀ B] {n : ℕ}
    (b : Fin (n+1) → U.P →ₐ[Z₀] B) :
    ∃ t : T(U,n) →ₐ[Z₀] B, ∀ j, t.comp (PiTensorProduct.singleAlgHom j) = b j := by
  let m := (MultilinearMap.mkPiAlgebra Z₀ (Fin (n+1)) B).compLinearMap
    (fun j => (b j).toLinearMap)
  have hm (x : Fin (n+1) → U.P) : m x = ∏ j, b j (x j) := rfl
  let t := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨t, fun j => AlgHom.ext fun x => ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod Z₀ (MonoidHom.mulSingle _ j x)) = b j x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single j]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro l _ hl
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hl, map_one]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- Over the zero PD base there is no extra compatibility condition on a lift. -/
theorem envelopeLift {n : ℕ} (D : DividedPowerRing.{0}) (t : T(U,n) →+* D)
    (ht : (RingHom.ker ε(U,n).toRingHom).map t ≤ D.ideal) :
    ∃! g : (U.envelope n).object ⟶ D, g.toRingHom.comp (U.envelope n).map = t := by
  let target : CompatibleTarget Z₀ (algebraMap Z₀ T(U,n)) (RingHom.ker ε(U,n).toRingHom) :=
    ⟨D, t, ht, compatible D _⟩
  obtain ⟨g, ⟨hg, hpd⟩, hu⟩ := compatibleEnvelope_isCompatibleEnvelope Z₀ _ _ target
  exact ⟨DividedPowers.DPMorphism.mk' hpd, hg, fun f hf =>
    DividedPowers.DPMorphism.ext (funext (RingHom.congr_fun
      (hu f.toRingHom ⟨hf, f.isDPMorphism⟩)))⟩

theorem vertex_ext {n : ℕ} {D : DividedPowerRing.{0}} (f g : (U.envelope n).object ⟶ D)
    (h : ∀ j x, f (U.vertex j x) = g (U.vertex j x)) : f = g := by
  let t := f.toRingHom.comp (U.envelope n).map
  let t' := g.toRingHom.comp (U.envelope n).map
  let := (t.comp (algebraMap Z₀ _)).toAlgebra
  let a : T(U,n) →ₐ[Z₀] D := { t with commutes' := fun _ => rfl }
  let b : T(U,n) →ₐ[Z₀] D := { t' with
    commutes' := fun x => by
      change g ((U.envelope n).map (algebraMap Z₀ T(U,n) x)) =
        f ((U.envelope n).map (algebraMap Z₀ T(U,n) x))
      rw [← vertex_base U (0 : Fin (n+1)), h] }
  have hab : a = b := PiTensorProduct.algHom_ext fun j => AlgHom.ext (h j)
  have hc : (RingHom.ker ε(U,n).toRingHom).map t ≤ D.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono (U.envelope n).carries).trans f.ideal_comp
  exact (U.envelopeLift D t hc).unique rfl (congrArg AlgHom.toRingHom hab.symm)

end

variable {U} {n m k : ℕ}

private theorem exists_substitution (f : U.Change V) (u : Fin (n+1) → Fin (m+1)) :
    ∃ g : (U.envelope n).object ⟶ (V.envelope m).object,
      ∀ j x, g (U.vertex j x) = V.vertex (u j) (f.ambient x) := by
  let b : Fin (n+1) → U.P →ₐ[Z₀] T(V,m) :=
    fun j => (PiTensorProduct.singleAlgHom (u j)).comp f.ambient
  obtain ⟨t, ht⟩ := U.tensorLift b
  have he : ε(V,m).comp t = f.closed.comp ε(U,n) := by
    apply PiTensorProduct.algHom_ext
    intro j
    rw [AlgHom.comp_assoc, ht, AlgHom.comp_assoc,
      show ε(U,n).comp (PiTensorProduct.singleAlgHom j) = U.π from
        (AffineCris.exists_tensorAugmentation U.base U.π n).exists.choose_spec j]
    dsimp only [b]
    rw [← AlgHom.comp_assoc, show ε(V,m).comp (PiTensorProduct.singleAlgHom (u j)) = V.π from
      (AffineCris.exists_tensorAugmentation V.base V.π m).exists.choose_spec (u j), f.comm]
  have hk : (RingHom.ker ε(U,n).toRingHom).map t.toRingHom ≤ RingHom.ker ε(V,m).toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => RingHom.mem_ker.mpr ?_
    exact (AlgHom.congr_fun he x).trans
      ((congrArg f.closed (RingHom.mem_ker.mp hx)).trans (map_zero _))
  obtain ⟨g,hg,-⟩ := U.envelopeLift (V.envelope m).object
    ((V.envelope m).map.comp t.toRingHom) (by
      rw [← Ideal.map_map]
      exact (Ideal.map_mono hk).trans (V.envelope m).carries)
  exact ⟨g, fun j x => (RingHom.congr_fun hg (PiTensorProduct.singleAlgHom j x)).trans
    (congrArg (V.envelope m).map (AlgHom.congr_fun (ht j) x))⟩

/-- Change of vertices and presentation on the actual compatible envelope. -/
def substitution (f : U.Change V) (u : Fin (n+1) → Fin (m+1)) :=
  (exists_substitution f u).choose

theorem substitution_vertex (f : U.Change V) (u : Fin (n+1) → Fin (m+1)) (j) (x) :
    substitution f u (U.vertex j x) = V.vertex (u j) (f.ambient x) :=
  (exists_substitution f u).choose_spec j x

theorem substitution_refl (U : Presentation K) (n : ℕ) :
    substitution U.refl (id : Fin (n+1) → _) = 𝟙 _ :=
  U.vertex_ext _ _ fun j x => substitution_vertex _ _ j x

theorem substitution_trans (f : U.Change V) (g : V.Change W)
    (u : Fin (n+1) → Fin (m+1)) (v : Fin (m+1) → Fin (k+1)) :
    substitution f u ≫ substitution g v = substitution (f.trans g) (v ∘ u) := by
  apply U.vertex_ext
  intro j x
  rw [ConcreteCategory.comp_apply, substitution_vertex, substitution_vertex, substitution_vertex]
  rfl

/-- The common scalar from the base, independent of the vertex. -/
@[expose] def scalar (U : Presentation K) (n : ℕ) : K →+* complete (U.envelope n).object :=
  (pdSystem (U.envelope n).object.dividedPowers).of.comp
    ((U.envelope n).map.comp (algebraMap Z₀ T(U,n)))

theorem substitution_scalar (f : U.Change V) (u : Fin (n+1) → Fin (m+1)) (x : K) :
    completeMap (substitution f u) (U.scalar n x) = V.scalar m x := by
  have he : substitution f u ((U.envelope n).map (algebraMap Z₀ T(U,n) x)) =
      (V.envelope m).map (algebraMap Z₀ T(V,m) x) := by
    refine (congrArg (substitution f u) (U.vertex_base (0 : Fin (n+1)) x).symm).trans ?_
    rw [substitution_vertex]
    exact (congrArg (V.vertex _) (f.ambient.commutes x)).trans (V.vertex_base _ x)
  apply Subtype.ext
  funext i
  exact (completeMap_val _ _ i _ (show (U.scalar n x).val i = Ideal.Quotient.mk _
    ((U.envelope n).map (algebraMap Z₀ T(U,n) x)) from rfl)).trans
      (congrArg (Ideal.Quotient.mk _) he)

/-- The completed tensor envelope with its fixed coefficient algebra. -/
@[expose] def term (U : Presentation K) (n : ℕ) : CommAlgCat.{0} K :=
  letI := (U.scalar n).toAlgebra
  CommAlgCat.of K (complete (U.envelope n).object)

/-- Substitution on the completed terms, linear over the common base. -/
@[expose] def changeMap (f : U.Change V) (u : Fin (n+1) → Fin (m+1)) :
    U.term n ⟶ V.term m :=
  CommAlgCat.ofHom (R := K) (X := (U.term n : Type)) (Y := (V.term m : Type)) (show U.term n →ₐ[K] V.term m from
    { (completeMap (substitution f u)).hom.toRingHom with commutes' := substitution_scalar f u })

theorem changeMap_refl (U : Presentation K) (n : ℕ) :
    changeMap U.refl (id : Fin (n+1) → _) = 𝟙 _ := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom ((congrArg completeMap (substitution_refl U n)).trans
    (completeMap_id _)) x

theorem changeMap_trans (f : U.Change V) (g : V.Change W)
    (u : Fin (n+1) → Fin (m+1)) (v : Fin (m+1) → Fin (k+1)) :
    changeMap f u ≫ changeMap g v = changeMap (f.trans g) (v ∘ u) := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact ConcreteCategory.congr_hom ((completeMap_comp (substitution f u)
    (substitution g v)).symm.trans (congrArg completeMap (substitution_trans f g u v))) x

/-- Paper: GB Proposition 5.2.1, p. 28. Factorially completed tensor nerve. -/
@[expose] def nerve (U : Presentation K) : CosimplicialObject (CommAlgCat.{0} K) where
  obj a := U.term a.len
  map θ := changeMap U.refl θ.toOrderHom
  map_id a := changeMap_refl U a.len
  map_comp θ φ := (changeMap_trans U.refl U.refl θ.toOrderHom φ.toOrderHom).symm

/-- The strict map of nerves induced by a square of presentations. -/
@[expose] def map (f : U.Change V) : U.nerve ⟶ V.nerve where
  app a := changeMap f (id : Fin (a.len+1) → _)
  naturality _ _ θ :=
    (changeMap_trans U.refl f θ.toOrderHom id).trans (changeMap_trans f V.refl id θ.toOrderHom).symm

theorem map_refl (U : Presentation K) : map U.refl = 𝟙 _ :=
  NatTrans.ext (funext fun a => changeMap_refl U a.len)

theorem map_trans (f : U.Change V) (g : V.Change W) :
    map f ≫ map g = map (f.trans g) :=
  NatTrans.ext (funext fun a => changeMap_trans f g (id : Fin (a.len+1) → _) id)

end Presentation
end Masullo.ADII.Scholze.SpecialComparison
