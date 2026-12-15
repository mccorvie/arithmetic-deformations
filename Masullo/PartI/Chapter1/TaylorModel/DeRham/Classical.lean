module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
public import Mathlib.RingTheory.PiTensorProduct

/-! Proposition I.1.7.2.1, p. 50. The classical nerve of the diagonal.
We allow arbitrary functions of the vertices so that the extra copy used for
differentiation can also be identified with any of the old copies. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Crystalline DividedPowers
open scoped TensorProduct PiTensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

section

variable {P : Type} [CommRing P] {J : Ideal P}
  {hJ : (botDPRing P).ideal.map (RingHom.id P) ≤ J}
  (E : DividedPowerEnvelope (botDPRing P) (RingHom.id P) J hJ)
  (T : DividedPowerRing.{0})

/-- A PD map over the trivial PD structure is determined by the presenting ring. -/
theorem lift_ext (f g : E.object ⟶ T)
    (he : f.toRingHom.comp E.algebraMap.toRingHom = g.toRingHom.comp E.algebraMap.toRingHom) :
    f = g := by
  apply envelopeHom_ext E T f g _ he
  apply DPMorphism.ext
  funext x
  have h := RingHom.congr_fun E.algebraMap_comp x
  exact (congrArg f.toRingHom h.symm).trans ((RingHom.congr_fun he x).trans (congrArg g.toRingHom h))

/-- Universal map from the ordinary envelope over the zero PD ideal. -/
theorem exists_lift (p : P →+* T) (hp : J.map p ≤ T.ideal) :
    ∃ f : E.object ⟶ T, f.toRingHom.comp E.algebraMap.toRingHom = p := by
  have hd : (botDPRing P).dividedPowers.IsDPMorphism T.dividedPowers p := by
    apply IsDPMorphism.on_span _ _ Ideal.span_empty.symm <;> intro <;> simp
  let t := DPMorphism.mk' hd
  let y : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id P) hJ)
      (IdealPair.Hom.ofDPMorphism t) :=
    ⟨IdealPair.Hom.ofRingHom p hp, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  refine ⟨((E.homEquiv T t).symm y).val, ?_⟩
  have he := E.homEquiv_apply T t ((E.homEquiv T t).symm y)
  exact congrArg IdealPair.Hom.toRingHom (he.symm.trans
    (congrArg Subtype.val ((E.homEquiv T t).apply_symm_apply y)))

end

section

variable {A B C : SmoothZ} {n m k : ℕ}
local notation "Power(" A "," n ")" => ⨂[ℤ] (_ : Fin ((n : ℕ) + 1)), A

private def factor (A : SmoothZ) {n : ℕ} (i : Fin (n+1)) : A.obj →+* Power(A.obj,n) :=
  (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin (n+1) => A.obj) i).toRingHom

private theorem tensor_ext {T : Type} [CommRing T] (f g : Power(A.obj,n) →+* T)
    (he : ∀ i x, f (factor A i x) = g (factor A i x)) : f = g := by
  let lift (p : Power(A.obj,n) →+* T) : Power(A.obj,n) →ₐ[ℤ] T :=
    { p with commutes' := RingHom.congr_fun (RingHom.ext_int
        (p.comp (algebraMap ℤ (Power(A.obj,n)))) (algebraMap ℤ T)) }
  have he' : lift f = lift g := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    exact he i
  exact congrArg AlgHom.toRingHom he'

private theorem tensor_lift {T : Type} [CommRing T] (f : Fin (n+1) → A.obj →+* T) :
    ∃ a : Power(A.obj,n) →+* T, ∀ i x, a (factor A i x) = f i x := by
  let m := (MultilinearMap.mkPiAlgebra ℤ (Fin (n+1)) T).compLinearMap
    (fun i => (f i).toIntAlgHom.toLinearMap)
  have hm (x : Fin (n+1) → A.obj) : m x = ∏ i, f i (x i) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨a.toRingHom, fun i x => ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod ℤ (MonoidHom.mulSingle _ i x)) = f i x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- Paper: Proposition I.1.7.2.1, p. 50. Multiplication on the tensor power of A. -/
def diagonal (A : SmoothZ) (n : ℕ) : Power(A.obj,n) →+* A.obj :=
  (tensor_lift (A := A) (fun _ : Fin (n+1) => RingHom.id A.obj)).choose

private theorem diagonal_factor (i : Fin (n+1)) (x : A.obj) :
    diagonal A n (factor A i x) = x :=
  (tensor_lift (A := A) (fun _ : Fin (n+1) => RingHom.id A.obj)).choose_spec i x

/-- Paper: Proposition I.1.7.2.1, p. 50. The ordinary PD envelope of the diagonal
before factorial completion. -/
@[expose] def envelope (A : SmoothZ) (n : ℕ) :=
  ordinaryEnvelope (botDPRing (Power(A.obj,n))) (RingHom.id _) (RingHom.ker (diagonal A n))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Proposition I.1.7.2.1, p. 50. One of the copies of A in the envelope. -/
def vertex (A : SmoothZ) {n : ℕ} (i : Fin (n+1)) : A.obj →+* (envelope A n).object :=
  (envelope A n).algebraMap.toRingHom.comp (factor A i)

/-- The vertex is the image of the corresponding tensor inclusion. -/
theorem vertex_eq_tensorInclusion (A : smoothRings.FullSubcategory)
    (n : ℕ) (i : Fin (n+1)) :
    vertex A i = (envelope A n).algebraMap.toRingHom.comp
      (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin (n+1) => A.obj) i).toRingHom := by
  unfold vertex factor
  rfl

/-- Multiplication of all copies induces the diagonal section on PD rings. -/
theorem exists_collapse (A : SmoothZ) (n : ℕ) :
    ∃ f : (envelope A n).object ⟶ botDPRing A.obj, ∀ i x, f (vertex A i x) = x := by
  have h : (RingHom.ker (diagonal A n)).map (diagonal A n) ≤ (⊥ : Ideal A.obj) := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun _ hx => RingHom.mem_ker.mp hx
  obtain ⟨f, hf⟩ := exists_lift (envelope A n) (botDPRing A.obj) (diagonal A n) h
  exact ⟨f, fun i x => (RingHom.congr_fun hf (factor A i x)).trans (diagonal_factor i x)⟩

/-- The different copies agree modulo the PD ideal. -/
theorem vertex_mod (i j : Fin (n+1)) (x : A.obj) :
    Ideal.Quotient.mk (envelope A n).object.ideal (vertex A i x) =
    Ideal.Quotient.mk _ (vertex A j x) := by
  apply Ideal.Quotient.eq.mpr
  change (envelope A n).algebraMap.toRingHom _ - (envelope A n).algebraMap.toRingHom _ ∈ _
  rw [← map_sub]
  apply (envelope A n).algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  change diagonal A n (factor A i x - factor A j x) = 0
  rw [map_sub, diagonal_factor, diagonal_factor, sub_self]

/-- PD maps out of the diagonal envelope are determined on all vertices. -/
theorem vertex_ext {T : DividedPowerRing.{0}} (f g : (envelope A n).object ⟶ T)
    (he : ∀ i x, f (vertex A i x) = g (vertex A i x)) : f = g :=
  lift_ext _ _ f g (tensor_ext _ _ he)

/-- Simultaneous action of a smooth-algebra morphism and a map of vertex sets. -/
theorem exists_reindex (f : A ⟶ B) (u : Fin (n+1) → Fin (m+1)) :
    ∃ t : (envelope A n).object ⟶ (envelope B m).object,
      ∀ i x, t (vertex A i x) = vertex B (u i) (f.hom.hom x) := by
  obtain ⟨p, hp⟩ := tensor_lift (A := A) (fun i => (vertex B (u i)).comp f.hom.hom)
  let q := Ideal.Quotient.mk (envelope B m).object.ideal
  have he : q.comp p = ((q.comp (vertex B (u 0))).comp f.hom.hom).comp (diagonal A n) := by
    apply tensor_ext
    intro i x
    simp only [RingHom.comp_apply, hp, diagonal_factor]
    exact vertex_mod _ _ _
  have hc : (RingHom.ker (diagonal A n)).map p ≤ (envelope B m).object.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change p x ∈ (envelope B m).object.ideal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (RingHom.congr_fun he x).trans ((congrArg ((q.comp (vertex B (u 0))).comp f.hom.hom)
      (RingHom.mem_ker.mp hx)).trans (map_zero _))
  obtain ⟨t, ht⟩ := exists_lift (envelope A n) _ p hc
  exact ⟨t, fun i x => (RingHom.congr_fun ht (factor A i x)).trans (hp i x)⟩

/-- Paper: Proposition I.1.7.2.1, p. 50. Relabelling on the classical PD envelope. -/
def reindex (f : A ⟶ B) (u : Fin (n+1) → Fin (m+1)) :=
  (exists_reindex f u).choose

/-- The PD map sends a coefficient in vertex i to its image in vertex u(i). -/
theorem reindex_vertex (f : A ⟶ B) (u : Fin (n+1) → Fin (m+1)) (i) (x) :
    reindex f u (vertex A i x) = vertex B (u i) (f.hom.hom x) :=
  (exists_reindex f u).choose_spec i x

end

section

variable {D E F : DividedPowerRing.{0}}

/-- Paper: Proposition I.1.7.2.1, p. 50. Factorial completion, with the completed
base acting by setting q equal to one. -/
@[expose] def complete (D : DividedPowerRing.{0}) : CommAlgCat.{0} Sh :=
  let R := (pdSystem D.dividedPowers).limit
  letI := ((algebraMap ℤ R).comp completedBaseAug).toAlgebra
  CommAlgCat.of Sh R

/-- The map of factorial completions associated to a PD morphism. -/
@[expose] def completeMap (f : D ⟶ E) : complete D ⟶ complete E :=
  CommAlgCat.ofHom (R := Sh) (X := (complete D : Type)) (Y := (complete E : Type))
    (show complete D →ₐ[Sh] complete E from
      { pdMap f.isDPMorphism with
        commutes' := fun r => map_intCast (pdMap f.isDPMorphism) (completedBaseAug r) })

/-- The map on a residue class is given by the original PD map. -/
theorem completeMap_val (f : D ⟶ E) (z : complete D) (n : ℕ) (x : D)
    (hx : z.val n = Ideal.Quotient.mk _ x) :
    (completeMap f z).val n = Ideal.Quotient.mk _ (f x) := by
  change Ideal.quotientMap _ f.toRingHom (pd_le f.isDPMorphism n) (z.val n) = _
  rw [hx]
  rfl

/-- The identity fixes all factorial residues. -/
theorem completeMap_id (D : DividedPowerRing.{0}) : completeMap (𝟙 D) = 𝟙 _ := by
  ext z
  apply Subtype.ext
  funext n
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val n)
  exact (completeMap_val (𝟙 D) z n x hx.symm).trans hx

/-- The composite acts by the composite on every factorial residue. -/
theorem completeMap_comp (f : D ⟶ E) (g : E ⟶ F) :
    completeMap (f ≫ g) = completeMap f ≫ completeMap g := by
  ext z
  apply Subtype.ext
  funext n
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (z.val n)
  exact (completeMap_val (f ≫ g) z n x hx.symm).trans
    (completeMap_val g _ n (f x) (completeMap_val f z n x hx.symm)).symm

end

section

variable {A B C : SmoothZ} {n m k : ℕ}

/-- Identity relabelling of the diagonal envelope. -/
theorem reindex_id (A : SmoothZ) (n : ℕ) :
    reindex (𝟙 A) (id : Fin (n+1) → _) = 𝟙 _ :=
  vertex_ext _ _ (fun i x => reindex_vertex _ _ i x)

/-- Substitution in two successive maps of diagonals. -/
theorem reindex_comp (f : A ⟶ B) (g : B ⟶ C) (u : Fin (n+1) → Fin (m+1)) (v : Fin (m+1) → Fin (k+1)) :
    reindex f u ≫ reindex g v = reindex (f ≫ g) (v ∘ u) := by
  apply vertex_ext
  intro i x
  change reindex g v (reindex f u (vertex A i x)) = _
  rw [reindex_vertex, reindex_vertex, reindex_vertex]
  rfl

/-- Paper: Proposition I.1.7.2.1, p. 50. The map on completed diagonal envelopes.
It also applies to functions which do not preserve the vertex order. -/
@[expose] def map (f : A ⟶ B) (u : Fin (n+1) → Fin (m+1)) :=
  completeMap (reindex f u)

/-- The identity acts trivially on the completed nerve. -/
theorem map_id (A : SmoothZ) (n : ℕ) :
    map (𝟙 A) (id : Fin (n+1) → _) = 𝟙 _ := by
  rw [map, reindex_id, completeMap_id]

/-- Composition for simultaneous maps of the algebra and vertex set. -/
theorem map_comp (f : A ⟶ B) (g : B ⟶ C) (u : Fin (n+1) → Fin (m+1)) (v : Fin (m+1) → Fin (k+1)) :
    map f u ≫ map g v = map (f ≫ g) (v ∘ u) := by
  rw [map, map, map, ← completeMap_comp, reindex_comp]

/-- Paper: Proposition I.1.7.2.1, p. 50. The classical cosimplicial algebra V. -/
@[expose] def nerve (A : SmoothZ) : SimplexCategory ⥤ CommAlgCat.{0} Sh where
  obj a := complete (envelope A a.len).object
  map u := map (𝟙 A) u.toOrderHom
  map_id a := map_id A a.len
  map_comp u v := by
    rw [map_comp, Category.id_comp]
    rfl

/-- Paper: Proposition I.1.7.2.1, p. 50. Strict functoriality in all smooth rings. -/
@[expose] def diagram : SmoothZ ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Sh) where
  obj := nerve
  map f := {
    app := fun a => map f (id : Fin (a.len+1) → _)
    naturality := by
      intro a b u
      dsimp only [nerve]
      rw [map_comp, map_comp, Category.id_comp, Category.comp_id]
      rfl }
  map_id A := NatTrans.ext (funext fun a => map_id A a.len)
  map_comp f g := NatTrans.ext (funext fun a =>
    (map_comp f g (id : Fin (a.len+1) → _) id).symm)

end

end Masullo.ADII.Affine.ClassicalCech
