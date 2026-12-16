module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Change
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD

/-! Complete I.3.5.4.1, p. 106, lines 8292–8303. The single block
of fixed coordinates is the coefficient ring of a tensor product,
and only the moving labels are copied. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," a "]" =>
  MvPolynomial (Fin (SimplexCategory.len a + 1) × {v // v ∈ Subtype.val V}) A₀

open MvPolynomial

/-- The closed algebra of the relative crystalline site. -/
@[expose] def base (E : Sm) : CrisBase Z₀ where
  R := E.obj
  alg := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
  extends_pd := by
    let f := (algebraMap R E.obj).comp F.x.toRingHom
    have h : (Z₀).ideal.map f = ⊥ := Ideal.map_bot
    refine ⟨h.symm ▸ dividedPowersBot _, ?_⟩
    exact DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm
      (fun x hx => (Set.notMem_empty x hx).elim) (fun x hx => (Set.notMem_empty x hx).elim)

/-- Étaleness of the frame and smoothness over R suffice for GB's smooth
identity presentation. -/
theorem smooth (E : Sm) : Algebra.Smooth Z₀ (base F E).R := by
  let := F.x.toRingHom.toAlgebra
  let := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
  have : IsScalarTower A₀ R E.obj := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale A₀ R := F.etale
  have : Algebra.Smooth R E.obj := E.property
  exact Algebra.Smooth.comp A₀ R E.obj

theorem finite (E : Sm) : Algebra.FiniteType Z₀ (base F E).R := by
  have := smooth F E
  infer_instance

attribute [local instance] smooth finite

/-- The identity presentation, with all tensor products over the common block. -/
@[expose] def identity (E : Sm) : Presentation A₀ :=
  Presentation.diagonal (base F E)

variable (V : generators F E) (a : SimplexCategory)
local notation "P[" V "]" => MvPolynomial {v // v ∈ Subtype.val V} Z₀

/-- The smooth polynomial presentation on precisely the chosen labels. -/
@[expose] def labels : Presentation A₀ where
  base := base F E
  P := P[V]
  π := aeval (fun v : V.val => v.val)
  onto := by
    let := ((algebraMap R E.obj).comp F.x.toRingHom).toAlgebra
    have hv := (mem_generators_iff F E V.val).mp V.property
    have he : Set.range (fun v : V.val => v.val) = (V.val : Set E.obj) := by
      ext x
      exact ⟨fun ⟨v,h⟩ => h ▸ v.property, fun h => ⟨⟨x,h⟩, rfl⟩⟩
    change Function.Surjective (aeval (R := A₀) (fun v : V.val => v.val))
    rw [← AlgHom.range_eq_top, aeval_range, he]
    exact hv

theorem labels_X (v : V.val) : (labels F V).π (X v) = v.val :=
  aeval_X (R := Z₀) (S₁ := (base F E).R) (fun w : V.val => w.val) v

local notation "T" => PiTensorProduct Z₀ (fun _ : Fin (a.len + 1) => P[V])
local notation "ε" => AffineCris.tensorAugmentation (base F E) (Presentation.π (labels F V)) (SimplexCategory.len a)

/-- A variable in block j goes into tensor factor j. -/
@[expose] def blocks : B[V,a] →+* T :=
  eval₂Hom (algebraMap Z₀ T)
    (fun jv => PiTensorProduct.singleAlgHom (R := Z₀)
      (A := fun _ : Fin (a.len+1) => P[V]) jv.1 (X jv.2))

theorem blocks_X (j : Fin (a.len+1)) (v : V.val) :
    blocks F V a (X (j,v)) =
      PiTensorProduct.singleAlgHom (R := Z₀) (A := fun _ : Fin (a.len+1) => P[V]) j (X v) :=
  eval₂Hom_X' _ _ _

theorem blocks_C (t : A₀) :
    blocks F V a (C t) = algebraMap Z₀ T t :=
  eval₂Hom_C _ _ _

theorem blocks_eval : (ε).toRingHom.comp (blocks F V a) = evaluation₀ F V a := by
  apply MvPolynomial.ringHom_ext
  · intro t
    erw [RingHom.comp_apply, blocks_C, evaluation₀, eval₂Hom_C]
    exact (ε).commutes t
  · rintro ⟨j,v⟩
    erw [RingHom.comp_apply, blocks_X, evaluation₀, eval₂Hom_X']
    exact (AlgHom.congr_fun ((AffineCris.exists_tensorAugmentation (base F E)
      (labels F V).π a.len).exists.choose_spec j) (X v)).trans (labels_X F V v)

private theorem blocks_bijective : Function.Bijective (blocks F V a) := by
  let D := MvPolynomial (Fin (a.len+1) × ↥V.val) Z₀
  let b : Fin (a.len+1) → P[V] →ₐ[Z₀] D := fun j => rename (Prod.mk j)
  obtain ⟨g,hg⟩ := (labels F V).tensorLift b
  let f : D →ₐ[Z₀] T := { blocks F V a with commutes' := blocks_C F V a }
  have hf (j : Fin (a.len+1)) : f.comp (b j) = PiTensorProduct.singleAlgHom (R := Z₀)
      (A := fun _ : Fin (a.len+1) => P[V]) j := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, show b j (X v) = X (j,v) from rename_X _ _]
    exact blocks_X F V a j v
  have hgf : g.comp f = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨j,v⟩
    exact (congrArg g (blocks_X F V a j v)).trans
      ((AlgHom.congr_fun (hg j) (X v)).trans (rename_X _ _))
  have hfg : f.comp g = AlgHom.id _ _ := by
    apply PiTensorProduct.algHom_ext
    intro j
    erw [AlgHom.comp_assoc, hg, hf]
    rfl
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, AlgHom.congr_fun hgf, AlgHom.congr_fun hfg⟩

/-- The polynomial and tensor presentations of the relative diagonal agree
over A₀ for all vertex counts, including an empty list of labels. -/
def blocksEquiv : B[V,a] ≃+* T :=
  RingEquiv.ofBijective (blocks F V a) (blocks_bijective F V a)

theorem blocksEquiv_apply (x : B[V,a]) : blocksEquiv F V a x = blocks F V a x := by rfl

/-- PD maps out of the relative ordinary envelope are determined on
polynomials, including the common block. -/
theorem ordinary_ext {D : DividedPowerRing.{0}} (f g : (ordinary F V a).object ⟶ D)
    (h : ∀ x, f ((ordinary F V a).algebraMap.toRingHom x) =
      g ((ordinary F V a).algebraMap.toRingHom x)) : f = g := by
  let i := (ordinary F V a).algebraMap
  have hc : (RingHom.ker (evaluation₀ F V a)).map (g.toRingHom.comp i.toRingHom) ≤ D.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono i.ideal_comp).trans g.ideal_comp
  exact (ordinary_lift_unique F V a D _ hc).unique h (fun _ => rfl)

local notation "D" => Presentation.envelope (labels F V) (SimplexCategory.len a)
local notation "L" => ordinary F V a

private theorem exists_blocksIso :
    ∃ i : (L).object ≅ (D).object,
      ∀ x, i.hom ((L).algebraMap.toRingHom x) = (D).map (blocks F V a x) := by
  let e := blocksEquiv F V a
  let J := RingHom.ker (evaluation₀ F V a)
  let J' := RingHom.ker (ε).toRingHom
  have he : (ε).toRingHom.comp e.toRingHom = evaluation₀ F V a :=
    (congrArg (fun t => (ε).toRingHom.comp t) (RingHom.ext (blocksEquiv_apply F V a))).trans
      (blocks_eval F V a)
  have hj : J.map e.toRingHom ≤ J' := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => RingHom.mem_ker.mpr ?_
    exact (RingHom.congr_fun he x).trans (RingHom.mem_ker.mp hx)
  have hj' : J'.map e.symm.toRingHom ≤ J := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => RingHom.mem_ker.mpr ?_
    exact (RingHom.congr_fun he (e.symm x)).symm.trans
      ((congrArg (ε) (e.apply_symm_apply x)).trans (RingHom.mem_ker.mp hx))
  obtain ⟨f,hf,-⟩ := ordinary_lift_unique F V a (D).object
    ((D).map.comp e.toRingHom) (by
      erw [← Ideal.map_map]
      exact (Ideal.map_mono hj).trans (D).carries)
  obtain ⟨g,hg,-⟩ := (labels F V).envelopeLift (n := a.len) (L).object
    ((L).algebraMap.toRingHom.comp e.symm.toRingHom) (by
      erw [← Ideal.map_map]
      exact (Ideal.map_mono hj').trans (L).algebraMap.ideal_comp)
  have hfg : f ≫ g = 𝟙 _ := by
    apply ordinary_ext
    intro x
    exact (congrArg g (hf x)).trans ((RingHom.congr_fun hg (e x)).trans
      (congrArg (L).algebraMap.toRingHom (e.symm_apply_apply x)))
  have hgf : g ≫ f = 𝟙 _ := by
    apply (labels F V).vertex_ext
    intro j x
    let z : T := PiTensorProduct.singleAlgHom (R := Z₀)
      (A := fun _ : Fin (a.len+1) => P[V]) j x
    exact (congrArg f (RingHom.congr_fun hg z)).trans
      ((hf (e.symm z)).trans (congrArg (D).map (e.apply_symm_apply z)))
  exact ⟨⟨f,g,hfg,hgf⟩, fun x => (hf x).trans (congrArg (D).map (blocksEquiv_apply F V a x))⟩

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The PD isomorphism
before factorial completion, with the compatible envelope used in GB. -/
def blocksIso : (L).object ≅ (D).object := (exists_blocksIso F V a).choose

theorem blocksIso_apply (x : B[V,a]) :
    (blocksIso F V a).hom ((L).algebraMap.toRingHom x) = (D).map (blocks F V a x) :=
  (exists_blocksIso F V a).choose_spec x

theorem blocksIso_X (j : Fin (a.len+1)) (v : V.val) :
    (blocksIso F V a).hom ((L).algebraMap.toRingHom (X (j,v))) =
      (labels F V).vertex j (X v) :=
  (blocksIso_apply F V a _).trans (congrArg (D).map (blocks_X F V a j v))

theorem blocksIso_C (t : A₀) :
    (blocksIso F V a).hom ((L).algebraMap.toRingHom (C t)) =
      (labels F V).vertex (0 : Fin (a.len+1)) (C t) :=
  (blocksIso_apply F V a _).trans ((congrArg (D).map (blocks_C F V a t)).trans
    ((labels F V).vertex_base _ t).symm)

end Masullo.ADII.Scholze.SpecialComparison
