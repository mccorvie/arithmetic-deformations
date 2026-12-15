module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris.Finite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. For a pair of tests the remaining
comparison is excision for kernels of the two parallel restrictions.
All four terms in this criterion are evaluations of the given diagram. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
attribute [local instance] HasDerivedCategory.standard

variable {A B : Type u} [CommRing A] [CommRing B] {C : Type (u+1)} [Category.{u} C]
    {x y z w : C} {a : x ⟶ y} {b : x ⟶ z} {p : y ⟶ w} {q : z ⟶ w}
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)

section Singleton

/-- Matching on a singleton epi is evaluation on its target. -/
public theorem isIso_matchingComponent_singleton (a : x ⟶ y) [Epi a] :
    IsIso (matchingComponent (fun _ : PUnit.{u+1} => a) PUnit.unit K) := by
  let d := matchingComponent (fun _ : PUnit.{u+1} => a) PUnit.unit K
  have (n : ℕ) : IsIso (d.f n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro s t h
      exact Subtype.ext (funext fun i => by cases i; exact h)
    · intro s
      refine ⟨⟨fun _ => s, ?_⟩, rfl⟩
      intro i j v f g h
      have : f = g := (cancel_epi a).mp h
      subst g
      rfl
  exact HomologicalComplex.Hom.isIso_of_components d

/-- A restriction along an epi is an epimorphism of complexes for a
termwise injective diagram, by extension of singleton matching families. -/
public theorem epi_test_restriction (a : x ⟶ y) [Epi a] (hK : ∀ n, Injective (K.X n)) :
    Epi (K.asFunctor.map a) := by
  let d := fun _ : PUnit.{u+1} => a
  have : Epi (matchingAugmentation d K) :=
    epi_of_epi_f _ (fun n => matchingRestriction_epi d (K.X n))
  have : IsIso (matchingComponent d PUnit.unit K) := isIso_matchingComponent_singleton K a
  have e : matchingAugmentation d K ≫ matchingComponent d PUnit.unit K =
      K.asFunctor.map a := rfl
  rw [← e]
  infer_instance

end Singleton

/-- Matching on two epis is the pullback over their chosen intersection. -/
public theorem testPair_pullback [Epi a] [Epi b] (sq : IsPushout a b p q) :
    IsPullback (X := K.asFunctor.obj y) (Y := K.asFunctor.obj z)
      (matchingComponent (testPair a b) (some PUnit.unit) K)
      (matchingComponent (testPair a b) none K)
      (K.asFunctor.map p) (K.asFunctor.map q) := by
  have := sq.epi_inr_of_epi
  let d := fun _ : PUnit.{u+1} => a
  let e := fun _ : PUnit.{u+1} => q
  have : IsIso (matchingComponent d PUnit.unit K) := isIso_matchingComponent_singleton K a
  have : IsIso (matchingComponent e PUnit.unit K) := isIso_matchingComponent_singleton K q
  have h := matchingPullback d b (fun _ => p) e (fun _ => sq) K
  refine h.of_iso (Iso.refl _) (asIso (matchingComponent d PUnit.unit K))
    (Iso.refl _) (asIso (matchingComponent e PUnit.unit K)) ?_ ?_ ?_ ?_
  · exact (Category.id_comp (matchingComponent (testPair a b) (some PUnit.unit) K)).symm
  · exact (Category.comp_id (matchingNew d b K)).trans (Category.id_comp _).symm
  · rfl
  · rw [Iso.refl_hom, Category.id_comp]
    rfl

/-- The two-piece sequence has middle term `K(y) ⊞ K(z)` and last
term `K(w)`, with difference of the restrictions along `p` and `q`. -/
public theorem testPair_shortExact [Epi a] [Epi b] (sq : IsPushout a b p q)
    (hK : ∀ n, Injective (K.X n)) : (testPair_pullback K sq).shortComplex'.ShortExact := by
  have := sq.epi_inr_of_epi
  have := epi_test_restriction K q hK
  exact shortExact_of_pullback_epi (testPair_pullback K sq)

/-- Restrict cochains vanishing on the first test to cochains on the
second test vanishing on the intersection. -/
@[expose] public def testKernelMap (sq : IsPushout a b p q) :
    kernel (K.asFunctor.map a) ⟶ kernel (K.asFunctor.map q) :=
  kernel.map _ _ (K.asFunctor.map b) (K.asFunctor.map p)
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sq.w])

/-- After any triangulated functor, descent on the pair is equivalent
to excision for the two kernels, computed before applying the functor. -/
public theorem isIso_testPair_iff [Epi a] [Epi b] (sq : IsPushout a b p q)
    (hK : ∀ n, Injective (K.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.CommShift ℤ] [R.IsTriangulated] :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    IsIso (F.map (matchingAugmentation (testPair a b) K)) ↔
      IsIso (F.map (testKernelMap K sq)) := by
  have := epi_test_restriction K a hK
  exact isIso_toPullback_iff_kernelMap R (testPair_pullback K sq)
    (matchingAugmentation (testPair a b) K) (K.asFunctor.map a) (K.asFunctor.map b) rfl rfl
    (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, sq.w])

/-- Unreduced binary descent is equivalent to the quasi-isomorphism
on the two kernels. -/
public theorem quasiIso_testPair_iff [Epi a] [Epi b] (sq : IsPushout a b p q)
    (hK : ∀ n, Injective (K.X n)) :
    QuasiIso (matchingAugmentation (testPair a b) K) ↔ QuasiIso (testKernelMap K sq) :=
  (isIso_chartQ_map_iff _).symm.trans
    ((isIso_testPair_iff K sq hK (𝟭 _)).trans (isIso_chartQ_map_iff _))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
