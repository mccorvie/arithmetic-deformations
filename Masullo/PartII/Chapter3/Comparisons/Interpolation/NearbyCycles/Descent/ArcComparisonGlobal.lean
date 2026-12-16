module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherSolved
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRelativeLocal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoverRow

/-! Complete II.3.8.4.1. A local comparison of nonnegative complexes on the arc
site at p is global under Čech descent on both sides. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
universe u

open CategoryTheory HomologicalComplex ArcRelative ArcHigher

variable {p : ℕ} {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

/-- The descent test with one covering ring, in all cohomological degrees. -/
@[expose] public def DescentAt (p : ℕ)
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) : Prop :=
  ∀ a : Arrow CommRingCat.{u}, IsArcAt p a.hom.hom → Descends F a

private theorem inductive_step (f : F ⟶ G) (hf : DescentAt p F) (hg : DescentAt p G)
    (hi : LocallyZero f p) (hs : LocallySurjective f p)
    (hz : ∀ R, ArcRelative.Zero (f.app R)) (n : ℕ)
    (lower : ∀ j, j < n → ∀ R, ArcRelative.Lift (f.app R) j) (R : CommRingCat.{u}) :
    ArcRelative.Lift (f.app R) n := by
  intro x y hx hy
  obtain ⟨S, a, ha, h⟩ := local_lift f hi hs R n x y hx hy
  let A := Arrow.mk a
  apply ArcRelative.pullback (f.app R) _ _ _ (square f A) (hf A ha) (hg A ha) n x y hx hy
  exact solved_total f A n hz (fun T j hj ↦ lower j hj T) x y h

/-- If both presheaves of complexes have Čech descent, a local isomorphism
on cohomology that is injective on zero cycles gives a global comparison. -/
public theorem global_of_local (f : F ⟶ G) (hf : DescentAt p F) (hg : DescentAt p G)
    (hi : LocallyZero f p) (hs : LocallySurjective f p)
    (hz : ∀ R, ArcRelative.Zero (f.app R)) (R : CommRingCat.{u}) : QuasiIso (f.app R) := by
  refine (quasiIso_iff_lift _).mpr ⟨hz R, ?_⟩
  intro n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih => exact inductive_step f hf hg hi hs hz n ih R

/-- The injective arc model satisfies the target-side descent test. -/
public theorem arc_descent
    (I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ)
    [∀ n, Injective (I.X n)] : DescentAt p (ArcResolution.sections I) :=
  fun a ha ↦ ArcResolution.coverDescent a ha I

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcComparison
