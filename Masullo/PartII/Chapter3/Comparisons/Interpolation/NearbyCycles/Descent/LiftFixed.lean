module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowDerived
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowAction

/-! Complete II.3.8.4.1. Completing each term of a p-torsion-free
Laurent diagram preserves the fixed complex after derived reduction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open CategoryTheory PrimeComparison ArtinSchreier Choices
attribute [local instance] HasDerivedCategory.standard
universe u

variable (p : Nat.Primes) {X : CosimplicialObject CommRingCat.{u}} (φ : X ⟶ X)

/-- The termwise completion map. -/
@[expose] public def inclusion (X : CosimplicialObject CommRingCat.{u}) :
    X ⟶ X ⋙ completion p.val := Functor.whiskerLeft X (unit p.val)

/-- The completed Frobenius. -/
@[expose] public def action :
    X ⋙ completion p.val ⟶ X ⋙ completion p.val :=
  Functor.whiskerRight φ (completion p.val)

/-- Frobenius commutes with completion over the integers. -/
public theorem square :
    φ ≫ inclusion p X = inclusion p X ≫ action p φ :=
  NatTrans.ext (funext fun a ↦ (unit p.val).naturality (φ.app a))

/-- Reduction identifies the diagrams as cosimplicial rings. -/
public theorem mod_iso (X : CosimplicialObject CommRingCat.{u}) :
    IsIso ((reduced p).map (inclusion p X)) := by
  have (a : SimplexCategory) : IsIso (((reduced p).map (inclusion p X)).app a) := by
    let e := RingEquiv.ofBijective _ (bijective p.val (X.obj a))
    exact e.toCommRingCatIso.isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- The completed action still lifts the absolute Frobenius. -/
public theorem action_power (hp : (reduced p).map φ = power p X) :
    (reduced p).map (action p φ) = power p (X ⋙ completion p.val) := by
  have := mod_iso p X
  apply (cancel_epi ((reduced p).map (inclusion p X))).mp
  rw [← Functor.map_comp, ← square, Functor.map_comp, hp]
  exact NatTrans.ext (funext fun a ↦ ((absoluteFrobenius p).naturality
    ((inclusion p X).app a)).symm)

/-- Completion is an equivalence of the alternating Artin–Schreier fibres. -/
public theorem quasiIso_fibre (X : CosimplicialObject CommRingCat.{u}) :
    QuasiIso ((alternatingFibre p).map (inclusion p X)) := by
  have := mod_iso p X
  exact BaseOpen.quasiIso_cocone _ _ _
    (FiniteFixed.sub_comm _ _ _ (powerMap_naturality p (inclusion p X)))
    (inferInstanceAs (QuasiIso (cochains.map ((reduced p).map (inclusion p X)))))

/-- The integral arrow on fixed complexes. -/
@[expose] public def toCompleted : fixedObject φ ⟶ fixedObject (action p φ) :=
  induced φ (action p φ) (inclusion p X) (square p φ)

/-- All powers of p are handled by this same arrow. -/
public theorem invert (hp : (reduced p).map φ = power p X)
    (hx : ∀ a, IsLeftRegular (p.val : X.obj a)) (n : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ n)).map (toCompleted p φ)) :=
  FiniteFixed.isIso_derivedReduction_pow _ p.val
    (Reflection.invert_induced p φ (action p φ) (inclusion p X) (square p φ) hp
      (action_power p φ hp) hx (fun a ↦ regular _ _ (hx a)) (quasiIso_fibre p X)) n

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
