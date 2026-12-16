module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedZero
import TauCeti.RingTheory.Perfectoid.Integral.Pi

/-! Complete II.3.8.4.1. A ring over the affine base has a single arc
refinement at p by the residue of a marked test, even without completeness. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory Limits Opposite TauCeti Coherent Reflection PrimeComparison Generic Points
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

variable (P : Prism p.val T) {B : CommAlgCat.{u} (T ⧸ P.ideal)}
local notation "𝒯" => ObjectProperty.FullSubcategory (tests p B)
local notation "F" => perfectResidue p B

open PadicTest

/-- Realize the product of the covering cells functorially on maps into it.
The index type may be empty. -/
public theorem product (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {A : Type u} [CommRing A] (ρ : B →+* A) :
    ∃ (Y : 𝒯) (w : (F).obj Y ≃+*
      (∀ I : CoveringCellIndex p.val A, MvPolynomial (TestRing.SolutionName A) A ⧸ I.val)),
      Realizes ((coveringRingHom p.val A).comp ρ) Y w := by
  cases isEmpty_or_nonempty (CoveringCellIndex p.val A) with
  | inl h => exact zero p _
  | inr h =>
    let c := coveringTest p.val A (B := A) h
    have : Fact (¬ IsUnit (p.val : c.ProdRing)) := by
      obtain ⟨i⟩ := c.nonempty
      refine ⟨fun hu ↦ IsCell.not_isUnit_p (p := p.val) (V := c.Cell i) ?_⟩
      simpa only [map_natCast] using hu.map (Pi.evalRingHom c.Cell i)
    exact exists_realization P hp (A := c.ProdRing) ((coveringRingHom p.val A).comp ρ)

/-- Every ring under B maps by an arc cover at p to the residue of a test
with a universal lifting property for its incoming arrows. -/
public theorem refine_ring (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    {A : Type u} [CommRing A] (ρ : B →+* A) :
    ∃ (Y : 𝒯) (g : A →+* (F).obj Y), IsArcAt p.val g ∧
      g.comp ρ = ((perfectMarking p B).app Y).hom ∧
      Realizes ((perfectMarking p B).app Y).hom Y (RingEquiv.refl _) := by
  obtain ⟨Y, w, hw⟩ := product P hp ρ
  let g := w.symm.toRingHom.comp (coveringRingHom p.val A)
  have hg : IsArcAt p.val g := (covering_arc p.val A).comp (IsArcAt.equiv p.val w.symm)
  have he : g.comp ρ = ((perfectMarking p B).app Y).hom :=
    RingHom.ext (fun b ↦ w.symm_apply_eq.mpr (hw.mark b).symm)
  refine ⟨Y, g, hg, he, fun _ ↦ rfl, ?_, hw.delta⟩
  intro S _ _ hs f
  obtain ⟨k, hk, hu⟩ := hw.lift hs (w.toRingHom.comp f)
  refine ⟨k, RingHom.ext (fun x ↦ w.injective (RingHom.congr_fun hk x)), ?_⟩
  intro l hl
  exact hu l (RingHom.ext (fun x ↦ congrArg w (RingHom.congr_fun hl x)))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
