module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Covering

/-! Complete II.3.8.4.1. Lifting individual cell points suffices
to obtain an arc cover at p, even for the empty family of cells. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti PadicTest
universe u

/-- Factor the universal product cover through the candidate ring.
There is no nonemptiness or completeness assumption on the base. -/
public theorem arc_of_cells (p : ℕ) [Fact p.Prime] {B C : Type u} [CommRing B] [CommRing C]
    (f : B →+* C) (h : ∀ (A : Type u) [CommRing A] [IsCell p A] (ρ : B →+* A),
      ∃ g : C →+* A, g.comp f = ρ) : IsArcAt p f := by
  let U := fun I : CoveringCellIndex p B ↦ MvPolynomial (TestRing.SolutionName B) B ⧸ I.val
  have lifts (I : CoveringCellIndex p B) :
      ∃ g : C →+* U I, g.comp f = (Ideal.Quotient.mk I.val).comp MvPolynomial.C := by
    have : IsCell p (U I) := I.property
    exact h (U I) _
  let a := RingHom.pi fun I ↦ (lifts I).choose
  have ha : a.comp f = coveringRingHom p B :=
    RingHom.ext fun x ↦ funext fun I ↦
      (RingHom.congr_fun (lifts I).choose_spec x).trans (coveringRingHom_apply p B x I).symm
  exact IsArcAt.of_comp (show IsArcAt p (a.comp f) from ha.symm ▸ covering_arc p B)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
