module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftEvaluation
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpModel
import TauCeti.RingTheory.AdicCompletion.Basic

/-! Complete II.3.8.4.1. Teichmüller lifts of constant p-power root
sequences supply the idempotents in a p-adically complete ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open Perfection

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- Every idempotent in the closed fibre lifts, without assuming regularity of p. -/
public theorem closed : Lifting (Ideal.Quotient.mk (Ideal.span {(p : A)})) := by
  refine ⟨Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · rw [Ideal.mk_ker]
    exact IsAdicComplete.le_jacobson _
  intro x hx
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨1, mul_one _, Subsingleton.elim _ _⟩
  have : Fact (¬IsUnit (p : A)) :=
    ⟨(inferInstance : IsHausdorff (Ideal.span {(p : A)}) A).not_isUnit_of_span_singleton⟩
  let z : Perfection (ModP A p) p :=
    ⟨fun _ ↦ x, fun _ ↦ hx.pow_eq (Fact.out : p.Prime).ne_zero⟩
  have hz : IsIdempotentElem z := extMonoid fun _ ↦ hx
  exact ⟨teichmuller p _ z, hz.map _, mk_teichmuller z⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
