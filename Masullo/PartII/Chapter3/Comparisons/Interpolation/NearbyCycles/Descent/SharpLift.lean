module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericWithTorsion
import TauCeti.RingTheory.AdicCompletion.Basic

/-! Complete II.3.8.4.1. Multiplicative lifts from a perfect reduction
are unique. This will force naturality on the punctured rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
open TauCeti Perfection

/-- Agreement modulo p suffices to compare multiplicative maps out
of any perfect monoid, including into rings with p-torsion. -/
public theorem unique_lift (p : ℕ) [Fact p.Prime] {M : Type*} [CommMonoid M]
    [PerfectRing M p] {B : Type*} [CommRing B] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (f g : M →* B) (h : ∀ x, Ideal.Quotient.mk (Ideal.span {(p : B)}) (f x) =
      Ideal.Quotient.mk _ (g x)) : f = g := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact MonoidHom.ext fun _ ↦ Subsingleton.elim _ _
  have : Fact (¬ IsUnit (p : B)) :=
    ⟨(inferInstance : IsHausdorff (Ideal.span {(p : B)}) B).not_isUnit_of_span_singleton⟩
  apply (liftMonoidHom p M B).injective
  apply MonoidHom.ext
  intro x
  apply (quotientMulEquiv p (Ideal.span {(p : B)})).injective
  apply extMonoid
  intro n
  exact h ((powMulEquiv M (p ^ n)).symm x)

/-- Restricting to the unlocalized ring detects equality of multiplicative
maps from a Laurent reduction. -/
public theorem localized_ext {A E : Type*} [CommRing A] [CommRing E] [Algebra A E]
    (S : Submonoid A) [IsLocalization S E] (p : ℕ) {W : Type*} [CommMonoid W]
    (f g : ModP E p →* W) (h : ∀ x : A,
      f (Ideal.Quotient.mk _ (algebraMap A E x)) = g (Ideal.Quotient.mk _ (algebraMap A E x))) :
    f = g := by
  apply MonoidHom.ext
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj S y
  let π := Ideal.Quotient.mk (Ideal.span {(p : E)})
  have hu := ((IsLocalization.map_units E s).map π).map g
  apply hu.mul_right_cancel
  change f (π y) * g (π (algebraMap A E s.val)) = g (π y) * g (π (algebraMap A E s.val))
  exact (congrArg (f (π y) * ·) (h s.val).symm).trans (by
    rw [← map_mul f, ← map_mul g, ← map_mul π, hx]
    exact h x)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Sharp
