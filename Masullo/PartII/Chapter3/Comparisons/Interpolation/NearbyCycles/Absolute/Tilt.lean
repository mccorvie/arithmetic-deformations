module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Vanishing
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Residue
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Presentation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Absolute.Approximation
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TiltOpen
import TauCeti.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Complete II.3.8.4.1. The characteristic-p side of the comparison
on the base of a perfect prism with a monic root property modulo p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Absolute
open AlgebraicGeometry CategoryTheory Limits PrimeComparison EtaleCoefficients TauCeti
open Polynomial
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (BaseOpen.orbit p e) E]
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p.val : T)})
local notation "σ" => Ideal.Quotient.mk (Ideal.span {(p.val : E)})

/-- The mod-p fixed-point calculation over the perfect prism has
no nonzero cohomology away from degree zero when every positive-degree
monic polynomial has a root over the common residue ring. -/
public theorem value_tilt (he : P.ideal = Ideal.span {e})
    (perf : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : ∀ f : (ModP (T ⧸ P.ideal) p.val)[X], f.Monic → 1 ≤ f.natDegree → ∃ z, f.eval z = 0)
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} i).obj
      (value (Spec (CommRingCat.of (ModP E p.val))) p.val)) := by
  have hz : (p.val : ModP T p.val) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hE : (p.val : ModP E p.val) = 0 := by
    rw [← map_natCast σ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let D : P.Orientation := ⟨e, he⟩
  have hc := PrismTilt.reduction_complete P D perf
  rw [he, Ideal.map_span, Set.image_singleton] at hc
  have hct : Completed.Contracts p.val (π e) :=
    Completed.contracts_of_complete p.property hz .of_isAdicComplete
  let := (Ideal.quotientMap (Ideal.span {(p.val : E)}) (algebraMap T E)
    (Ideal.span_natCast_le_comap (n := p.val))).toAlgebra
  have : IsLocalization.Away (π e) (ModP E p.val) := by
    change IsLocalization (Submonoid.powers (π e)) (ModP E p.val)
    rw [← PrismTilt.orbit_mod]
    apply IsLocalization.of_surjective (BaseOpen.orbit p e) E π Ideal.Quotient.mk_surjective
      σ Ideal.Quotient.mk_surjective rfl
    simp only [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]
  exact value_vanish _ p.property hE
    (surjective p.property hz (PrismTilt.perfect perf) (π e)
      (S := ModP E p.val) hct (root_mod P D h)) i hi

end Masullo.ADIV.Interpolation.NearbyCycles.Absolute
