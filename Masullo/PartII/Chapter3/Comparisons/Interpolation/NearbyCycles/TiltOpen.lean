module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Sharp
public import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Complete II.3.8.4.1. The characteristic-p Laurent open for the empty presentation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
local notation:max "orb" e:arg =>
  Submonoid.closure (Set.range (fun n : ℕ => (DeltaRing.frobenius p T)^[n] e))
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})

/-- The entire forward orbit generates exactly the powers of the equation
after reduction modulo p. -/
public theorem orbit_mod (e : T) : (orb e).map π = Submonoid.powers (π e) := by
  refine le_antisymm (Submonoid.map_le_iff_le_comap.mpr (Submonoid.closure_le.mpr ?_))
    (Submonoid.powers_le.mpr ⟨e, Submonoid.subset_closure ⟨0, rfl⟩, rfl⟩)
  rintro _ ⟨n, rfl⟩
  change π ((DeltaRing.frobenius p T)^[n] e) ∈ Submonoid.powers (π e)
  induction n with
  | zero => exact Submonoid.mem_powers _
  | succ n ih =>
    have hz : π (p : T) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Function.iterate_succ_apply', DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      hz, zero_mul, add_zero]
    exact pow_mem ih p

variable (P : Prism p T) (D : P.Orientation)
    [Fact (¬IsUnit (p : T ⧸ P.ideal))]
    {E : Type*} [CommRing E] [Algebra T E]

local notation "ι" => Ideal.quotientMap (Ideal.span {(p : E)}) (algebraMap T E)
    (Ideal.span_natCast_le_comap (n := p))

private theorem localizes [IsLocalization (orb D.gen) E] :
    letI := (ι).toAlgebra
    IsLocalization.Away (π D.gen) (ModP E p) := by
  let := (ι).toAlgebra
  change IsLocalization (Submonoid.powers (π D.gen)) (ModP E p)
  rw [← orbit_mod]
  apply IsLocalization.of_surjective (orb D.gen) E π Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {(p : E)})) Ideal.Quotient.mk_surjective rfl
  simp only [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]

/-- For a localization of the prism at the whole forward orbit of its
equation, the reduction is the tilt localized at a parameter with sharp
associated to p. -/
public def laurent (perf : Function.Bijective (DeltaRing.frobenius p T))
    (E : Type*) [CommRing E] [Algebra T E] [IsLocalization (orb D.gen) E] :
    ModP E p ≃+* Localization.Away (equiv P D perf (π D.gen)) := by
  let := (Ideal.quotientMap (Ideal.span {(p : E)}) (algebraMap T E)
    (Ideal.span_natCast_le_comap (n := p))).toAlgebra
  have := localizes P D (E := E)
  exact IsLocalization.ringEquivOfRingEquiv
    (T := Submonoid.powers (equiv P D perf (π D.gen))) _ _ (equiv P D perf)
    (Submonoid.map_powers _ (π D.gen))

/-- The isomorphism on the Laurent open restricts to the tilt identification
on functions pulled back from the prism. -/
public theorem laurent_apply (perf : Function.Bijective (DeltaRing.frobenius p T))
    [IsLocalization (orb D.gen) E] (x : T) :
    laurent P D perf E (Ideal.Quotient.mk _ (algebraMap T E x)) =
      algebraMap _ (Localization.Away (equiv P D perf (π D.gen))) (equiv P D perf (π x)) := by
  let := (ι).toAlgebra
  have := localizes P D (E := E)
  exact IsLocalization.ringEquivOfRingEquiv_eq
    (S := ModP E p) (T := Submonoid.powers (equiv P D perf (π D.gen))) (j := equiv P D perf)
    (Submonoid.map_powers _ (π D.gen)) (π x)

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
