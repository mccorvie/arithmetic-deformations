module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltIntegral
import TauCeti.RingTheory.IntegralClosure.PRootClosure
import Mathlib.RingTheory.LocalProperties.Reduced

/-! Complete II.3.8.4.1. Reflection of divisibility across a punctured cover
of a perfect characteristic-p ring with a uniform loss of precision. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
universe u

open TauCeti
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    [CharP R p] [PerfectRing R p] {d : R} {f : R →+* S}

local notation "U" => Localization.Away d
local notation "j" => algebraMap R (U)

include hp in
private theorem reduced : IsReduced R := by
  apply (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr
  intro x hx
  exact (PerfectRing.bijective_frobenius (R := R) (p := p)).injective
    (hx.trans (zero_pow hp.out.ne_zero).symm)

include hp in
private theorem roots (d : R) :
    (⊥ : Subalgebra R (Localization.Away d)).IsPRootClosed p := by
  have h := reduced (R := R) (p := p)
  let L := Localization.Away d
  apply Subalgebra.isPRootClosed_iff.mpr
  intro x hx
  rcases subsingleton_or_nontrivial L with hL | hL
  · exact Algebra.mem_bot.mpr ⟨0, Subsingleton.elim _ _⟩
  have : CharP L p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (algebraMap R L), CharP.cast_eq_zero, map_zero]
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp hx
  obtain ⟨z, hz⟩ := (PerfectRing.bijective_frobenius (R := R) (p := p)).surjective y
  refine Algebra.mem_bot.mpr ⟨z, (frobenius_inj L p) ?_⟩
  change algebraMap R L z ^ p = x ^ p
  rw [← map_pow, show z ^ p = y from hz, hy]

include hp in
private theorem clear {z : U} (h : IsIntegral R z) : j d * z ∈ (⊥ : Subalgebra R (U)) := by
  have hz : z ∈ awayCompleteIntegralClosure d (U) :=
    integralClosure_le_awayCompleteIntegralClosure h
  obtain ⟨k, hk⟩ := mem_awayCompleteIntegralClosure.mp hz
  apply (roots (p := p) d).mem_of_pow_pow_mem (n := k)
  have he : k ≤ p ^ k := (Nat.lt_two_pow_self (n := k)).le.trans
    (Nat.pow_le_pow_left hp.out.two_le _)
  obtain ⟨a, ha⟩ := hk (p ^ k)
  rw [Algebra.smul_def, map_pow] at ha
  refine Algebra.mem_bot.mpr ⟨d ^ (p ^ k - k) * a, ?_⟩
  rw [map_mul, ha, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he, mul_pow]

include hp in
/-- If f(x) is divisible by the (n+2)nd power of f(d), then x is
divisible by the nth power of d, up to d-torsion. In particular d*x
is literally divisible by d^(n+1). -/
public theorem bound (hf : ArcUntilt.Covers d f) {n : ℕ} {x : R}
    (hx : f d ^ (n+2) ∣ f x) : d ^ (n+1) ∣ d * x := by
  let u := (IsLocalization.Away.invSelf d : U)
  have hu : j d * u = 1 := IsLocalization.Away.mul_invSelf _
  let z := j x * u ^ (n+1)
  have hz : z * j d ^ (n+1) = j x := by
    dsimp only [z]
    rw [mul_assoc, ← mul_pow, mul_comm u, hu, one_pow, mul_one]
  have hi := integral hf (n := n+1) hx z hz (IsLocalization.Away.algebraMap_isUnit _)
  obtain ⟨y, hy⟩ := Algebra.mem_bot.mp (clear (p := p) hi)
  have he : j (d ^ n * y) = j x := by
    rw [map_mul, map_pow, hy, ← mul_assoc, ← pow_succ, mul_comm, hz]
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq d he
  have h0 : d * (d ^ n * y - x) = 0 := by
    have := reduced (R := R) (p := p)
    refine IsReduced.eq_zero _ ⟨m+1, ?_⟩
    rw [mul_pow, pow_succ d, pow_succ' (_ - _), mul_mul_mul_comm, mul_sub, hm, sub_self, zero_mul]
  rw [mul_sub, sub_eq_zero, ← mul_assoc, ← pow_succ'] at h0
  exact ⟨y, h0.symm⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltBound
