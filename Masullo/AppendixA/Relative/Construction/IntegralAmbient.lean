module

public import Masullo.AppendixA.Relative.Construction.IntegralFraction
public import Masullo.PartI.Chapter1.Envelopes.FractionAlgebras

/-! Complete A.7.3.6. Apply the divided-power estimate to each actual
prime factor of the pre-completion envelope. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII TauCeti DeltaRing
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ

variable {P B D : Type*} [CommRing P] [Algebra S P] [CommRing B] [CommRing D]
  (L : Ambient P) (p : Nat.Primes) {m : ℕ}
local instance primeFactIntegral (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local notation "A" => Localization (L.denoms p)
local notation "ι" => algebraMap P (A)
local notation "b" => algebraMap S P
local notation "t" => ι ((b) h)

private theorem prime_unit : IsUnit (p.val : A) := by
  have hp : (p.val : P) ∈ L.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom P).toMonoidHom ≤ L.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr p.property.ne_zero),
      Int.cast_natCast _⟩
  simpa only [map_natCast] using IsLocalization.map_units (A) (⟨_, hp⟩ : L.denoms p)

private theorem prime_sum :
    ∑ i ∈ Finset.range p.val, (1 + (t)) ^ i = ι ((b) (qInt p.val)) := by
  rw [qInt_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, h, map_sub, map_one, map_sub, map_one, add_sub_cancel]

private theorem prime_frob :
    letI := L.localizationDelta p
    (t) ∣ frobenius p.val (A) (t) := by
  let := L.deltaRing p
  let := L.localizationDelta p
  rw [← (L.localizationCoeff_isDeltaMap p).map_frobenius]
  apply map_dvd
  rw [h, map_sub, map_one, map_sub, map_one, L.frobenius_deltaRing p,
    L.adams_q _ p.property.ne_zero]
  exact sub_one_dvd_pow_sub_one _ _

private theorem prime_frac (x : P) :
    letI := L.localizationDelta p
    IsUnit (∑ i ∈ Finset.range p.val, (1 + (t)) ^ i) ∧
      (∑ i ∈ Finset.range p.val, (1 + (t)) ^ i) * L.fraction p x =
        frobenius p.val (A) (ι x) := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let d : L.denoms p := ⟨(b) (qInt p.val), by
    apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
    exact Submonoid.subset_closure ⟨0, rfl⟩⟩
  rw [prime_sum, ← (L.localizationCoeff_isDeltaMap p).map_frobenius,
    L.frobenius_deltaRing]
  refine ⟨IsLocalization.map_units (A) d, ?_⟩
  exact (congrArg (ι d.val * ·)
    (Localization.mk_eq_mk'_apply (L.lambda.adams p.val x) d)).trans
      (IsLocalization.mk'_spec' _ _ d)


private theorem coefficients (f : (A) →+* D) (g : B →+* D) (k : P →+* B)
    (he : ∀ z, f (ι z) = g (k z)) (x : P) (n : ℕ) :
    letI := L.localizationDelta p
    ι x ∈ through p.val (g.range.comap f) n := by
  let := L.deltaRing p
  let := L.localizationDelta p
  induction n generalizing x with
  | zero => exact zero_iff.mpr ⟨k x,(he x).symm⟩
  | succ n ih =>
    refine succ_iff.mpr ⟨ih x, ?_⟩
    rw [← (L.localizationCoeff_isDeltaMap p).map_delta]
    exact ih _

private theorem small (f : (A) →+* D) (g : B →+* D) {r : A} (hr : (p.val : A) * r = 1)
    (hs : IsUnit (m.factorial : B)) (hle : p.val ≤ m) : f r ∈ g.range := by
  have hu : IsUnit (p.val : B) := isUnit_of_dvd_unit
    (Nat.cast_dvd_cast (Nat.dvd_factorial p.property.pos hle)) hs
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  refine ⟨z, (hu.map g).mul_left_cancel ?_⟩
  rw [← map_mul, hz, map_one, map_natCast, ← map_natCast f, ← map_mul, hr, map_one]

/-- The restriction of a rational evaluation to the p-th fractional
algebra takes values in the integral lattice after inverting m!. -/
theorem prime_integral (f : (A) →+* D) (g : B →+* D) (k : P →+* B)
    (J : Ideal P) (he : ∀ z, f (ι z) = g (k z))
    (hs : IsUnit (m.factorial : B)) (hm : k ((b) h) ^ m = 0)
    (hj : ∀ x ∈ J, k x ∈ increments B) (y : L.Ef J p) : f y.val ∈ g.range := by
  let := L.localizationDelta p
  obtain ⟨r,hr⟩ := (prime_unit L p).exists_right_inv
  have ht : (f (t)) ^ m = 0 := by rw [he, ← map_pow, hm, map_zero]
  refine Algebra.adjoin_induction (p := fun z _ => f z ∈ g.range)
    ?_ (fun z => ⟨k z, (he z).symm⟩) ?_ ?_ y.property
  · rintro _ ⟨x,hx,n,rfl⟩
    obtain ⟨hu,ha⟩ := prime_frac L p x
    exact fraction f g hr (small L p f g hr hs) (coefficients L p f g k he _) ht
      (prime_frob L p) (coefficients L p f g k he x) ⟨k x,hj x hx,he x⟩ hu ha n
  · intro x y _ _ hx hy
    rw [map_add]
    exact g.range.add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact g.range.mul_mem hx hy

end Masullo.ADI.Scholze.Construction.IntegralOrbit
