module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Laurent
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Complete II.3.8.4.1. The comparison row on adjoining the completion
before inverting the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open TauCeti

variable {R : Type*} [CommRing R] (t : R)
local notation "I" => Ideal.span (singleton t : Set R)
local notation "S" => AdicCompletion (I) R
local notation "ι" => algebraMap R (S)

private theorem dense (n : ℕ) (b : S) : ∃ a : R, ι t ^ n ∣ b - ι a := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (I) R n b)
  have hm : b - ι a ∈ ((I) ^ n • ⊤ : Submodule R (S)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _),
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ha.symm.trans (AdicCompletion.eval_of (I) R n a).symm
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨z, _, hz⟩ := hm
  exact ⟨a, z, by rw [← map_pow, ← Algebra.smul_def, hz]⟩

private theorem detects (n : ℕ) (a : R) (ha : ι t ^ n ∣ ι a) : t^n ∣ a := by
  let q := AdicCompletion.evalₐ (I) n
  have h (r : R) : q (ι r) = Ideal.Quotient.mk ((I)^n) r :=
    AdicCompletion.evalₐ_of (I) n r
  have hz : q (ι (t^n)) = 0 := by
    rw [h, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨z, hz'⟩ := ha
  have he : q (ι a) = 0 := by rw [hz', ← map_pow, map_mul, hz, zero_mul]
  rwa [h, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at he

private theorem contractCompletion {p : ℕ} (hp : p.Prime) (hR : (p : R) = 0) :
    Contracts p (ι t) := by
  have hc : IsAdicComplete ((I).map ι) (S) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (M := R) (Submodule.fg_span_singleton t))
  rw [Ideal.map_span, Set.image_singleton] at hc
  exact contracts_of_complete hp (by rw [← map_natCast ι, hR, map_zero]) .of_isAdicComplete

/-- Completion of an Artin–Schreier contracting pair preserves the kernel
and cokernel on the generic open, even for a non-separated source. -/
public theorem completed_row {p : ℕ} (hp : p.Prime) (hR : (p : R) = 0) (hr : Contracts p t)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra (S) B]
    [IsLocalization.Away t A] [IsLocalization.Away (ι t) B]
    (g : A →+* B) (comm : ∀ r, g (algebraMap R A r) = algebraMap (S) B (ι r)) :
    (∀ y, ∃ x z, y = g x + (z - z^p)) ∧
    (∀ x y, g x = y - y^p → ∃ z, x = z - z^p ∧ y = g z) ∧
    (∀ x, x - x^p = 0 → g x = 0 → x = 0) := by
  have hA : (p : A) = 0 := by rw [← map_natCast (algebraMap R A), hR, map_zero]
  have hB : (p : B) = 0 := by rw [← map_natCast g, hA, map_zero]
  exact exact_row hp hA hB hr (contractCompletion t hp hR) (algebraMap R A) (algebraMap (S) B) g
    (reflect t ι g comm (detects t)) (approximate t ι g comm (dense t))

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
