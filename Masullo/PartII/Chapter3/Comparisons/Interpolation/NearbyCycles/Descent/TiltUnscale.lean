module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPowers

/-! Complete II.3.8.4.1. Returning from a Frobenius-scaled
approximation to the original precision over perfect rings. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {p : ℕ} {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A]

private theorem pad_primitive (δ : B →ₗ[R] A) (d : R) (x : B) (z : A) {m s t : ℕ}
    (h : algebraMap R A d ^ m ∣ δ x - algebraMap R A d ^ t * z) (ht : t ≤ s) :
    ∃ y, algebraMap R A d ^ m ∣ δ y - algebraMap R A d ^ s * z := by
  refine ⟨d ^ (s-t) • x, ?_⟩
  have e := dvd_mul_of_dvd_right h (algebraMap R A d ^ (s-t))
  rw [mul_sub, ← mul_assoc _ _ z, ← pow_add, Nat.sub_add_cancel ht] at e
  rwa [map_smul, Algebra.smul_def, map_pow]

/-- Once both source and target rings have unique Frobenius roots,
one power of d absorbs the loss, independent of the precision m. -/
public theorem Powers.unscale (hB : Powers p B) (hA : Powers p A)
    (δ : B →ₗ[R] A) (hδ : ∀ x (k : ℕ), δ (x ^ p^k) = δ x ^ p^k)
    (d : R) (m : ℕ) (z : A) (h : ∃ (k t : ℕ) (x : B), t*1 < p^k ∧
      algebraMap R A d ^ (m*p^k) ∣ δ x - algebraMap R A d ^ t * z ^ p^k) :
    ∃ y, algebraMap R A d ^ m ∣ δ y - algebraMap R A d * z := by
  obtain ⟨k, t, x, ht, hx⟩ := h
  rw [mul_one] at ht
  obtain ⟨u, v, he⟩ := pad_primitive δ d x _ hx ht.le
  obtain ⟨f, hf⟩ := hB k
  obtain ⟨g, hg⟩ := hA k
  obtain ⟨y, rfl⟩ := f.surjective u
  obtain ⟨w, rfl⟩ := g.surjective v
  refine ⟨y, w, g.injective ?_⟩
  rw [hf, hδ] at he
  rw [map_sub, map_mul, map_mul, hg (δ y), hg (algebraMap _ _ d), hg z,
    hg (algebraMap _ _ d ^ m), ← pow_mul, he]

/-- Bijective Frobenius powers imply that a nilpotent vanishes, also
when the parameter is a zero divisor. -/
public theorem Powers.reduced [hp : Fact p.Prime] (hA : Powers p A) :
    IsReduced A := by
  constructor
  rintro x ⟨n, hn⟩
  obtain ⟨g, hg⟩ := hA n
  have h : n < p^n := (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left hp.out.two_le _)
  apply g.injective
  rw [map_zero, hg]
  exact pow_eq_zero_of_le h.le hn

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
