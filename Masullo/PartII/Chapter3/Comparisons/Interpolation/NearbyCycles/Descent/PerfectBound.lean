module

public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.RingTheory.DeltaRing.Completion

/-! Complete II.3.8.4.1. A distinguished element in a perfect δ-ring
gives a bounded prism after completion at the two generators. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

local notation "𝔭" => Ideal.span {(p : A)}
local notation "q" => Ideal.Quotient.mk (Ideal.span {(p : A)})

private theorem reduced (hf : IsPerfect p A) (x : A) (h : q x ^ p = 0) : q x = 0 := by
  have hx : frobenius p A x ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, frobenius_apply, map_add, map_pow, h, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show (p : A) ∈ 𝔭 from Ideal.subset_span rfl),
      zero_mul, zero_add]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨z, rfl⟩ := hf.bijective.surjective y
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨z, hf.bijective.injective (by rw [hy, map_mul, map_natCast])⟩

variable {d : A}

/-- If a multiple of a distinguished element is divisible by p²,
the multiplier is divisible by p. This includes prisms with d dividing p. -/
public theorem divide (hf : IsPerfect p A) (hd : IsDistinguished p d) {x : A}
    (hx : d * x ∈ 𝔭 ^ 2) : (p : A) ∣ x := by
  have h₀ : q (d * x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by decide : 2 ≠ 0) hx)
  have h₁ : q (delta p (d * x)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa only [pow_one] using delta_mem_pow_of_mem_pow_succ
      (p := p) (I := 𝔭) (n := 1) (Ideal.subset_span rfl) hx
  have hp₀ : q (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [delta_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    hp₀, zero_mul, zero_mul, add_zero] at h₁
  have hs : (q x ^ p) ^ 2 = 0 := by
    have hu : IsUnit (q (delta p d)) := (isDistinguished_iff.mp hd).map _
    apply hu.mul_left_inj.mp
    rw [zero_mul, pow_two, mul_assoc, eq_neg_of_add_eq_zero_right h₁, mul_neg,
      ← mul_assoc, ← mul_pow, ← map_mul, mul_comm x d, h₀, zero_pow hp.out.ne_zero,
      zero_mul, neg_zero]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply reduced hf
  rw [← map_pow]
  exact reduced hf _ (by rw [map_pow]; exact pow_eq_zero_of_le hp.out.two_le hs)

/-- For a distinguished element, p-adic separation suffices for regularity. -/
public theorem regular (hf : IsPerfect p A) (hd : IsDistinguished p d) [IsHausdorff 𝔭 A] :
    IsRegular d := by
  refine isLeftRegular_iff_isRegular.mp (isLeftRegular_iff_right_eq_zero_of_mul.mpr fun x hx ↦ ?_)
  apply IsHausdorff.haus' (I := 𝔭)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd x
  | succ n ih =>
    obtain ⟨y, rfl⟩ := divide hf hd (x := x) (by rw [hx]; exact zero_mem _)
    have hy : d * y = 0 := by
      apply isLeftRegular_iff_right_eq_zero_of_mul.mp hf.isRegular_natCast.left
      rwa [mul_left_comm]
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y hy)

private theorem killed (hf : IsPerfect p A) (hd : IsDistinguished p d)
    (x : A ⧸ Ideal.span {d}) (hx : (p : A ⧸ Ideal.span {d}) ^ 2 * x = 0) :
    (p : A ⧸ Ideal.span {d}) * x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {d})), ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, rfl⟩ := divide hf hd (x := z) (by
    rw [← hz, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _)
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {d})), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨w, hf.isRegular_natCast.left ?_⟩
  dsimp only
  rw [← mul_assoc, ← pow_two, hz, mul_left_comm d]

/-- The quotient of a perfect δ-ring by any distinguished element
has p-power torsion annihilated by p. -/
public theorem bounded (hf : IsPerfect p A) (P : Prism p A)
    (hd : IsDistinguished p d) (he : P.ideal = Ideal.span {d}) : P.IsBounded := by
  rw [Prism.isBounded_iff, he]
  refine ⟨1, ?_⟩
  intro x h
  obtain ⟨m, hm⟩ := h
  rw [pow_one]
  induction m generalizing x with
  | zero => rw [pow_zero, one_mul] at hm; rw [hm, mul_zero]
  | succ n ih =>
    rw [pow_succ, mul_assoc] at hm
    apply killed hf hd
    rw [pow_two, mul_assoc]
    exact ih _ hm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
