module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.AdjacentCoefficients

/-! Complete I.3.5.7. The logarithm and exponential preserve compatible vectors in consecutive quotient modules. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

namespace LogData
variable {m : ℕ} {B C T M N W : Type} [CommRing B] [CommRing C] [CommRing T]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module C N]
    [AddCommGroup W] [Module T W]
    (P : LogData (m+1) B) (Q : LogData m C) (a : B →+* T) (b : C →+* T)
    (f : M →+ W) (g : N →+ W)

private theorem compare_step {x : B} {y : C} (ht : a x = b y)
    (hf : ∀ c z, f (c • z) = a c • f z) (hg : ∀ c z, g (c • z) = b c • g z)
    {D : M →+ M} {E : N →+ N}
    (he : ∀ v w, f v = g w → f (D v) = g (E w))
    (v : M) (w : N) (hv : f v = g w) (j : ℕ) :
    f (D ((fun t => x • D t)^[j] v)) = g (E ((fun t => y • E t)^[j] w)) := by
  induction j with
  | zero => exact he v w hv
  | succ n ih =>
    apply he
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ w,hf,hg,ht,ih]

theorem adjacent_log {x : B} {y : C} (h : a P.h = b Q.h) (ht : a x = b y)
    (hf : ∀ c z, f (c • z) = a c • f z) (hg : ∀ c z, g (c • z) = b c • g z)
    {D : M →+ M} {E : N →+ N}
    (he : ∀ v w, f v = g w → f (D v) = g (E w))
    (v : M) (w : N) (hv : f v = g w) :
    f (P.log x D v) = g (Q.log y E w) := by
  rw [log_apply,log_apply,hf,hg,adjacent_w P Q a b h]
  congr 1
  have hz : a P.h ^ m = 0 := by rw [h, ← map_pow, Q.nil, map_zero]
  rw [Finset.sum_range_succ,map_add,hf,map_mul,map_mul,map_pow a P.h,hz,
    mul_zero,zero_mul,zero_smul,add_zero,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hi := adjacent_inv P Q a b (j+1) (Nat.succ_pos _) (Nat.dvd_factorial
    (Nat.succ_pos _) (Nat.succ_le_succ (Finset.mem_range.mp hj).le))
  simp only [hf,hg,map_mul,map_pow,map_neg,map_one,h,hi,compare_step a b f g ht hf hg he v w hv j]

theorem adjacent_exp {x : B} {y : C} (h : a P.h = b Q.h) (ht : a x = b y)
    (hf : ∀ c z, f (c • z) = a c • f z) (hg : ∀ c z, g (c • z) = b c • g z)
    {D : M →+ M} {E : N →+ N}
    (he : ∀ v w, f v = g w → f (D v) = g (E w))
    (v : M) (w : N) (hv : f v = g w) :
    f (P.exp x D v) = g (Q.exp y E w) := by
  rw [exp_apply,exp_apply,hf,hg,adjacent_u P Q a b h]
  congr 1
  have hz : a (P.h * P.u) ^ m = 0 := by
    rw [map_mul,mul_pow,h, ← map_pow, Q.nil,map_zero,zero_mul]
  rw [Finset.sum_range_succ,map_add,hf,map_mul,map_pow,hz,
    zero_mul,zero_smul,add_zero,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hi := adjacent_inv P Q a b (j+1).factorial (Nat.factorial_pos _)
    (Nat.factorial_dvd_factorial (Nat.succ_le_succ (Finset.mem_range.mp hj).le))
  simp only [hf,hg,map_mul,map_pow,h,adjacent_u P Q a b h,hi,
    compare_step a b f g ht hf hg he v w hv j]

end LogData
end Masullo.ADII.Scholze.TaylorCrystal
