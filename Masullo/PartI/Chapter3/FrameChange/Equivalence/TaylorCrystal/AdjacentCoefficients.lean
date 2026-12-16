module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogOpen

/-! Complete I.3.5.7. Consistency of the divided series coefficients across adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

namespace LogData
variable {m : ℕ} {B C T : Type} [CommRing B] [CommRing C] [CommRing T]
    (P : LogData (m+1) B) (Q : LogData m C) (a : B →+* T) (b : C →+* T)

private theorem unique_right {x y z : T} (h : x*y=1) (k : x*z=1) : y=z := by
  rw [← one_mul y, ← k, mul_comm x, mul_assoc, h, mul_one]

theorem adjacent_inv (j : ℕ) (hj : 0 < j) (hd : j ∣ (m+1).factorial) :
    a (P.inv j) = b (Q.inv j) := by
  apply unique_right (x := (j : T))
  · rw [← map_natCast a, ← map_mul, P.cancel j hj
      (dvd_trans hd (Nat.factorial_dvd_factorial (Nat.le_succ _))), map_one]
  rw [← map_natCast b, ← map_mul, Q.cancel j hj hd, map_one]

theorem adjacent_u (h : a P.h = b Q.h) : a P.u = b Q.u := by
  rw [P.series, Q.series, Finset.sum_range_succ, map_add, map_sum, map_sum]
  have hz : a P.h ^ m = 0 := by rw [h, ← map_pow, Q.nil, map_zero]
  rw [map_mul, map_mul, map_pow a P.h, hz, mul_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hi := adjacent_inv P Q a b (j+1) (Nat.succ_pos _)
    (Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ hj'.le))
  simp only [map_mul,map_neg,map_one,map_pow,h,hi]

theorem adjacent_w (h : a P.h = b Q.h) : a P.w = b Q.w := by
  apply unique_right (x := a P.u)
  · rw [← map_mul,P.unit,map_one]
  rw [adjacent_u P Q a b h, ← map_mul,Q.unit,map_one]

end LogData
end Masullo.ADII.Scholze.TaylorCrystal
