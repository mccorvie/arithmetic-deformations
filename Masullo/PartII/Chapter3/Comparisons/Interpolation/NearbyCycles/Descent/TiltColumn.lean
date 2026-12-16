module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRows

/-! Complete II.3.8.4.1. Eliminating a pivot column in a
system of relations for cochains. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

variable {p : ℕ} {X Y : Stage.{u} p} {I J : Type*} [Fintype I] {s : Finset J}
    {z : X.A} {M : I → J → X.R} {b : I → X.R} {x : I → X.A} {w : J → X.S}

local notation "j₀" => algebraMap X.R X.A

variable [DecidableEq J]

private theorem sumColumn (k : I → X.R) {v : J} {a : X.R}
    (h : ∀ i, M i v = a * k i) :
    ∑ i, j₀ (M i v) * x i = j₀ a * (∑ i, j₀ (k i) * x i) := by
  rw [Finset.mul_sum]
  simp only [h, map_mul, mul_assoc]

private theorem remove (H : Relations X z s M b x w)
    (u : I) (v : J) (hv : v ∈ s) (k : I → X.R)
    (hk : ∀ i, M i v = M u v * k i) (hd : ∀ j ∈ s, M u v ∣ M u j) :
    Relations X (z - j₀ (b u) * (∑ i, j₀ (k i) * x i)) (s.erase v)
      (fun i j ↦ M i j - M u j * k i) (fun i ↦ b i - b u * k i) x w := by
  constructor
  · rw [H.value, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, map_mul, sub_mul, mul_assoc]
  · intro i
    have h0 : X.f (M i v - M u v * k i) * w v = 0 := by
      rw [hk i, sub_self, map_zero, zero_mul]
    have he := Finset.sum_erase_add s (fun j ↦ X.f (M i j - M u j * k i) * w j) hv
    rw [h0, add_zero] at he
    rw [he, map_sub, map_mul, H.rows u, H.rows i, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sub, map_mul, sub_mul, mul_right_comm (X.f (M u j)) (w j)]
  · intro j hj
    have hjs := (Finset.mem_erase.mp hj).2
    obtain ⟨c, hc⟩ := hd j hjs
    have ht := (residual X.d X.U 3).sub_mem (H.cols j hjs) (mul_mem (H.cols v hv) c)
    rw [sumColumn k hk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at ht
    convert ht using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, sub_mul, hc, map_mul, map_mul, mul_assoc, mul_assoc,
      mul_left_comm (j₀ c) (j₀ (M u v))]

/-- The removed contribution can be approximated with arbitrarily small
fractional loss. Failure therefore persists on a shorter system. -/
public theorem Relations.eliminate [Fact p.Prime] (H : Relations X z s M b x w)
    (hz : ¬ Approx p X.d X.U z) (u : I) (v : J) (hv : v ∈ s)
    (ha : M u v ∣ X.d ^ 3) (hd : ∀ i, ∀ j ∈ s, M u v ∣ M i j) :
    ∃ z' M' b', Relations X z' (s.erase v) M' b' x w ∧ ¬ Approx p X.d X.U z' := by
  choose k hk using fun i ↦ hd i v hv
  have hc := H.cols v hv
  rw [sumColumn k hk] at hc
  have he := transfer X.stable X.charA X.cover ha (H.row_dvd u (hd u)) hc
  refine ⟨_, _, _, remove H u v hv k hk (hd u), fun h ↦ hz ?_⟩
  simpa only [sub_add_cancel] using h.add he X.stable X.charA

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
