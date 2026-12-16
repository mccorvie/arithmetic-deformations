module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSystem

/-! Complete II.3.8.4.1. Eliminating one column by subtracting
multiples of a row through a pivot dividing the matrix entries. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable {I J : Type*} [Fintype I] {s : Finset J} {M : I → J → R}
    {b : I → R} {x : I → S} {w : J → S}

variable [DecidableEq J]

private theorem sumColumn (k : I → R) {v : J} {a : R}
    (h : ∀ i, M i v = a * k i) :
    ∑ i, f (M i v) * x i = f a * (∑ i, f (k i) * x i) := by
  rw [Finset.mul_sum]
  simp only [h, map_mul, mul_assoc]

private theorem remove (H : System d f z s M b x w)
    (u : I) (v : J) (hv : v ∈ s) (k : I → R)
    (hk : ∀ i, M i v = M u v * k i) (hd : ∀ j ∈ s, M u v ∣ M u j) :
    System d f (z - f (b u) * (∑ i, f (k i) * x i)) (s.erase v)
      (fun i j ↦ M i j - M u j * k i) (fun i ↦ b i - b u * k i) x w := by
  constructor
  · rw [H.value, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, map_mul, sub_mul, mul_assoc]
  · intro i
    have h0 : f (M i v - M u v * k i) * w v = 0 := by
      rw [hk i, sub_self, map_zero, zero_mul]
    have he := Finset.sum_erase_add s (fun j ↦ f (M i j - M u j * k i) * w j) hv
    rw [h0, add_zero] at he
    rw [he]
    rw [map_sub, map_mul, H.rows u, H.rows i, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sub, map_mul, sub_mul, mul_right_comm (f (M u j)) (w j)]
  · intro j hj
    have hjs := (Finset.mem_erase.mp hj).2
    obtain ⟨c, hc⟩ := hd j hjs
    have ht := (H.cols j hjs).sub_mul (H.cols v hv) c
    rw [sumColumn k hk, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib] at ht
    convert ht using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, sub_mul, hc, map_mul, map_mul, mul_assoc, mul_assoc, mul_left_comm (f c) (f (M u v))]

/-- The pivot term admits an approximation. Any failure therefore
persists on a system with one fewer column. -/
public theorem System.eliminate {p : ℕ} [Fact p.Prime]
    (H : System d f z s M b x w) (hf : ArcUntilt.Covers d f) (hs : (p : S) = 0)
    (hz : ¬ Good p d f z) (u : I) (v : J) (hv : v ∈ s)
    (ha : M u v ∣ d ^ 3) (hd : ∀ i, ∀ j ∈ s, M u v ∣ M i j) :
    ∃ z' M' b', System d f z' (s.erase v) M' b' x w ∧ ¬ Good p d f z' := by
  choose k hk using fun i ↦ hd i v hv
  have hc := H.cols v hv
  rw [sumColumn k hk] at hc
  have he := solve_term hf hs ha (H.row_dvd u (hd u)) hc
  refine ⟨_, _, _, remove H u v hv k hk (hd u), fun h ↦ hz ?_⟩
  simpa only [sub_add_cancel] using h.add hs he

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
