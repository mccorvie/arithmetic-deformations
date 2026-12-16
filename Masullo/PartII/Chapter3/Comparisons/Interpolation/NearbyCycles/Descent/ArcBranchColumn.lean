module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBranchPivot

/-! Complete II.3.8.4.1. A fixed denominator for the eliminated term, without
any assumption on characteristic, flatness or regularity. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
universe u


attribute [local instance] Problem.base Problem.target
open TiltSpread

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

private theorem remove (H : TiltSpread.System d f z s M b x w)
    (u : I) (v : J) (hv : v ∈ s) (k : I → R)
    (hk : ∀ i, M i v = M u v * k i) (hd : ∀ j ∈ s, M u v ∣ M u j) :
    TiltSpread.System d f (z - f (b u) * (∑ i, f (k i) * x i)) (s.erase v)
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

private theorem term {a b₀ : R} (ha : a ∣ d ^ 3) (hb : f a ∣ f b₀) (hz : Lift d f (f a * z)) :
    ∃ x, f d ^ 6 ∣ f x - f d ^ 3 * (f b₀ * z) := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨c, hc⟩ := ha
  have hdiv : f d ^ 3 ∣ f c * f b₀ := by
    rw [← map_pow, hc, map_mul, mul_comm (f a)]
    exact mul_dvd_mul_left _ hb
  refine ⟨c*b₀*x, ?_⟩
  have h := mul_dvd_mul hdiv hx
  rw [← pow_add, mul_sub, ← mul_assoc (f c * f b₀) (f a), mul_right_comm (f c) (f b₀) (f a),
    mul_comm (f c) (f a), ← map_mul f a, ← hc, map_pow, mul_assoc (f d ^ 3)] at h
  rw [map_mul, map_mul]
  exact h

/-- Column reduction preserves the original numerator up to
the subgroup of approximable elements. -/
public theorem eliminate {X : Problem.{u}} {z : X.S} {M : I → J → X.R}
    {b : I → X.R} {x : I → X.S} {w : J → X.S}
    (H : TiltSpread.System X.d X.f z s M b x w) (u : I) (v : J) (hv : v ∈ s)
    (ha : M u v ∣ X.d ^ 3) (hd : ∀ i, ∀ j ∈ s, M u v ∣ M i j) :
    ∃ z' M' b', TiltSpread.System X.d X.f z' (s.erase v) M' b' x w ∧ Close X (z - z') := by
  choose k hk using fun i ↦ hd i v hv
  have hc := H.cols v hv
  rw [sumColumn k hk] at hc
  refine ⟨_, _, _, remove H u v hv k hk (hd u), ?_⟩
  rw [sub_sub_cancel]
  exact term ha (H.row_dvd u (hd u)) hc


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
