module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltDetect

/-! Complete II.3.8.4.1. Linear relations among cochain
values, with auxiliary solutions over the cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

variable {p : ℕ} {X Y : Stage.{u} p} {I J : Type*} [Fintype I] {s : Finset J}
    {z : X.A} {M : I → J → X.R} {b : I → X.R} {x : I → X.A} {w : J → X.S}

local notation "j₀" => algebraMap X.R X.A

/-- The rows are exact expressions in S. The columns give congruences
to actual boundaries in A. -/
public structure Relations (X : Stage.{u} p) {I J : Type*} [Fintype I]
    (z : X.A) (s : Finset J) (M : I → J → X.R) (b : I → X.R) (x : I → X.A)
    (w : J → X.S) : Prop where
  value : z = ∑ i, algebraMap X.R X.A (b i) * x i
  rows : ∀ i, X.f (b i) = ∑ j ∈ s, X.f (M i j) * w j
  cols : ∀ j ∈ s, (∑ i, algebraMap X.R X.A (M i j) * x i) ∈ residual X.d X.U 3

/-- Transport all relations under specialization. -/
public theorem Relations.map (H : Relations X z s M b x w) (h : Change X Y) :
    Relations Y (h.g z) s (fun i j ↦ h.i (M i j)) (h.i ∘ b) (h.g ∘ x) (h.l ∘ w) := by
  constructor
  · rw [H.value, map_sum]
    simp only [map_mul, h.scalar, Function.comp_apply]
  · intro i
    simpa only [map_sum, map_mul, h.comm, Function.comp_apply] using congrArg h.l (H.rows i)
  · intro j hj
    simpa only [map_sum, map_mul, h.scalar, Function.comp_apply] using h.map (H.cols j hj)

/-- A divisor of a row divides its value in the covering algebra. -/
public theorem Relations.row_dvd (H : Relations X z s M b x w) {a : X.R} (u : I)
    (ha : ∀ j ∈ s, a ∣ M u j) : X.f a ∣ X.f (b u) := by
  rw [H.rows u]
  exact Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left (map_dvd X.f (ha j hj)) _

/-- The case in which all coefficients are divisible by d³. -/
public theorem Relations.small [Fact p.Prime] (H : Relations X z s M b x w)
    (h : ∀ i, ∀ j ∈ s, X.d ^ 3 ∣ M i j) : Approx p X.d X.U z := by
  rw [H.value]
  exact sum _ _ X.stable X.charA fun i ↦
    negligible X.stable X.charA X.cover (H.row_dvd i (h i)) _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
