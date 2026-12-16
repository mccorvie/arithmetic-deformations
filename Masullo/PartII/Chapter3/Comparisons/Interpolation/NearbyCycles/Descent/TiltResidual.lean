module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSheaf

/-! Complete II.3.8.4.1. Congruences modulo the image of a
differential. Only its linearity and Frobenius stability enter here. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {d : R} {U : Submodule R A} {p : ℕ} [hp : Fact p.Prime] {z : A}

local notation "j" => algebraMap R A

/-- The submodule one can lift modulo dⁿ through a prescribed submodule.
In applications U is the image of the preceding differential. -/
@[expose] public def residual (d : R) (U : Submodule R A) (n : ℕ) : Submodule R A where
  carrier := {x | ∃ y ∈ U, j d ^ n ∣ y - x}
  zero_mem' := ⟨0, U.zero_mem, by rw [sub_zero]; exact dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩
    exact ⟨a+b, U.add_mem ha hb, by rw [add_sub_add_comm]; exact dvd_add h₁ h₂⟩
  smul_mem' := by
    rintro t x ⟨a, ha, hx⟩
    refine ⟨t • a, U.smul_mem t ha, ?_⟩
    rw [← smul_sub, Algebra.smul_def]
    exact dvd_mul_of_dvd_right hx _

/-- Membership by an explicit approximation. -/
public theorem mem_residual {n : ℕ} :
    z ∈ residual d U n ↔ ∃ y ∈ U, j d ^ n ∣ y - z := Iff.rfl

/-- Stability of the image under all Frobenius powers. -/
@[expose] public def Stable (p : ℕ) (U : Submodule R A) : Prop :=
  ∀ a ∈ U, ∀ k : ℕ, a ^ p ^ k ∈ U

/-- Multiplying a member by an element of the base preserves membership. -/
public theorem mul_mem (hz : z ∈ U) (c : R) : j c * z ∈ U := by
  rw [← Algebra.smul_def]
  exact U.smul_mem c hz

/-- Multiplication by a power of the parameter is a special case. -/
public theorem pow_mem (hz : z ∈ U) (d : R) (n : ℕ) : j d ^ n * z ∈ U := by
  rw [← map_pow]
  exact mul_mem hz _

include hp in
/-- Scaling the exponent of a congruence by a Frobenius power. -/
public theorem raise (hU : Stable p U) (hpA : (p : A) = 0)
    {n : ℕ} (hz : z ∈ residual d U n) (k : ℕ) : z ^ p^k ∈ residual d U (n*p^k) := by
  obtain ⟨y, hy, h⟩ := mem_residual.mp hz
  exact mem_residual.mpr ⟨_, hU y hy k, TiltSpread.raise p hpA h k⟩

/-- An approximation to order three with arbitrarily small fractional
loss. The scale may depend on the chosen bound K. -/
@[expose] public def Approx (p : ℕ) (d : R) (U : Submodule R A) (z : A) : Prop :=
  ∀ K : ℕ, ∃ k t : ℕ, t*K < p^k ∧ j d ^ t * z ^ p^k ∈ residual d U (3*p^k)

/-- An unscaled lift already meets all the precision requirements. -/
public theorem of_residual (p : ℕ) (hz : z ∈ residual d U 3) : Approx p d U z := by
  intro K
  exact ⟨0, 0, by simp, by simpa only [pow_zero, pow_one, one_mul, Nat.mul_one] using hz⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
