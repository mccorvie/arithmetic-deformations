module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltResidues

/-! Complete II.3.8.4.1. Construction of a compatible tower of
primitives from the fixed estimate at d³. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {p : ℕ} {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A]
variable {C : Type u} [CommRing C] [Algebra R C]
    {d : R} {f : B →ₗ[R] A} {g : A →ₗ[R] C}

local notation "a" => algebraMap R A d
local notation "c" => algebraMap R C d
local notation "J" => Ideal.span (singleton d : Set R)
open AdicCompletion

private theorem initial (h : Liftable d f g) (z : AdicCauchySequence (J) A)
    (hz : ∀ n, c^n ∣ g (z n)) : ∃ y, a^2 ∣ f y - a*z 2 := by
  obtain ⟨y, hy⟩ := h.lift _ (hz 3)
  exact ⟨y, reduce_precision z (by decide : 2 ≤ 3) ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hy)⟩

private theorem improve_next (h : Liftable d f g) (z : AdicCauchySequence (J) A)
    (hz : ∀ n, c^n ∣ g (z n)) (n : ℕ) (y : B) (hy : a^(n+2) ∣ f y - a*z (n+2)) :
    ∃ w, a^(n+1+2) ∣ f w - a*z (n+1+2) ∧
      y ≡ w [SMOD ((J)^n • ⊤ : Submodule R B)] := by
  have h' : a^(n+2) ∣ f y - a*z (n+2+2) := by
    have he := mod_iff.mp (z.property (show n+2 ≤ n+2+2 by omega))
    have hv := dvd_add hy (dvd_mul_of_dvd_right he a)
    rwa [mul_sub, sub_add_sub_cancel] at hv
  obtain ⟨u, hu⟩ := h.improve (hz (n+2+2)) h'
  refine ⟨_, reduce_precision z (show n+1+2 ≤ n+2+2 by omega) hu, mod_iff.mpr ?_⟩
  rw [sub_sub_cancel, Algebra.smul_def, map_pow]
  exact dvd_mul_right _ _

/-- A single power of d kills the positive cohomology after
completion. No regularity of d on any term has been assumed. -/
public theorem Liftable.complete (h : Liftable d f g) (z : AdicCompletion (J) A)
    (hz : AdicCompletion.map (J) g z = 0) :
    ∃ y, AdicCompletion.map (J) f y = d • z := by
  obtain ⟨v, rfl⟩ := AdicCompletion.mk_surjective (J) A z
  have hv := finite_closed v hz
  obtain ⟨x, hx⟩ := initial h v hv
  let P (n : ℕ) (y : B) := a^(n+2) ∣ f y - a*v (n+2)
  let next (n : ℕ) (y : {w // P n w}) : {w // P (n+1) w} :=
    ⟨_, (improve_next h v hv n y.val y.property).choose_spec.1⟩
  let w : ∀ n, {y // P n y} := Nat.rec (motive := fun n ↦ {y // P n y}) ⟨x, hx⟩ next
  let t : AdicCauchySequence (J) B :=
    AdicCauchySequence.mk (J) B (fun n ↦ (w n).val)
      (fun n ↦ (improve_next h v hv n (w n).val (w n).property).choose_spec.2)
  refine ⟨AdicCompletion.mk (J) B t, completed_eq v t ?_⟩
  intro n
  have hle : n ≤ n+2 := by omega
  exact reduce_precision v hle ((pow_dvd_pow _ hle).trans (w n).property)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
