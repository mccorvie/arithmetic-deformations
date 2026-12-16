module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueLift

/-! Complete II.3.8.4.1. Exact reduction of locally constant integral
sections by postcomposition, without restrictions on the space. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

variable (p : ℕ)

private theorem reduce_down (z : ULift.{u+1} (ZMod 0)) :
    (reduceScalar p z).down = Int.cast (R := ZMod p) z.down := by
  obtain ⟨z⟩ := z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  change (reduceScalar p (n : ULift.{u+1} (ZMod 0))).down = (n : ZMod p)
  rw [map_intCast]
  rfl

private theorem divided (z : ULift.{u+1} (ZMod 0)) (h : reduceScalar p z = 0) :
    p • (ULift.up (Int.ediv z.down p) : ULift.{u+1} (ZMod 0)) = z := by
  have hd : (p : ℤ) ∣ (z.down : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← reduce_down, h]
    rfl
  apply ULift.ext
  change p • (Int.ediv z.down p) = (z.down : ℤ)
  rw [nsmul_eq_mul]
  exact Int.mul_ediv_cancel' hd

variable (X : Type u) [TopologicalSpace X]

/-- A set-theoretic lift of the values preserves local constancy. -/
public theorem reduce_surjective : Function.Surjective (reduceSection p X) := by
  intro f
  let g : ULift.{u+1} (ZMod p) → ULift.{u+1} (ZMod 0) :=
    fun z ↦ ULift.up (ZMod.intCast_surjective z.down).choose
  refine ⟨LocallyConstant.map g f, LocallyConstant.ext fun x ↦ ULift.ext ?_⟩
  change (reduceScalar p (g (f x))).down = (f x).down
  rw [reduce_down]
  exact (ZMod.intCast_surjective (f x).down).choose_spec

/-- Kernel of coefficient reduction on sections. -/
public theorem reduce_zero_iff (f : LocallyConstant X (ULift.{u+1} (ZMod 0))) :
    reduceSection p X f = 0 ↔ ∃ g, p • g = f := by
  constructor
  · intro h
    refine ⟨LocallyConstant.map (fun z : ULift.{u+1} (ZMod 0) ↦ ULift.up (Int.ediv z.down p)) f,
      LocallyConstant.ext fun x ↦ ?_⟩
    exact divided p (f x) (DFunLike.congr_fun h x)
  · rintro ⟨g, rfl⟩
    rw [map_nsmul]
    apply LocallyConstant.ext
    intro x
    apply ULift.ext
    change p • ((reduceSection p X g) x).down = (0 : ZMod p)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Integral locally constant sections admit cancellation by nonzero p. -/
public theorem section_regular (hp : p ≠ 0) :
    Function.Injective (fun f : LocallyConstant X (ULift.{u+1} (ZMod 0)) ↦ p • f) := by
  intro f g h
  apply LocallyConstant.ext
  intro x
  apply ULift.ext
  have e : p • ((f x).down : ℤ) = p • ((g x).down : ℤ) :=
    congrArg ULift.down (DFunLike.congr_fun h x)
  rw [nsmul_eq_mul, nsmul_eq_mul] at e
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp) e


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
