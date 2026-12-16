module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Compatible

/-! Complete I.3.5.7. The open tower of factorial localizations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
local notation "u(" R ")" => algebraMap S Ah(R) h

variable (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module Ah(R) M]

theorem zero_precision_tensor (v : Bm(R,0) ⊗[Ah(R)] M) : v = 0 := by
  have he : (1 : Bm(R,0)) = 0 := by
    have h : Ideal.Quotient.mk (hIdeal(Ah(R)) ^ (0 : ℕ)) (1 : Ah(R)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem,pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    simpa only [map_one,map_zero] using congrArg (algebraMap Am(R,0) Bm(R,0)) h
  exact (one_smul Bm(R,0) v).symm.trans ((congrArg (· • v) he).trans (zero_smul _ _))

theorem transition_unit (m : ℕ) (v : M) :
    (precNext R m).toLinearMap.rTensor M (1 ⊗ₜ[Ah(R)] v) =
    (precWiden R m).toLinearMap.rTensor M (1 ⊗ₜ[Ah(R)] v) := by
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply,map_one,map_one]

/-- Transition data for the actual rings of the logarithmic construction. -/
@[expose] def factorialTower : OpenTower Ah(R) M where
  h := u(R)
  B m := Bm(R,m)
  V m := ModuleCat.of Ah(R) (Bt(R,m) ⊗[Ah(R)] M)
  r m := (precNext R m).toLinearMap.rTensor M
  w m := (precWiden R m).toLinearMap.rTensor M
  nil := open_nil R
  zero := zero_precision_tensor R M
  surj m := next_surjective R m M
  trunc m := widen_truncation R m
  unit := transition_unit R M

end Masullo.ADII.Scholze.Patching
