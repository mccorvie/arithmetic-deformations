module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogIntegral

/-! Complete I.3.5.7. Compatibility of the divided logarithm on the
overlap with the finite logarithm of I.3.4.1.1. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

@[expose] def finiteLog (R : Type) [CommRing R] (m : ℕ) : LogData m Bm(R,m) where
  h := precH R m
  inv := precInv R m
  u := lamDivH R m
  w := hDivLam R m
  nil := by
    rw [precH, ← map_pow, precMap, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m),
      map_zero]
  cancel := precInv_mul R m
  series := rfl
  unit := Ring.mul_inverse_cancel _ (isUnit_lamDivH R m)

variable {R : Type} [CommRing R] {d : ℕ} (F : ZFrame d R) (m : ℕ) (i : Fin d)
  {W : Type} [AddCommGroup W] [Module Bm(R,m) W]

private theorem iter_eq (T : W →+ W) (n : ℕ) (v : W) : iterHom T n v = T^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterHom,AddMonoidHom.comp_apply,ih,Function.iterate_succ_apply']

theorem finiteLog_eq (D : W →+ W) :
    (finiteLog R m).log (precMap R m (F.lift.t i)) D = logOp F m i D := by
  ext v
  rw [LogData.log_apply]
  simp only [logOp,AddMonoidHom.smul_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply,iter_eq]
  rfl

theorem finiteExp_eq (D : W →+ W) :
    (finiteLog R m).exp (precMap R m (F.lift.t i)) D = expOp F m i D := by
  ext v
  rw [LogData.exp_apply]
  simp only [expOp,AddMonoidHom.smul_apply,AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply,iter_eq]
  rfl

private theorem log_eval {m : ℕ} {K W : Type} [CommRing K] [AddCommGroup W] [Module K W]
    (P : LogData m K) (t : K) {B M C N : Type} [CommRing B] [CommRing C]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module C N]
    (f : K →+* C) (g : W →+ N) (hg : ∀ b v, g (b • v) = f b • g v)
    (a : M → W) (x : B) (T : M →+ M) (D : W →+ W)
    (ha : ∀ v, a (x • v) = t • a v)
    (hd : ∀ v, D (a v) = a (T v))
    (e : M →+ N) (he : ∀ v, g (a v) = e v) (v : M) :
    (P.map f).eval e x T v = g (P.log t D (a v)) := by
  have h (j : ℕ) : (fun y => t • D y)^[j] (a v) =
      a ((fun y => x • T y)^[j] v) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,hd,Function.iterate_succ_apply' _ _ v,ha]
  simp only [LogData.log_apply,LogData.eval_apply,h,hd,hg,map_sum,he,
    LogData.map,map_mul,map_pow,map_neg,map_one]

theorem finiteLog_eval {B M C N : Type} [CommRing B] [CommRing C]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module C N]
    (f : Bm(R,m) →+* C) (g : W →+ N) (hg : ∀ b v, g (b • v) = f b • g v)
    (a : M → W) (x : B) (T : M →+ M) (D : W →+ W)
    (ha : ∀ v, a (x • v) = precMap R m (F.lift.t i) • a v)
    (hd : ∀ v, D (a v) = a (T v))
    (e : M →+ N) (he : ∀ v, g (a v) = e v) (v : M) :
    ((finiteLog R m).map f).eval e x T v = g (logOp F m i D (a v)) := by
  rw [← finiteLog_eq]
  exact log_eval (finiteLog R m) (precMap R m (F.lift.t i)) f g hg a x T D ha hd e he v

end Masullo.ADII.Scholze.TaylorCrystal
