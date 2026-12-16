module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogData

/-! Complete I.3.5.7. Evaluate a divided logarithm after applying the
integral operators. The fractions are taken only in the target. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.LogData
variable {m : ℕ} {B C U : Type} [CommRing B] [CommRing C] [CommRing U]
  {M W N : Type} [AddCommGroup M] [AddCommGroup W] [AddCommGroup N]
  [Module B M] [Module U W] [Module C N] (P : LogData m C)

def eval (g : M →+ N) (x : B) (T : M →+ M) : M →+ N :=
  P.w • ∑ j ∈ Finset.range m, ((-1 : C)^j * P.h^j * P.inv (j+1)) • g.comp (step x T j)

theorem eval_apply (g : M →+ N) (x : B) (T : M →+ M) (v : M) :
    P.eval g x T v = P.w • ∑ j ∈ Finset.range m, ((-1 : C)^j * P.h^j * P.inv (j+1)) •
      g (T ((fun y => x • T y)^[j] v)) := by
  simp only [eval,AddMonoidHom.smul_apply,AddMonoidHom.finsetSum_apply]
  rfl

theorem eval_const (g : M →+ N) (x : B) (T : M →+ M) {v : M} (h : T v = 0) :
    P.eval g x T v = 0 := by
  have he (j : ℕ) : T ((fun y => x • T y)^[j] v) = 0 := by
    induction j with
    | zero => exact h
    | succ j ih => rw [Function.iterate_succ_apply',ih,smul_zero,map_zero]
  simp only [eval_apply,he,map_zero,smul_zero,Finset.sum_const_zero]

theorem eval_log (a : C →+* U) (k : U →+* C) (ka : k.comp a = RingHom.id _)
    (g : W →+ N) (hg : ∀ b v, g (b • v) = k b • g v)
    (i : M → W) (x : B) (u : U) (T : M →+ M) (D : W →+ W)
    (hi : ∀ v, i (x • v) = u • i v) (hd : ∀ v, D (i v) = i (T v))
    (e : M →+ N) (he : ∀ v, g (i v) = e v) (v : M) :
    g ((P.map a).log u D (i v)) = P.eval e x T v := by
  have h (j : ℕ) : (fun y => u • D y)^[j] (i v) = i ((fun y => x • T y)^[j] v) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,hd,Function.iterate_succ_apply' _ _ v,hi]
  have hk (b) : k (a b) = b := RingHom.congr_fun ka _
  simp only [log_apply,eval_apply,h,hd,hg,map_sum,he,LogData.map,map_mul,map_pow,map_neg,
    map_one,hk]

end Masullo.ADII.Scholze.TaylorCrystal.LogData
