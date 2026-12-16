module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogOpen
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.OverlapExtension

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

variable {K C M N W : Type} [CommRing K] [CommRing C]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup W] [Module C W]
  (k : K →+* C) (u : M →+ W) (v : N →+ W)

theorem exp_relation {m : ℕ} (P : LogData m K) (x : K)
    (hu : ∀ b w, u (b • w) = k b • u w)
    (hv : ∀ b w, v (b • w) = k b • v w)
    (D : M →+ M) (T : N →+ N)
    (h : ∀ a b, u a = v b → u (D a) = v (T b))
    (a : M) (b : N) (hab : u a = v b) :
    u (P.exp x D a) = v (P.exp x T b) := by
  have he (j : ℕ) :
      u ((fun y => x • D y)^[j] a) = v ((fun y => x • T y)^[j] b) := by
    induction j with
    | zero => exact hab
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ b,hu,hv,h _ _ ih]
  simp only [LogData.exp_apply,hu,hv,map_sum,h _ _ (he _)]

variable {d m : ℕ} {R : Type} [CommRing R] (G : ZFrame d R)

theorem jackson_relation {M N W C : Type} [CommRing C] [AddCommGroup M] [AddCommGroup N]
    [Module Bm(R,m) M] [Module Bm(R,m) N] [AddCommGroup W] [Module C W]
    (k : Bm(R,m) →+* C) (u : M →+ W) (v : N →+ W)
    (hu : ∀ b w, u (b • w) = k b • u w)
    (hv : ∀ b w, v (b • w) = k b • v w)
    (D : PrecQConnection G m M) (T : PrecQConnection G m N) (j : Fin d)
    (h : ∀ a b, u a = v b →
      u (logOp G m j (D.D j) a) = v (logOp G m j (T.D j) b))
    (a : M) (b : N) (hab : u a = v b) :
    u (D.D j a) = v (T.D j b) := by
  have he := exp_relation k u v (finiteLog R m) (precMap R m (G.lift.t j))
    hu hv _ _ h a b hab
  rwa [finiteExp_eq,finiteExp_eq,expOp_logOp,expOp_logOp] at he

end Masullo.ADII.Scholze.TaylorCrystal
