module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogOpen
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Tangent
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairLeibniz

/-! Complete I.3.5.7. Logarithmic partials on a mixed pair at the
ordinary diagonal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (B : MixedTest F G p)

theorem mixed_h : B.right (algebraMap S Ah(R) h) = B.test.q - 1 := by
  change B.right (algebraMap S Ah(R) (Polynomial.X - 1)) = _
  rw [map_sub,map_one,map_sub,map_one,B.endpoints.second]

theorem mixed_partial (i : Fin e) (a : Ah(R)) :
    pairD B i (B.right a) = B.right (G.lift.partialOp i a) := by
  apply (right_coordinate B i).1.left
  dsimp only
  rw [pairD_spec,← RingHom.comp_apply,sigma_right,RingHom.comp_apply,← mixed_h,
    ← map_mul,← map_mul,G.lift.partial_difference,map_sub]
  rfl

variable {m : ℕ} {C : Type} [CommRing C] (f : B.test.B →+* C)
  (P : LogData m C) (i : Fin e)

theorem mixed_rule {M N : Type} [AddCommGroup M] [Module B.test.B M]
    [AddCommGroup N] [Module C N]
    (hp : P.h = f (B.test.q - 1))
    (g : M →+ N) (hg : ∀ b v, g (b • v) = f b • g v)
    (T : M →+ M)
    (hl : ∀ b v, T (b • v) = pairD B i b • v + sigma B i b • T v)
    (b : B.test.B) (v : M) :
    P.eval g (B.right (G.lift.t i)) T (b • v) =
      P.eval f.toAddMonoidHom (B.right (G.lift.t i)) (pairD B i) b • g v +
      f b • P.eval g (B.right (G.lift.t i)) T v := by
  have hs : sigma B i (B.test.q - 1) = B.test.q - 1 := by rw [map_sub,sigma_q,map_one]
  apply P.integral_rule f g hg _ _ hp _ T (pairD_scalar B i _ hs)
  · intro w
    rw [hl,pairD_fixed B i _ hs,hs,zero_smul,zero_add]
  · intro a w
    rw [hl,add_assoc,← mul_smul,← add_smul,pairD_spec,add_sub_cancel]

def pairLog (hp : P.h = f (B.test.q - 1)) : Tangent f where
  d := P.eval f.toAddMonoidHom (B.right (G.lift.t i)) (pairD B i)
  rule x y := (mixed_rule B f P i hp f.toAddMonoidHom (map_mul f)
    (pairD B i) (pairD_mul B i) x y).trans (add_comm _ _)

theorem pairLog_apply (hp : P.h = f (B.test.q - 1)) (x : B.test.B) :
    (pairLog B f P i hp).d x =
      P.eval f.toAddMonoidHom (B.right (G.lift.t i)) (pairD B i) x := by rfl

theorem pairLog_left (hp : P.h = f (B.test.q - 1)) (x : Ah(R)) :
    (pairLog B f P i hp).d (B.left x) = 0 := by
  rw [pairLog_apply]
  exact P.eval_const _ _ _ (pairD_fixed B i _ (RingHom.congr_fun (sigma_left B i) x))

theorem pairLog_right (k : Bm(R,m) →+* C)
    (ha : f.comp B.right = k.comp (precMap R m))
    (hp : ((finiteLog R m).map k).h = f (B.test.q - 1)) (x : Ah(R)) :
    (pairLog B f ((finiteLog R m).map k) i hp).d (B.right x) =
      k (precPartial G m i (precMap R m x)) := by
  have he := finiteLog_eval G m i k k.toAddMonoidHom (map_mul k)
    (precMap R m) (G.lift.t i) (G.lift.partialOp i) (precJackson G m i)
    (map_mul _ _) (precJackson_precMap G m i) (f.comp B.right).toAddMonoidHom
    (RingHom.congr_fun ha.symm) x
  rw [logOp_unit] at he
  rw [pairLog_apply]
  refine Eq.trans ?_ he
  have hu (j : ℕ) : (fun y => B.right (G.lift.t i) • pairD B i y)^[j] (B.right x) =
      B.right ((fun y => G.lift.t i • G.lift.partialOp i y)^[j] x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,mixed_partial,Function.iterate_succ_apply' _ _ x]
      exact (map_mul _ _ _).symm
  simp only [LogData.eval_apply,hu,mixed_partial]
  rfl

end Masullo.ADII.Scholze.TaylorCrystal
