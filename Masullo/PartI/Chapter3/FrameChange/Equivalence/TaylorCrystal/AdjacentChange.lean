module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.AdjacentSeries
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.AdjacentPartial

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenChange

/-! Complete I.3.5.7. Logarithm, Jacobian and exponential commute with the common reduction. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
variable {d e : ℕ} {R : Type} [CommRing R]

variable {m : ℕ} {M N W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]
    [Module Bm(R,m+1) M] [Module Bm(R,m) N] [Module Bt(R,m) W]
    {F : ZFrame d R} (G : ZFrame e R) (f : M →+ W) (g : N →+ W)

theorem adjacent_change
    (hf : ∀ c z, f (c • z) = precNext R m c • f z)
    (hg : ∀ c z, g (c • z) = precWiden R m c • g z)
    (D : PrecQConnection F (m+1) M) (E : PrecQConnection F m N)
    (he : ∀ i v w, f v = g w → f (D.D i v) = g (E.D i w))
    (j : Fin e) (v : M) (w : N) (hv : f v = g w) :
    f ((D.changeFrame G).D j v) = g ((E.changeFrame G).D j w) := by
  let a := (precNext R m).toRingHom
  let b := (precWiden R m).toRingHom
  have h : a (finiteLog R (m+1)).h = b (finiteLog R m).h := precNext_precMap R m _
  have hl (x : M) (y : N) (hxy : f x = g y) :
      f (logOp G (m+1) j ((D.changeFrame G).D j) x) =
      g (logOp G m j ((E.changeFrame G).D j) y) := by
    rw [PrecQConnection.changeFrame_log,PrecQConnection.changeFrame_log,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf,hg,adjacent_partial]
    have hi := LogData.adjacent_log (finiteLog R (m+1)) (finiteLog R m) a b f g
      h (precNext_precMap R m (F.lift.t i)) hf hg (he i) x y hxy
    rw [finiteLog_eq,finiteLog_eq] at hi
    rw [hi]
  have ht := LogData.adjacent_exp (finiteLog R (m+1)) (finiteLog R m) a b f g
    h (precNext_precMap R m (G.lift.t j)) hf hg hl v w hv
  rwa [finiteExp_eq,finiteExp_eq,expOp_logOp,expOp_logOp] at ht

end Masullo.ADII.Scholze.TaylorCrystal
