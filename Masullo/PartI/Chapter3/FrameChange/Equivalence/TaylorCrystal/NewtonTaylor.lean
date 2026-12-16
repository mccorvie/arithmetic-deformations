module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonOp
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Specialize

/-! Complete I.3.5.7. Finite Jackson–Newton sums on a single
moving endpoint. The recurrence uses integral coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.NewtonData
open TauCeti DeltaRing PDNewton
variable {p : ℕ} [Fact p.Prime] {P T : PDTest p} (N : NewtonData P T)

theorem first_toric : delta p (N.f N.t) = 0 := by
  rw [← N.fd.map_delta,N.toric,map_zero]

theorem second_toric : delta p (N.g N.t) = 0 := by
  rw [← N.gd.map_delta,N.toric,map_zero]

@[expose] def Γ : ℕ → T.B :=
  value T (N.f N.t) (N.g N.t) N.first_toric N.second_toric N.near

theorem gamma_zero : N.Γ 0 = 1 :=
  value_zero N.first_toric N.second_toric N.near

theorem gamma_succ (n : ℕ) :
    QCrys.qInteger T.q (n+1) * N.Γ (n+1) =
      (N.g N.t - T.q^n * N.f N.t) * N.Γ n :=
  value_succ N.first_toric N.second_toric N.near n

@[expose] def term (hd : N.Dense) (x : P.B) (n : ℕ) :=
  N.Γ n * N.f ((N.deriv hd)^[n] x)

theorem term_zero (hd : N.Dense) (x : P.B) : N.term hd x 0 = N.f x := by
  rw [term,gamma_zero,one_mul,Function.iterate_zero_apply]

theorem term_step (hd : N.Dense) (x : P.B) (n : ℕ) :
    N.term hd (N.t*x) (n+1) =
      (N.g N.t - T.q^n * N.f N.t) * N.term hd x n +
      T.q^(n+1) * N.f N.t * N.term hd x (n+1) := by
  simp only [term,N.iterate_step,map_add,map_mul,map_pow,QCrys.map_qInteger,N.fq]
  rw [mul_add,← mul_assoc,mul_comm (N.Γ (n+1)) (QCrys.qInteger _ _),gamma_succ]
  ring

@[expose] def partialSum (hd : N.Dense) (x : P.B) (n : ℕ) :=
  ∑ i ∈ Finset.range n, N.term hd x i

theorem partial_succ (hd : N.Dense) (x : P.B) (n : ℕ) :
    N.partialSum hd x (n+1) = N.partialSum hd x n + N.term hd x n :=
  Finset.sum_range_succ _ _

theorem partial_zero (hd : N.Dense) (x : P.B) : N.partialSum hd x 0 = 0 :=
  Finset.sum_range_zero _

theorem partial_step (hd : N.Dense) (x : P.B) (n : ℕ) :
    N.partialSum hd (N.t*x) (n+1) =
      N.g N.t * N.partialSum hd x n + T.q^n * N.f N.t * N.term hd x n := by
  induction n with
  | zero =>
    rw [partial_succ,partial_zero,partial_zero,term_zero,term_zero,pow_zero,
      mul_zero,one_mul,map_mul]
  | succ n ih =>
    rw [partial_succ,ih,term_step,partial_succ]
    ring

theorem partial_scale (hd : N.Dense) (a : P.B) (ha : N.σ a = a) (x : P.B) (n : ℕ) :
    N.partialSum hd (a*x) n = N.f a * N.partialSum hd x n := by
  simp only [partialSum,term,N.deriv_scale hd a ha,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem partial_add (hd : N.Dense) (x y : P.B) (n : ℕ) :
    N.partialSum hd (x+y) n = N.partialSum hd x n + N.partialSum hd y n := by
  simp only [partialSum,term,iterate_map_add,map_add,mul_add,Finset.sum_add_distrib]

theorem partial_fixed (hd : N.Dense) (x : P.B) (hx : N.σ x = x) (n : ℕ) :
    N.partialSum hd x (n+1) = N.f x := by
  induction n with
  | zero => rw [partial_succ,partial_zero,term_zero,zero_add]
  | succ n ih =>
    rw [partial_succ,ih,term,Function.iterate_succ_apply,N.deriv_fixed hd x hx,
      iterate_map_zero,map_zero,mul_zero,add_zero]

end Masullo.ADII.Scholze.TaylorCrystal.NewtonData
