module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonDense

/-! Complete I.3.5.7. The moving-coordinate Jackson operator
preserves every level of the joint filtration. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.NewtonData
open TauCeti DeltaRing Relative
variable {p : ℕ} [Fact p.Prime] {P T : PDTest p} (N : NewtonData P T)
local notation "u" => (P.q - 1) * N.t
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

def deriv (hd : N.Dense) : P.B →+ P.B where
  toFun x := (N.divides hd x).choose
  map_zero' := by
    apply N.regular.left
    exact (N.divides hd 0).choose_spec.symm.trans (by dsimp only; rw [map_zero,sub_self,mul_zero])
  map_add' x y := by
    apply N.regular.left
    dsimp only
    rw [mul_add,← (N.divides hd x).choose_spec,← (N.divides hd y).choose_spec,
      ← (N.divides hd (x+y)).choose_spec,map_add,add_sub_add_comm]


theorem deriv_spec (hd : N.Dense) (x : P.B) : u * (N.deriv hd) x = N.σ x - x := (N.divides hd x).choose_spec.symm

theorem deriv_fixed (hd : N.Dense) (x : P.B) (hx : N.σ x = x) : (N.deriv hd) x = 0 := by
  apply N.regular.left
  dsimp only
  rw [deriv_spec,hx,sub_self,mul_zero]

theorem deriv_scalar (hd : N.Dense) (a : P.B) (ha : N.σ a = a) (x : P.B) :
    (N.deriv hd) (a*x) = a * (N.deriv hd) x := by
  apply N.regular.left
  dsimp only
  rw [deriv_spec,mul_left_comm _ a,deriv_spec,map_mul,ha,mul_sub]

theorem deriv_scale (hd : N.Dense) (a : P.B) (ha : N.σ a = a) (x : P.B) (n : ℕ) :
    (N.deriv hd)^[n] (a*x) = a * (N.deriv hd)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,deriv_scalar _ _ _ ha,Function.iterate_succ_apply']

theorem deriv_step (hd : N.Dense) (x : P.B) :
    (N.deriv hd) (N.t*x) = x + P.q * N.t * (N.deriv hd) x := by
  apply N.regular.left
  dsimp only
  rw [deriv_spec,mul_add,mul_left_comm _ (P.q * N.t),deriv_spec,map_mul,N.st]
  ring

theorem iterate_step (hd : N.Dense) (x : P.B) (n : ℕ) :
    (N.deriv hd)^[n+1] (N.t*x) =
      QCrys.qInteger P.q (n+1) * (N.deriv hd)^[n] x + P.q^(n+1) * N.t * (N.deriv hd)^[n+1] x := by
  induction n with
  | zero =>
    rw [QCrys.qInteger_succ,QCrys.qInteger_zero,pow_zero,pow_one,zero_add,zero_add,one_mul]
    exact N.deriv_step hd x
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ (n+1),ih,map_add,
      N.deriv_scalar hd _ (by rw [QCrys.map_qInteger,N.sq]),
      mul_assoc (P.q ^ _), N.deriv_scalar hd _ (by rw [map_pow,N.sq]),deriv_step,
      QCrys.qInteger_succ P.q (n+1),Function.iterate_succ_apply' _ (n+1),
      Function.iterate_succ_apply' _ n,pow_succ P.q (n+1)]
    ring

theorem deriv_small (hd : N.Dense) (n : ℕ) (x : P.B) (hx : x ∈ I(P) ^ n) : (N.deriv hd) x ∈ I(P) ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c,e,rfl⟩ := Ideal.mem_span_pair.mp ha
      rw [add_mul,mul_comm c,mul_comm e,mul_assoc,mul_assoc,map_add,
        N.deriv_scalar hd (p : P.B) (map_natCast _ _),N.deriv_scalar hd (P.q - 1)
          (by rw [map_sub,map_one,N.sq])]
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert ..))
          (ih _ (Ideal.mul_mem_left _ c hb)))
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          (ih _ (Ideal.mul_mem_left _ e hb)))
    · rw [map_add]
      exact Ideal.add_mem _ ha hb

end Masullo.ADII.Scholze.TaylorCrystal.NewtonData
