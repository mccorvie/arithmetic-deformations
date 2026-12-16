module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonTaylor

/-! Complete I.3.5.7. The interpolation identity passes through
the joint completion without a uniform denominator assumption. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.NewtonData
open TauCeti Relative
variable {p : ℕ} [Fact p.Prime] {P T : PDTest p} (N : NewtonData P T)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem partial_form (hd : N.Dense) {x : P.B} (hx : N.Form x) :
    ∃ n : ℕ, ∀ k ≥ n, N.partialSum hd x k = N.g x := by
  induction hx with
  | @const x h =>
    refine ⟨1,fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ hk).elim
    | succ k => exact (N.partial_fixed hd x h.1 k).trans h.2
  | add _ _ ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := jh
    refine ⟨max n m,fun k hk => ?_⟩
    rw [partial_add,hn _ (le_of_max_le_left hk),hm _ (le_of_max_le_right hk),map_add]
  | @step x _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ hk).elim
    | succ k =>
      have h := hn (k+1) ((Nat.le_succ _).trans hk)
      have he := hn k (Nat.le_of_succ_le_succ hk)
      rw [partial_succ,he,add_eq_left] at h
      rw [partial_step,he,h,mul_zero,add_zero,map_mul]

theorem partial_cleared (hd : N.Dense) {x : P.B} (hx : N.Cleared x) :
    ∃ n : ℕ, ∀ k ≥ n, N.partialSum hd x k = N.g x := by
  obtain ⟨a,ha,h⟩ := hx
  obtain ⟨n,hn⟩ := N.partial_form hd h
  refine ⟨n,fun k hk => ?_⟩
  have e := hn k hk
  rw [N.partial_scale hd _ ha.1.1,map_mul,← ha.1.2] at e
  exact (ha.2 0).left e

theorem partial_small (hd : N.Dense) (n : ℕ) (x : P.B) (hx : x ∈ I(P)^n) (k : ℕ) :
    N.partialSum hd x k ∈ I(T)^n := by
  have he (m : ℕ) : (N.deriv hd)^[m] x ∈ I(P)^n := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact N.deriv_small hd n _ ih
  apply Ideal.sum_mem
  intro m _
  apply Ideal.mul_mem_left
  rw [← test_ideal_map N.f N.fq,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (he m)

/-- An invariant element is insensitive to the moving endpoint. -/
theorem fixed_eq (hd : N.Dense) (x : P.B) (hx : N.σ x = x) : N.f x = N.g x := by
  let := T.complete
  apply (IsHausdorff.eq_iff_smodEq (I := I(T))).mpr
  intro n
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top]
  obtain ⟨y,hy,hxy⟩ := hd n x
  obtain ⟨k,hk⟩ := N.partial_cleared hd hy.1
  have he : N.partialSum hd (x-y) (k+1) = N.f x - N.g y := by
    apply eq_sub_of_add_eq
    rw [← hk (k+1) (Nat.le_succ k),← partial_add,sub_add_cancel,N.partial_fixed hd _ hx]
  have h := N.partial_small hd n _ hxy (k+1)
  rw [he] at h
  have hg := Ideal.mem_map_of_mem N.g hxy
  rw [Ideal.map_pow,test_ideal_map N.g N.gq,map_sub] at hg
  rw [← sub_sub_sub_cancel_right (N.f x) (N.g x) (N.g y)]
  exact Ideal.sub_mem _ h hg

end Masullo.ADII.Scholze.TaylorCrystal.NewtonData
