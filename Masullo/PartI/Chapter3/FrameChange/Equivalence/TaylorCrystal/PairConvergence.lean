module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairNilpotence

/-! Complete I.3.5.6.1. Topological nilpotence on the actual mixed test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative CategoryTheory
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "u(" i ")" => (A.test.q - 1) * A.right (G.lift.t i)
variable (i : Fin e)
local notation "D" => pairD A i

theorem pairD_small (n : ℕ) (x : A.test.B) (hx : x ∈ I(A.test) ^ n) :
    D x ∈ I(A.test) ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c,e,rfl⟩ := Ideal.mem_span_pair.mp ha
      rw [add_mul,mul_comm c,mul_comm e, mul_assoc,mul_assoc,map_add,
        pairD_scalar A i (p : A.test.B) (map_natCast _ _),pairD_scalar A i (A.test.q - 1)
          (by rw [map_sub,map_one,sigma_q])]
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert ..))
          (ih _ (Ideal.mul_mem_left _ c hb)))
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          (ih _ (Ideal.mul_mem_left _ e hb)))
    · rw [map_add]
      exact Ideal.add_mem _ ha hb

theorem pairD_eventually (n : ℕ) (x : A.test.B) :
    ∃ m : ℕ, ∀ k ≥ m, D^[k] x ∈ I(A.test) ^ n := by
  obtain ⟨y,⟨m,hm⟩,hy⟩ := pairD_dense A i n x
  have h (k : ℕ) : D^[k] (x-y) ∈ I(A.test) ^ n := by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact pairD_small A i n _ ih
  refine ⟨m,fun k hk => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hh := h (j+m)
  rw [iterate_map_sub,Function.iterate_add_apply D j m y,hm,iterate_map_zero,sub_zero] at hh
  rwa [add_comm]

end Masullo.ADII.Scholze.TaylorCrystal
