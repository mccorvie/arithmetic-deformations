module

public import Masullo.PartI.Chapter3.FrameChange.PrecisionTransition
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-! Complete I.3.5.6.1. From joint convergence to factorial divisibility
modulo h on a complete test, including p = 2. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
variable {p : ℕ} [Fact p.Prime] (T : PDTest p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

private theorem nat_unit (m : ℕ) (hm : ¬ p ∣ m) : IsUnit (m : T.B) := by
  have hc : IsCoprime (p : ℤ) (m : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm
  obtain ⟨c,d,he⟩ := hc
  have h : (c : T.B) * p + d * m = 1 := by simpa using congrArg (Int.castRingHom T.B) he
  let := T.complete
  apply isUnit_of_mul_isUnit_right («x» := (d : T.B))
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (I(T))
  rw [← h,sub_add_cancel_right]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert ..)))

theorem factorial_span (n : ℕ) :
    ∃ k : ℕ, I(T) ^ k ≤ Ideal.span {(n.factorial : T.B), T.q - 1} := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span
    ((Set.finite_singleton _).insert _))
  rw [Ideal.span_le,Set.pair_subset_iff]
  refine ⟨?_,Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero n) p
    (Fact.out : p.Prime).ne_one
  refine ⟨k,?_⟩
  rw [he,Nat.cast_mul,Nat.cast_pow]
  exact (Ideal.mul_unit_mem_iff_mem _ (nat_unit T m hm)).mp
    (Ideal.subset_span (Set.mem_insert ..))

theorem factorial_special {B M : Type} [CommRing B] [AddCommGroup M]
    [Module T.B M] [Module B M] (u : B →+* T.B) (hu : ∀ (a : B) (x : M), a • x = u a • x)
    (b : B) (hb : u b = T.q - 1) (n : ℕ) (x : M)
    (hx : x ∈ Ideal.span {(n.factorial : T.B), T.q - 1} • (⊤ : Submodule T.B M)) :
    x ∈ Ideal.span {(n.factorial : B), b} • (⊤ : Submodule B M) := by
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun _ _ hx hy => add_mem hx hy)
  obtain ⟨c,d,rfl⟩ := Ideal.mem_span_pair.mp hr
  rw [add_smul,mul_smul,mul_smul,smul_comm c,smul_comm d,← hb,
    ← map_natCast u,← hu,← hu]
  exact add_mem (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert ..)) Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) Submodule.mem_top)

end Masullo.ADII.Scholze.TaylorCrystal
