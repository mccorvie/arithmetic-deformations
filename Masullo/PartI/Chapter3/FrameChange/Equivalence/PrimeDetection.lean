module

public import Masullo.PartI.Chapter3.CompletedCrystals.QConnections
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Coprime.Lemmas

/-! Complete, second proof of Theorem I.3.5.6.1, p. 115.
Detect factorial quasi-nilpotence on the completed special fibres.
The argument applies without a freeness assumption on the underlying module. -/

namespace Masullo.ADII.Scholze

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "pI(" p "," A ")" => Ideal.span {((p : ℕ) : A)}

section

variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]

private theorem coprime_mem {a b : ℕ} (hab : a.Coprime b) {x : V}
    (ha : x ∈ pI(a, A) • (⊤ : Submodule A V)) (hb : x ∈ pI(b, A) • (⊤ : Submodule A V)) :
    x ∈ pI(a * b, A) • (⊤ : Submodule A V) := by
  obtain ⟨s, t, he⟩ := hab.cast (R := A)
  rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, ← one_smul A x,
    ← he, add_smul, mul_smul s, mul_smul t]
  apply Submodule.add_mem
  · rw [Submodule.mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hb)
  · rw [mul_comm, Submodule.mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ha)

private theorem completed_iff (I : Ideal A) (a : ℕ) (x : V) :
    AdicCompletion.of I V x ∈ I ^ a • (⊤ : Submodule A (AdicCompletion I V)) ↔
      x ∈ I ^ a • (⊤ : Submodule A V) := by
  constructor
  · intro h
    have he := AdicCompletion.pow_smul_top_le_ker_eval I a h
    rwa [LinearMap.mem_ker, AdicCompletion.eval_of, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at he
  · intro h
    exact Submodule.smul_top_le_comap_smul_top _ _ h

private theorem eventual (z : ℕ → V)
    (hp : ∀ p : ℕ, p.Prime → ∀ a : ℕ, ∃ K : ℕ, ∀ k, K ≤ k →
      AdicCompletion.of pI(p, A) V (z k) ∈ pI(p, A) ^ a •
        (⊤ : Submodule A (AdicCompletion pI(p, A) V))) (n : ℕ) (hn : n ≠ 0) :
    ∃ K : ℕ, ∀ k, K ≤ k → z k ∈ pI(n, A) • (⊤ : Submodule A V) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact (hn rfl).elim
  | prime_pow p a h =>
    obtain ⟨K, hK⟩ := hp p h a
    refine ⟨K, fun k hk => ?_⟩
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow]
    exact (completed_iff _ _ _).mp (hK k hk)
  | coprime a b _ _ h ha hb =>
    obtain ⟨Ka, hKa⟩ := ha (left_ne_zero_of_mul hn)
    obtain ⟨Kb, hKb⟩ := hb (right_ne_zero_of_mul hn)
    exact ⟨max Ka Kb, fun k hk => coprime_mem h (hKa k (le_of_max_le_left hk))
      (hKb k (le_of_max_le_right hk))⟩

private theorem mod_iff (u : A) (x : V) (n : ℕ) :
    let U := Ideal.span {u} • (⊤ : Submodule A V)
    U.mkQ x ∈ pI(n, A) • (⊤ : Submodule A (V ⧸ U)) ↔
      x ∈ Ideal.span {(n : A), u} • (⊤ : Submodule A V) := by
  intro U
  rw [← Submodule.mem_comap, Submodule.comap_smul_top_of_surjective _ _ U.mkQ_surjective,
    Submodule.ker_mkQ, Ideal.span_insert, Submodule.sup_smul]

end

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
  {M : Type} [AddCommGroup M] [Module Ah(R) M]

/-- Paper: Complete I.3.5.6.1, p. 115. Quasi-nilpotence of a transported
connection is equivalent to p-adic convergence to zero of every orbit
on each completed special fibre. The test includes p = 2. -/
public theorem QConnection.quasiNilpotent_iff_completed (C : QConnection F M) :
    C.QuasiNilpotent ↔
      let U := hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M)
      ∀ (v : M) (i : Fin d) (p : ℕ), p.Prime → ∀ a : ℕ, ∃ K : ℕ, ∀ k, K ≤ k →
        AdicCompletion.of pI(p, Ah(R)) (M ⧸ U) (U.mkQ ((⇑(C.D i))^[k] v)) ∈
          pI(p, Ah(R)) ^ a • (⊤ : Submodule Ah(R) (AdicCompletion pI(p, Ah(R)) (M ⧸ U))) := by
  constructor
  · intro hq U v i p hp a
    obtain ⟨K, hK⟩ := hq v i (p ^ a) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero a hp.ne_zero))
    refine ⟨K, fun k hk => (completed_iff _ _ _).mpr ?_⟩
    rw [Ideal.span_singleton_pow, ← Nat.cast_pow]
    apply (mod_iff (algebraMap S Ah(R) h) ((⇑(C.D i))^[k] v) (p ^ a)).mpr
    apply Submodule.smul_mono_left _ (hK k hk)
    rw [Ideal.span_insert, Ideal.span_insert]
    exact sup_le_sup ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
      (Nat.cast_dvd_cast (Nat.dvd_factorial (pow_pos hp.pos a) le_rfl)))) le_rfl
  · intro hp v i n _
    let U := hIdeal(Ah(R)) • (⊤ : Submodule Ah(R) M)
    obtain ⟨K, hK⟩ := eventual (A := Ah(R)) (fun k => U.mkQ ((⇑(C.D i))^[k] v)) (hp v i)
      n.factorial (Nat.factorial_ne_zero _)
    exact ⟨K, fun k hk => (mod_iff _ _ _).mp (hK k hk)⟩

end Masullo.ADII.Scholze
