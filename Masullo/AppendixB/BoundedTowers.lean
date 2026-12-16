module

public import Masullo.AppendixB.Questions
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.NumberField.CMField
import Masullo.AppendixB.BoundedTowers_Imports

/-! Complete, Appendix B, §§B.1–B.2, pp. 599–605 (TeX lines 51848–52245).
This module re-exports the definitions for Appendix B and states the bounded-tower
obstructions to (Q2) and (Q3) and the sanity witnesses. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### Section B.2.1: Signed units, split-prime towers, and Proposition B.2.1.1 -/

section BoundedTower

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.2.1, p. 603. The subgroup `E_𝔯` of units of `A = 𝓞_F` positive at every
real place occurring in `𝔯` (i.e. in `S`). -/
@[expose] def signedUnitSubgroup (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Subgroup (𝓞 F)ˣ where
  carrier := { u | ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property (u : F) }
  one_mem' τ _ := by simp
  mul_mem' {u v} hu hv τ hτ := by
    rw [Units.coe_mul, map_mul]
    exact mul_pos (hu τ hτ) (hv τ hτ)
  inv_mem' {u} hu τ hτ := by
    have hinv : InfinitePlace.embedding_of_isReal τ.property ((u⁻¹ : (𝓞 F)ˣ) : F) =
        (InfinitePlace.embedding_of_isReal τ.property (u : F))⁻¹ := by
      rw [← map_inv₀]
      congr 1
      exact Units.val_inv_eq_inv_val (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
    rw [hinv]
    exact inv_pos.mpr (hu τ hτ)

/-- Paper: Complete B.2.1, p. 603. Characterizing lemma: membership in `E_𝔯`. -/
theorem mem_signedUnitSubgroup_iff (S : Set {τ : InfinitePlace F // τ.IsReal}) (u : (𝓞 F)ˣ) :
    u ∈ signedUnitSubgroup F S ↔
      ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property (u : F) :=
  Iff.rfl

/-- Paper: Complete B.2.1, p. 603. The signed units are the kernel of the unit sign map
used in Part III to define positive unit residues. -/
theorem signedUnitSubgroup_eq_ker (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    signedUnitSubgroup F S = (unitSignHom S).ker := by
  ext e
  rw [mem_signedUnitSubgroup_iff, MonoidHom.mem_ker, funext_iff]
  constructor
  · intro h τ
    rw [Pi.one_apply, ← Units.val_eq_one]
    exact sign_eq_one_iff.mpr (h τ.val τ.property)
  · intro h τ hτ
    have := h ⟨τ, hτ⟩
    rw [Pi.one_apply, ← Units.val_eq_one] at this
    exact sign_eq_one_iff.mp this

/-- Paper: Complete B.2.1, p. 603. The prescribed signs cut out a subgroup `E_𝔯` of finite index
in `Aˣ`. -/
theorem signedUnitSubgroup_finiteIndex (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    (signedUnitSubgroup F S).FiniteIndex := by
  rw [signedUnitSubgroup_eq_ker]
  exact Subgroup.finiteIndex_ker (unitSignHom S)

/-- Paper: Complete B.2.1, p. 603. By Dirichlet's unit theorem, `rk E_𝔯 = r_1 + r_2 - 1`. -/
theorem signedUnitSubgroup_rank (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Module.finrank ℤ (Additive (signedUnitSubgroup F S)) = NumberField.Units.rank F := by
  have hfi := signedUnitSubgroup_finiteIndex F S
  rw [← NumberField.Units.finrank_eq]
  let N : Submodule ℤ (Additive (𝓞 F)ˣ) :=
    AddSubgroup.toIntSubmodule (signedUnitSubgroup F S).toAddSubgroup
  have hq : Finite (Additive (𝓞 F)ˣ ⧸ N) :=
    inferInstanceAs (Finite ((𝓞 F)ˣ ⧸ signedUnitSubgroup F S))
  have h0 : Module.finrank ℤ (Additive (𝓞 F)ˣ ⧸ N) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr (isAddTorsion_iff_isTorsion_int.mp
      isAddTorsion_of_finite)
  have h := N.finrank_quotient_add_finrank
  rw [h0, zero_add] at h
  exact h

/-- Paper: Complete B.2.1, p. 603. The unit rank `NumberField.Units.rank F` equals
`r_1 + r_2 - 1`. -/
theorem unitRank_eq_nrRealPlaces_add_nrComplexPlaces_sub_one :
    NumberField.Units.rank F =
      InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F - 1 := by
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

/-- Paper: Complete B.2.1, p. 603. The ray class field `H = F(𝔯)` with infinite part `𝔯` and
trivial finite part `(1)`. -/
@[expose] def rayClassFieldReal (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) : IntermediateField F Ω :=
  rayClassField F Ω 1 S

/-- Paper: Complete B.2.1, p. 603. The finite part `𝔭^n` of the tower modulus `𝔣_n = 𝔯𝔭^n`. -/
@[expose] def towerModulus {F : Type u} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : (Ideal (𝓞 F))⁰ :=
  primeIdeal v ^ n

/-- Paper: Complete B.2.1, p. 603. The tower field `F_n = F(𝔣_n) = F(𝔯𝔭^n)`. -/
@[expose] def towerField (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : IntermediateField F Ω :=
  rayClassField F Ω (towerModulus v n) S

/-- Paper: Complete B.2.1, p. 603. At level `n = 0`, `F_0 = H = F(𝔯)`. -/
theorem towerField_zero (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) :
    towerField F Ω S v 0 = rayClassFieldReal F Ω S := by
  rw [towerField, rayClassFieldReal, towerModulus, pow_zero]

/-- Paper: Complete B.2.1, p. 603. A rational prime `p` splits completely in the normal closure
`M` of a finite extension `K/ℚ` when `p` is prime, `K/ℚ` is finite-dimensional, and `M` has
`[M : ℚ]` primes of `𝓞_M` lying above `(p) ⊆ ℤ`. -/
@[expose] def RationalPrimeSplitsCompletelyInNormalClosure
    (K : Type u) [Field K] [CharZero K] (p : ℕ) : Prop :=
  p.Prime ∧ FiniteDimensional ℚ K ∧
    let M := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (integralClosure ℤ M)).ncard = Module.finrank ℚ M

section UnitPowerHelpers
variable {R : Type*} [CommRing R]

/-- First-order expansion: if `w ≡ 1` modulo `I` then `w ^ i ≡ 1 + i (w - 1)` modulo `I ^ 2`. -/
private theorem bt_pow_sub_mem (I : Ideal R) {w : R} (hw : w - 1 ∈ I) (i : ℕ) :
    w ^ i - 1 - i * (w - 1) ∈ I ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : w ^ (i + 1) - 1 - ((i + 1 : ℕ) : R) * (w - 1) =
        w * (w ^ i - 1 - i * (w - 1)) + i * ((w - 1) * (w - 1)) := by
      push_cast; ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul hw hw

/-- For odd `p ∈ I` and `w ≡ 1` modulo `I`, `1 + w + ⋯ + w ^ (p - 1) ≡ p` modulo `I ^ 2`. -/
private theorem bt_geom_sum_sub_mem (I : Ideal R) {p : ℕ} (hpo : Odd p) (hpI : (p : R) ∈ I) {w : R}
    (hw : w - 1 ∈ I) : (∑ i ∈ Finset.range p, w ^ i) - p ∈ I ^ 2 := by
  obtain ⟨k, hk⟩ := hpo
  have hs : (∑ i ∈ Finset.range p, (i : R)) = p * k := by
    rw [← Nat.cast_sum, ← Nat.cast_mul]
    congr 1
    have h := Finset.sum_range_id_mul_two p
    have h1 : p - 1 = 2 * k := by omega
    rw [h1] at h
    nlinarith
  have e : (∑ i ∈ Finset.range p, w ^ i) - p =
      (∑ i ∈ Finset.range p, (w ^ i - 1 - i * (w - 1))) + k * (p * (w - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  rw [e]
  refine add_mem (Ideal.sum_mem _ fun i _ ↦ bt_pow_sub_mem I hw i) (Ideal.mul_mem_left _ _ ?_)
  rw [pow_two]
  exact Ideal.mul_mem_mul hpI hw

variable [IsDedekindDomain R] (P : Ideal R) [hP : P.IsPrime]

/-- The exact `P`-order of an element, read from the powers of `P` containing it. -/
private theorem bt_emult_iff (y : R) (m : ℕ) :
    emultiplicity P (Ideal.span {y}) = m ↔ y ∈ P ^ m ∧ y ∉ P ^ (m + 1) := by
  rw [emultiplicity_eq_coe, Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]

/-- Exact `P`-orders add under multiplication. -/
private theorem bt_mul_exact (hP0 : P ≠ ⊥) {a b : R} {m n : ℕ} (ha : a ∈ P ^ m ∧ a ∉ P ^ (m + 1))
    (hb : b ∈ P ^ n ∧ b ∉ P ^ (n + 1)) : a * b ∈ P ^ (m + n) ∧ a * b ∉ P ^ (m + n + 1) := by
  rw [← bt_emult_iff] at ha hb ⊢
  rw [← Ideal.span_singleton_mul_span_singleton,
    emultiplicity_mul (Ideal.prime_of_isPrime hP0 hP), ha, hb, Nat.cast_add]

/-- Every nonzero element has an exact `P`-order. -/
private theorem bt_exists_exact (hP0 : P ≠ ⊥) {y : R} (hy : y ≠ 0) :
    ∃ m : ℕ, y ∈ P ^ m ∧ y ∉ P ^ (m + 1) := by
  have hf : FiniteMultiplicity P (Ideal.span {y}) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP0 hP)
      (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  exact ⟨multiplicity P (Ideal.span {y}), (bt_emult_iff P y _).mp hf.emultiplicity_eq_multiplicity⟩

/-- At an unramified odd prime, `w ↦ w ^ p` raises the order of `w - 1` by exactly one. -/
private theorem bt_pow_prime_exact (hP0 : P ≠ ⊥) {p : ℕ} (hpo : Odd p)
    (hp1 : (p : R) ∈ P) (hp2 : (p : R) ∉ P ^ 2)
    {w : R} {m : ℕ} (hm : 1 ≤ m) (hw : w - 1 ∈ P ^ m ∧ w - 1 ∉ P ^ (m + 1)) :
    w ^ p - 1 ∈ P ^ (m + 1) ∧ w ^ p - 1 ∉ P ^ (m + 1 + 1) := by
  have hwP : w - 1 ∈ P := Ideal.pow_le_self (by omega) hw.1
  have hs := bt_geom_sum_sub_mem P hpo hp1 hwP
  have hS : (∑ i ∈ Finset.range p, w ^ i) ∈ P ^ 1 ∧
      (∑ i ∈ Finset.range p, w ^ i) ∉ P ^ (1 + 1) := by
    constructor
    · rw [pow_one]
      have := add_mem (Ideal.pow_le_self two_ne_zero hs) hp1
      rwa [sub_add_cancel] at this
    · intro h
      apply hp2
      have := sub_mem h hs
      rwa [sub_sub_cancel] at this
  rw [← mul_geom_sum]
  exact bt_mul_exact P hP0 hw hS

/-- The order of `w ^ (p ^ k) - 1` is exactly `m + k`. -/
private theorem bt_pow_primePow_exact (hP0 : P ≠ ⊥) {p : ℕ} (hpo : Odd p)
    (hp1 : (p : R) ∈ P) (hp2 : (p : R) ∉ P ^ 2)
    {w : R} {m : ℕ} (hm : 1 ≤ m) (hw : w - 1 ∈ P ^ m ∧ w - 1 ∉ P ^ (m + 1)) (k : ℕ) :
    w ^ p ^ k - 1 ∈ P ^ (m + k) ∧ w ^ p ^ k - 1 ∉ P ^ (m + k + 1) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact bt_pow_prime_exact P hP0 hpo hp1 hp2 (hm.trans (Nat.le_add_right m k)) ih

/-- With prime residue field, an element of order `m` generates `P ^ m / P ^ (m + 1)`. -/
private theorem bt_exists_nat_correct (hP0 : P ≠ ⊥)
    (hsurj : ∀ d : R, ∃ j : ℕ, d + j ∈ P) {m : ℕ} {x y : R}
    (hx : x ∈ P ^ m) (hy : y ∈ P ^ m ∧ y ∉ P ^ (m + 1)) : ∃ j : ℕ, x + j * y ∈ P ^ (m + 1) := by
  obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ hP0 y x hy.1 hy.2 hx
  obtain ⟨j, hj⟩ := hsurj d
  refine ⟨j, ?_⟩
  rw [← hde, show y * d + e + j * y = y * (d + j) + e by ring]
  exact add_mem (by rw [pow_succ]; exact Ideal.mul_mem_mul hy.1 hj) he

/-- Every `a ≡ 1` modulo `P ^ m` is inverted by a power of `w` modulo each `P ^ (m + k)`. -/
private theorem bt_exists_pow_correct (hP0 : P ≠ ⊥) {p : ℕ} (hpo : Odd p)
    (hp1 : (p : R) ∈ P) (hp2 : (p : R) ∉ P ^ 2)
    (hsurj : ∀ d : R, ∃ j : ℕ, d + j ∈ P)
    {w : R} {m : ℕ} (hm : 1 ≤ m) (hw : w - 1 ∈ P ^ m ∧ w - 1 ∉ P ^ (m + 1))
    {a : R} (ha : a - 1 ∈ P ^ m) (k : ℕ) : ∃ j : ℕ, a * w ^ j - 1 ∈ P ^ (m + k) := by
  induction k with
  | zero => exact ⟨0, by simpa using ha⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    have hy := bt_pow_primePow_exact P hP0 hpo hp1 hp2 hm hw k
    obtain ⟨i, hi⟩ := bt_exists_nat_correct P hP0 hsurj hj hy
    refine ⟨j + p ^ k * i, ?_⟩
    have hle : (P ^ (m + k)) ^ 2 ≤ P ^ (m + k + 1) := by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega)
    have h1 := hle (bt_pow_sub_mem (P ^ (m + k)) hy.1 i)
    have h2 : (a * w ^ j - 1) * ((w ^ p ^ k) ^ i - 1) ∈ P ^ (m + k + 1) := by
      refine hle ?_
      rw [pow_two]
      refine Ideal.mul_mem_mul hj ?_
      obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (w ^ p ^ k) i
      rw [hc]
      exact Ideal.mul_mem_right _ _ hy.1
    have e : a * w ^ (j + p ^ k * i) - 1 = (a * w ^ j - 1 + i * (w ^ p ^ k - 1)) +
        ((w ^ p ^ k) ^ i - 1 - i * (w ^ p ^ k - 1)) +
        (a * w ^ j - 1) * ((w ^ p ^ k) ^ i - 1) := by
      rw [pow_add, pow_mul]; ring
    rw [e, ← add_assoc m k 1]
    exact add_mem (add_mem hi h1) h2

end UnitPowerHelpers

section SplitPrimeLocalHelpers

/-- Above a completely split prime every ramification index and residue degree is one. -/
private theorem bt_split_each {M : Type*} [Field M] [NumberField M] {p : ℕ} (hp : p.Prime)
    (h : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)).ncard = Module.finrank ℚ M)
    (w : Ideal (𝓞 M)) [w.IsPrime] [hw : w.LiesOver (Ideal.span {(p : ℤ)})] :
    w.ramificationIdx ℤ = 1 ∧ w.inertiaDeg ℤ = 1 := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpp : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hpI.ne_zero).mpr hpI
  have hpm : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hpp.isMaximal
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hpI.ne_zero)
  have hfin : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)).Finite :=
    IsDedekindDomain.primesOver_finite _ _
  let _ : Fintype ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)) := hfin.fintype
  have hs := Ideal.sum_ramification_inertia_eq_finrank (p := (Ideal.span {(p : ℤ)} : Ideal ℤ))
    (S := 𝓞 M)
  rw [RingOfIntegers.rank, ← h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_ones] at hs
  have hpos : ∀ q ∈ (Finset.univ : Finset ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M))),
      1 ≤ q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ := by
    intro q _
    have := q.property.1
    have h2 := q.property.2
    exact Nat.mul_pos (Ideal.ramificationIdx_pos ℤ q.val) (Ideal.inertiaDeg_pos q.val ℤ)
  have h1 := (Finset.sum_eq_sum_iff_of_le hpos).mp hs.symm ⟨w, ‹_›, hw⟩ (Finset.mem_univ _)
  exact ⟨Nat.eq_one_of_mul_eq_one_right h1.symm, Nat.eq_one_of_mul_eq_one_left h1.symm⟩

/-- A prime of `F` above a completely split `p` is unramified with residue field of `p` elements. -/
private theorem bt_split_prime_facts {F : Type u} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    (p : 𝓞 F) ∈ v.asIdeal ∧ (p : 𝓞 F) ∉ v.asIdeal ^ 2 ∧ Nat.card (𝓞 F ⧸ v.asIdeal) = p := by
  obtain ⟨-, -, hs⟩ := hsplit
  let M := IntermediateField.normalClosure ℚ F (AlgebraicClosure F)
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ F (AlgebraicClosure F)
  have : NumberField M := ⟨⟩
  let j : F →ₐ[ℚ] M := (Algebra.ofId F (AlgebraicClosure F)).restrictScalars ℚ |>.codRestrict
    M.toSubalgebra fun x ↦ AlgHom.fieldRange_le_normalClosure
      ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars ℚ) ⟨x, rfl⟩
  let _ : Algebra F M := j.toRingHom.toAlgebra
  obtain ⟨w, hw1, hw2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 M) v.asIdeal
  have : w.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans w v.asIdeal _
  have hw := bt_split_each hp hs w
  rw [Ideal.ramificationIdx_tower (R := ℤ) (q := v.asIdeal),
    Ideal.inertiaDeg_tower (R := ℤ) (q := v.asIdeal)] at hw
  have he := Nat.eq_one_of_mul_eq_one_right hw.1
  have hf := Nat.eq_one_of_mul_eq_one_right hw.2
  have hmem : (p : 𝓞 F) ∈ v.asIdeal := by
    have := (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    simpa using this
  refine ⟨hmem, fun h2 ↦ ?_, ?_⟩
  · have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
      rw [Ideal.map_span, Set.image_singleton]; simp
    have hp0 : (Ideal.span {(p : 𝓞 F)}) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (p := Ideal.span {(p : ℤ)}) (q := v.asIdeal)
      (by rw [hmap]; exact hp0)
    rw [he, hmap] at hm
    have hfm : FiniteMultiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)}) :=
      FiniteMultiplicity.of_prime_left v.prime hp0
    have := hfm.not_pow_dvd_of_multiplicity_lt (m := 2) (by omega)
    exact this (Ideal.dvd_span_singleton.mpr h2)
  · have := Ideal.pow_inertiaDeg (R := 𝓞 F) p v.asIdeal
    rw [hf, pow_one] at this
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact this.symm

end SplitPrimeLocalHelpers

section UnitClosureHelpers

/-- In positive unit rank there is a unit of infinite order. -/
private theorem bt_exists_not_isOfFinOrder {F : Type u} [Field F] [NumberField F]
    (hrank : 0 < NumberField.Units.rank F) :
    ∃ u : (𝓞 F)ˣ, ¬ IsOfFinOrder u := by
  by_contra! h
  have ht : IsAddTorsion (Additive (𝓞 F)ˣ) := fun x ↦
    (isOfFinAddOrder_ofMul_iff (x := x.toMul)).mpr (h x.toMul)
  have h0 : Module.finrank ℤ (Additive (𝓞 F)ˣ) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr (isAddTorsion_iff_isTorsion_int.mp ht)
  rw [NumberField.Units.finrank_eq] at h0
  omega

/-- Closure of the signed units at a split prime. -/
private theorem bt_unit_closure {F : Type u} [Field F] [NumberField F]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : 𝓞 F, a - 1 ∈ v.asIdeal ^ N →
      ∃ e ∈ signedUnitSubgroup F S, a * (e : 𝓞 F) - 1 ∈ v.asIdeal ^ n := by
  obtain ⟨hp1, hp2, hcard⟩ := bt_split_prime_facts hp hsplit v hv
  have : Fact p.Prime := ⟨hp⟩
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard' : Fintype.card (𝓞 F ⧸ v.asIdeal) = p := by rw [← Nat.card_eq_fintype_card, hcard]
  have hchar : CharP (𝓞 F ⧸ v.asIdeal) p := charP_of_card_eq_prime hcard'
  have hsurj : ∀ d : 𝓞 F, ∃ j : ℕ, d + j ∈ v.asIdeal := by
    intro d
    have hb : Function.Bijective (ZMod.castHom dvd_rfl (𝓞 F ⧸ v.asIdeal) : ZMod p →+* _) :=
      ZMod.castHom_bijective _ hcard'
    obtain ⟨z, hz⟩ := hb.2 (-(Ideal.Quotient.mk v.asIdeal d))
    refine ⟨z.val, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_add, map_natCast, ← map_natCast (ZMod.castHom dvd_rfl (𝓞 F ⧸ v.asIdeal)) z.val,
      ZMod.natCast_zmod_val, hz, add_neg_cancel]
  obtain ⟨u, hu⟩ := bt_exists_not_isOfFinOrder hrank
  have hp1' : p - 1 ≠ 0 := by have := hp.two_le; omega
  let w : (𝓞 F)ˣ := u ^ (2 * (p - 1))
  have hwS : w ∈ signedUnitSubgroup F S := by
    have h2 : u ^ 2 ∈ signedUnitSubgroup F S := fun τ _ ↦ by
      rw [Units.val_pow_eq_pow_val, map_pow, map_pow]
      exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (NumberField.Units.coe_ne_zero u))
    have : w = (u ^ 2) ^ (p - 1) := pow_mul u 2 (p - 1)
    rw [this]
    exact pow_mem h2 _
  have hw1 : (w : 𝓞 F) - 1 ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq, map_one]
    have hne : Ideal.Quotient.mk v.asIdeal (u ^ 2 : (𝓞 F)ˣ) ≠ 0 :=
      ((u ^ 2).isUnit.map (Ideal.Quotient.mk v.asIdeal)).ne_zero
    have := FiniteField.pow_card_sub_one_eq_one _ hne
    rw [hcard', ← map_pow, ← Units.val_pow_eq_pow_val, ← pow_mul] at this
    exact this
  have hw0 : (w : 𝓞 F) - 1 ≠ 0 := by
    intro h
    apply hu
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * (p - 1), by omega, ?_⟩
    exact Units.ext (sub_eq_zero.mp h)
  obtain ⟨m, hm⟩ := bt_exists_exact v.asIdeal v.ne_bot hw0
  have hm1 : 1 ≤ m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    exact hm.2 (by rwa [zero_add, pow_one])
  refine ⟨m, fun n hn a ha ↦ ?_⟩
  obtain ⟨j, hj⟩ := bt_exists_pow_correct v.asIdeal v.ne_bot hp_odd hp1 hp2 hsurj hm1 hm ha (n - m)
  refine ⟨w ^ j, pow_mem hwS j, ?_⟩
  rwa [Units.val_pow_eq_pow_val, ← Nat.add_sub_cancel' hn]

/-- The signed ray class group is finite, by the exact sequence (III.2.3.1.4). -/
private theorem bt_finite_rayClassGroup {F : Type u} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Finite (RayClassGroup I S) := by
  have hR : Finite (𝓞 F ⧸ I.val) := Ring.HasFiniteQuotients.finiteQuotient
    (by rw [Ne, ← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I.property)
  have hU : Finite (𝓞 F ⧸ I.val)ˣ := inferInstance
  have hT : Finite (S → SignTypeˣ) := inferInstance
  have hP : Finite ((𝓞 F ⧸ I.val)ˣ × (S → SignTypeˣ)) := inferInstance
  have hk : Finite (rayForget I S).ker := by
    rw [← rayDelta_range]
    exact Finite.of_surjective _ (rayDelta I S).rangeRestrict_surjective
  have hC : Finite (ClassGroup (𝓞 F)) := inferInstance
  have hq : Finite (RayClassGroup I S ⧸ (rayForget I S).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (rayForget I S))
  exact Finite.of_subgroup_quotient (rayForget I S).ker

end UnitClosureHelpers

section TowerHelpers

/-- Inclusion of ray class fields from the split-prime criterion, by Bauer's theorem. -/
private theorem bt_rayClassField_le (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (I J : (Ideal (𝓞 F))⁰)
    (T : Set (HeightOneSpectrum (𝓞 F))) (hT : T.Finite) (hTI : ∀ v ∉ T, ¬ v.asIdeal ∣ I.val)
    (hTJ : ∀ v ∉ T, ¬ v.asIdeal ∣ J.val)
    (h : ∀ a : 𝓞 F, a - 1 ∈ J.val → (∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a) →
      ∃ b : 𝓞 F, Ideal.span {b} = Ideal.span {a} ∧ b - 1 ∈ I.val ∧
        ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property b) :
    rayClassField F Ω I S ≤ rayClassField F Ω J S := by
  obtain ⟨hI1, hI2, hI3⟩ := rayClassField_spec F Ω I S
  obtain ⟨hJ1, hJ2, hJ3⟩ := rayClassField_spec F Ω J S
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : NumberField (rayClassField F Ω I S) := NumberField.of_module_finite F _
  have : NumberField (rayClassField F Ω J S) := NumberField.of_module_finite F _
  have : IsGalois F (rayClassField F Ω J S) := hJ2.toIsGalois
  refine (IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely _ _).mpr ?_
  refine Filter.mem_of_superset hT.compl_mem_cofinite fun v hv hs ↦ ?_
  obtain ⟨a, ha, ha1, haS⟩ := (hJ3 v (hTJ v hv)).mp hs
  obtain ⟨b, hb, hb1, hbS⟩ := h a ha1 haS
  exact (hI3 v (hTI v hv)).mpr ⟨b, hb.trans ha, hb1, hbS⟩

/-- A prime other than `v` does not divide `v ^ n`. -/
private theorem bt_not_dvd_tower {v w : HeightOneSpectrum (𝓞 F)} (hw : w ≠ v) (n : ℕ) :
    ¬ w.asIdeal ∣ (towerModulus v n).val := by
  intro h
  have h1 : w.asIdeal ∣ v.asIdeal ^ n := h
  have h2 := w.prime.dvd_of_dvd_pow h1
  exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd h2)).symm)

/-- The tower moduli decrease as ideals. -/
private theorem bt_tower_le {v : HeightOneSpectrum (𝓞 F)} {m n : ℕ} (h : m ≤ n) :
    (towerModulus v n).val ≤ (towerModulus v m).val := Ideal.pow_le_pow_right h

/-- Once the signed units are dense in `1 + v ^ N`, ray-principality lifts from level `N` to `n`. -/
private theorem bt_isRayPrincipal_tower (S : Set {τ : InfinitePlace F // τ.IsReal})
    {v : HeightOneSpectrum (𝓞 F)} {N n : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ a : 𝓞 F, a - 1 ∈ v.asIdeal ^ N →
      ∃ e ∈ signedUnitSubgroup F S, a * (e : 𝓞 F) - 1 ∈ v.asIdeal ^ n)
    {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hJ : IsRayPrincipal (towerModulus v N) S J) (hn : N ≤ n) :
    IsRayPrincipal (towerModulus v n) S J := by
  obtain ⟨z, hz, hzS, b, d, hd0, hdu, hb, hbd⟩ := hJ
  have hdv : d ∉ v.asIdeal := by
    intro hd
    have h1 : IsUnit (Ideal.Quotient.mk v.asIdeal d) := hdu.map (Ideal.Quotient.factor
      (Ideal.pow_le_self hN0 : (towerModulus v N).val ≤ v.asIdeal))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hd] at h1
    exact v.isPrime.ne_top (Ideal.Quotient.zero_eq_one_iff.mp (isUnit_zero_iff.mp h1))
  have hcop : IsCoprime (Ideal.span {d}) (v.asIdeal ^ n) := by
    obtain ⟨y, i, hi, hyi⟩ := v.isMaximal.exists_inv hdv
    exact IsCoprime.pow_right (Ideal.isCoprime_iff_exists.mpr
      ⟨y * d, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self d), i, hi, hyi⟩)
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  have hcd : d * c - 1 ∈ v.asIdeal ^ n := by
    have : d * c - 1 = -y := by rw [← hxy]; ring
    rw [this]; exact neg_mem hy
  have hdu' : IsUnit (Ideal.Quotient.mk (towerModulus v n).val d) :=
    IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) (by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _)]
      exact Ideal.Quotient.eq.mpr hcd)
  have ha : b * c - 1 ∈ v.asIdeal ^ N := by
    have : b * c - 1 = (b - d) * c + (d * c - 1) := by ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hbd) (Ideal.pow_le_pow_right hn hcd)
  obtain ⟨e, he, hae⟩ := hN _ ha
  let e' : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom e
  refine ⟨z * e', ?_, fun τ hτ ↦ ?_, b * e, d, hd0, hdu', ?_, ?_⟩
  · rw [map_mul, hz]
    have : toPrincipalIdeal (𝓞 F) F e' = 1 := by
      rw [toPrincipalIdeal_eq_iff, Units.val_one]
      change FractionalIdeal.spanSingleton _ (algebraMap (𝓞 F) F e) = 1
      rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr e.isUnit,
        FractionalIdeal.coeIdeal_top]
    rw [this, mul_one]
  · rw [Units.val_mul, map_mul]
    exact mul_pos (hzS τ hτ) (he τ hτ)
  · have hm : ((b * (e : 𝓞 F) : 𝓞 F) : F) = (b : F) * ((e : 𝓞 F) : F) := rfl
    have he' : (e' : F) = ((e : 𝓞 F) : F) := rfl
    rw [hm, hb, Units.val_mul, he']
    ring
  · have : b * e - d = d * (b * c * e - 1) - b * e * (d * c - 1) := by ring
    rw [this]
    exact sub_mem (Ideal.mul_mem_left _ _ hae) (Ideal.mul_mem_left _ _ hcd)

/-- A power of a ray class is trivial exactly when the power of the ideal is ray principal. -/
private theorem bt_mk_pow_eq_one_iff (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (x : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hx : x ∈ idealsPrimeToLevel I) (k : ℕ) :
    RayClassGroup.mk I S ⟨x, hx⟩ ^ k = 1 ↔ IsRayPrincipal I S (x ^ k) := by
  rw [← map_pow, RayClassGroup.mk_eq_one_iff, SubgroupClass.coe_pow]

end TowerHelpers

section SplitPrimeHelpers

/-- A finite Galois extension of `ℚ` has infinitely many completely split rational primes. -/
private theorem btC_infinite_split (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M] :
    {p : ℕ | p.Prime ∧
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).ncard = Module.finrank ℚ M}.Infinite := by
  have h := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ M 1
  refine (h.image Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨Rat.HeightOneSpectrum.prime_absNorm_asIdeal v, ?_⟩
  rw [← Rat.HeightOneSpectrum.primesOver_eq_primesOver_span_absNorm v (𝓞 M)]
  exact NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp hv

/-- For `E ≤ N` with `N/ℚ` normal, almost every rational prime split completely in `N` is split
completely in `E`. -/
private theorem btC_eventually_split {Ω : Type*} [Field Ω] [CharZero Ω]
    {E N : IntermediateField ℚ Ω} [NumberField E] [NumberField N] [Normal ℚ N] (h : E ≤ N) :
    {p : ℕ | p.Prime ∧
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 N)).ncard = Module.finrank ℚ N ∧
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard ≠ Module.finrank ℚ E}.Finite := by
  have hb := (E.le_iff_eventually_splitCompletely_imp_splitCompletely N).mp h
  rw [Filter.eventually_cofinite] at hb
  refine (hb.image fun v ↦ Ideal.absNorm v.asIdeal).subset ?_
  rintro p ⟨hp, hN, hE⟩
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  refine ⟨v, fun himp ↦ hE ?_, hv⟩
  rw [Rat.HeightOneSpectrum.primesOver_eq_primesOver_span_absNorm v (𝓞 N),
    Rat.HeightOneSpectrum.primesOver_eq_primesOver_span_absNorm v (𝓞 E), hv] at himp
  exact himp hN

/-- The normal closures over `ℚ` inside one normal field are monotone along a tower. -/
private theorem btC_normalClosure_le (K L C : Type*) [Field K] [Field L] [Field C] [CharZero K]
    [CharZero L] [CharZero C] [Algebra K L] [Algebra L C] [Normal ℚ C] :
    IntermediateField.normalClosure ℚ K C ≤ IntermediateField.normalClosure ℚ L C := by
  let i : K →ₐ[ℚ] L := (algebraMap K L).toRatAlgHom
  let j : L →ₐ[ℚ] C := (algebraMap L C).toRatAlgHom
  have : Nonempty (K →ₐ[ℚ] C) := ⟨j.comp i⟩
  have : Nonempty (L →ₐ[ℚ] C) := ⟨j⟩
  rw [normalClosure_eq_iSup_adjoin' ℚ K C, normalClosure_eq_iSup_adjoin' ℚ L C]
  refine iSup_le fun x ↦ ?_
  rw [← minpoly.algHom_eq i i.injective x]
  exact le_iSup (fun y : L ↦ IntermediateField.adjoin ℚ ((minpoly ℚ y).rootSet C)) (i x)

private theorem btC_normal (K : Type*) [Field K] [NumberField K] :
    Normal ℚ (AlgebraicClosure K) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.normal ℚ _

/-- Complete splitting in the normal closure does not depend on the algebraic closure used. -/
private theorem btC_split_iff (K : Type u) [Field K] [NumberField K] (C : Type*) [Field C]
    [CharZero C] [Algebra K C] [Normal ℚ C] (p : ℕ) :
    RationalPrimeSplitsCompletelyInNormalClosure K p ↔ p.Prime ∧
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (IntermediateField.normalClosure ℚ K C))).ncard =
        Module.finrank ℚ (IntermediateField.normalClosure ℚ K C) := by
  have := btC_normal K
  have : Nonempty (K →ₐ[ℚ] C) := ⟨(algebraMap K C).toRatAlgHom⟩
  have : Nonempty (K →ₐ[ℚ] AlgebraicClosure K) := ⟨(algebraMap K _).toRatAlgHom⟩
  let e : IntermediateField.normalClosure ℚ K (AlgebraicClosure K) ≃ₐ[ℚ]
      IntermediateField.normalClosure ℚ K C := IsNormalClosure.equiv (K := K)
  have h1 := Ideal.ncard_primesOver_congr
    ((RingOfIntegers.mapAlgEquiv e).restrictScalars ℤ) (Ideal.span {(p : ℤ)})
  have h2 := e.toLinearEquiv.finrank_eq
  exact ⟨fun h ↦ ⟨h.1, h1.trans (h.2.2.trans h2)⟩,
    fun h ↦ ⟨h.1, inferInstance, h1.symm.trans (h.2.trans h2.symm)⟩⟩

/-- Infinitely many odd primes split completely in the normal closures of both fields of a
tower. -/
private theorem btC_tower_infinite (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] :
    {p : ℕ | p.Prime ∧ Odd p ∧ RationalPrimeSplitsCompletelyInNormalClosure K p ∧
      RationalPrimeSplitsCompletelyInNormalClosure L p}.Infinite := by
  have := btC_normal L
  let C := AlgebraicClosure L
  let _ : Algebra K C := ((algebraMap L C).comp (algebraMap K L)).toAlgebra
  let N := IntermediateField.normalClosure ℚ L C
  let E := IntermediateField.normalClosure ℚ K C
  have hN : NumberField N := ⟨⟩
  have hE : NumberField E := ⟨⟩
  have : Normal ℚ N := normalClosure.normal ℚ L C
  have : IsGalois ℚ N := ⟨⟩
  have hle : E ≤ N := btC_normalClosure_le K L C
  refine (((btC_infinite_split N).sdiff (btC_eventually_split hle)).sdiff
    (Set.finite_singleton 2)).mono ?_
  rintro p ⟨⟨⟨hp, hpN⟩, hpE⟩, hp2⟩
  refine ⟨hp, hp.odd_of_ne_two hp2, (btC_split_iff K C p).mpr ⟨hp, ?_⟩,
    (btC_split_iff L C p).mpr ⟨hp, hpN⟩⟩
  by_contra hne
  exact hpE ⟨hp, hpN, hne⟩

end SplitPrimeHelpers

/-- Paper: Complete B.2.1, proof of Proposition B.2.1.1, p. 603. The tower is increasing:
`F_n ⊆ F_{n+1}` for every `n`. -/
theorem boundedTower_mono (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    towerField F Ω S v n ≤ towerField F Ω S v (n + 1) :=
  bt_rayClassField_le F Ω S _ _ {v} (Set.finite_singleton v) (fun _ hw ↦ bt_not_dvd_tower F hw n)
    (fun _ hw ↦ bt_not_dvd_tower F hw (n + 1))
    fun a ha haS ↦ ⟨a, rfl, bt_tower_le F (Nat.le_succ n) ha, haS⟩

/-- Paper: Complete Proposition B.2.1.1 (`B:prop:bounded`), p. 603 (first assertion).
Assuming `r_1 + r_2 - 1 > 0`, for any odd rational prime `p` split completely in the normal
closure of `F/ℚ` and every prime `𝔭 ∣ p` of `F`, the ray class field tower `F_n = F(𝔯𝔭^n)`
(`n ≥ 0`) is eventually constant. -/
theorem boundedTower_eventually_constant (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → towerField F Ω S v n = towerField F Ω S v N := by
  obtain ⟨N, hN⟩ := bt_unit_closure hrank S p hp hp_odd hsplit v hv
  refine ⟨N, fun n hn ↦ le_antisymm ?_
    (monotone_nat_of_le_succ (fun k ↦ boundedTower_mono F Ω S v k) hn)⟩
  refine bt_rayClassField_le F Ω S _ _ {v} (Set.finite_singleton v)
    (fun _ hw ↦ bt_not_dvd_tower F hw n) (fun _ hw ↦ bt_not_dvd_tower F hw N) fun a ha haS ↦ ?_
  obtain ⟨e, he, hae⟩ := hN n hn a ha
  refine ⟨a * e, Ideal.span_singleton_mul_right_unit e.isUnit a, hae, fun τ hτ ↦ ?_⟩
  have hm : ((a * (e : 𝓞 F) : 𝓞 F) : F) = (a : F) * ((e : 𝓞 F) : F) := rfl
  rw [hm, map_mul]
  exact mul_pos (haS τ hτ) (he τ hτ)

/-- Paper: Complete Proposition B.2.1.1 (`B:prop:bounded`), p. 603 (second assertion).
Under the same hypotheses, the ray class groups `Cl_{𝔯𝔭^n}(F)` (`n ≥ 0`) have a common positive
exponent bound `e > 0`. -/
theorem boundedTower_common_exponent
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ e : ℕ, 0 < e ∧ ∀ (n : ℕ) (c : RayClassGroup (towerModulus v n) S), c ^ e = 1 := by
  obtain ⟨N, hN⟩ := bt_unit_closure hrank S p hp hp_odd hsplit v hv
  have hfin (n : ℕ) : Finite (RayClassGroup (towerModulus v n) S) := bt_finite_rayClassGroup _ S
  refine ⟨∏ n ∈ Finset.range (N + 2), Nat.card (RayClassGroup (towerModulus v n) S),
    Finset.prod_pos fun n _ ↦ Nat.card_pos, fun n c ↦ ?_⟩
  rcases lt_or_ge n (N + 2) with h | h
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem
      (fun n ↦ Nat.card (RayClassGroup (towerModulus v n) S)) (Finset.mem_range.mpr h)
    rw [hk, pow_mul, pow_card_eq_one', one_pow]
  · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem
      (fun n ↦ Nat.card (RayClassGroup (towerModulus v n) S))
      (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1)))
    rw [hk, pow_mul]
    suffices hc : c ^ Nat.card (RayClassGroup (towerModulus v (N + 1)) S) = 1 by rw [hc, one_pow]
    obtain ⟨⟨J, hJn⟩, rfl⟩ := RayClassGroup.mk_surjective _ S c
    have hle : N + 1 ≤ n := by omega
    have hJ : J ∈ idealsPrimeToLevel (towerModulus v (N + 1)) := by
      refine (Subgroup.closure_le _).mpr ?_ hJn
      rintro _ ⟨a, ha, rfl⟩
      refine Subgroup.subset_closure ⟨a, ?_, rfl⟩
      rw [Ideal.isCoprime_iff_sup_eq] at ha ⊢
      exact top_le_iff.mp (ha ▸ sup_le_sup_left (bt_tower_le F hle) _)
    refine (bt_mk_pow_eq_one_iff F _ S J hJn _).mpr ?_
    refine bt_isRayPrincipal_tower F S (Nat.succ_ne_zero N) (fun a ha ↦
      hN n (by omega) a (Ideal.pow_le_pow_right (Nat.le_succ N) ha)) ?_ hle
    exact (bt_mk_pow_eq_one_iff F _ S J hJ _).mp pow_card_eq_one'

/-- Paper: Complete Proposition B.2.1.1 (`B:prop:bounded`), p. 603 (third assertion).
There exist infinitely many odd rational primes `p` split completely in the normal closure of
`H/ℚ` (where `H = F(𝔯)`), hence also split completely in the normal closure of `F/ℚ`. -/
theorem boundedTower_exists_split_prime_over_H (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    { p : ℕ | p.Prime ∧ Odd p ∧
      RationalPrimeSplitsCompletelyInNormalClosure F p ∧
      RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p }.Infinite := by
  have hfin : FiniteDimensional F (rayClassFieldReal F Ω S) := (rayClassField_spec F Ω 1 S).1
  have : NumberField (rayClassFieldReal F Ω S) := NumberField.of_module_finite F _
  exact btC_tower_infinite F (rayClassFieldReal F Ω S)

end BoundedTower

section
open Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem btA_exists_prime_over [IsDomain R] (f : R →+* S) (hf : f.FinitePresentation)
    (hinj : Function.Injective f) :
    ∃ a : R, a ≠ 0 ∧ ∀ P : Ideal R, P.IsPrime → a ∉ P →
      ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap f = P := by
  obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hf)
  have hbot : (⊥ : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap f) := by
    have hmin : (⊥ : Ideal R) ∈ (Ideal.comap f ⊥).minimalPrimes := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hinj]
      exact ⟨⟨Ideal.isPrime_bot, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
    obtain ⟨Q, hQ, -, hQ'⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes f (I := ⊥) ⊥ hmin
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQ'⟩
  rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion₂] at hbot
  obtain ⟨D, hD, hbD⟩ := hbot
  rw [PrimeSpectrum.BasicConstructibleSetData.toSet] at hbD
  refine ⟨D.f, fun h ↦ hbD.2 ?_, fun P hP haP ↦ ?_⟩
  · rw [h]; simp
  · have hmem : (⟨P, hP⟩ : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap f) := by
      rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet]
      refine Set.mem_iUnion₂.mpr ⟨D, hD, ?_, fun h ↦ haP (by simpa using h)⟩
      intro x hx
      have : x ∈ (⊥ : Ideal R) := hbD.1 hx
      rw [Ideal.mem_bot.mp this]
      exact P.zero_mem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q.asIdeal, Q.isPrime, congrArg PrimeSpectrum.asIdeal hQ⟩

private theorem btA_algebraic {A C : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing C] [Algebra A C] [Algebra.FiniteType A C] {ι : Type*} (P : ι → Ideal A)
    (hP : ∀ i, (P i).IsPrime) (havoid : ∀ a : A, a ≠ 0 → ∃ i, a ∉ P i) (N : ι → ℕ)
    (hN : ∀ i, 1 < N i)
    (H : ∀ i, ∀ c : C, c ^ N i - c ∈ (P i).map (algebraMap A C)) (t : C) :
    ∃ p : A[X], p ≠ 0 ∧ aeval t p = 0 := by
  by_contra hcon
  push Not at hcon
  let f : A[X] →+* C := (aeval t : A[X] →ₐ[A] C).toRingHom
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    exact hcon p h0 hp
  have hcomp : f.comp (Polynomial.C : A →+* A[X]) = algebraMap A C :=
    (aeval t : A[X] →ₐ[A] C).comp_algebraMap
  have hft : f.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := (Polynomial.C : A →+* A[X])) ?_
    rw [hcomp]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨a, ha0, ha⟩ := btA_exists_prime_over f
    (RingHom.FinitePresentation.of_finiteType.mp hft) hinj
  obtain ⟨n, hn⟩ : ∃ n, a.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact ha0 (by ext n; rw [h n, coeff_zero])
  obtain ⟨i, hi⟩ := havoid _ hn
  have := hP i
  obtain ⟨Q, hQ, hQP⟩ := ha ((P i).map Polynomial.C) Ideal.isPrime_map_C_of_isPrime
    fun h ↦ hi (Ideal.mem_map_C_iff.mp h n)
  have hle : (P i).map (algebraMap A C) ≤ Q := by
    rw [← hcomp, ← Ideal.map_map, ← hQP]
    exact Ideal.map_comap_le
  have hX : (X ^ N i - X : A[X]) ∈ (P i).map Polynomial.C := by
    rw [← hQP, Ideal.mem_comap]
    have : f (X ^ N i - X) = t ^ N i - t := by
      rw [map_sub, map_pow]
      simp [f]
    rw [this]
    exact hle (H i t)
  have h1 := Ideal.mem_map_C_iff.mp hX (N i)
  rw [coeff_sub, coeff_X_pow_self, coeff_X_of_ne_one (hN i).ne', sub_zero] at h1
  exact (hP i).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

private theorem btA_finite_points {A B Ω : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [Field Ω] [Algebra A Ω]
    (hΩ : Function.Injective (algebraMap A Ω)) {ι : Type*} (P : ι → Ideal A)
    (hP : ∀ i, (P i).IsPrime) (havoid : ∀ a : A, a ≠ 0 → ∃ i, a ∉ P i) (N : ι → ℕ)
    (hN : ∀ i, 1 < N i) (J : Set (B →ₐ[A] Ω)) (K : Ideal B)
    (hK : ∀ φ ∈ J, ∀ b ∈ K, φ b = 0)
    (H : ∀ i, ∀ c : B ⧸ K, c ^ N i - c ∈ (P i).map (algebraMap A (B ⧸ K))) :
    J.Finite := by
  classical
  have key (b : B) : ∃ p : A[X], p ≠ 0 ∧ ∀ φ ∈ J, aeval (φ b) p = 0 := by
    obtain ⟨p, hp, hp'⟩ := btA_algebraic (C := B ⧸ K) P hP havoid N hN H (Ideal.Quotient.mk K b)
    refine ⟨p, hp, fun φ hφ ↦ ?_⟩
    have h1 : aeval (φ b) p =
        Ideal.Quotient.liftₐ K φ (hK φ hφ) (aeval (Ideal.Quotient.mk K b) p) := by
      rw [← aeval_algHom_apply]
      rfl
    rw [h1, hp', map_zero]
  choose p hp0 hp using key
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A B).out
  have hfin : (Set.pi Set.univ fun b : s ↦ ((p b.1).map (algebraMap A Ω)).rootSet Ω).Finite :=
    Set.Finite.pi fun b ↦ Polynomial.rootSet_finite _ _
  refine Set.Finite.of_finite_image (f := fun φ (b : s) ↦ φ b.1) (hfin.subset ?_) ?_
  · rintro _ ⟨φ, hφ, rfl⟩ b -
    refine (mem_rootSet_of_ne ((Polynomial.map_ne_zero_iff hΩ).mpr (hp0 _))).mpr ?_
    rw [aeval_map_algebraMap]
    exact hp _ φ hφ
  · intro φ _ φ' _ h
    refine AlgHom.ext_of_adjoin_eq_top hs fun b hb ↦ ?_
    exact congrFun h ⟨b, hb⟩

private theorem btA_exists_prime_notMem (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0) :
    ∃ w : {w : HeightOneSpectrum (𝓞 F) // w ≠ v}, a ∉ w.val.asIdeal := by
  have hnv : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot)
  have hna : Ideal.absNorm (Ideal.span {a}) ≠ 0 := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using ha))
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes
    (Ideal.absNorm v.asIdeal * Ideal.absNorm (Ideal.span {a}) + 1)
  have hnp : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℤ (𝓞 F) :=
    Ideal.absNorm_span_natCast p
  have htop : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro h
    rw [h, Ideal.absNorm_top] at hnp
    exact hp.one_lt.ne' ((Nat.pow_eq_one.mp hnp.symm).resolve_right Module.finrank_pos.ne')
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  have hpm : (p : 𝓞 F) ∈ m := hle (Ideal.mem_span_singleton_self _)
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast Ideal.mem_bot.mp hpm)
  have hdvd : p ∣ Ideal.absNorm m := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (hnp ▸ Ideal.absNorm_dvd_absNorm_of_le hle)
    rcases k with - | k
    · exact absurd (Ideal.absNorm_eq_one_iff.mp (by rw [hk, pow_zero])) hm.ne_top
    · exact hk ▸ dvd_pow_self p k.succ_ne_zero
  have hlt (b : ℕ) (hb : p ∣ b) (hb0 : b ≠ 0) (hb' : b ≤ Ideal.absNorm v.asIdeal *
      Ideal.absNorm (Ideal.span {a})) : False := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hb
    omega
  refine ⟨⟨⟨m, hm.isPrime, hm0⟩, ?_⟩, fun h ↦ ?_⟩
  · rintro rfl
    exact hlt _ hdvd hnv (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hna))
  · refine hlt _ (hdvd.trans (Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem m).mpr h))) hna
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hnv))
end

section
private theorem btA_appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

private theorem btA_frobenius_comp {Y : Scheme.{u}} {a b : ℕ} {f g : Y ⟶ Y}
    (hf : IsPowerFrobenius a f) (hg : IsPowerFrobenius b g) : IsPowerFrobenius (b * a) (f ≫ g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨fun y ↦ by rw [Scheme.Hom.comp_apply, hf1, hg1], fun U s ↦ ?_⟩
  have h := Scheme.Hom.appLE_comp_appLE f g U U U
    (fun y (hy : y ∈ U) ↦ show g y ∈ U by rw [hg1 y]; exact hy)
    (fun y (hy : y ∈ U) ↦ show f y ∈ U by rw [hf1 y]; exact hy)
  rw [← h, CommRingCat.comp_apply, hg2, map_pow, hf2, ← pow_mul, mul_comm]

private theorem btA_frobenius_id (Y : Scheme.{u}) : IsPowerFrobenius 1 (𝟙 Y) := by
  refine ⟨fun y ↦ rfl, fun U s ↦ ?_⟩
  rw [pow_one]
  have : (𝟙 Y : Y ⟶ Y).appLE U U le_rfl = 𝟙 _ := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    exact (Category.id_comp _).trans (Y.presheaf.map_id _)
  exact congrArg (fun φ : Γ(Y, U) ⟶ Γ(Y, U) ↦ φ s) this

/-- Iterates of a power Frobenius lying over an endomorphism. -/
private theorem btA_exists_frobenius_iterate {Y X : Scheme.{u}} {S : Scheme.{u}} (π : Y ⟶ X)
    [X.Over S] (ψ : End (X.asOver S)) {q : ℕ} {Φ : Y ⟶ Y} (hΦ : IsPowerFrobenius q Φ)
    (h : Φ ≫ π = π ≫ ψ.asHom.left) (n : ℕ) :
    ∃ Φ' : Y ⟶ Y, IsPowerFrobenius (q ^ n) Φ' ∧ Φ' ≫ π = π ≫ (ψ ^ n).asHom.left := by
  induction n with
  | zero =>
    refine ⟨𝟙 Y, by rw [pow_zero]; exact btA_frobenius_id Y, ?_⟩
    rw [pow_zero, End.one_asHom, Over.id_left, Category.id_comp]
    exact (Category.comp_id _).symm
  | succ n ih =>
    obtain ⟨Φ', hΦ', h'⟩ := ih
    refine ⟨Φ ≫ Φ', by rw [pow_succ]; exact btA_frobenius_comp hΦ hΦ', ?_⟩
    rw [pow_succ, End.mul_asHom, Over.comp_left]
    let α : X ⟶ X := ψ.asHom.left
    let β : X ⟶ X := (ψ ^ n).asHom.left
    calc (Φ ≫ Φ') ≫ π = Φ ≫ Φ' ≫ π := Category.assoc _ _ _
      _ = Φ ≫ π ≫ β := congrArg (Φ ≫ ·) h'
      _ = (Φ ≫ π) ≫ β := (Category.assoc _ _ _).symm
      _ = (π ≫ α) ≫ β := congrArg (· ≫ β) h
      _ = π ≫ α ≫ β := Category.assoc _ _ _

private theorem btA_section_pow_eq {Z Y X : Scheme.{u}} (k : Z ⟶ Y) (π : Y ⟶ X) {q : ℕ}
    {Φ : Y ⟶ Y} (hΦ : IsPowerFrobenius q Φ) (h : k ≫ Φ ≫ π = k ≫ π) (U : X.Opens)
    (hU : ⊤ ≤ (k ≫ π) ⁻¹ᵁ U) (s : Γ(X, U)) :
    ((k ≫ π).appLE U ⊤ hU s) ^ q = (k ≫ π).appLE U ⊤ hU s := by
  obtain ⟨h1, h2⟩ := hΦ
  have hV : (⊤ : Z.Opens) ≤ k ⁻¹ᵁ (π ⁻¹ᵁ U) := hU
  have e1 : (k ≫ π).appLE U ⊤ hU = π.appLE U (π ⁻¹ᵁ U) le_rfl ≫ k.appLE (π ⁻¹ᵁ U) ⊤ hV :=
    (Scheme.Hom.appLE_comp_appLE k π U (π ⁻¹ᵁ U) ⊤ le_rfl hV).symm
  have hΦU : π ⁻¹ᵁ U ≤ Φ ⁻¹ᵁ (π ⁻¹ᵁ U) :=
    fun y (hy : y ∈ π ⁻¹ᵁ U) ↦ show Φ y ∈ π ⁻¹ᵁ U by rw [h1 y]; exact hy
  have hkΦ : (⊤ : Z.Opens) ≤ (k ≫ Φ) ⁻¹ᵁ (π ⁻¹ᵁ U) := hV.trans (fun z hz ↦ hΦU hz)
  have e2 : (k ≫ π).appLE U ⊤ hU = π.appLE U (π ⁻¹ᵁ U) le_rfl ≫
      Φ.appLE (π ⁻¹ᵁ U) (π ⁻¹ᵁ U) hΦU ≫ k.appLE (π ⁻¹ᵁ U) ⊤ hV := by
    rw [Scheme.Hom.appLE_comp_appLE k Φ, Scheme.Hom.appLE_comp_appLE (k ≫ Φ) π]
    exact btA_appLE_congr (by rw [Category.assoc]; exact h.symm) _ _ _ _
  conv_rhs => rw [e2]
  rw [e1, CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply, h2, map_pow]

/-- A map from an affine scheme into an affine open is determined by its pullback of sections. -/
private theorem btA_SpecMap_appLE_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : CommRingCat.{u}} (f : Spec R ⟶ X) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    Spec.map (f.appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom) ≫ hU.fromSpec = f := by
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU (isAffineOpen_top _), ← Category.assoc]
  convert Category.id_comp _ using 2
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id]

/-- Sections on an affine open, pulled back along a map from an affine scheme. -/
private theorem btA_appLE_SpecMap_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {R : CommRingCat.{u}} (θ : Γ(X, U) ⟶ R) (e : ⊤ ≤ (Spec.map θ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map θ ≫ hU.fromSpec).appLE U ⊤ e ≫ (Scheme.ΓSpecIso R).hom = θ := by
  apply Spec.map_injective
  rw [← cancel_mono hU.fromSpec]
  exact btA_SpecMap_appLE_fromSpec hU _ e
end

section
variable (F : Type u) [Field F] [NumberField F]

/-- The prime power ideals `𝔩^e`, `𝔩 ≠ 𝔭`, are trivial in `DR(𝔣_n)` when `e` kills the ray
class group. -/
private theorem btA_deligneRibetRel (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v w : HeightOneSpectrum (𝓞 F)) (hw : w ≠ v) (n e : ℕ)
    (he : ∀ c : RayClassGroup (towerModulus v n) S, c ^ e = 1) :
    DeligneRibetRel (towerModulus v n) S (primeIdeal w ^ e) 1 := by
  have hcop : IsCoprime (primeIdeal w).val (towerModulus v n).val := by
    have h : IsCoprime w.asIdeal v.asIdeal := by
      have := w.isMaximal
      have := v.isMaximal
      exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne ‹_› ‹_›
        fun h ↦ hw (HeightOneSpectrum.ext h))
    exact h.pow_right
  have hcop' : IsCoprime (primeIdeal w ^ e : (Ideal (𝓞 F))⁰).val (towerModulus v n).val :=
    hcop.pow_left
  have hr : IsRayPrincipal (towerModulus v n) S (FractionalIdeal.mk0 F (primeIdeal w) ^ e) := by
    have h := he (RayClassGroup.mk (towerModulus v n) S ⟨FractionalIdeal.mk0 F (primeIdeal w),
      Subgroup.subset_closure ⟨primeIdeal w, hcop, rfl⟩⟩)
    rw [← map_pow, RayClassGroup.mk_eq_one_iff] at h
    exact h
  refine ⟨1, towerModulus v n, primeIdeal w ^ e, 1, ?_, ?_, (one_mul _).symm, (one_mul _).symm,
    (one_mul _).symm, ?_⟩
  · exact (Ideal.one_eq_top.trans (Ideal.isCoprime_iff_sup_eq.mp hcop').symm)
  · exact (Ideal.one_eq_top.trans
      (by rw [Submonoid.coe_one, Ideal.one_eq_top, top_sup_eq]))
  · rwa [map_one, div_one, map_pow]

/-- On a subscheme `Spec C` of an affine open fixed by `ψ_w^e`, the `q_w^e`-power map is the
identity modulo `w`. -/
private theorem btA_pow_sub_mem {X : Scheme.{u}} [X.Over (specA F)] (L : FullLambdaStructure F X)
    (w : HeightOneSpectrum (𝓞 F)) (e : ℕ) {U : X.Opens} (hU : IsAffineOpen U)
    [Algebra (𝓞 F) Γ(X, U)]
    (hα : hU.fromSpec ≫ (X ↘ specA F) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) Γ(X, U))))
    (K : Ideal Γ(X, U))
    (hg : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hU.fromSpec) ≫
        (L.psi (primeIdeal w ^ e)).asHom.left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hU.fromSpec)
    (c : Γ(X, U) ⧸ K) :
    c ^ (Ideal.absNorm w.asIdeal ^ e) - c ∈
      w.asIdeal.map (algebraMap (𝓞 F) (Γ(X, U) ⧸ K)) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  let W : Ideal (Γ(X, U) ⧸ K) := w.asIdeal.map (algebraMap (𝓞 F) (Γ(X, U) ⧸ K))
  let m : Γ(X, U) ⧸ K →+* (Γ(X, U) ⧸ K) ⧸ W := Ideal.Quotient.mk W
  let g : Spec (CommRingCat.of (Γ(X, U) ⧸ K)) ⟶ X :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hU.fromSpec
  let β : 𝓞 F ⧸ w.asIdeal →+* (Γ(X, U) ⧸ K) ⧸ W :=
    Ideal.quotientMap W (algebraMap (𝓞 F) (Γ(X, U) ⧸ K)) Ideal.le_comap_map
  have hcomm : (Spec.map (CommRingCat.ofHom m) ≫ g) ≫ (X ↘ specA F) =
      Spec.map (CommRingCat.ofHom β) ≫ specResidueToSpecA F w := by
    have hring : CommRingCat.ofHom (algebraMap (𝓞 F) Γ(X, U)) ≫
        CommRingCat.ofHom (Ideal.Quotient.mk K) ≫ CommRingCat.ofHom m =
        CommRingCat.ofHom (Ideal.Quotient.mk w.asIdeal) ≫ CommRingCat.ofHom β := by
      ext a
      rfl
    have h1 := congrArg Spec.map hring
    rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, ← hα] at h1
    refine Eq.trans ?_ h1
    simp only [g, Category.assoc]
    exact (Category.assoc _ _ _).symm
  let k : Spec (CommRingCat.of ((Γ(X, U) ⧸ K) ⧸ W)) ⟶ residueFiber F X w :=
    pullback.lift _ _ hcomm
  let π : residueFiber F X w ⟶ X := pullback.fst _ _
  have hkπ : k ≫ π = Spec.map (CommRingCat.ofHom m) ≫ g := pullback.lift_fst _ _ _
  have hΦ : residueFiberEndo F (L.psi (primeIdeal w)) w ≫ π =
      π ≫ (L.psi (primeIdeal w)).asHom.left := pullback.lift_fst _ _ _
  obtain ⟨Φ, hΦ1, hΦ2⟩ := btA_exists_frobenius_iterate π (L.psi (primeIdeal w)) (L.frobenius w) hΦ e
  have hfix : k ≫ Φ ≫ π = k ≫ π := by
    rw [hΦ2, ← map_pow]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hkπ]
    exact (Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom m) ≫ ·) hg)
  let θ : Γ(X, U) ⟶ CommRingCat.of ((Γ(X, U) ⧸ K) ⧸ W) :=
    CommRingCat.ofHom (Ideal.Quotient.mk K) ≫ CommRingCat.ofHom m
  have hθ : k ≫ π = Spec.map θ ≫ hU.fromSpec := by
    rw [hkπ, Spec.map_comp, Category.assoc]
  have hle : ⊤ ≤ (Spec.map θ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    intro z _
    have : hU.fromSpec (Spec.map θ z) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at this
    exact this
  have h := btA_section_pow_eq k π hΦ1 hfix U (hθ ▸ hle) b
  rw [btA_appLE_congr hθ U ⊤ _ hle] at h
  have h2 := congrArg (Scheme.ΓSpecIso _).hom.hom h
  rw [map_pow] at h2
  have h3 : ((Scheme.ΓSpecIso (CommRingCat.of ((Γ(X, U) ⧸ K) ⧸ W))).hom.hom
      ((Spec.map θ ≫ hU.fromSpec).appLE U ⊤ hle b)) = θ b :=
    congrArg (fun f ↦ f b) (btA_appLE_SpecMap_fromSpec hU θ hle)
  rw [h3] at h2
  refine (Ideal.Quotient.eq_zero_iff_mem (I := W)).mp ?_
  rw [map_sub, map_pow]
  exact sub_eq_zero.mpr h2

/-- A map from a reduced affine scheme is determined by geometric points with trivial common
kernel. -/
private theorem btA_ext_of_points {X S : Scheme.{u}} [X.Over S] [IsSeparated (X ↘ S)]
    {C Ω : Type u} [CommRing C] [IsReduced C] [Field Ω] {J : Type u} (φ : J → (C →+* Ω))
    (hφ : ∀ c, (∀ j, φ j c = 0) → c = 0) (f g : Spec (CommRingCat.of C) ⟶ X)
    (h : f ≫ (X ↘ S) = g ≫ (X ↘ S))
    (hfg : ∀ j, Spec.map (CommRingCat.ofHom (φ j)) ≫ f = Spec.map (CommRingCat.ofHom (φ j)) ≫ g) :
    f = g := by
  let ι : (∐ fun _ : J ↦ Spec (CommRingCat.of Ω)) ⟶ Spec (CommRingCat.of C) :=
    Sigma.desc fun j ↦ Spec.map (CommRingCat.ofHom (φ j))
  have hι (j : J) : Sigma.ι (fun _ : J ↦ Spec (CommRingCat.of Ω)) j ≫ ι =
      Spec.map (CommRingCat.ofHom (φ j)) := Sigma.ι_comp_desc _ _
  have hdom : IsDominant ι := by
    refine ⟨?_⟩
    have hker : PrimeSpectrum.vanishingIdeal (Set.range ι) = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      refine hφ c fun j ↦ ?_
      let x : Spec (CommRingCat.of Ω) := (⊥ : PrimeSpectrum Ω)
      have h1 := (PrimeSpectrum.mem_vanishingIdeal _ _).mp hc
        (Spec.map (CommRingCat.ofHom (φ j)) x)
        ⟨Sigma.ι (fun _ : J ↦ Spec (CommRingCat.of Ω)) j x, by
          rw [← Scheme.Hom.comp_apply, hι]⟩
      exact h1
    rw [DenseRange, dense_iff_closure_eq]
    refine (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (Set.range ι)).symm.trans ?_
    rw [hker]
    exact PrimeSpectrum.zeroLocus_bot
  refine ext_of_isDominant_of_isSeparated (X ↘ S) h ι (Sigma.hom_ext _ _ fun j ↦ ?_)
  rw [← Category.assoc, ← Category.assoc, hι, hfg]

private theorem btA_locallyOfFiniteType_fromSpec {X S : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : X ⟶ S) [LocallyOfFiniteType f] :
    LocallyOfFiniteType (hU.fromSpec ≫ f) :=
  inferInstance

/-- Finitely many geometric points of an affine open are fixed by all the `ψ_w^e`, `w ≠ v`. -/
private theorem btA_finite_affine (Ω : Type u) [Field Ω] [Algebra F Ω] (𝒳 : FullLambdaScheme F)
    (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (he : 0 < e) {U : 𝒳.scheme.Opens}
    (hU : IsAffineOpen U) :
    {x : GeomPoint F Ω 𝒳.scheme | (∀ w ≠ v,
        x.val ≫ (𝒳.lambda.psi (primeIdeal w ^ e)).asHom.left = x.val) ∧
      ⊤ ≤ x.val ⁻¹ᵁ U}.Finite := by
  have hsep : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
  let α : CommRingCat.of (𝓞 F) ⟶ Γ(𝒳.scheme, U) :=
    Spec.preimage (hU.fromSpec ≫ (𝒳.scheme ↘ specA F))
  have hαmap : Spec.map α = hU.fromSpec ≫ (𝒳.scheme ↘ specA F) := Spec.map_preimage _
  let _ : Algebra (𝓞 F) Γ(𝒳.scheme, U) := α.hom.toAlgebra
  let _ : Algebra (𝓞 F) Ω := ((algebraMap F Ω).comp (algebraMap (𝓞 F) F)).toAlgebra
  have hα : hU.fromSpec ≫ (𝒳.scheme ↘ specA F) =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) Γ(𝒳.scheme, U))) := hαmap.symm
  have : Algebra.FiniteType (𝓞 F) Γ(𝒳.scheme, U) := by
    have h : LocallyOfFiniteType (Spec.map α) := by
      have h' : LocallyOfFiniteType (𝒳.scheme ↘ specA F) := 𝒳.locallyOfFiniteType
      rw [hαmap]
      exact @btA_locallyOfFiniteType_fromSpec _ _ _ hU _ h'
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  let ψ (w : HeightOneSpectrum (𝓞 F)) : 𝒳.scheme ⟶ 𝒳.scheme :=
    (𝒳.lambda.psi (primeIdeal w ^ e)).asHom.left
  have hψ (w : HeightOneSpectrum (𝓞 F)) : ψ w ≫ (𝒳.scheme ↘ specA F) = 𝒳.scheme ↘ specA F :=
    Over.w (𝒳.lambda.psi (primeIdeal w ^ e)).asHom
  let J : Set (Γ(𝒳.scheme, U) →ₐ[𝓞 F] Ω) := {φ | ∀ w ≠ v,
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec) ≫ ψ w =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec}
  have hJ : J.Finite := by
    let K : Ideal Γ(𝒳.scheme, U) := ⨅ φ : J, RingHom.ker φ.val.toRingHom
    have hK : ∀ φ ∈ J, ∀ b ∈ K, φ b = 0 := fun φ hφ b hb ↦ (Ideal.mem_iInf.mp hb) ⟨φ, hφ⟩
    have hred : IsReduced (Γ(𝒳.scheme, U) ⧸ K) := by
      refine (Ideal.isRadical_iff_quotient_reduced K).mp fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := hb
      refine Ideal.mem_iInf.mpr fun φ ↦ ?_
      exact eq_zero_of_pow_eq_zero ((map_pow φ.val b n).symm.trans (hK φ φ.property _ hn))
    refine btA_finite_points (A := 𝓞 F) ?_
      (fun w : {w : HeightOneSpectrum (𝓞 F) // w ≠ v} ↦ w.val.asIdeal) (fun w ↦ w.val.isPrime)
      (btA_exists_prime_notMem F v) (fun w ↦ Ideal.absNorm w.val.asIdeal ^ e)
      (fun w ↦ Nat.one_lt_pow he.ne' ?_) J K hK fun w c ↦ ?_
    · exact (algebraMap F Ω).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)
    · have h0 : Ideal.absNorm w.val.asIdeal ≠ 0 :=
        Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
          (mem_nonZeroDivisors_iff_ne_zero.mpr w.val.ne_bot)
      have h1 : Ideal.absNorm w.val.asIdeal ≠ 1 :=
        fun h ↦ w.val.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
      omega
    · refine btA_pow_sub_mem F 𝒳.lambda w.val e hU hα K ?_ c
      refine btA_ext_of_points (X := 𝒳.scheme) (S := specA F) (Ω := Ω)
        (fun φ : J ↦ Ideal.Quotient.lift K φ.val.toRingHom (hK φ φ.property)) ?_ _ _ ?_ ?_
      · intro c hc
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_iInf.mpr fun φ ↦ hc φ)
      · exact (Category.assoc _ _ _).trans (congrArg
          ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hU.fromSpec) ≫ ·) (hψ w.val))
      · intro φ
        have hφ := φ.property w.val w.property
        have hfac : Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift K φ.val.toRingHom
              (hK φ φ.property))) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) =
            Spec.map (CommRingCat.ofHom φ.val.toRingHom) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 1
        have hfix := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hU.fromSpec) hfac)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ψ w.val) hfix).trans (hφ.trans hfix.symm))
  refine ((hJ.image fun φ ↦ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec).preimage
    (f := fun x : GeomPoint F Ω 𝒳.scheme ↦ x.val) Subtype.val_injective.injOn).subset ?_
  rintro x ⟨hx, hxU⟩
  let φ : Γ(𝒳.scheme, U) ⟶ CommRingCat.of Ω :=
    x.val.appLE U ⊤ hxU ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom
  have hφ : Spec.map φ ≫ hU.fromSpec = x.val := by
    exact btA_SpecMap_appLE_fromSpec hU (R := CommRingCat.of Ω) x.val hxU
  have hφα : α ≫ φ = CommRingCat.ofHom (algebraMap (𝓞 F) Ω) := by
    apply Spec.map_injective
    refine (Spec.map_comp _ _).trans ((congrArg (Spec.map φ ≫ ·) hαmap).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (𝒳.scheme ↘ specA F)) hφ).trans
        (x.property.trans ?_))))
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap (𝓞 F) F))
      (CommRingCat.ofHom (algebraMap F Ω))).symm
  let φ' : Γ(𝒳.scheme, U) →ₐ[𝓞 F] Ω :=
    { toRingHom := φ.hom
      commutes' := fun a ↦ congrArg (fun f ↦ f.hom a) hφα }
  refine ⟨φ', fun w hw ↦ ?_, hφ⟩
  have h := hx w hw
  rw [← hφ] at h
  exact h

private theorem btA_finite_fixed (Ω : Type u) [Field Ω] [Algebra F Ω] (𝒳 : FullLambdaScheme F)
    (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) (he : 0 < e) :
    {x : GeomPoint F Ω 𝒳.scheme | ∀ w ≠ v,
        x.val ≫ (𝒳.lambda.psi (primeIdeal w ^ e)).asHom.left = x.val}.Finite := by
  have : CompactSpace 𝒳.scheme := by
    have : CompactSpace (specA F) := inferInstanceAs (CompactSpace (Spec _))
    have : QuasiCompact (𝒳.scheme ↘ specA F) := 𝒳.quasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (𝒳.scheme ↘ specA F)
  let 𝒰 := 𝒳.scheme.affineCover.finiteSubcover
  refine (Set.finite_iUnion fun i : 𝒰.I₀ ↦
    btA_finite_affine F Ω 𝒳 v e he (isAffineOpen_opensRange (𝒰.f i))).subset ?_
  intro x hx
  let z : specOmega Ω := (⊥ : PrimeSpectrum Ω)
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (x.val z)
  refine Set.mem_iUnion.mpr ⟨i, hx, fun z' _ ↦ ?_⟩
  have hz : z' = z := Subsingleton.elim (α := PrimeSpectrum Ω) z' z
  rw [hz]
  exact ⟨y, hy⟩

end

/-! ### Section B.2.2: Common finite set of geometric points and failure of `(Q2)` and `(Q3)` -/

section btBHelpers

private theorem btB_exists_point {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    (G : Scheme.{u}) (f : G ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType f]
    (x : G) (hx : IsClosed {x}) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ G,
      y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω)) ∧
        ∀ z, y z = x := by
  have hJ : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have h1 : LocallyOfFiniteType (G.fromSpecResidueField x) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hx
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (G.fromSpecResidueField x ≫ f)
  have h2 : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have h3 : φ.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h2
  let _ : Algebra F (G.residueField x) := φ.hom.toAlgebra
  have h4 : Algebra.FiniteType F (G.residueField x) := h3
  have h5 : Module.Finite F (G.residueField x) := finite_of_finite_type_of_isJacobsonRing F _
  have h6 : Algebra.IsAlgebraic F (G.residueField x) := Algebra.IsAlgebraic.of_finite F _
  let ψ : G.residueField x →ₐ[F] Ω := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ G.fromSpecResidueField x, ?_, fun z ↦ ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp]
    congr 1
    ext a
    exact ψ.commutes a
  · rw [Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _

private theorem btB_isAffine {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    (G : Scheme.{u}) (f : G ⟶ Spec (CommRingCat.of F)) [LocallyOfFiniteType f]
    (hfin : Finite {y : Spec (CommRingCat.of Ω) ⟶ G //
      y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω))}) : IsAffine G := by
  have hJ : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  let z₀ : Spec (CommRingCat.of Ω) := IsLocalRing.closedPoint Ω
  have hc : (closedPoints G).Finite := by
    refine (Set.finite_range fun y : {y : Spec (CommRingCat.of Ω) ⟶ G //
      y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω))} ↦ y.val z₀).subset fun x hx ↦ ?_
    obtain ⟨y, hy, hyx⟩ := btB_exists_point (Ω := Ω) G f x hx
    exact ⟨⟨y, hy⟩, hyx z₀⟩
  have hcl : IsClosed (closedPoints G) := by
    rw [← Set.biUnion_of_singleton (closedPoints G)]
    exact hc.isClosed_biUnion fun x hx ↦ hx
  have huniv : closedPoints G = Set.univ := by
    rw [← hcl.closure_eq]
    exact closure_closedPoints
  have : Finite G := Set.finite_univ_iff.mp (huniv ▸ hc)
  infer_instance


/-- `Spec F ⟶ Spec A` is a monomorphism. -/
private theorem btB_mono_specFToSpecA (F : Type u) [Field F] [NumberField F] :
    Mono (specFToSpecA F) := by
  have : Epi (CommRingCat.ofHom (algebraMap (𝓞 F) F)) := IsLocalization.epi (𝓞 F)⁰ F
  exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) F)).op))

/-- Points of `P ×_A K` over `K` inject into the points of `X` over `A`, when `P ⟶ X` and
`K ⟶ A` are monomorphisms. The image consists of points factoring through `P`. -/
private theorem btB_points_injective {P X A K O : Scheme.{u}} (ι : P ⟶ X) [Mono ι] (s : X ⟶ A)
    (p : P ⟶ A) (hp : ι ≫ s = p) (m : K ⟶ A) [Mono m] (t : O ⟶ K) :
    ∃ j : {y : O ⟶ pullback p m // y ≫ pullback.snd p m = t} → {x : O ⟶ X // x ≫ s = t ≫ m},
      Function.Injective j ∧
        ∀ y, ∃ z : {z : O ⟶ P // z ≫ p = t ≫ m}, z.val ≫ ι = (j y).val := by
  have key : ∀ y : {y : O ⟶ pullback p m // y ≫ pullback.snd p m = t},
      (y.val ≫ pullback.fst p m) ≫ p = t ≫ m := fun y ↦ by
    rw [Category.assoc, pullback.condition, ← Category.assoc, y.property]
  refine ⟨fun y ↦ ⟨(y.val ≫ pullback.fst p m) ≫ ι, by rw [Category.assoc, hp, key y]⟩,
    fun y z h ↦ ?_, fun y ↦ ⟨⟨_, key y⟩, rfl⟩⟩
  have h2 : y.val ≫ pullback.fst p m = z.val ≫ pullback.fst p m :=
    (cancel_mono ι).mp (congrArg Subtype.val h)
  exact Subtype.ext (pullback.hom_ext h2 (y.property.trans z.property.symm))

/-- For `G` affine over `F`, ring maps `Γ(G) → Ω` over `F` inject into the `Ω`-points over `F`. -/
private theorem btB_ringHom_injective {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    (G : Scheme.{u}) [IsAffine G] (f : G ⟶ Spec (CommRingCat.of F)) :
    ∃ k : {φ : Γ(G, ⊤) →+* Ω //
        φ.comp ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ f.appTop).hom = algebraMap F Ω} →
        {y : Spec (CommRingCat.of Ω) ⟶ G //
          y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F Ω))},
      Function.Injective k := by
  have hiso : G.isoSpec.inv ≫ f =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ f.appTop) := by
    rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  refine ⟨fun φ ↦ ⟨Spec.map (CommRingCat.ofHom φ.val) ≫ G.isoSpec.inv, ?_⟩, fun φ ψ h ↦ ?_⟩
  · rw [Category.assoc, hiso, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext φ.property)
  · have h1 := (cancel_mono G.isoSpec.inv).mp (congrArg Subtype.val h)
    exact Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective h1))

/-- The geometric points of the generic fibre of the periodic locus inject into `𝒳(𝔣)(F̄)`. -/
private theorem btB_exists_injective {F Ω : Type u} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] {X : Scheme.{u}} [X.Over (specA F)] (L : FullLambdaStructure F X)
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ j : {y : specOmega Ω ⟶ pullback (periodicLocus F L I S ↘ specA F) (specFToSpecA F) //
        y ≫ pullback.snd (periodicLocus F L I S ↘ specA F) (specFToSpecA F) =
          specOmegaToSpecF F Ω} → periodicGeomPoints F Ω L I S,
      Function.Injective j := by
  have hm := btB_mono_specFToSpecA F
  have hmι : Mono (periodicLocusι F L I S) :=
    inferInstanceAs (Mono (periodicIdealSheaf F L I S).subschemeι)
  obtain ⟨j, hj, hj'⟩ := btB_points_injective (periodicLocusι F L I S) (X ↘ specA F)
    (periodicLocus F L I S ↘ specA F) rfl (specFToSpecA F) (specOmegaToSpecF F Ω)
  exact ⟨fun y ↦ ⟨j y, hj' y⟩, fun y z h ↦ hj (congrArg Subtype.val h)⟩

/-- The generic fibre of the periodic locus is locally of finite type over `F`. -/
private theorem btB_locallyOfFiniteType {F : Type u} [Field F] [NumberField F]
    (𝒳 : FullLambdaScheme F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    LocallyOfFiniteType
      (pullback.snd (periodicLocus F 𝒳.lambda I S ↘ specA F) (specFToSpecA F)) := by
  have hP : LocallyOfFiniteType (periodicLocus F 𝒳.lambda I S ↘ specA F) := by
    have h1 : LocallyOfFiniteType (periodicLocusι F 𝒳.lambda I S) :=
      inferInstanceAs (LocallyOfFiniteType (periodicIdealSheaf F 𝒳.lambda I S).subschemeι)
    have h2 : LocallyOfFiniteType (𝒳.scheme ↘ specA F) := 𝒳.locallyOfFiniteType
    exact inferInstanceAs
      (LocallyOfFiniteType (periodicLocusι F 𝒳.lambda I S ≫ (𝒳.scheme ↘ specA F)))
  exact (inferInstance :
    MorphismProperty.IsStableUnderBaseChange @LocallyOfFiniteType).of_isPullback
    (IsPullback.of_hasPullback _ _) hP

/-- If the periodic locus has finitely many geometric generic points, then `F ⊗_A B_𝔣` has at
most that many `F`-algebra maps to `F̄`. -/
private theorem btB_card_algHom_le {F Ω : Type u} [Field F] [NumberField F] [Field Ω]
    [Algebra F Ω] [IsAlgClosed Ω] (𝒳 : FullLambdaScheme F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (T : Set (GeomPoint F Ω 𝒳.scheme))
    (hT : T.Finite) (hsub : periodicGeomPoints F Ω 𝒳.lambda I S ⊆ T) :
    Nat.card ((F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S) →ₐ[F] Ω) ≤ T.ncard := by
  obtain ⟨e⟩ := periodicRing_baseChange_iso F 𝒳 I S
  obtain ⟨j, hj⟩ := btB_exists_injective (Ω := Ω) 𝒳.lambda I S
  have hPfin : Finite (periodicGeomPoints F Ω 𝒳.lambda I S) := (hT.subset hsub).to_subtype
  have hfin := Finite.of_injective j hj
  have hf := btB_locallyOfFiniteType 𝒳 I S
  have haff := @btB_isAffine F Ω _ _ _ _
    (pullback (periodicLocus F 𝒳.lambda I S ↘ specA F) (specFToSpecA F))
    (pullback.snd (periodicLocus F 𝒳.lambda I S ↘ specA F) (specFToSpecA F)) hf hfin
  obtain ⟨k, hk⟩ := btB_ringHom_injective (F := F) (Ω := Ω)
    (pullback (periodicLocus F 𝒳.lambda I S ↘ specA F) (specFToSpecA F))
    (pullback.snd (periodicLocus F 𝒳.lambda I S ↘ specA F) (specFToSpecA F))
  let i : (GenericPeriodicRing F 𝒳.lambda I S →ₐ[F] Ω) → _ := fun φ ↦
    k ⟨φ.toRingHom, RingHom.ext fun a ↦ φ.commutes a⟩
  have hi : Function.Injective i := fun φ ψ h ↦
    AlgHom.ext fun a ↦ RingHom.congr_fun (congrArg Subtype.val (hk h)) a
  calc Nat.card ((F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda I S) →ₐ[F] Ω)
      = Nat.card (GenericPeriodicRing F 𝒳.lambda I S →ₐ[F] Ω) :=
        Nat.card_congr (e.arrowCongr AlgEquiv.refl)
    _ ≤ Nat.card (periodicGeomPoints F Ω 𝒳.lambda I S) :=
        Nat.card_le_card_of_injective (j ∘ i) (hj.comp hi)
    _ ≤ T.ncard := Set.ncard_le_ncard hsub hT

/-- An order spanning an `F`-algebra `E` recovers `E` after tensoring with `F`. -/
private theorem btB_tensor_order {A F E : Type u} [CommRing A] [Field F] [Algebra A F]
    [IsDomain A] [IsFractionRing A F] [CommRing E] [Algebra F E] [Algebra A E]
    [IsScalarTower A F E] (O : Subalgebra A E) (hO : Submodule.span F (O : Set E) = ⊤) :
    Nonempty ((F ⊗[A] O) ≃ₐ[F] E) := by
  have hloc : IsLocalizedModule A⁰ O.val.toLinearMap := by
    refine ⟨fun s ↦ ?_, fun y ↦ ?_, fun {x y} h ↦ ⟨1, ?_⟩⟩
    · have hs : algebraMap A F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      rw [Module.End.isUnit_iff]
      constructor
      · intro a b hab
        have h1 : algebraMap A F s • a = algebraMap A F s • b := by
          rw [algebraMap_smul, algebraMap_smul]
          exact hab
        exact smul_right_injective E hs h1
      · intro b
        refine ⟨(algebraMap A F s)⁻¹ • b, ?_⟩
        change (s : A) • ((algebraMap A F s)⁻¹ • b) = b
        rw [← algebraMap_smul F (s : A), smul_inv_smul₀ hs]
    · have hy : y ∈ Submodule.span F (O : Set E) := hO ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem x hx => exact ⟨(⟨x, hx⟩, 1), one_smul _ _⟩
      | zero => exact ⟨(0, 1), by rw [smul_zero, map_zero]⟩
      | add x y _ _ hx hy =>
        obtain ⟨⟨a, s⟩, ha⟩ := hx
        obtain ⟨⟨b, t⟩, hb⟩ := hy
        refine ⟨(t • a + s • b, s * t), ?_⟩
        rw [smul_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, ← ha,
          ← hb, smul_smul,
          smul_smul, mul_comm t s]
      | smul c x _ hx =>
        obtain ⟨⟨a, s⟩, ha⟩ := hx
        obtain ⟨r, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := A) c
        have ht' : algebraMap A F t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
        refine ⟨(r • a, ⟨t, ht⟩ * s), ?_⟩
        rw [map_smul, ← ha]
        change (t * s : A) • ((algebraMap A F r / algebraMap A F t) • x) = r • ((s : A) • x)
        rw [← algebraMap_smul F (t * s : A), ← algebraMap_smul F r, ← algebraMap_smul F (s : A) x,
          smul_smul, smul_smul, map_mul]
        congr 1
        field_simp
    · rw [one_smul, one_smul]
      exact Subtype.ext h
  have hbc : IsBaseChange F O.val.toLinearMap :=
    (isLocalizedModule_iff_isBaseChange A⁰ F _).mp hloc
  let g : (F ⊗[A] O) →ₐ[F] E := Algebra.TensorProduct.lift (Algebra.ofId F E) O.val
    fun _ _ ↦ Commute.all _ _
  have hg : ∀ x, g x = hbc.equiv x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul c o =>
      rw [IsBaseChange.equiv_tmul, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
      rfl
  refine ⟨AlgEquiv.ofBijective g ?_⟩
  rw [show (g : F ⊗[A] O → E) = hbc.equiv from funext hg]
  exact hbc.equiv.bijective

/-- An isomorphism from a spanning order in `F ⊗_A B` to `R` induces `F ⊗_A B ≃ F ⊗_A R`. -/
private theorem btB_generic_iso_of_order {A F B R : Type u} [CommRing A] [Field F] [Algebra A F]
    [IsDomain A] [IsFractionRing A F] [CommRing B] [Algebra A B] [CommRing R] [Algebra A R]
    (O : Subalgebra A (F ⊗[A] B)) (hO : Submodule.span F (O : Set (F ⊗[A] B)) = ⊤)
    (e : O ≃ₐ[A] R) : Nonempty ((F ⊗[A] B) ≃ₐ[F] (F ⊗[A] R)) := by
  obtain ⟨t⟩ := btB_tensor_order (A := A) (F := F) O hO
  exact ⟨t.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl e)⟩

/-- There is a finite prime of `F` above any rational prime. -/
private theorem btB_exists_prime_over (F : Type u) [Field F] [NumberField F] (p : ℕ)
    (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpI.ne_zero).mpr hpI
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    this.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hpI.ne_zero)
  obtain ⟨Q, hQ, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F)
    (Ideal.span {(p : ℤ)})
  refine ⟨⟨Q, hQ.isPrime, ?_⟩, hQl⟩
  rintro rfl
  have h := hQl.over
  rw [Ideal.under_bot, Ideal.span_singleton_eq_bot] at h
  exact hpI.ne_zero h

end btBHelpers

section PointCountHelpers

/-- Points of a finite product of fields. -/
private theorem bt_card_algHom_pi {F Ω ι : Type*} [Field F] [Field Ω] [Algebra F Ω] [Finite ι]
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra F (K i)] :
    Nonempty (((∀ i, K i) →ₐ[F] Ω) ≃ Σ i, (K i →ₐ[F] Ω)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let g : (Σ i, (K i →ₐ[F] Ω)) → ((∀ i, K i) →ₐ[F] Ω) := fun x ↦ x.2.comp (Pi.evalAlgHom F K x.1)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨i, f⟩ ⟨j, f'⟩ h
      obtain rfl : i = j := by
        by_contra hij
        have h1 := DFunLike.congr_fun h (Pi.single i 1)
        have h2 : f ((Pi.single i (1 : K i) : ∀ i, K i) i) =
          f' ((Pi.single i (1 : K i) : ∀ i, K i) j) := h1
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij), map_one, map_zero] at h2
        exact one_ne_zero h2
      congr 1
      ext y
      have h1 := DFunLike.congr_fun h (Pi.single i y)
      have h2 : f ((Pi.single i y : ∀ i, K i) i) = f' ((Pi.single i y : ∀ i, K i) i) := h1
      rwa [Pi.single_eq_same] at h2
    · intro φ
      have hsum : ∑ i, φ (Pi.single i 1) = 1 := by
        rw [← map_sum, Finset.univ_sum_single (fun i ↦ (1 : K i))]
        exact map_one φ
      obtain ⟨i, hi⟩ : ∃ i, φ (Pi.single i 1) ≠ 0 := by
        by_contra! h
        rw [Finset.sum_eq_zero fun i _ ↦ h i] at hsum
        exact zero_ne_one hsum
      have hi1 : φ (Pi.single i 1) = 1 := by
        have h1 : φ (Pi.single i 1) * φ (Pi.single i 1) = φ (Pi.single i 1) := by
          rw [← map_mul, ← Pi.single_mul, one_mul]
        exact mul_left_cancel₀ hi (h1.trans (mul_one _).symm)
      have key (x : ∀ i, K i) : φ x = φ (Pi.single i (x i)) := by
        have h1 : Pi.single i (x i) = Pi.single i 1 * x := by
          rw [← Pi.single_mul_left, one_mul]
        rw [h1, map_mul, hi1, one_mul]
      refine ⟨⟨i, AlgHom.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.single F K i) hi1 fun a b ↦ ?_⟩,
        AlgHom.ext fun x ↦ (key x).symm⟩
      change φ (Pi.single i (a * b)) = φ (Pi.single i a) * φ (Pi.single i b)
      rw [← map_mul, ← Pi.single_mul]
  exact ⟨(Equiv.ofBijective g hg).symm⟩

/-- A finite product of finite extensions has as many geometric points as its total degree. -/
private theorem bt_card_algHom_pi_eq {F Ω ι : Type*} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [Fintype ι] (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra F (K i)]
    [∀ i, FiniteDimensional F (K i)] :
    Nat.card ((∀ i, K i) →ₐ[F] Ω) = ∑ i, Module.finrank F (K i) := by
  obtain ⟨e⟩ := bt_card_algHom_pi (F := F) (Ω := Ω) K
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.card_eq_fintype_card, AlgHom.card F (K i) Ω]

variable {F : Type u} [Field F] [NumberField F]

/-- In the tower the cofactor of `v ^ (n - j)` in `v ^ n` is `v ^ j`. -/
private theorem bt_idealDiv_tower (v : HeightOneSpectrum (𝓞 F)) {n j : ℕ} (hj : j ≤ n)
    (h : (towerModulus v (n - j)).val ∣ (towerModulus v n).val) :
    idealDiv (towerModulus v n) (towerModulus v (n - j)) h = towerModulus v j := by
  refine (existsUnique_idealDiv (towerModulus v n) (towerModulus v (n - j)) h).unique
    (mul_idealDiv _ _ h) ?_
  rw [towerModulus, towerModulus, towerModulus, ← pow_add, Nat.sub_add_cancel hj]

/-- The divisors of `v ^ n` are the powers `v ^ (n - j)` for `0 ≤ j ≤ n`. -/
private theorem bt_divisor_bijective (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Function.Bijective (fun j : Fin (n + 1) ↦ (⟨towerModulus v (n - j),
      pow_dvd_pow v.asIdeal (Nat.sub_le n j)⟩ : IdealDivisor (towerModulus v n))) := by
  constructor
  · intro i j h
    have h1 : v.asIdeal ^ (n - i) = v.asIdeal ^ (n - j) :=
      congrArg (fun x : IdealDivisor (towerModulus v n) ↦ x.val.val) h
    have h2 := pow_injective_of_not_isUnit v.prime.not_isUnit v.prime.ne_zero h1
    exact Fin.ext (by have := i.is_lt; have := j.is_lt; omega)
  · rintro ⟨D, hD⟩
    obtain ⟨k, hk, hDk⟩ := (dvd_prime_pow v.prime n).mp hD
    rw [associated_iff_eq] at hDk
    refine ⟨⟨n - k, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
    change v.asIdeal ^ (n - (n - k)) = D.val
    rw [Nat.sub_sub_self hk, hDk]

end PointCountHelpers

section FailureQ2Q3

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete Lemma B.2.2.1, (B.2.2.1), p. 604. The ideal sheaf on `𝒳` cutting out the
common fixed locus `Y = ⋂_{𝔩 ≠ 𝔭} Eq(ψ_𝔩^e, id_𝒳)`. -/
@[expose] def commonFixedIdealSheaf {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) :
    X.IdealSheafData :=
  ⨆ w : {w : HeightOneSpectrum (𝓞 F) // w ≠ v},
    equalizerIdealSheaf F (L.psi (primeIdeal w.val ^ e)) 1

/-- Paper: Complete Lemma B.2.2.1, (B.2.2.1), p. 604. The closed subscheme
`Y = ⋂_{𝔩 ≠ 𝔭} Eq(ψ_𝔩^e, id_𝒳) ⊂ 𝒳`. -/
@[expose] def commonFixedLocus {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) (v : HeightOneSpectrum (𝓞 F)) (e : ℕ) : Scheme.{u} :=
  (commonFixedIdealSheaf F L v e).subscheme

/-- Paper: Complete Lemma B.2.2.1, proof, p. 604. If `e` annihilates the ray class group
`Cl_{𝔯𝔭^n}(F)`, then `𝔩^e ~_{𝔣_n} 1` for every prime `𝔩 ≠ 𝔭`, so the defining equations
`ψ_𝔩^e = id_𝒳` of the common fixed locus `Y` are among those of `𝒳(𝔣_n)`; hence `𝒳(𝔣_n) ⊆ Y`
(the ideal sheaf of `Y` is contained in that of `𝒳(𝔣_n)`). -/
theorem commonFixedIdealSheaf_le_periodicIdealSheaf {X : Scheme.{u}} [X.Over (specA F)]
    (L : FullLambdaStructure F X) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n e : ℕ)
    (he : ∀ c : RayClassGroup (towerModulus v n) S, c ^ e = 1) :
    commonFixedIdealSheaf F L v e ≤ periodicIdealSheaf F L (towerModulus v n) S := by
  refine iSup_le fun w ↦ ?_
  refine le_trans (le_of_eq ?_) (le_iSup (fun p : {p : (Ideal (𝓞 F))⁰ × (Ideal (𝓞 F))⁰ //
    DeligneRibetRel (towerModulus v n) S p.1 p.2} ↦
      equalizerIdealSheaf F (L.psi p.val.1) (L.psi p.val.2))
        ⟨(primeIdeal w.val ^ e, 1), btA_deligneRibetRel F S v w.val w.property n e he⟩)
  dsimp only
  rw [map_one]

/-- Paper: Complete Lemma B.2.2.1 (`B:lem:fixed`), p. 604. For any number field `F` of positive
unit rank, any odd rational prime `p` split completely in the normal closure of `F/ℚ`, any
`𝔭 ∣ p`, any real modulus `𝔯`, and any flat separated finite-type full `Λ_A`-scheme `𝒳`, there
is a finite set `Σ ⊆ 𝒳(F̄)` containing `𝒳(𝔣_n)(F̄)` for every `n ≥ 0`. -/
theorem periodicGeomPoints_tower_subset_finite (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (𝒳 : FullLambdaScheme F) :
    ∃ T : Set (GeomPoint F Ω 𝒳.scheme),
      T.Finite ∧ ∀ n : ℕ, periodicGeomPoints F Ω 𝒳.lambda (towerModulus v n) S ⊆ T := by
  obtain ⟨e, he, hex⟩ := boundedTower_common_exponent F hrank S p hp hp_odd hsplit v hv
  refine ⟨_, btA_finite_fixed F Ω 𝒳 v e he, fun n x hx w hw ↦ ?_⟩
  have : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
  have h := (mem_periodicGeomPoints_iff F Ω 𝒳.lambda (towerModulus v n) S x).mp hx _ _
    (btA_deligneRibetRel F S v w hw n e (hex n))
  rw [map_one, End.one_asHom] at h
  exact h.trans (Category.comp_id _)


/-- Paper: Complete Theorem B.2.2.2, (B.2.2.3), p. 604. The geometric point count
of the generic ray class algebra at level `𝔯𝔭^n` is the sum of the degrees
of its `n + 1` ray field factors. -/
theorem genericRayClassAlgebra_tower_points_eq_sum (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Nat.card ((F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S) →ₐ[F] Ω) =
      ∑ j ∈ Finset.range (n + 1), Module.finrank F (towerField F Ω S v j) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hfin : Finite (IdealDivisor (towerModulus v n)) := idealDivisor_finite _
  let _ : Fintype (IdealDivisor (towerModulus v n)) := Fintype.ofFinite _
  let _ : Fintype {D : (Ideal (𝓞 F))⁰ // D.val ∣ (towerModulus v n).val} :=
    inferInstanceAs (Fintype (IdealDivisor (towerModulus v n)))
  obtain ⟨e⟩ := integralRayClassAlgebra_generic_decomp F Ω (towerModulus v n) S
  have hfd (D : IdealDivisor (towerModulus v n)) : FiniteDimensional F
      (rayClassField F Ω (idealDiv (towerModulus v n) D.val D.property) S) :=
    (rayClassField_spec F Ω _ S).1
  rw [Nat.card_congr (AlgEquiv.arrowCongr e (AlgEquiv.refl : Ω ≃ₐ[F] Ω)), bt_card_algHom_pi_eq,
    Finset.sum_range]
  symm
  refine Fintype.sum_bijective _ (bt_divisor_bijective v n) _ _ fun j ↦ ?_
  rw [towerField, bt_idealDiv_tower v (Nat.lt_succ_iff.mp j.is_lt)]

/-- Paper: Complete Theorem B.2.2.2, (B.2.2.3), p. 604. At level `𝔣_n = 𝔯𝔭^n`, the generic ray
class algebra `F ⊗_A R(𝔣_n)` has at least `n + 1` geometric points over `F̄`. -/
theorem genericRayClassAlgebra_tower_points_ge (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    n + 1 ≤
      Nat.card ((F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S) →ₐ[F] Ω) := by
  rw [genericRayClassAlgebra_tower_points_eq_sum]
  have h (j : ℕ) : 1 ≤ Module.finrank F (towerField F Ω S v j) := by
    have : FiniteDimensional F (towerField F Ω S v j) := (rayClassField_spec F Ω _ S).1
    exact Module.finrank_pos
  calc n + 1 = ∑ _j ∈ Finset.range (n + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ h j

/-- Paper: Complete Theorem B.2.2.2 (`B:thm:q2`), p. 604 (strong tower assertion).
For every number field `F` of positive unit rank, every product `𝔯` of real places, every odd
rational prime `p` split completely in the normal closure of `F/ℚ`, and every `𝔭 ∣ p`, no flat
separated finite-type full `Λ_{𝓞_F}`-scheme `𝒳` can realize even the generic ray class algebras
`F ⊗_A R(𝔯𝔭^n)` at every level `n ≥ 0`. -/
theorem not_realize_genericRayClassAlgebra_tower (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (𝒳 : FullLambdaScheme F) :
    ¬ ∀ n : ℕ,
      Nonempty ((F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda (towerModulus v n) S) ≃ₐ[F]
        (F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S)) := by
  intro h
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨T, hT, hsub⟩ :=
    periodicGeomPoints_tower_subset_finite F Ω hrank S p hp hp_odd hsplit v hv 𝒳
  obtain ⟨e⟩ := h T.ncard
  have h1 := genericRayClassAlgebra_tower_points_ge F Ω S v T.ncard
  have h2 := btB_card_algHom_le 𝒳 (towerModulus v T.ncard) S T hT (hsub T.ncard)
  rw [Nat.card_congr (e.arrowCongr (AlgEquiv.refl (R := F) (A₁ := Ω)))] at h2
  exact absurd (h1.trans h2) (Nat.not_succ_le_self _)

/-- Paper: Complete Theorem B.2.2.2 (`B:thm:q2`), p. 604 (negative answer to `(Q2)`).
For every number field `F` of positive unit rank and every product `𝔯` of real places, Question
`(Q2)` has a negative answer in the context `(𝓞_F, M_F, 𝔯)`. -/
theorem questionQ2_false (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ¬ QuestionQ2 F Ω S := by
  rintro ⟨𝒳, h⟩
  obtain ⟨p, hp, hodd, hsplit, -⟩ :=
    (boundedTower_exists_split_prime_over_H F Ω hrank S).nonempty
  obtain ⟨v, hv⟩ := btB_exists_prime_over F p hp
  refine not_realize_genericRayClassAlgebra_tower F Ω hrank S p hp hodd hsplit v hv 𝒳 fun n ↦ ?_
  obtain ⟨e, -⟩ := h (towerModulus v n)
  exact ⟨Algebra.TensorProduct.congr AlgEquiv.refl e⟩

/-- Paper: Complete Theorem B.2.2.3 (`B:thm:q3`), p. 605 (strong tower assertion).
For every number field `F` of positive unit rank, every product `𝔯` of real places, every odd
rational prime `p` split completely in the normal closure of `F/ℚ`, and every `𝔭 ∣ p`, no flat
separated finite-type full `Λ_{𝓞_F}`-scheme `𝒳` satisfies even the maximal-order condition
`B̃_{𝔣_n} ≃ R(𝔣_n)` respecting the restricted lifts at every level `𝔣_n = 𝔯𝔭^n`. -/
theorem not_realize_maximalOrder_tower (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (𝒳 : FullLambdaScheme F) :
    letI : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
    ¬ ∀ n : ℕ,
      ∃ O : Subalgebra (𝓞 F) (F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda (towerModulus v n) S),
        IsMaximalIntegralLambdaOrder F (periodicRingBaseChangePsi F 𝒳.lambda (towerModulus v n) S)
          O ∧
        ∃ L : LambdaAStructure F O,
          (∀ (a : (Ideal (𝓞 F))⁰) (y : O),
            (L.psi a y).val =
              periodicRingBaseChangePsi F 𝒳.lambda (towerModulus v n) S a y.val) ∧
          ExistsLambdaAlgEquiv L.psi (integralRayClassLambda F Ω (towerModulus v n) S).psi := by
  intro h
  refine not_realize_genericRayClassAlgebra_tower F Ω hrank S p hp hp_odd hsplit v hv 𝒳 fun n ↦ ?_
  obtain ⟨O, hO, L, -, e, -⟩ := h n
  exact btB_generic_iso_of_order O hO.2.1 e

/-- Paper: Complete Theorem B.2.2.3 (`B:thm:q3`), p. 605. A consequence of the generic obstruction.
For every number field `F` of positive unit rank, every product `𝔯` of real places, every odd
rational prime `p` split completely in the normal closure of `F/ℚ`, and every `𝔭 ∣ p`, no flat
separated finite-type full `Λ_{𝓞_F}`-scheme `𝒳` realizes the maximal-order
isomorphisms `B̃_{𝔣_n} ≃ R(𝔣_n)` even as `A`-algebras at every level `𝔣_n = 𝔯𝔭^n`. -/
theorem not_realize_maximalOrder_tower_asAlgebra (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (𝒳 : FullLambdaScheme F) :
    letI : IsSeparated (𝒳.scheme ↘ specA F) := 𝒳.separated
    ¬ ∀ n : ℕ,
      ∃ O : Subalgebra (𝓞 F) (F ⊗[𝓞 F] PeriodicRing F 𝒳.lambda (towerModulus v n) S),
        IsMaximalIntegralLambdaOrder F (periodicRingBaseChangePsi F 𝒳.lambda (towerModulus v n) S)
          O ∧
        Nonempty (O ≃ₐ[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S) := by
  intro h
  refine not_realize_genericRayClassAlgebra_tower F Ω hrank S p hp hp_odd hsplit v hv 𝒳 fun n ↦ ?_
  obtain ⟨O, hO, ⟨e⟩⟩ := h n
  exact btB_generic_iso_of_order O hO.2.1 e

/-- Paper: Complete Theorem B.2.2.3 (`B:thm:q3`), p. 605 (negative answer to `(Q3)`).
For every number field `F` of positive unit rank and every product `𝔯` of real places, Question
`(Q3)` has a negative answer in the context `(𝓞_F, M_F, 𝔯)`. -/
theorem questionQ3_false (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ¬ QuestionQ3 F Ω S := by
  rintro ⟨𝒳, Btilde, hmax, hmem, -, -, hiso⟩
  obtain ⟨p, hp, hodd, hsplit, -⟩ :=
    (boundedTower_exists_split_prime_over_H F Ω hrank S).nonempty
  obtain ⟨v, hv⟩ := btB_exists_prime_over F p hp
  exact not_realize_maximalOrder_tower F Ω hrank S p hp hodd hsplit v hv 𝒳 fun n ↦
    ⟨Btilde (towerModulus v n), hmax _, hiso (towerModulus v n)⟩

end FailureQ2Q3

/-! ### Non-vacuity and sanity witnesses -/

section BiquadraticHelpers

/-- `√2 = ζ - ζ³` and `i = ζ²` generate the field of eighth roots of unity. -/
private theorem btC2_adjoin_eq {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ζ : Ω} (h : ζ ^ 4 = -1) :
    IntermediateField.adjoin ℚ ({ζ - ζ ^ 3, ζ ^ 2} : Set Ω) =
      IntermediateField.adjoin ℚ ({ζ} : Set Ω) := by
  have h2 : (2 : Ω) ≠ 0 := by
    have := algebraRat.charZero Ω
    exact two_ne_zero
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hζ := IntermediateField.mem_adjoin_simple_self ℚ ζ
    rintro x (rfl | rfl)
    · exact sub_mem hζ (pow_mem hζ 3)
    · exact pow_mem hζ 2
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    let E := IntermediateField.adjoin ℚ ({ζ - ζ ^ 3, ζ ^ 2} : Set Ω)
    have ha : ζ - ζ ^ 3 ∈ E := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hi : ζ ^ 2 ∈ E :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hζ : ζ = (ζ - ζ ^ 3) * (1 + ζ ^ 2) / 2 := by
      rw [eq_div_iff h2]
      linear_combination ζ * h
    have hm : (ζ - ζ ^ 3) * (1 + ζ ^ 2) / 2 ∈ E :=
      div_mem (mul_mem ha (add_mem (one_mem _) hi)) (ofNat_mem E 2)
    exact Set.mem_of_eq_of_mem hζ hm

end BiquadraticHelpers

section Witnesses

/-- The scheme is the multiplicative group over `A` with each ideal lift acting by the
power given by the absolute norm of that ideal. -/
@[expose] def IsMultiplicativeGroupWithPowerLifts {F : Type u} [Field F] [NumberField F]
    (𝒳 : FullLambdaScheme F) : Prop :=
  ∃ e : 𝒳.scheme ≅ Spec (CommRingCat.of (LaurentPolynomial (𝓞 F))),
    e.hom ≫ Spec.map (CommRingCat.ofHom (LaurentPolynomial.C (R := 𝓞 F))) =
      (𝒳.scheme ↘ specA F) ∧
    ∀ a : (Ideal (𝓞 F))⁰,
      (𝒳.lambda.psi a).asHom.left ≫ e.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂
          (LaurentPolynomial.C (R := 𝓞 F))
          ((LaurentPolynomial.isUnit_T (R := 𝓞 F) 1).unit ^ Ideal.absNorm a.val)))

section LambdaSchemeHelpers

/-- In a commutative ring killed by a prime `p`, the `p ^ n`-th power map is a ring map. -/
private theorem btD_exists_powHom {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (h0 : (p : R) = 0) (n : ℕ) : ∃ P : R →+* R, ∀ x, P x = x ^ p ^ n := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨RingHom.id R, fun _ ↦ Subsingleton.elim _ _⟩
  · have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr h0
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨iterateFrobenius R p n, fun x ↦ iterateFrobenius_def p n x⟩

/-- On a principal open of an affine scheme, an endomorphism raising global sections to the
`q`-th power raises the sections of the principal open to the `q`-th power. -/
private theorem btD_appLE_basicOpen {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ Y) (q : ℕ)
    (h : ∀ s : Γ(Y, ⊤), f.appTop s = s ^ q) (r : Γ(Y, ⊤))
    (e : Y.basicOpen r ≤ f ⁻¹ᵁ Y.basicOpen r) (t : Γ(Y, Y.basicOpen r)) :
    f.appLE (Y.basicOpen r) (Y.basicOpen r) e t = t ^ q := by
  have hloc := (isAffineOpen_top Y).isLocalization_basicOpen r
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers r) t
  have hres (x : Γ(Y, ⊤)) : f.appLE (Y.basicOpen r) (Y.basicOpen r) e
      (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) x) =
        (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) x) ^ q := by
    rw [← map_pow, ← h x]
    have h1 := Scheme.Hom.map_appLE f e (homOfLE (Y.basicOpen_le r)).op
    have h2 : f.appTop ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op =
        f.appLE ⊤ (Y.basicOpen r) le_top :=
      (congrArg (· ≫ Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op)
        (Scheme.Hom.appLE_eq_app (f := f) (U := ⊤)).symm).trans
          (Scheme.Hom.appLE_map f (U := ⊤) (V := ⊤) le_top (homOfLE (Y.basicOpen_le r)).op)
    exact congrArg (fun g ↦ g.hom x) (h1.trans h2.symm)
  have hu : IsUnit (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) (r ^ n)) :=
    IsLocalization.map_units _ (⟨r ^ n, n, rfl⟩ : Submonoid.powers r)
  refine (hu.pow q).mul_right_cancel ?_
  calc _ = f.appLE (Y.basicOpen r) (Y.basicOpen r) e t *
        f.appLE (Y.basicOpen r) (Y.basicOpen r) e
          (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) (r ^ n)) := by rw [hres]
    _ = f.appLE (Y.basicOpen r) (Y.basicOpen r) e
          (algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) a) := by rw [← map_mul]; exact congrArg _ hx
    _ = (t * algebraMap Γ(Y, ⊤) Γ(Y, Y.basicOpen r) (r ^ n)) ^ q := by
        rw [hres]; exact congrArg (· ^ q) hx.symm
    _ = _ := mul_pow _ _ _

/-- An endomorphism of an affine scheme raising global sections to the `q`-th power is the
`q`-power Frobenius. -/
private theorem btD_isPowerFrobenius {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ Y) {q : ℕ}
    (hq : q ≠ 0) (h : ∀ s : Γ(Y, ⊤), f.appTop s = s ^ q) : IsPowerFrobenius q f := by
  have hD (r : Γ(Y, ⊤)) : f ⁻¹ᵁ Y.basicOpen r = Y.basicOpen r := by
    rw [Scheme.preimage_basicOpen_top, h r, Scheme.basicOpen_pow _ _ (Nat.pos_of_ne_zero hq)]
  have hf (y : Y) : f y = y := by
    refine (inseparable_iff_forall_isOpen.mpr fun s hs ↦ ?_).eq
    have key (z : Y) (r : Γ(Y, ⊤)) : f z ∈ Y.basicOpen r ↔ z ∈ Y.basicOpen r := by
      conv_rhs => rw [← hD r]
      rfl
    constructor
    · intro hy
      obtain ⟨_, ⟨r, rfl⟩, hyr, hrs⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen Y) (U := ⟨s, hs⟩) hy
      exact hrs ((key y r).mp hyr)
    · intro hy
      obtain ⟨_, ⟨r, rfl⟩, hyr, hrs⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen Y) (U := ⟨s, hs⟩) hy
      exact hrs ((key y r).mpr hyr)
  refine ⟨hf, fun U s ↦ ?_⟩
  obtain ⟨κ, a, hU⟩ := (isBasis_basicOpen Y).exists_iSup_eq U
  have hle (k : κ) : Y.basicOpen (a k) ≤ U := by
    rw [hU]
    exact le_iSup (fun k ↦ Y.basicOpen (a k)) k
  refine Y.sheaf.eq_of_locally_eq' (fun k ↦ Y.basicOpen (a k)) U (fun k ↦ homOfLE (hle k)) hU.le
    _ _ fun k ↦ ?_
  have e : Y.basicOpen (a k) ≤ f ⁻¹ᵁ Y.basicOpen (a k) := (hD (a k)).ge
  have h1 := Scheme.Hom.map_appLE f e (homOfLE (hle k)).op
  have h2 := Scheme.Hom.appLE_map f (U := U) (V := U)
    (fun y (hy : y ∈ U) ↦ show f y ∈ U by rw [hf y]; exact hy) (homOfLE (hle k)).op
  refine (congrArg (fun g ↦ g.hom s) (h2.trans h1.symm)).trans ?_
  refine (btD_appLE_basicOpen f q h (a k) e (Y.presheaf.map (homOfLE (hle k)).op s)).trans ?_
  exact (map_pow (Y.presheaf.map (homOfLE (hle k)).op).hom s q).symm

/-- A ring endomorphism of the global sections of an affine scheme comes from a morphism. -/
private theorem btD_exists_hom {Z : Scheme.{u}} [IsAffine Z] (P : Γ(Z, ⊤) ⟶ Γ(Z, ⊤)) :
    ∃ g : Z ⟶ Z, g.appTop = P := by
  refine ⟨Z.isoSpec.hom ≫ Spec.map P ≫ Z.isoSpec.inv, ?_⟩
  have h1 : Z.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).hom := by
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]
  have h2 : Z.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso Γ(Z, ⊤)).hom, Iso.inv_hom_id, ← h1, ← Scheme.Hom.comp_appTop,
      Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, h1, h2, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (F : Type u) [Field F] [NumberField F]

/-- The structure map `A → Γ(X, 𝒪)` of an `A`-scheme. -/
private def btD_structureHom (X : Scheme.{u}) [X.Over (specA F)] : 𝓞 F →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 F))).inv ≫ (X ↘ specA F).appTop).hom

/-- Functions in `v Γ(X, 𝒪)` vanish on the `v`-fibre. -/
private theorem btD_fst_appTop_eq_zero {X : Scheme.{u}} [X.Over (specA F)]
    (v : HeightOneSpectrum (𝓞 F)) {b : Γ(X, ⊤)}
    (hb : b ∈ v.asIdeal.map (btD_structureHom F X)) :
    (pullback.fst (X ↘ specA F) (specResidueToSpecA F v)).appTop b = 0 := by
  have hle : v.asIdeal.map (btD_structureHom F X) ≤
      RingHom.ker (pullback.fst (X ↘ specA F) (specResidueToSpecA F v)).appTop.hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    let γ := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 F))).inv
    have e1 : (X ↘ specA F).appTop ≫
        (pullback.fst (X ↘ specA F) (specResidueToSpecA F v)).appTop =
        (specResidueToSpecA F v).appTop ≫
          (pullback.snd (X ↘ specA F) (specResidueToSpecA F v)).appTop :=
      (Scheme.Hom.comp_appTop _ _).symm.trans
        ((congrArg Scheme.Hom.appTop pullback.condition).trans (Scheme.Hom.comp_appTop _ _))
    have e2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk v.asIdeal))
    have h3 : Ideal.Quotient.mk v.asIdeal a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    refine RingHom.mem_ker.mpr ((congrArg (fun g ↦ g.hom (γ.hom a)) e1).trans ?_)
    refine (congrArg (fun g ↦ (pullback.snd (X ↘ specA F)
      (specResidueToSpecA F v)).appTop.hom (g.hom a)) e2.symm).trans ?_
    exact (congrArg (fun z ↦ (pullback.snd (X ↘ specA F) (specResidueToSpecA F v)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 F ⧸ v.asIdeal))).inv.hom z)) h3).trans
        ((congrArg _ (map_zero _)).trans (map_zero _))
  exact hle hb

/-- An endomorphism of an affine `A`-scheme which is the `q_v`-power map on functions modulo `v`
induces the `q_v`-power Frobenius on the `v`-fibre. -/
private theorem btD_frobenius {X : Scheme.{u}} [X.Over (specA F)] [IsAffine X]
    (ψ : End (X.asOver (specA F))) (f : X ⟶ X) (hf : ψ.asHom.left = f)
    (v : HeightOneSpectrum (𝓞 F))
    (h : ∀ b : Γ(X, ⊤), f.appTop b - b ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (btD_structureHom F X)) :
    IsPowerFrobenius (Ideal.absNorm v.asIdeal) (residueFiberEndo F ψ v) := by
  have : IsAffine (specA F) := inferInstanceAs (IsAffine (Spec _))
  have : IsAffine (specResidue F v) := inferInstanceAs (IsAffine (Spec _))
  have hZ : IsAffine (residueFiber F X v) :=
    inferInstanceAs (IsAffine (pullback (X ↘ specA F) (specResidueToSpecA F v)))
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨p, hchar⟩ := CharP.exists (𝓞 F ⧸ v.asIdeal)
  obtain ⟨n, hp, hcard⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) p
  have hq : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact hcard
  let κ : (𝓞 F ⧸ v.asIdeal) →+* Γ(residueFiber F X v, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 F ⧸ v.asIdeal))).inv ≫
      (pullback.snd (X ↘ specA F) (specResidueToSpecA F v)).appTop).hom
  have h0 : (p : Γ(residueFiber F X v, ⊤)) = 0 := by
    rw [← map_natCast κ, CharP.cast_eq_zero, map_zero]
  obtain ⟨P, hP⟩ := btD_exists_powHom hp h0 n
  obtain ⟨g, hg⟩ := btD_exists_hom (CommRingCat.ofHom P)
  have hgx (x : Γ(residueFiber F X v, ⊤)) : g.appTop.hom x = x ^ p ^ (n : ℕ) :=
    (congrArg (fun k : Γ(residueFiber F X v, ⊤) ⟶ Γ(residueFiber F X v, ⊤) ↦ k.hom x) hg).trans
      (hP x)
  have hfg : residueFiberEndo F ψ v = g := by
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (ext_of_isAffine ?_)
      rw [hf]
      refine (Scheme.Hom.comp_appTop _ _).trans (Eq.trans ?_ (Scheme.Hom.comp_appTop _ _).symm)
      ext b
      have h1 := btD_fst_appTop_eq_zero F v (h b)
      rw [map_sub, sub_eq_zero, map_pow, hq] at h1
      exact h1.trans (hgx _).symm
    · refine (pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans (ext_of_isAffine ?_))
      refine Eq.trans ?_ (Scheme.Hom.comp_appTop _ _).symm
      refine (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (𝓞 F ⧸ v.asIdeal))).inv).mp ?_
      refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
      refine Eq.trans ?_ (hgx (κ c)).symm
      rw [← map_pow, ← hcard, FiniteField.pow_card]
      rfl
  refine btD_isPowerFrobenius _ (hq ▸ pow_ne_zero _ hp.ne_zero) fun s ↦ ?_
  rw [hfg, hq]
  exact hgx s

section SpecAlgebra

variable (B : Type u) [CommRing B] [Algebra (𝓞 F) B]

/-- `Spec B` as an `A`-scheme, for an `A`-algebra `B`. -/
private abbrev btD_over : (Spec (CommRingCat.of B)).Over (specA F) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) B))⟩

/-- The endomorphism of `Spec B` over `Spec A` attached to an `A`-algebra endomorphism of `B`. -/
private def btD_specEnd (φ : B →ₐ[𝓞 F] B) :
    letI := btD_over F B
    End ((Spec (CommRingCat.of B)).asOver (specA F)) :=
  letI := btD_over F B
  End.of (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom))
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun a ↦ φ.commutes a)))))

private theorem btD_specEnd_left (φ : B →ₐ[𝓞 F] B) :
    letI := btD_over F B
    (btD_specEnd F B φ).asHom.left = Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  rfl

/-- The lifts of `Spec B` attached to a commuting family of `A`-algebra endomorphisms. -/
private def btD_psi (φ : (Ideal (𝓞 F))⁰ →* (B →ₐ[𝓞 F] B)) :
    letI := btD_over F B
    (Ideal (𝓞 F))⁰ →* End ((Spec (CommRingCat.of B)).asOver (specA F)) :=
  letI := btD_over F B
  { toFun := fun a ↦ btD_specEnd F B (φ a)
    map_one' := by
      refine End.ext (Over.OverMorphism.ext ?_)
      rw [btD_specEnd_left, map_one]
      exact Spec.map_id _
    map_mul' := fun a b ↦ by
      refine End.ext (Over.OverMorphism.ext ?_)
      rw [btD_specEnd_left, mul_comm a b, map_mul]
      exact Spec.map_comp (CommRingCat.ofHom (φ a).toRingHom) (CommRingCat.ofHom (φ b).toRingHom) }

/-- If `φ_v` is the `q_v`-power map modulo `v B`, then `Spec φ_v` is the `q_v`-power Frobenius on
the `v`-fibre. -/
private theorem btD_psi_frobenius (φ : (Ideal (𝓞 F))⁰ →* (B →ₐ[𝓞 F] B))
    (v : HeightOneSpectrum (𝓞 F))
    (hφ : ∀ b : B, φ (primeIdeal v) b - b ^ Ideal.absNorm v.asIdeal ∈
        v.asIdeal.map (algebraMap (𝓞 F) B)) :
    letI := btD_over F B
    IsPowerFrobenius (Ideal.absNorm v.asIdeal)
      (residueFiberEndo F (btD_psi F B φ (primeIdeal v)) v) := by
  let _ := btD_over F B
  refine btD_frobenius F _ (Spec.map (CommRingCat.ofHom (φ (primeIdeal v)).toRingHom)) rfl v
    fun b ↦ ?_
  let ι := (Scheme.ΓSpecIso (CommRingCat.of B)).inv
  obtain ⟨c, rfl⟩ : ∃ c : B, ι.hom c = b :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom b,
      congrArg (fun g ↦ g.hom b) (Scheme.ΓSpecIso (CommRingCat.of B)).hom_inv_id⟩
  have h1 : (Spec.map (CommRingCat.ofHom (φ (primeIdeal v)).toRingHom)).appTop.hom (ι.hom c) =
      ι.hom (φ (primeIdeal v) c) :=
    (congrArg (fun g ↦ g.hom c) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (φ (primeIdeal v)).toRingHom))).symm
  have h2 : btD_structureHom F (Spec (CommRingCat.of B)) = ι.hom.comp (algebraMap (𝓞 F) B) :=
    (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap (𝓞 F) B)))).symm
  rw [h2, ← Ideal.map_map]
  have h3 := Ideal.mem_map_of_mem ι.hom (hφ c)
  rw [map_sub, map_pow, ← h1] at h3
  exact h3

/-- A flat finite-type `A`-algebra `B` with commuting `A`-algebra endomorphisms `φ_𝔞`, such that
`φ_v` is the `q_v`-power map modulo `v B`, gives a full `Λ_A`-scheme `Spec B`. -/
private def btD_lambdaScheme [Module.Flat (𝓞 F) B] [Algebra.FiniteType (𝓞 F) B]
    (φ : (Ideal (𝓞 F))⁰ →* (B →ₐ[𝓞 F] B))
    (hφ : ∀ (v : HeightOneSpectrum (𝓞 F)) (b : B),
      φ (primeIdeal v) b - b ^ Ideal.absNorm v.asIdeal ∈
        v.asIdeal.map (algebraMap (𝓞 F) B)) : FullLambdaScheme F :=
  letI := btD_over F B
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) B))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hsep : IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) B))) := inferInstance
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) B))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hqc : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 F) B))) := inferInstance
  ⟨Spec (CommRingCat.of B), btD_over F B, hflat, hsep, hft, hqc,
    ⟨hflat, hsep, btD_psi F B φ, fun v ↦ btD_psi_frobenius F B φ v (hφ v)⟩⟩

end SpecAlgebra

section LaurentLifts

variable (R : Type u) [CommRing R]

open LaurentPolynomial in
/-- The `n`-th power map `T ↦ T ^ n` of the Laurent polynomial ring. -/
private def btD_gmPow (n : ℕ) : LaurentPolynomial R →ₐ[R] LaurentPolynomial R :=
  { LaurentPolynomial.eval₂ (LaurentPolynomial.C (R := R))
      ((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ n) with
    commutes' := fun r ↦ LaurentPolynomial.eval₂_C _ _ r }

private theorem btD_gmPow_C_mul_T (n : ℕ) (r : R) (k : ℤ) :
    btD_gmPow R n (LaurentPolynomial.C r * LaurentPolynomial.T k) =
      LaurentPolynomial.C r * LaurentPolynomial.T (n * k) := by
  refine (LaurentPolynomial.eval₂_C_mul_T _ _ r k).trans (congrArg _ ?_)
  have h (m : ℤ) : (((LaurentPolynomial.isUnit_T (R := R) 1).unit ^ m :
      (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = LaurentPolynomial.T m := by
    induction m with
    | zero => rw [zpow_zero, Units.val_one, LaurentPolynomial.T_zero]
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
    | pred i ih =>
      refine ((LaurentPolynomial.isUnit_T (R := R) 1).unit.isUnit).mul_right_cancel ?_
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih]
      refine Eq.trans ?_ (LaurentPolynomial.T_add _ _)
      rw [sub_add_cancel]
  rw [← zpow_natCast, ← zpow_mul, h]

private theorem btD_laurent_ringHom_ext {S : Type*} [Semiring S]
    {f g : LaurentPolynomial R →+* S}
    (h : ∀ (r : R) (k : ℤ), f (LaurentPolynomial.C r * LaurentPolynomial.T k) =
      g (LaurentPolynomial.C r * LaurentPolynomial.T k)) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => exact h a n

private theorem btD_gmPow_one : btD_gmPow R 1 = 1 := by
  refine AlgHom.toRingHom_injective (btD_laurent_ringHom_ext R fun r k ↦ ?_)
  refine (btD_gmPow_C_mul_T R 1 r k).trans ?_
  rw [Nat.cast_one, one_mul]
  rfl

private theorem btD_gmPow_mul (m n : ℕ) :
    btD_gmPow R (m * n) = btD_gmPow R m * btD_gmPow R n := by
  refine AlgHom.toRingHom_injective (btD_laurent_ringHom_ext R fun r k ↦ ?_)
  refine (btD_gmPow_C_mul_T R (m * n) r k).trans (Eq.symm ?_)
  refine (congrArg (btD_gmPow R m) (btD_gmPow_C_mul_T R n r k)).trans ?_
  rw [btD_gmPow_C_mul_T, Nat.cast_mul, mul_assoc]

/-- `T ↦ T ^ n` is injective in `n`. -/
private theorem btD_gmPow_ne_one [Nontrivial R] {n : ℕ} (hn : n ≠ 1) : btD_gmPow R n ≠ 1 := by
  intro h
  have h1 := btD_gmPow_C_mul_T R n 1 1
  rw [h, AlgHom.one_apply, map_one, one_mul, one_mul, mul_one] at h1
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact hn (by exact_mod_cast h2.symm)

end LaurentLifts

/-- The lifts `T ↦ T ^ {N 𝔞}` on `A[T, T⁻¹]`. -/
private def btD_gmPhi :
    (Ideal (𝓞 F))⁰ →* (LaurentPolynomial (𝓞 F) →ₐ[𝓞 F] LaurentPolynomial (𝓞 F)) where
  toFun a := btD_gmPow (𝓞 F) (Ideal.absNorm a.val)
  map_one' := by
    rw [OneMemClass.coe_one, map_one, btD_gmPow_one]
  map_mul' a b := by
    rw [Submonoid.coe_mul, map_mul, btD_gmPow_mul]

private theorem btD_exists_powHom_quotient (v : HeightOneSpectrum (𝓞 F)) {R : Type*} [CommRing R]
    [Algebra (𝓞 F) R] (hv : v.asIdeal.map (algebraMap (𝓞 F) R) = ⊥) :
    ∃ P : R →+* R, ∀ x, P x = x ^ Ideal.absNorm v.asIdeal := by
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  obtain ⟨p, hchar⟩ := CharP.exists (𝓞 F ⧸ v.asIdeal)
  obtain ⟨n, hp, hcard⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) p
  have hq : Ideal.absNorm v.asIdeal = p ^ (n : ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    exact hcard
  have hpv : (p : 𝓞 F) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have h0 : (p : R) = 0 := by
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 F) R) hpv
    rwa [hv, Ideal.mem_bot, map_natCast] at this
  rw [hq]
  exact btD_exists_powHom hp h0 n

/-- Every `a ∈ A` satisfies `a ≡ a ^ q_v` modulo `v`. -/
private theorem btD_sub_pow_absNorm_mem (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    a - a ^ Ideal.absNorm v.asIdeal ∈ v.asIdeal := by
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

private theorem btD_gmPhi_frobenius (v : HeightOneSpectrum (𝓞 F)) (b : LaurentPolynomial (𝓞 F)) :
    btD_gmPhi F (primeIdeal v) b - b ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (algebraMap (𝓞 F) (LaurentPolynomial (𝓞 F))) := by
  let J := v.asIdeal.map (algebraMap (𝓞 F) (LaurentPolynomial (𝓞 F)))
  obtain ⟨P, hP⟩ := btD_exists_powHom_quotient F v (R := LaurentPolynomial (𝓞 F) ⧸ J) (by
    have h : algebraMap (𝓞 F) (LaurentPolynomial (𝓞 F) ⧸ J) =
        (Ideal.Quotient.mk J).comp (algebraMap (𝓞 F) (LaurentPolynomial (𝓞 F))) := rfl
    rw [h, ← Ideal.map_map, Ideal.map_quotient_self])
  have key : (Ideal.Quotient.mk J).comp (btD_gmPow (𝓞 F) (Ideal.absNorm v.asIdeal)).toRingHom =
      P.comp (Ideal.Quotient.mk J) := by
    refine btD_laurent_ringHom_ext (𝓞 F) fun r k ↦ ?_
    refine (congrArg (Ideal.Quotient.mk J) (btD_gmPow_C_mul_T _ _ r k)).trans
      (Eq.trans ?_ (hP _).symm)
    rw [← map_pow, mul_pow, LaurentPolynomial.T_pow, map_mul, map_mul, ← map_pow]
    congr 1
    refine Ideal.Quotient.eq.mpr ?_
    rw [← map_sub]
    exact Ideal.mem_map_of_mem (algebraMap (𝓞 F) (LaurentPolynomial (𝓞 F)))
      (btD_sub_pow_absNorm_mem F v r)
  refine Ideal.Quotient.eq.mp ?_
  rw [map_pow, ← hP]
  exact congrArg (fun g ↦ g b) key

private instance btD_finiteType_laurent (R : Type u) [CommRing R] :
    Algebra.FiniteType R (LaurentPolynomial R) :=
  have : AddMonoid.FG ℤ := AddGroup.fg_iff_addMonoid_fg.mp inferInstance
  AddMonoidAlgebra.finiteType_of_fg R ℤ

/-- The multiplicative group over `A` with the power lifts `T ↦ T ^ {N 𝔞}`. -/
private def btD_gm : FullLambdaScheme F :=
  btD_lambdaScheme F (LaurentPolynomial (𝓞 F)) (btD_gmPhi F) (btD_gmPhi_frobenius F)

private theorem btD_gm_isPower : IsMultiplicativeGroupWithPowerLifts (btD_gm F) := by
  refine ⟨Iso.refl _, ?_, fun a ↦ ?_⟩
  · exact Category.id_comp _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The power lift at a finite prime is not the identity. -/
private theorem btD_gm_ne_id (v : HeightOneSpectrum (𝓞 F)) :
    ((btD_gm F).lambda.psi (primeIdeal v)).asHom.left ≠ 𝟙 (btD_gm F).scheme := by
  intro h
  have hne : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  have h1 : CommRingCat.ofHom (btD_gmPow (𝓞 F) (Ideal.absNorm v.asIdeal)).toRingHom =
      𝟙 (CommRingCat.of (LaurentPolynomial (𝓞 F))) :=
    Spec.map_injective (h.trans (Spec.map_id _).symm)
  exact btD_gmPow_ne_one (𝓞 F) hne
    (AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom h1))

end LambdaSchemeHelpers

section QuadraticHelpers

variable {K : Type*} [Field K] [NumberField K]

/-- `√2` as an algebraic integer. -/
private theorem btD_isIntegral {a : K} (ha : a ^ 2 = 2) : IsIntegral ℤ a := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℤ),
    Polynomial.monic_X_pow_sub_C (2 : ℤ) two_ne_zero, ?_⟩
  rw [← Polynomial.aeval_def, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha,
    map_ofNat, sub_self]

private theorem btD_sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := by
  intro h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (btD_isIntegral h)
  have hn : n ^ 2 = 2 := by
    rw [eq_intCast] at h
    exact_mod_cast h
  rcases le_or_gt |n| 1 with h1 | h1
  · rw [← sq_abs] at hn
    nlinarith [abs_nonneg n]
  · rw [← sq_abs] at hn
    nlinarith

private theorem btD_prime_seven : Nat.Prime 7 := by decide

private theorem btD_finrank_adjoin {L : Type*} [Field L] [CharZero L] {a : L} (ha : a ^ 2 = 2) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {a}) = 2 := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two btD_sq_ne_two
  have hmin : minpoly ℚ a = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha, map_ofNat, sub_self])
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
  have hint : IsIntegral ℚ a := by
    refine ⟨_, Polynomial.monic_X_pow_sub_C (2 : ℚ) two_ne_zero, ?_⟩
    rw [← Polynomial.aeval_def, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ha,
      map_ofNat, sub_self]
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

/-- A quadratic field containing `a = √2` is generated by `a`. -/
private theorem btD_adjoin_eq_top (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    IntermediateField.adjoin ℚ {a} = ⊤ :=
  IntermediateField.eq_of_le_of_finrank_eq le_top
    ((btD_finrank_adjoin ha).trans (hd.symm.trans IntermediateField.finrank_top'.symm))

/-- Two ring maps out of a quadratic field containing `a = √2` agree when they agree at `a`. -/
private theorem btD_ringHom_ext {L : Type*} [Field L] [CharZero L]
    (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) {f g : K →+* L} (h : f a = g a) :
    f = g := by
  refine RingHom.ext fun x ↦ ?_
  have hx : x ∈ IntermediateField.adjoin ℚ {a} := by
    rw [btD_adjoin_eq_top hd ha]
    exact IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, h]
  | algebraMap q => rw [eq_ratCast, map_ratCast, map_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

private theorem btD_isTotallyReal (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    IsTotallyReal K := by
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  have hstar : starRingEnd ℂ (w.embedding a) = w.embedding a := by
    have h1 : (w.embedding a - (Real.sqrt 2 : ℂ)) * (w.embedding a + (Real.sqrt 2 : ℂ)) = 0 := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]
      have h3 : (w.embedding a) ^ 2 = 2 := by rw [← map_pow, ha, map_ofNat]
      linear_combination h3 - h2
    rcases mul_eq_zero.mp h1 with h | h
    · rw [sub_eq_zero.mp h, Complex.conj_ofReal]
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_ofReal]
  exact btD_ringHom_ext hd ha hstar

private theorem btD_rank (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    NumberField.Units.rank K = 1 := by
  have := btD_isTotallyReal hd ha
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [NumberField.nrComplexPlaces_eq_zero_iff.mpr this, hd] at h1
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    NumberField.nrComplexPlaces_eq_zero_iff.mpr this]
  omega

/-- `1 + √2` as a unit. -/
private theorem btD_exists_unit (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    ∃ u ∈ signedUnitSubgroup K Set.univ, ¬ IsOfFinOrder u := by
  let b : 𝓞 K := ⟨a, btD_isIntegral ha⟩
  have hb : b ^ 2 = 2 := RingOfIntegers.ext ha
  let w : (𝓞 K)ˣ := ⟨1 + b, b - 1, by linear_combination hb, by linear_combination hb⟩
  have hw : ((w : 𝓞 K) : K) = 1 + a := rfl
  have hpos (τ : {τ : InfinitePlace K // τ.IsReal}) :
      0 < InfinitePlace.embedding_of_isReal τ.property (((w ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    have h1 : (((w ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) = ((w : 𝓞 K) : K) ^ 2 := by
      rw [Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap, map_pow]
    rw [h1, map_pow]
    refine sq_pos_of_ne_zero ((map_ne_zero _).mpr ?_)
    exact RingOfIntegers.coe_ne_zero_iff.mpr w.ne_zero
  refine ⟨w ^ 2, fun τ _ ↦ hpos τ, fun h ↦ ?_⟩
  obtain ⟨n, hn, hwn⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have := btD_isTotallyReal hd ha
  obtain ⟨w0⟩ : Nonempty (InfinitePlace K) := inferInstance
  let τ : {τ : InfinitePlace K // τ.IsReal} := ⟨w0, this.isReal w0⟩
  let φ := InfinitePlace.embedding_of_isReal τ.property
  have h1 : φ (((w ^ 2 : (𝓞 K)ˣ) : 𝓞 K) : K) ^ n = 1 := by
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hwn, Units.val_one, map_one, map_one]
  have h2 := (pow_eq_one_iff_of_nonneg (hpos τ).le hn.ne').mp h1
  have h3 : (1 + a) ^ 2 = 1 := by
    refine φ.injective ?_
    rw [map_one, ← hw, ← map_pow, ← Units.val_pow_eq_pow_val]
    exact h2
  have h4 : a = -1 := by linear_combination (h3 - ha) / 2
  rw [h4] at ha
  norm_num at ha

/-- The nontrivial automorphism of a quadratic field containing `a = √2` sends `a` to `-a`. -/
private theorem btD_exists_conj (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    ∃ σ : K ≃+* K, σ a = -a := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  have hcard : Nat.card Gal(K/ℚ) = 2 := (IsGalois.card_aut_eq_finrank ℚ K).trans hd
  have : Nontrivial Gal(K/ℚ) := (Finite.one_lt_card_iff_nontrivial).mp (by rw [hcard]; norm_num)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(K/ℚ))
  refine ⟨σ.toRingEquiv, ?_⟩
  have h1 : (σ a - a) * (σ a + a) = 0 := by
    have h3 : (σ a) ^ 2 = 2 := by rw [← map_pow, ha, map_ofNat]
    linear_combination h3 - ha
  rcases mul_eq_zero.mp h1 with h | h
  · refine absurd (AlgEquiv.ext fun x ↦ ?_) hσ
    exact congrArg (fun f : K →+* K ↦ f x)
      (btD_ringHom_ext hd ha (f := (σ.toRingEquiv : K →+* K)) (g := RingHom.id K)
        (sub_eq_zero.mp h))
  · exact eq_neg_of_add_eq_zero_left h

private theorem btD_seven_isPrime : (Ideal.span {((7 : ℕ) : ℤ)} : Ideal ℤ).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp btD_prime_seven)

/-- `7` splits in a quadratic field containing `√2`. -/
private theorem btD_seven_ncard (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    ((Ideal.span {((7 : ℕ) : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 2 := by
  have hp := btD_seven_isPrime
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  let b : 𝓞 K := ⟨a, btD_isIntegral ha⟩
  have hb : b ^ 2 = 2 := RingOfIntegers.ext ha
  obtain ⟨σ, hσ⟩ := btD_exists_conj hd ha
  let s : 𝓞 K →+* 𝓞 K := RingOfIntegers.mapRingHom (σ : K →+* K)
  have hs : s b = -b := RingOfIntegers.ext hσ
  obtain ⟨P, hP, hPo⟩ : Nonempty ((Ideal.span {((7 : ℕ) : ℤ)} : Ideal ℤ).primesOver (𝓞 K)) :=
    inferInstance
  have h7 (Q : Ideal (𝓞 K)) (hQ : Q.LiesOver (Ideal.span {((7 : ℕ) : ℤ)})) : (7 : 𝓞 K) ∈ Q := by
    have h : ((7 : ℕ) : ℤ) ∈ Q.under ℤ := hQ.over ▸ Ideal.mem_span_singleton_self _
    have h' : algebraMap ℤ (𝓞 K) ((7 : ℕ) : ℤ) ∈ Q := h
    rwa [map_natCast, Nat.cast_ofNat] at h'
  have hPs : (P.comap s).LiesOver (Ideal.span {((7 : ℕ) : ℤ)}) := by
    refine ⟨hPo.over.trans ?_⟩
    refine Eq.trans ?_ (Ideal.comap_comap (algebraMap ℤ (𝓞 K)) s).symm
    exact congrArg (fun f : ℤ →+* 𝓞 K ↦ P.comap f) (RingHom.ext_int _ _)
  have hne : P ≠ P.comap s := by
    intro h
    have key : b - 3 ∈ P ∧ b + 3 ∈ P := by
      have h1 : (b - 3) * (b + 3) ∈ P := by
        have : (b - 3) * (b + 3) = (-1) * 7 := by linear_combination hb
        rw [this]
        exact P.mul_mem_left _ (h7 P hPo)
      rcases hP.mem_or_mem h1 with h2 | h2
      · refine ⟨h2, ?_⟩
        rw [h, Ideal.mem_comap, map_sub, hs, map_ofNat] at h2
        have := P.neg_mem h2
        rwa [neg_sub, sub_neg_eq_add, add_comm] at this
      · refine ⟨?_, h2⟩
        rw [h, Ideal.mem_comap, map_add, hs, map_ofNat] at h2
        have := P.neg_mem h2
        rwa [neg_add, neg_neg, ← sub_eq_add_neg] at this
    refine hP.ne_top ((Ideal.eq_top_iff_one P).mpr ?_)
    have h1 : (1 : 𝓞 K) = 7 - ((b + 3) - (b - 3)) := by ring
    rw [h1]
    exact P.sub_mem (h7 P hPo) (P.sub_mem key.2 key.1)
  have hmax : (Ideal.span {((7 : ℕ) : ℤ)} : Ideal ℤ).IsMaximal :=
    hp.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; norm_num)
  have hfin := IsDedekindDomain.primesOver_finite (Ideal.span {((7 : ℕ) : ℤ)}) (𝓞 K)
  have h2 : 2 ≤ ((Ideal.span {((7 : ℕ) : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard := by
    rw [← Set.ncard_pair hne]
    refine Set.ncard_le_ncard ?_ hfin
    rintro _ (rfl | rfl)
    · exact ⟨hP, hPo⟩
    · exact ⟨Ideal.comap_isPrime s P, hPs⟩
  have h3 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {((7 : ℕ) : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, hd] at h3
  exact le_antisymm (Nat.le_of_dvd two_pos ⟨_, h3.symm⟩) h2

/-- `7` splits completely in the normal closure of a quadratic field containing `√2`. -/
private theorem btD_seven_splits (hd : Module.finrank ℚ K = 2) {a : K} (ha : a ^ 2 = 2) :
    RationalPrimeSplitsCompletelyInNormalClosure K 7 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  refine ⟨btD_prime_seven, inferInstance, ?_⟩
  let f₀ : K →ₐ[ℚ] AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).toRatAlgHom
  let e₀ : K ≃ₐ[ℚ] f₀.fieldRange := AlgEquiv.ofInjectiveField f₀
  have : Normal ℚ f₀.fieldRange := Normal.of_algEquiv e₀
  have hE : IntermediateField.normalClosure ℚ K (AlgebraicClosure K) = f₀.fieldRange := by
    refine le_antisymm (iSup_le fun f ↦ ?_) (AlgHom.fieldRange_le_normalClosure f₀)
    rw [← AlgHom.fieldRange_of_normal (f.comp e₀.symm.toAlgHom)]
    rintro _ ⟨x, rfl⟩
    exact ⟨e₀ x, congrArg f (e₀.symm_apply_apply x)⟩
  intro M
  have hM : Module.finrank ℚ M = 2 := by
    refine (congrArg (fun E : IntermediateField ℚ (AlgebraicClosure K) ↦ Module.finrank ℚ E)
      hE).trans ?_
    rw [← hd]
    exact e₀.toLinearEquiv.finrank_eq.symm
  have : Algebra.IsQuadraticExtension ℚ M := ⟨hM⟩
  have hmem : f₀ a ∈ M := AlgHom.fieldRange_le_normalClosure f₀ ⟨a, rfl⟩
  have hsq : (⟨f₀ a, hmem⟩ : M) ^ 2 = 2 := Subtype.ext (by
    refine (map_pow f₀ a 2).symm.trans ?_
    rw [ha, map_ofNat]
    rfl)
  rw [hM]
  exact btD_seven_ncard hM hsq

private theorem btD_exists_over_seven :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := by
  have hp : (Ideal.span {(7 : ℤ)} : Ideal ℤ).IsPrime := btD_seven_isPrime
  obtain ⟨P, hP, hPo⟩ : Nonempty ((Ideal.span {(7 : ℤ)} : Ideal ℤ).primesOver (𝓞 K)) :=
    inferInstance
  refine ⟨⟨P, hP, ?_⟩, hPo⟩
  rintro rfl
  have h : (7 : ℤ) ∈ (⊥ : Ideal (𝓞 K)).under ℤ := hPo.over ▸ Ideal.mem_span_singleton_self _
  have h' : algebraMap ℤ (𝓞 K) 7 = 0 := h
  rw [map_ofNat] at h'
  exact OfNat.ofNat_ne_zero 7 h'

end QuadraticHelpers

/-- Paper: Complete B.1.1, p. 600, and B.2.1–B.2.2, pp. 603–605. Joint-hypothesis non-vacuity
witness for Proposition B.2.1.1, Lemma B.2.2.1, Theorem B.2.2.2, and Theorem B.2.2.3:
`F = ℚ(√2)` is a number field of unit rank `1 > 0` (`r_1 = 2`, `r_2 = 0`), the odd prime `p = 7`
splits completely in the normal closure of `F/ℚ` with a prime `v ∣ 7`, the multiplicative group
has non-identity lifts at all finite primes, and the totally positive unit subgroup
`E_𝔯` (for `S = Set.univ`) contains an element of infinite order (`3 + 2√2`). -/
theorem realQuadraticTwo_positiveUnitRank_splitSeven_witness :
    ∃ (α : AlgebraicClosure ℚ), α ^ 2 = 2 ∧
      let F := IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
      ∃ (_ : NumberField F),
        NumberField.Units.rank F = 1 ∧
        Nat.Prime 7 ∧ Odd 7 ∧
        RationalPrimeSplitsCompletelyInNormalClosure F 7 ∧
        (∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)})) ∧
        (∃ 𝒳 : FullLambdaScheme F,
          ∀ w : HeightOneSpectrum (𝓞 F),
            (𝒳.lambda.psi (primeIdeal w)).asHom.left ≠ 𝟙 𝒳.scheme) ∧
        ∃ u ∈ signedUnitSubgroup F Set.univ, ¬ IsOfFinOrder u := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  refine ⟨α, hα, ?_⟩
  intro F
  have hd : Module.finrank ℚ F = 2 := btD_finrank_adjoin hα
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hd⟩
  have hF : NumberField F := inferInstance
  have ha : (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : F) ^ 2 = 2 := Subtype.ext hα
  exact ⟨hF, btD_rank hd ha, btD_prime_seven, by decide, btD_seven_splits hd ha,
    btD_exists_over_seven, ⟨btD_gm F, btD_gm_ne_id F⟩, btD_exists_unit hd ha⟩

/-- Paper: Complete B.1.2, p. 600. Non-vacuity witness for `FullLambdaScheme`: the base scheme
`Spec (𝓞_F)` with identity lifts is a flat separated finite-type full `Λ_A`-scheme. -/
theorem specA_fullLambdaScheme_witness (F : Type u) [Field F] [NumberField F] :
    ∃ (𝒳 : FullLambdaScheme F) (e : 𝒳.scheme ≅ specA F),
      e.hom = (𝒳.scheme ↘ specA F) ∧
      ∀ a : (Ideal (𝓞 F))⁰, (𝒳.lambda.psi a).asHom.left = 𝟙 𝒳.scheme := by
  refine ⟨btD_lambdaScheme F (𝓞 F) 1 fun v b ↦ ?_, Iso.refl _, ?_, fun a ↦ ?_⟩
  · rw [Algebra.algebraMap_self, Ideal.map_id]
    exact btD_sub_pow_absNorm_mem F v b
  · exact (Spec.map_id _).symm
  · exact Spec.map_id _

/-- Paper: Complete B.1.2, pp. 600–602. Nontriviality witness for `FullLambdaScheme`: the
multiplicative group `𝔾_m / Spec A = Spec A[T, T⁻¹]` with the power lifts `ψ_𝔞(T) = T^{N𝔞}` is a
flat separated finite-type full `Λ_A`-scheme whose Frobenius lifts `ψ_v` are genuinely non-identity
at every finite prime `v ∈ M_F`. -/
theorem gm_fullLambdaScheme_witness (F : Type u) [Field F] [NumberField F] :
    ∃ 𝒳 : FullLambdaScheme F,
      IsMultiplicativeGroupWithPowerLifts 𝒳 ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (𝒳.lambda.psi (primeIdeal v)).asHom.left ≠ 𝟙 𝒳.scheme := by
  exact ⟨btD_gm F, btD_gm_isPower F, btD_gm_ne_id F⟩

/-- Paper: Complete B.1.2, (Q5), p. 601. Non-vacuity witness for the hypotheses of `(Q5)`:
`ℚ(√2, i)` is a CM field of degree `4 > 2`. -/
theorem biquadratic_cmField_witness :
    ∃ (α i : AlgebraicClosure ℚ), α ^ 2 = 2 ∧ i ^ 2 = -1 ∧
      let F := IntermediateField.adjoin ℚ ({α, i} : Set (AlgebraicClosure ℚ))
      ∃ (_ : NumberField F), NumberField.IsCMField F ∧ Module.finrank ℚ F = 4 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 8
  have h4 : ζ ^ 4 = -1 := by
    have h8 : (ζ ^ 4 - 1) * (ζ ^ 4 + 1) = 0 := by linear_combination hζ.pow_eq_one
    have hne : ζ ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h8).resolve_left hne)
  refine ⟨ζ - ζ ^ 3, ζ ^ 2, by linear_combination (ζ ^ 2 - 2) * h4,
    by linear_combination h4, ?_⟩
  rw [btC2_adjoin_eq h4]
  have : IsCyclotomicExtension {8} ℚ
      (IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  refine ⟨IsCyclotomicExtension.numberField {8} ℚ _,
    IsCyclotomicExtension.Rat.isCMField _ (S := {8}) ⟨8, rfl, by decide⟩, ?_⟩
  rw [IsCyclotomicExtension.Rat.finrank 8]
  decide

section CyclotomicEnlargementHelpers

/-- Over `ℚ` with the real place, related ideals have norms congruent modulo the level. -/
private theorem btG_absNorm_sub_mem {N a b : (Ideal (𝓞 ℚ))⁰}
    (h : DeligneRibetRel N Set.univ a b) :
    (Ideal.absNorm a.val : 𝓞 ℚ) - (Ideal.absNorm b.val : 𝓞 ℚ) ∈ N.val := by
  obtain ⟨D, J, a', b', -, -, rfl, rfl, rfl, z, hz, hzS, c, d, hd0, hdu, hc, hcd⟩ := h
  have hzpos : (0 : ℚ) < z := by
    have h := hzS ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ (Set.mem_univ _)
    rwa [eq_ratCast, Rat.cast_pos] at h
  have hn : (z : ℚ) * (Ideal.absNorm b'.val : ℚ) = (Ideal.absNorm a'.val : ℚ) := by
    have h1 : toPrincipalIdeal (𝓞 ℚ) ℚ z * FractionalIdeal.mk0 ℚ b' =
        FractionalIdeal.mk0 ℚ a' := by rw [hz, div_mul_cancel]
    have h2 := congrArg (fun x : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ ↦
      FractionalIdeal.absNorm (x : FractionalIdeal (𝓞 ℚ)⁰ ℚ)) h1
    simp only [Units.val_mul, map_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0,
      FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
      Algebra.norm_self, MonoidHom.id_apply, abs_of_pos hzpos] at h2
    exact h2
  have h3 : d * ((Ideal.absNorm a'.val : 𝓞 ℚ) - (Ideal.absNorm b'.val : 𝓞 ℚ)) =
      (c - d) * (Ideal.absNorm b'.val : 𝓞 ℚ) := by
    apply RingOfIntegers.coe_injective (K := ℚ)
    have hc' : algebraMap (𝓞 ℚ) ℚ c = (z : ℚ) * algebraMap (𝓞 ℚ) ℚ d := hc
    rw [map_mul, map_mul, map_sub, map_sub, map_natCast, map_natCast, hc', ← hn]
    ring
  have h4 : (Ideal.absNorm a'.val : 𝓞 ℚ) - (Ideal.absNorm b'.val : 𝓞 ℚ) ∈ J.val := by
    have h5 := Ideal.mul_mem_right (Ideal.absNorm b'.val : 𝓞 ℚ) _ hcd
    rw [← h3, ← Ideal.Quotient.eq_zero_iff_mem, map_mul] at h5
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hdu.mul_right_eq_zero.mp h5)
  have h6 := Ideal.mul_mem_mul (Ideal.absNorm_mem D.val) h4
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, Nat.cast_mul,
    Nat.cast_mul, ← mul_sub]
  exact h6

/-- A root of unity of order dividing `m` only sees exponents modulo `m`. -/
private theorem btG_pow_eq_pow {M : Type*} [Group M] {u : M} {m : ℕ} (hu : u ^ m = 1) {i j : ℕ}
    (h : (i : 𝓞 ℚ) - (j : 𝓞 ℚ) ∈ Ideal.span {(m : 𝓞 ℚ)}) : u ^ i = u ^ j := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have h1 := congrArg Rat.ringOfIntegersEquiv hc
  rw [map_mul, map_sub, map_natCast, map_natCast, map_natCast] at h1
  rw [← zpow_natCast, ← zpow_natCast, ← div_eq_one, div_eq_mul_inv, ← zpow_sub, ← h1,
    mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

/-- Evaluation of Laurent polynomials over `𝓞 ℚ` at a unit of `Ω`. -/
private def btG_eval (u : Ωˣ) : LaurentPolynomial (𝓞 ℚ) →+* Ω :=
  LaurentPolynomial.eval₂ ((algebraMap ℚ Ω).comp (algebraMap (𝓞 ℚ) ℚ)) u

private theorem btG_eval_C_mul_T (u : Ωˣ) (r : 𝓞 ℚ) (k : ℤ) :
    btG_eval u (LaurentPolynomial.C r * LaurentPolynomial.T k) =
      algebraMap ℚ Ω (algebraMap (𝓞 ℚ) ℚ r) * ((u ^ k : Ωˣ) : Ω) :=
  LaurentPolynomial.eval₂_C_mul_T _ _ r k

/-- The geometric point of the multiplicative group given by a unit of `Ω`. -/
private def btG_point (u : Ωˣ) : GeomPoint ℚ Ω (btD_gm ℚ).scheme :=
  ⟨Spec.map (CommRingCat.ofHom (btG_eval u)), by
    refine (Spec.map_comp (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (LaurentPolynomial (𝓞 ℚ))))
      (CommRingCat.ofHom (btG_eval u))).symm.trans (Eq.trans ?_
        (Spec.map_comp (CommRingCat.ofHom (algebraMap (𝓞 ℚ) ℚ))
          (CommRingCat.ofHom (algebraMap ℚ Ω))))
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    exact LaurentPolynomial.eval₂_C _ _ r⟩

/-- Roots of unity of order dividing `m` are periodic at the level `(m)∞`. -/
private theorem btG_point_mem {u : Ωˣ} {m : ℕ} (hu : u ^ m = 1) (N : (Ideal (𝓞 ℚ))⁰)
    (hN : N.val = Ideal.span {(m : 𝓞 ℚ)}) :
    btG_point u ∈ periodicGeomPoints ℚ Ω (btD_gm ℚ).lambda N Set.univ := by
  have : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
  refine (mem_periodicGeomPoints_iff ℚ Ω (btD_gm ℚ).lambda N Set.univ _).mpr fun b c hbc ↦ ?_
  have h := btG_absNorm_sub_mem hbc
  rw [hN] at h
  have h1 := btG_pow_eq_pow hu h
  have h2 : (btG_eval u).comp (btD_gmPow (𝓞 ℚ) (Ideal.absNorm b.val)).toRingHom =
      (btG_eval u).comp (btD_gmPow (𝓞 ℚ) (Ideal.absNorm c.val)).toRingHom := by
    refine btD_laurent_ringHom_ext (𝓞 ℚ) fun r k ↦ ?_
    refine (congrArg (btG_eval u) (btD_gmPow_C_mul_T (𝓞 ℚ) _ r k)).trans (Eq.trans ?_
      (congrArg (btG_eval u) (btD_gmPow_C_mul_T (𝓞 ℚ) _ r k)).symm)
    rw [btG_eval_C_mul_T, btG_eval_C_mul_T, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h1]
  refine (Spec.map_comp (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) (Ideal.absNorm b.val)).toRingHom)
    (CommRingCat.ofHom (btG_eval u))).symm.trans (Eq.trans ?_
      (Spec.map_comp (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) (Ideal.absNorm c.val)).toRingHom)
        (CommRingCat.ofHom (btG_eval u))))
  exact congrArg Spec.map (CommRingCat.hom_ext h2)

/-- The values of a ring homomorphism `B → Ω` lie in the image of the residue field embedding of
the corresponding point of `Spec B`. -/
private theorem btG_mem_range_residue {B K : Type u} [CommRing B] [Field K] (f : B →+* K) (b : B) :
    f b ∈ Set.range (Scheme.SpecToEquivOfField K (Spec (CommRingCat.of B))
      (Spec.map (CommRingCat.ofHom f))).2.hom := by
  let X := Spec (CommRingCat.of B)
  let g : Spec (CommRingCat.of K) ⟶ X := Spec.map (CommRingCat.ofHom f)
  let e := Scheme.SpecToEquivOfField K X g
  have hg : Spec.map e.2 ≫ X.fromSpecResidueField e.1 = g :=
    (Scheme.SpecToEquivOfField K X).symm_apply_apply g
  have h1 : CommRingCat.ofHom f = (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ g.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom := by
    rw [Iso.eq_inv_comp]
    exact (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)).symm
  have h2 : g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom =
      (X.fromSpecResidueField e.1).appTop ≫ (Scheme.ΓSpecIso _).hom ≫ e.2 := by
    rw [← Scheme.ΓSpecIso_naturality, ← Category.assoc, ← Scheme.Hom.comp_appTop, hg]
  rw [h2] at h1
  exact ⟨_, (congrArg (fun k ↦ k.hom b) h1).symm⟩

/-- Roots of unity lie in the periodic field of the multiplicative group over `ℚ`. -/
private theorem btG_mem_periodicField {u : Ωˣ} {m : ℕ} (hm : m ≠ 0) (hu : u ^ m = 1) :
    (u : Ω) ∈ periodicField ℚ Ω (btD_gm ℚ).lambda := by
  have hN0 : Ideal.span {(m : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm
  have h1 : (u : Ω) ∈ geomPointField ℚ (btG_point u) := by
    refine IntermediateField.subset_adjoin ℚ _ ?_
    have h := btG_mem_range_residue (btG_eval u)
      (LaurentPolynomial.C 1 * LaurentPolynomial.T 1)
    rw [btG_eval_C_mul_T, map_one, map_one, one_mul, zpow_one] at h
    exact h
  have h2 : geomPointField ℚ (btG_point u) ≤
      periodicFieldAt ℚ Ω (btD_gm ℚ).lambda ⟨_, hN0⟩ Set.univ :=
    le_iSup₂ (f := fun (x : GeomPoint ℚ Ω (btD_gm ℚ).scheme)
      (_ : x ∈ periodicGeomPoints ℚ Ω (btD_gm ℚ).lambda ⟨_, hN0⟩ Set.univ) ↦ geomPointField ℚ x)
      (btG_point u) (btG_point_mem hu ⟨_, hN0⟩ rfl)
  have h3 : periodicFieldAt ℚ Ω (btD_gm ℚ).lambda ⟨_, hN0⟩ Set.univ ≤
      periodicField ℚ Ω (btD_gm ℚ).lambda :=
    le_iSup₂ (f := fun (I : (Ideal (𝓞 ℚ))⁰) (S : Set {τ : InfinitePlace ℚ // τ.IsReal}) ↦
      periodicFieldAt ℚ Ω (btD_gm ℚ).lambda I S) ⟨_, hN0⟩ Set.univ
  exact h3 (h2 h1)

end CyclotomicEnlargementHelpers

/-- The quadratic field `ℚ(ζ₃)` admits an infinite `Λ`-geometric enlargement
in the cyclotomic extension. -/
theorem rational_infinite_enlargement :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      Module.finrank ℚ L = 2 ∧ HasInfiniteLambdaEnlargement ℚ (AlgebraicClosure ℚ) L := by
  have hroot (n : ℕ) [NeZero n] : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ n ∧
      IntermediateField.adjoin ℚ {ζ} ≤
        periodicField ℚ (AlgebraicClosure ℚ) (btD_gm ℚ).lambda ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))) =
        n.totient := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n
    refine ⟨ζ, hζ, ?_, ?_⟩
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hu : (hζ.isUnit (NeZero.ne n)).unit ^ n = 1 :=
        Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hζ.pow_eq_one, Units.val_one])
      exact btG_mem_periodicField (NeZero.ne n) hu
    · have : IsCyclotomicExtension {n} ℚ
          (IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))) :=
        hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
      exact IsCyclotomicExtension.Rat.finrank n _
  obtain ⟨ζ, hζ, hle, hdeg⟩ := hroot 3
  refine ⟨IntermediateField.adjoin ℚ {ζ}, hdeg.trans (by decide),
    periodicField ℚ (AlgebraicClosure ℚ) (btD_gm ℚ).lambda, hle, ⟨btD_gm ℚ, le_rfl⟩, ?_⟩
  intro hfin
  let L := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
  let K := periodicField ℚ (AlgebraicClosure ℚ) (btD_gm ℚ).lambda
  let _ : Algebra L K := (Subalgebra.inclusion
    (show L.toSubalgebra ≤ K.toSubalgebra from hle)).toRingHom.toAlgebra
  have : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ L :=
    Module.finite_of_finrank_pos (by rw [hdeg]; decide)
  have : Module.Finite L K := hfin
  have hK : FiniteDimensional ℚ K := Module.Finite.trans L K
  have : NeZero (3 ^ (Module.finrank ℚ K + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  obtain ⟨ξ, -, hξ, hξd⟩ := hroot (3 ^ (Module.finrank ℚ K + 1))
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.inclusion hξ).toLinearMap) (IntermediateField.inclusion hξ).injective
  rw [hξd, Nat.totient_prime_pow_succ Nat.prime_three] at h1
  have h2 : Module.finrank ℚ K < 3 ^ Module.finrank ℚ K := Nat.lt_pow_self (by decide)
  have h3 : 3 ^ Module.finrank ℚ K ≤ 3 ^ Module.finrank ℚ K * (3 - 1) :=
    Nat.le_mul_of_pos_right _ (by decide)
  exact absurd (h2.trans_le (h3.trans h1)) (lt_irrefl _)

section CommonFixedLocusHelpers

section EqualizerKernels

/-- A morphism coequalizing two `A`-endomorphisms factors through their equalizer. -/
private theorem btE_equalizerIdealSheaf_le_ker (F : Type u) [Field F] [NumberField F]
    {X Z : Scheme.{u}} [X.Over (specA F)] (f g : End (X.asOver (specA F))) (h : Z ⟶ X)
    (H : h ≫ f.asHom.left = h ≫ g.asHom.left) : equalizerIdealSheaf F f g ≤ h.ker := by
  let k : Over.mk (h ≫ (X ↘ specA F)) ⟶ X.asOver (specA F) := Over.homMk h
  let l := equalizer.lift k (show k ≫ f.asHom = k ≫ g.asHom from Over.OverMorphism.ext H)
  have hl : l.left ≫ (equalizer.ι f.asHom g.asHom).left = h :=
    congrArg CommaMorphism.left (equalizer.lift_ι k _)
  rw [← hl]
  exact Scheme.Hom.le_ker_comp _ _

private theorem btE_equalizer_condition (F : Type u) [Field F] [NumberField F]
    {X : Scheme.{u}} [X.Over (specA F)] (f g : End (X.asOver (specA F))) :
    (equalizer.ι f.asHom g.asHom).left ≫ f.asHom.left =
      (equalizer.ι f.asHom g.asHom).left ≫ g.asHom.left :=
  congrArg CommaMorphism.left (equalizer.condition f.asHom g.asHom)

variable {B : Type u} [CommRing B] (J : Ideal B)

/-- The closed immersion `Spec (B / J) ⟶ Spec B`. -/
private def btE_quot : Spec (CommRingCat.of (B ⧸ J)) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))

private instance btE_quot_isClosedImmersion : IsClosedImmersion (btE_quot J) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem btE_quot_ker_appTop (c : B) :
    (btE_quot J).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c) = 0 ↔ c ∈ J := by
  have h1 : (btE_quot J).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ J))).inv.hom (Ideal.Quotient.mk J c) :=
    (congrArg (fun g ↦ g.hom c) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk J)))).symm
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ J))).inv.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ J))).symm.commRingCatIsoToRingEquiv.injective
  rw [h1, map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]

private theorem btE_exists_inv (b : Γ(Spec (CommRingCat.of B), ⊤)) :
    ∃ c : B, (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c = b :=
  ⟨(Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom b,
    congrArg (fun g ↦ g.hom b) (Scheme.ΓSpecIso (CommRingCat.of B)).hom_inv_id⟩

private theorem btE_quot_ker_le {Z : Scheme.{u}} (h : Z ⟶ Spec (CommRingCat.of B))
    (H : ∀ c ∈ J, h.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c) = 0) :
    (btE_quot J).ker ≤ h.ker := by
  rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
  refine (Scheme.IdealSheafData.equivOfIsAffine
    (X := Spec (CommRingCat.of B))).symm.toOrderIso.monotone (fun b hb ↦ ?_)
  obtain ⟨c, rfl⟩ := btE_exists_inv b
  exact H c ((btE_quot_ker_appTop J c).mp hb)

private theorem btE_quot_ker_ne_bot (hJ : J ≠ ⊥) : (btE_quot J).ker ≠ ⊥ := by
  intro h
  rw [Scheme.ker_of_isAffine] at h
  have h1 : RingHom.ker (btE_quot J).appTop.hom = ⊥ :=
    (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of B))).symm.toOrderIso.injective (h.trans (OrderIso.map_bot _).symm)
  apply hJ
  rw [eq_bot_iff]
  intro c hc
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c ∈ RingHom.ker (btE_quot J).appTop.hom :=
    (btE_quot_ker_appTop J c).mpr hc
  rw [h1, Ideal.mem_bot] at h2
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv.injective
  exact (map_eq_zero_iff _ hinj).mp h2

private theorem btE_quot_ker_ne_top (hJ : J ≠ ⊤) : (btE_quot J).ker ≠ ⊤ := by
  intro h
  rw [Scheme.ker_of_isAffine] at h
  have h1 : RingHom.ker (btE_quot J).appTop.hom = ⊤ :=
    (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of B))).symm.toOrderIso.injective (h.trans (OrderIso.map_top _).symm)
  apply hJ
  rw [Ideal.eq_top_iff_one]
  refine (btE_quot_ker_appTop J 1).mp (RingHom.mem_ker.mp ?_)
  rw [h1]
  trivial

/-- The closed subscheme cut out by the kernel of `Spec (B / J) ⟶ Spec B` is `Spec (B / J)`. -/
private theorem btE_quot_subscheme :
    Nonempty ((btE_quot J).ker.subscheme ≅ Spec (CommRingCat.of (B ⧸ J))) :=
  ⟨(asIso (btE_quot J).toImage).symm⟩

end EqualizerKernels

section LaurentQuotient

variable (R : Type u) [CommRing R]

open LaurentPolynomial in
private theorem btE_T_sub_T_mem {m n : ℕ} (h : m ≡ n [MOD 3]) (k : ℤ) :
    (T (m * k) - T (n * k) : R[T;T⁻¹]) ∈ Ideal.span {(T 3 - 1 : R[T;T⁻¹])} := by
  have h3 : ∀ j : ℤ, Ideal.Quotient.mk (Ideal.span {(T 3 - 1 : R[T;T⁻¹])}) (T (3 * j)) = 1 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {(T 3 - 1 : R[T;T⁻¹])}) (T 3) = 1 :=
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
    have hn : ∀ j : ℕ, Ideal.Quotient.mk (Ideal.span {(T 3 - 1 : R[T;T⁻¹])}) (T (3 * j)) = 1 := by
      intro j
      rw [mul_comm, ← T_pow, map_pow, h1, one_pow]
    intro j
    obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact hn i
    · have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {(T 3 - 1 : R[T;T⁻¹])}))
        (T_add (R := R) (3 * (i : ℤ)) (3 * (-i : ℤ)))
      rw [map_mul, hn i, one_mul, ← mul_add, add_neg_cancel, mul_zero, T_zero, map_one] at h2
      exact h2.symm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd.mp h.symm)
  refine Ideal.Quotient.eq.mp ?_
  have e : (m : ℤ) * k = 3 * (j * k) + n * k := by
    have : (m : ℤ) = 3 * j + n := by push_cast at hj; linarith
    rw [this]; ring
  rw [e, T_add, map_mul, h3, one_mul]

open LaurentPolynomial in
/-- `R[T, T⁻¹] / (T ^ 3 - 1)` is `R[X] / (X ^ 3 - 1)`. -/
private theorem btE_laurent_quot_equiv :
    Nonempty ((R[T;T⁻¹] ⧸ Ideal.span {(T 3 - 1 : R[T;T⁻¹])}) ≃+*
      (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ 3 - 1})) := by
  let J := Ideal.span {(T 3 - 1 : R[T;T⁻¹])}
  let K := Ideal.span {(Polynomial.X : Polynomial R) ^ 3 - 1}
  have hX : (Ideal.Quotient.mk K Polynomial.X) ^ 3 = 1 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
  have hJ3 : Ideal.Quotient.mk J (T 3) = 1 :=
    (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
  let x : (Polynomial R ⧸ K)ˣ := Units.mkOfMulEqOne (Ideal.Quotient.mk K Polynomial.X)
    ((Ideal.Quotient.mk K Polynomial.X) ^ 2) (by rw [← pow_succ']; exact hX)
  let f : R[T;T⁻¹] →+* Polynomial R ⧸ K :=
    LaurentPolynomial.eval₂ ((Ideal.Quotient.mk K).comp Polynomial.C) x
  have hf : ∀ a ∈ J, f a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h3 : f (T 3) = 1 := (eval₂_T_n _ x 3).trans hX
    rw [map_mul, map_sub, h3, map_one, sub_self, mul_zero]
  let g : Polynomial R →+* R[T;T⁻¹] ⧸ J :=
    (Ideal.Quotient.mk J).comp (Polynomial.toLaurent : Polynomial R →+* R[T;T⁻¹])
  have hg : ∀ a ∈ K, g a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have h3 : g (Polynomial.X ^ 3) = 1 :=
      (congrArg (Ideal.Quotient.mk J) (Polynomial.toLaurent_X_pow 3)).trans hJ3
    rw [map_mul, map_sub, h3, map_one, sub_self, mul_zero]
  have hfT (n : ℕ) (r : R) : f (C r * T n) =
      Ideal.Quotient.mk K (Polynomial.C r * Polynomial.X ^ n) :=
    (eval₂_C_mul_T_n _ x r n).trans (by rw [map_mul, map_pow]; rfl)
  have hgX (n : ℕ) (r : R) : g (Polynomial.C r * Polynomial.X ^ n) =
      Ideal.Quotient.mk J (C r * T n) :=
    congrArg (Ideal.Quotient.mk J) (Polynomial.toLaurent_C_mul_X_pow n r)
  refine ⟨RingEquiv.ofRingHom (Ideal.Quotient.lift J f hf) (Ideal.Quotient.lift K g hg) ?_ ?_⟩
  · refine Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun r ↦ ?_) ?_)
    · have h1 := hgX 0 r
      have h2 := hfT 0 r
      rw [pow_zero, mul_one] at h1 h2
      change Ideal.Quotient.lift J f hf (g (Polynomial.C r)) = Ideal.Quotient.mk K (Polynomial.C r)
      rw [h1, Ideal.Quotient.lift_mk, h2]
    · have h1 := hgX 1 1
      have h2 := hfT 1 1
      rw [pow_one, map_one (Polynomial.C : R →+* Polynomial R), one_mul] at h1 h2
      change Ideal.Quotient.lift J f hf (g Polynomial.X) = Ideal.Quotient.mk K Polynomial.X
      rw [h1, Ideal.Quotient.lift_mk, h2]
  · refine Ideal.Quotient.ringHom_ext (btD_laurent_ringHom_ext R fun r k ↦ ?_)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Ideal.Quotient.mk J (C r * T k) =
        Ideal.Quotient.mk J (C r * T n) := by
      refine ⟨(k % 3).toNat, ?_⟩
      have h0 : ((k % 3).toNat : ℤ) = k % 3 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
      have h1 : (T k : R[T;T⁻¹]) = T (3 * (k / 3)) * T (k % 3) := by
        rw [← T_add, Int.mul_ediv_add_emod]
      have h2 := btE_T_sub_T_mem R (m := 3) (n := 0) rfl (k / 3)
      have h3 := Ideal.Quotient.eq.mpr h2
      rw [Nat.cast_zero, zero_mul, T_zero, map_one] at h3
      rw [h0, h1, mul_left_comm, map_mul]
      exact (congrArg (· * Ideal.Quotient.mk J (C r * T (k % 3))) h3).trans (one_mul _)
    change Ideal.Quotient.lift K g hg
      (Ideal.Quotient.lift J f hf (Ideal.Quotient.mk J (C r * T k))) =
      Ideal.Quotient.mk J (C r * T k)
    rw [hn, Ideal.Quotient.lift_mk, hfT, Ideal.Quotient.lift_mk, hgX]

end LaurentQuotient

section RationalThree

private theorem btE_natCast_sub_mem_iff (m n : ℕ) :
    ((m : 𝓞 ℚ) - (n : 𝓞 ℚ)) ∈ Ideal.span {(3 : 𝓞 ℚ)} ↔ m ≡ n [MOD 3] := by
  rw [Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_sub, map_natCast,
    map_natCast, map_ofNat, Nat.ModEq.comm, Nat.modEq_iff_dvd]
  rfl

private theorem btE_three_isPrime : (Ideal.span {(3 : 𝓞 ℚ)}).IsPrime := by
  have h : Prime (3 : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv]
    change Prime (Rat.ringOfIntegersEquiv 3)
    rw [map_ofNat]
    exact Int.prime_three
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

private theorem btE_three_ne_bot : Ideal.span {(3 : 𝓞 ℚ)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact OfNat.ofNat_ne_zero 3

private theorem btE_absNorm_modEq_zero {a : Ideal (𝓞 ℚ)} (h : a ≤ Ideal.span {(3 : 𝓞 ℚ)}) :
    Ideal.absNorm a ≡ 0 [MOD 3] := by
  refine (btE_natCast_sub_mem_iff _ _).mp ?_
  rw [Nat.cast_zero, sub_zero]
  exact h (Ideal.absNorm_mem a)

/-- A ray-principal quotient modulo `(3)∞` has numerator and denominator of congruent norms. -/
private theorem btE_modEq_of_isRayPrincipal (J a b : (Ideal (𝓞 ℚ))⁰)
    (hJ : J.val = Ideal.span {(3 : 𝓞 ℚ)})
    (hr : IsRayPrincipal J Set.univ (FractionalIdeal.mk0 ℚ a / FractionalIdeal.mk0 ℚ b)) :
    Ideal.absNorm a.val ≡ Ideal.absNorm b.val [MOD 3] := by
  obtain ⟨z, hz, hpos, b', d, -, hdu, hb', hbd⟩ := hr
  have hzpos : (0 : ℚ) < z := by
    have h := hpos ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ trivial
    rw [eq_ratCast (InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)] at h
    exact Rat.cast_pos.mp h
  have hN : (z : ℚ) * Ideal.absNorm b.val = Ideal.absNorm a.val := by
    rw [eq_div_iff_mul_eq'] at hz
    have hz' := congrArg (fun x : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ ↦ FractionalIdeal.absNorm x.val) hz
    rw [Units.val_mul, map_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0,
      FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
      FractionalIdeal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply,
      abs_of_pos hzpos] at hz'
    exact hz'
  have key : b' * (Ideal.absNorm b.val : 𝓞 ℚ) = (Ideal.absNorm a.val : 𝓞 ℚ) * d := by
    apply RingOfIntegers.coe_injective (K := ℚ)
    have hb'' : algebraMap (𝓞 ℚ) ℚ b' = (z : ℚ) * algebraMap (𝓞 ℚ) ℚ d := hb'
    rw [map_mul, map_mul, map_natCast, map_natCast, hb'']
    linear_combination (algebraMap (𝓞 ℚ) ℚ d) * hN
  refine (btE_natCast_sub_mem_iff _ _).mp ?_
  rw [← hJ]
  refine Ideal.Quotient.eq.mp (hdu.mul_right_cancel ?_)
  rw [← map_mul, ← key, map_mul, Ideal.Quotient.eq.mpr hbd, mul_comm]

/-- Deligne–Ribet related ideals at `(3)∞` have congruent norms modulo `3`. -/
private theorem btE_modEq_of_rel (I a b : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (h : DeligneRibetRel I Set.univ a b) :
    Ideal.absNorm a.val ≡ Ideal.absNorm b.val [MOD 3] := by
  obtain ⟨D, J, a', b', hDa, hDb, hIJ, ha, hb, hr⟩ := h
  have hmax : I.val.IsMaximal := by
    rw [hI]
    exact btE_three_isPrime.isMaximal btE_three_ne_bot
  by_cases haI : a.val ≤ I.val
  · have h1 : b.val ≤ I.val := by
      have : b.val ⊔ I.val = I.val := by rw [← hDb, hDa, sup_eq_right.mpr haI]
      exact sup_eq_right.mp this
    rw [hI] at haI h1
    exact (btE_absNorm_modEq_zero haI).trans (btE_absNorm_modEq_zero h1).symm
  · have hD : D = 1 := by
      refine Subtype.ext ?_
      rw [hDa, OneMemClass.coe_one, Ideal.one_eq_top]
      by_contra htop
      exact haI (le_sup_left.trans_eq (hmax.eq_of_le htop le_sup_right).symm)
    subst hD
    rw [one_mul] at hIJ ha hb
    subst hIJ ha hb
    exact btE_modEq_of_isRayPrincipal I a b hI hr

private theorem btE_absNorm_two : Ideal.absNorm (Ideal.span {(2 : 𝓞 ℚ)}) = 2 := by
  have e : 𝓞 ℚ ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv Rat.ringOfIntegersEquiv.toAddEquiv
  have h := Ideal.absNorm_span_natCast (S := 𝓞 ℚ) 2
  rw [LinearEquiv.finrank_eq e, Module.finrank_self, pow_one, Nat.cast_ofNat] at h
  exact h

private theorem btE_exists_primes :
    ∃ v w : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧ w ≠ v ∧
      Ideal.absNorm w.asIdeal = 2 := by
  have h2 : (Ideal.span {(2 : 𝓞 ℚ)}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [btE_absNorm_two]; exact Nat.prime_two)
  let w : HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(2 : 𝓞 ℚ)}, h2, by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero⟩
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {(3 : 𝓞 ℚ)}, btE_three_isPrime, btE_three_ne_bot⟩
  refine ⟨v, w, rfl, fun h ↦ ?_, btE_absNorm_two⟩
  have h1 := btE_absNorm_modEq_zero (a := w.asIdeal) (le_of_eq (congrArg (·.asIdeal) h))
  rw [btE_absNorm_two] at h1
  exact absurd h1 (by decide)

end RationalThree

section GmSheaves

/-- The ideal `(T ^ 3 - 1)` of `𝓞_ℚ[T, T⁻¹]`. -/
private def btE_J : Ideal (LaurentPolynomial (𝓞 ℚ)) :=
  Ideal.span {LaurentPolynomial.T 3 - 1}

/-- Functions pulled back along a morphism equalizing two endomorphisms of `Spec B`. -/
private theorem btE_appTop_eq {B : Type u} [CommRing B] {Z : Scheme.{u}}
    (h : Z ⟶ Spec (CommRingCat.of B)) (φ ψ : B →+* B)
    (H : h ≫ Spec.map (CommRingCat.ofHom φ) = h ≫ Spec.map (CommRingCat.ofHom ψ)) (c : B) :
    h.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (φ c)) =
      h.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (ψ c)) := by
  have key (θ : B →+* B) : h.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom (θ c)) =
      (h ≫ Spec.map (CommRingCat.ofHom θ)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom c) := by
    rw [Scheme.Hom.comp_appTop]
    exact congrArg h.appTop.hom (congrArg (fun g ↦ g.hom c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom θ)))
  rw [key φ, key ψ, H]

open LaurentPolynomial in
/-- A morphism to `𝔾_m` fixed by the fourth power map kills `T ^ 3 - 1`. -/
private theorem btE_appTop_eq_zero {Z : Scheme.{0}}
    (h : Z ⟶ Spec (CommRingCat.of (LaurentPolynomial (𝓞 ℚ))))
    (H : h ≫ Spec.map (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) 4).toRingHom) = h)
    {c : LaurentPolynomial (𝓞 ℚ)} (hc : c ∈ btE_J) :
    h.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv.hom c) = 0 := by
  let s : LaurentPolynomial (𝓞 ℚ) →+* Γ(Z, ⊤) :=
    h.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv.hom
  change s c = 0
  have h1 : s (btD_gmPow (𝓞 ℚ) 4 (C 1 * T 1)) = s (C 1 * T 1) :=
    btE_appTop_eq h (btD_gmPow (𝓞 ℚ) 4).toRingHom (RingHom.id _)
      (H.trans ((congrArg (h ≫ ·) (Spec.map_id _)).trans (Category.comp_id h)).symm) (C 1 * T 1)
  rw [btD_gmPow_C_mul_T, map_one, one_mul, one_mul] at h1
  have h2 : (T ((4 : ℕ) * 1) : LaurentPolynomial (𝓞 ℚ)) = T 1 * T 3 := by
    rw [← T_add]; rfl
  have hu : IsUnit (s (T 1)) := (isUnit_T 1).map s
  have h3 : s (T 3) = 1 := by
    rw [h2, map_mul] at h1
    exact hu.mul_left_cancel (h1.trans (mul_one _).symm)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  rw [map_mul, map_sub, h3, map_one, sub_self, mul_zero]

/-- The periodic ideal sheaf of `𝔾_m` at `(3)∞` lies in that of `T ^ 3 = 1`. -/
private theorem btE_periodic_le (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    periodicIdealSheaf ℚ (btD_gm ℚ).lambda I Set.univ ≤ (btE_quot btE_J).ker := by
  refine iSup_le fun p ↦ btE_equalizerIdealSheaf_le_ker ℚ
    (X := (btD_gm ℚ).scheme) _ _ (btE_quot btE_J) ?_
  have hp := btE_modEq_of_rel I _ _ hI p.property
  have hring : (Ideal.Quotient.mk btE_J).comp
        (btD_gmPow (𝓞 ℚ) (Ideal.absNorm p.val.1.val)).toRingHom =
      (Ideal.Quotient.mk btE_J).comp
        (btD_gmPow (𝓞 ℚ) (Ideal.absNorm p.val.2.val)).toRingHom := by
    refine btD_laurent_ringHom_ext (𝓞 ℚ) fun r k ↦ ?_
    refine (congrArg (Ideal.Quotient.mk btE_J) (btD_gmPow_C_mul_T _ _ r k)).trans
      (Eq.trans ?_ (congrArg (Ideal.Quotient.mk btE_J) (btD_gmPow_C_mul_T _ _ r k)).symm)
    rw [map_mul, map_mul]
    exact congrArg _ (Ideal.Quotient.eq.mpr (btE_T_sub_T_mem (𝓞 ℚ) hp k))
  have key (n : ℕ) : btE_quot btE_J ≫
      Spec.map (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) n).toRingHom) =
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk btE_J).comp (btD_gmPow (𝓞 ℚ) n).toRingHom)) :=
    (Spec.map_comp (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) n).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk btE_J))).symm
  exact (key _).trans
    ((congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hring).trans (key _).symm)

/-- The ideal sheaf of `T ^ 3 = 1` lies in the common fixed ideal sheaf of `𝔾_m` away from `3`. -/
private theorem btE_le_commonFixed {v w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ v)
    (hw2 : Ideal.absNorm w.asIdeal = 2) :
    (btE_quot btE_J).ker ≤ commonFixedIdealSheaf ℚ (btD_gm ℚ).lambda v 2 := by
  refine le_trans ?_ (le_iSup (fun w : {w : HeightOneSpectrum (𝓞 ℚ) // w ≠ v} ↦
    equalizerIdealSheaf ℚ ((btD_gm ℚ).lambda.psi (primeIdeal w.val ^ 2)) 1) ⟨w, hw⟩)
  refine btE_quot_ker_le btE_J _ fun c hc ↦ btE_appTop_eq_zero _ ?_ hc
  have h4 : Ideal.absNorm (primeIdeal w ^ 2).val = 4 := by
    rw [SubmonoidClass.coe_pow, map_pow]
    change Ideal.absNorm w.asIdeal ^ 2 = 4
    rw [hw2]
    rfl
  have h := btE_equalizer_condition ℚ ((btD_gm ℚ).lambda.psi (primeIdeal w ^ 2)) 1
  rw [← h4]
  exact h.trans (Category.comp_id _)

private theorem btE_J_ne_bot : btE_J ≠ ⊥ := by
  rw [btE_J, Ne, Ideal.span_singleton_eq_bot, sub_eq_zero, ← LaurentPolynomial.T_zero]
  intro h
  have h2 := congrArg LaurentPolynomial.degree h
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact absurd h2 (by decide)

private theorem btE_J_ne_top : btE_J ≠ ⊤ := by
  intro h
  have h1 : (1 : LaurentPolynomial (𝓞 ℚ)) ∈ btE_J := h ▸ Submodule.mem_top
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1
  have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id (𝓞 ℚ)) 1) hb
  rw [map_mul, map_sub, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, map_one, sub_self,
    mul_zero] at h2
  exact zero_ne_one h2

end GmSheaves

end CommonFixedLocusHelpers

/-- Paper: Complete Lemma B.2.2.1, (B.2.2.1), p. 604. Non-vacuity and nontriviality witness for
`commonFixedIdealSheaf` and `commonFixedLocus`: on `𝔾_m / Spec (𝓞_ℚ)` with power lifts
`ψ_𝔞(T) = T^{N𝔞}`, for the odd prime `v = (3)` and exponent `e = 2`, every prime `ℓ ≠ 3` satisfies
`3 ∣ (ℓ^2 - 1)` with equality at `ℓ = 2` (`2^2 - 1 = 3`), so `commonFixedIdealSheaf ℚ 𝒳.lambda v 2`
is cut out by `T^3 - 1` (neither `⊥` nor `⊤`, and equal to `periodicIdealSheaf` at
`𝔣_1 = (3)∞`), and `commonFixedLocus ℚ 𝒳.lambda v 2` is isomorphic to
`Spec (𝓞_ℚ[X]/(X^3 - 1))`. The signed ray class group at this level is killed by `2`. -/
theorem commonFixedLocus_witness :
    ∃ (𝒳 : FullLambdaScheme ℚ) (v : HeightOneSpectrum (𝓞 ℚ)),
      IsMultiplicativeGroupWithPowerLifts 𝒳 ∧
      v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
      (∀ c : RayClassGroup (towerModulus v 1) Set.univ, c ^ 2 = 1) ∧
      commonFixedIdealSheaf ℚ 𝒳.lambda v 2 ≠ ⊥ ∧
      commonFixedIdealSheaf ℚ 𝒳.lambda v 2 ≠ ⊤ ∧
      commonFixedIdealSheaf ℚ 𝒳.lambda v 2 =
        periodicIdealSheaf ℚ 𝒳.lambda (towerModulus v 1) Set.univ ∧
      Nonempty (commonFixedLocus ℚ 𝒳.lambda v 2 ≅
        Spec (CommRingCat.of
          (Polynomial (𝓞 ℚ) ⧸ Ideal.span {(Polynomial.X : Polynomial (𝓞 ℚ)) ^ 3 - 1}))) := by
  obtain ⟨v, w, hv, hw, hw2⟩ := btE_exists_primes
  have hI : (towerModulus v 1).val = Ideal.span {(3 : 𝓞 ℚ)} := (pow_one v.asIdeal).trans hv
  have hcl : ∀ c : RayClassGroup (towerModulus v 1) Set.univ, c ^ 2 = 1 := by
    obtain ⟨-, -, -, -, -, hcard⟩ := rayDeltaRationalWitness (towerModulus v 1) hI
    intro c
    rw [← hcard]
    exact pow_card_eq_one'
  have h1 := commonFixedIdealSheaf_le_periodicIdealSheaf ℚ (btD_gm ℚ).lambda Set.univ v 1 2 hcl
  have h2 := btE_periodic_le (towerModulus v 1) hI
  have h3 := btE_le_commonFixed hw hw2
  have he : commonFixedIdealSheaf ℚ (btD_gm ℚ).lambda v 2 = (btE_quot btE_J).ker :=
    le_antisymm (h1.trans h2) h3
  refine ⟨btD_gm ℚ, v, btD_gm_isPower ℚ, hv, hcl, ?_, ?_, le_antisymm h1 (h2.trans h3), ?_⟩
  · rw [he]
    exact btE_quot_ker_ne_bot btE_J btE_J_ne_bot
  · rw [he]
    exact btE_quot_ker_ne_top btE_J btE_J_ne_top
  · rw [commonFixedLocus, he]
    obtain ⟨i⟩ := btE_quot_subscheme btE_J
    obtain ⟨j⟩ := btE_laurent_quot_equiv (𝓞 ℚ)
    exact ⟨i ≪≫ Scheme.Spec.mapIso j.symm.toCommRingCatIso.op⟩

section RationalCoordinates

local notation "Qbar" => AlgebraicClosure ℚ
local notation "AllR" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})

/-- A compatible system of primitive roots of unity in the algebraic closure of `ℚ`. -/
private theorem btK_exists_roots : ∃ z : ℕ → Qbarˣ,
    (∀ N : ℕ, N ≠ 0 → IsPrimitiveRoot (z N : Qbar) N) ∧
      ∀ N M : ℕ, N ≠ 0 → M ≠ 0 → z (N * M) ^ M = z N := by
  let φ : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have key (N : ℕ) (hN : N ≠ 0) : ∃ ζ : Qbar, φ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
    have : NeZero N := ⟨hN⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar N
    have h1 : IsPrimitiveRoot (φ ζ) N := hζ.map_of_injective φ.injective
    obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one (Complex.isPrimitiveRoot_exp N hN).pow_eq_one
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  choose! ζ hζ using key
  have hprim (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (ζ N) N :=
    IsPrimitiveRoot.of_map_of_injective (f := φ)
      (by rw [hζ N hN]; exact Complex.isPrimitiveRoot_exp N hN) φ.injective
  have hne (N : ℕ) (hN : N ≠ 0) : ζ N ≠ 0 := (hprim N hN).ne_zero hN
  classical
  refine ⟨fun N ↦ if h : N ≠ 0 then Units.mk0 (ζ N) (hne N h) else 1, fun N hN ↦ ?_,
    fun N M hN hM ↦ ?_⟩
  · dsimp only
    rw [dite_eq_left hN, Units.val_mk0]
    exact hprim N hN
  · dsimp only
    rw [dite_eq_left hN, dite_eq_left (mul_ne_zero hN hM)]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0]
    apply φ.injective
    rw [map_pow]
    show φ (ζ (N * M)) ^ M = φ (ζ N)
    rw [hζ _ (mul_ne_zero hN hM), hζ N hN, ← Complex.exp_natCast_mul]
    congr 1
    have h1 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have h2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    push_cast
    field_simp

private theorem btK_absNorm_span (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem btK_ideal_eq_span (a : Ideal (𝓞 ℚ)) :
    a = Ideal.span {(Ideal.absNorm a : 𝓞 ℚ)} := by
  have : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal a
  have hI : a = Ideal.span {((Rat.ringOfIntegersEquiv x).natAbs : 𝓞 ℚ)} := by
    rw [hx, Ideal.submodule_span_eq]
    rcases Int.natAbs_eq (Rat.ringOfIntegersEquiv x) with h | h
    · have hh : x = ((Rat.ringOfIntegersEquiv x).natAbs : 𝓞 ℚ) :=
        Rat.ringOfIntegersEquiv.injective (by rw [map_natCast]; exact h)
      exact congrArg (fun y ↦ Ideal.span {y}) hh
    · have hh : x = -((Rat.ringOfIntegersEquiv x).natAbs : 𝓞 ℚ) :=
        Rat.ringOfIntegersEquiv.injective (by rw [map_neg, map_natCast]; exact h)
      exact (congrArg (fun y ↦ Ideal.span {y}) hh).trans (Ideal.span_singleton_neg _)
  have hN : Ideal.absNorm a = (Rat.ringOfIntegersEquiv x).natAbs :=
    (congrArg Ideal.absNorm hI).trans (btK_absNorm_span _)
  rw [hN]
  exact hI

private theorem btK_absNorm_ne_zero (a : (Ideal (𝓞 ℚ))⁰) : Ideal.absNorm a.val ≠ 0 :=
  Ideal.absNorm_ne_zero_of_nonZeroDivisors a

local notation "QIdeal" => (Ideal (𝓞 ℚ))⁰

/-- An arithmetic Frobenius in the integral closure over the base is also a Frobenius
on the absolute ring of integers. -/
private theorem btR_frob {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E]
    {v : HeightOneSpectrum (𝓞 K)} {τ : Gal(E/K)}
    (hτ : IsFrobeniusAbove τ v) :
    ∃ Q : Ideal (𝓞 E), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt Q := by
  obtain ⟨P, hP, hPv, hτP⟩ := hτ
  let j : 𝓞 E →+* integralClosure (𝓞 K) E :=
    (algebraMap (𝓞 E) E).codRestrict (integralClosure (𝓞 K) E) fun x ↦
      x.isIntegral_coe.tower_top
  have hunder : (P.comap j).under (𝓞 K) = P.under (𝓞 K) := by
    ext a
    exact Iff.rfl
  refine ⟨P.comap j, hP.comap j, ⟨hPv.over.trans hunder.symm⟩, fun x ↦ ?_⟩
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  exact hτP (j x)

/-- In a finite abelian subextension, prescribe a Frobenius away from the modulus. -/
private theorem btR_common_frob (I : QIdeal) (M : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ M] [IsAbelianGalois ℚ M] [NumberField M] (σ : Gal(Qbar/ℚ)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)), ¬ v.asIdeal ∣ I.val ∧
      ∃ (τ : Gal(Qbar/ℚ)) (Q : Ideal (𝓞 Qbar)), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
        (RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt Q ∧ σ⁻¹ * τ ∈ M.fixingSubgroup := by
  classical
  let T := {v : HeightOneSpectrum (𝓞 ℚ) | v.asIdeal ∣ I.val}
  have hT : T.Finite := Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨v, hv, hvT⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ M
    (ConjClasses.mk (AlgEquiv.restrictNormalHom M σ))).sdiff hT).nonempty
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAbove (Ω := Qbar) v
  obtain ⟨Q, hQ, hQv, hτQ⟩ := btR_frob hτ
  have hQ'M : (Q.under (𝓞 M)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_under (A := 𝓞 ℚ) (B := 𝓞 M) Q).symm⟩
  have hur : ∀ (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 ℚ) P := fun P _ _ ↦
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv P
  have hτM : IsArithFrobAt (𝓞 ℚ) (AlgEquiv.restrictNormalHom M τ) (Q.under (𝓞 M)) :=
    IsArithFrobAt.restrictNormal (M := M) hτQ
  have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur _ hτM
  have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom M τ) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom M σ) := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem hv
  have heq : AlgEquiv.restrictNormalHom M τ = AlgEquiv.restrictNormalHom M σ := by
    obtain ⟨γ, hγ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
    rw [← hγ, mul_comm' γ, mul_inv_cancel_right]
  have hker : σ⁻¹ * τ ∈ M.fixingSubgroup :=
    M.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).mp heq
  exact ⟨v, hvT, τ, Q, hQ, hQv, hτQ, hker⟩

/-- Choose one Frobenius agreeing with the automorphism on both the ray field and the
cyclotomic field. This avoids assuming a comparison of their reciprocity maps. -/
private theorem btR_action (I : QIdeal) {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val))
    (σ : Gal(Qbar/ℚ)) :
    ∃ a : QIdeal, (deligneRibetGaloisHom ℚ Qbar I AllR σ : DeligneRibet I AllR) =
      DeligneRibet.mk I AllR a ∧ σ ζ = ζ ^ Ideal.absNorm a.val := by
  classical
  let L := rayClassField ℚ Qbar I AllR
  let L' := IntermediateField.adjoin ℚ ({ζ} : Set Qbar)
  have : NeZero (Ideal.absNorm I.val) := ⟨btK_absNorm_ne_zero I⟩
  have : IsCyclotomicExtension {Ideal.absNorm I.val} ℚ L' :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ L := (rayClassField_spec ℚ Qbar I AllR).1
  have : FiniteDimensional ℚ L' := IsCyclotomicExtension.finiteDimensional {Ideal.absNorm I.val} ℚ _
  have : IsAbelianGalois ℚ L := (rayClassField_spec ℚ Qbar I AllR).2.1
  have : IsAbelianGalois ℚ L' := IsCyclotomicExtension.isAbelianGalois {Ideal.absNorm I.val} ℚ _
  let M : IntermediateField ℚ Qbar := L ⊔ L'
  have : FiniteDimensional ℚ M := inferInstanceAs (FiniteDimensional ℚ (↥(L ⊔ L') : Type))
  have : IsAbelianGalois ℚ M := inferInstanceAs (IsAbelianGalois ℚ (↥(L ⊔ L') : Type))
  have : NumberField M := NumberField.of_module_finite ℚ M
  obtain ⟨v, hvT, τ, Q, hQ, hQv, hτQ, hker⟩ := btR_common_frob I M σ
  have hs := (existsUnique_deligneRibetGaloisHom ℚ Qbar I AllR).exists.choose_spec
  have hfix : σ⁻¹ * τ ∈ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left hker
  have he : deligneRibetGaloisHom ℚ Qbar I AllR τ = deligneRibetGaloisHom ℚ Qbar I AllR σ :=
    (MonoidHom.eq_iff _).mpr (hs.1.symm ▸ hfix)
  refine ⟨primeIdeal v, by rw [← he]; exact hs.2 v hvT Q hQ hQv τ hτQ, ?_⟩
  have hζ : ζ ∈ M := (le_sup_right : L' ≤ M) (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have heζ : τ ζ = σ ζ := σ.symm_apply_eq.mp
    ((IntermediateField.mem_fixingSubgroup_iff M _).mp hker ζ hζ)
  have hn : (Ideal.absNorm I.val : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦ hvT
    (Ideal.dvd_iff_le.mpr ((btK_ideal_eq_span I.val).le.trans
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))))
  rw [← heζ]
  exact AlgHom.IsArithFrobAt.apply_eq_pow_absNorm_of_pow_eq_one hz.pow_eq_one v hn Q (σ := τ) hτQ

open Polynomial in
/-- An integral generator acted on by the norm powers generates an integral Λ-subring. -/
private theorem btR_power_order {E : Type} [CommRing E] [Algebra ℚ E] [Algebra (𝓞 ℚ) E]
    [IsScalarTower (𝓞 ℚ) ℚ E] (ψ : QIdeal →* (E →ₐ[ℚ] E))
    (x : E) (hx : IsIntegral (𝓞 ℚ) x) (hψ : ∀ a, ψ a x = x ^ Ideal.absNorm a.val) :
    IsIntegralLambdaSubring ℚ ψ (Algebra.adjoin (𝓞 ℚ) {x}) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  let f : Polynomial (𝓞 ℚ) →ₐ[𝓞 ℚ] E := aeval x
  let g := f.rangeRestrict
  have hX : g X = (⟨x, X, aeval_X x⟩ : f.range) := Subtype.ext (aeval_X x)
  have hmem (a : QIdeal) (y : f.range) : ψ a y.val ∈ f.range := by
    obtain ⟨p, hp⟩ := y.property
    rw [← hp]
    let φ := (ψ a).restrictScalars (𝓞 ℚ)
    have he : φ (aeval x p) = aeval (x ^ Ideal.absNorm a.val) p :=
      (aeval_algHom_apply φ x p).symm.trans (congrArg (fun z ↦ aeval z p) (hψ a))
    rw [show ψ a (f.toRingHom p) = aeval (x ^ Ideal.absNorm a.val) p from he]
    have hle : Algebra.adjoin (𝓞 ℚ) {x ^ Ideal.absNorm a.val} ≤ f.range := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact f.range.pow_mem (show x ∈ f.range from ⟨X, aeval_X x⟩) _
    exact hle (aeval_mem_adjoin_singleton (R := 𝓞 ℚ) (x := x ^ Ideal.absNorm a.val) (p := p))
  let φ (a : QIdeal) : f.range →ₐ[𝓞 ℚ] f.range :=
    (((ψ a).restrictScalars (𝓞 ℚ)).comp f.range.val).codRestrict f.range (hmem a)
  refine ⟨?_, ⟨{ toFun := φ, map_one' := ?_, map_mul' := ?_ }, ?_⟩, fun _ _ ↦ rfl⟩
  · rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact fun _ h ↦ adjoin_le_integralClosure hx h
  · exact AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_one ψ) (y : E))
  · exact fun a b ↦ AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_mul ψ a b) (y : E))
  · intro v y
    let J := v.asIdeal.map (algebraMap (𝓞 ℚ) f.range)
    let π := Ideal.Quotient.mk J
    obtain ⟨P, hP⟩ := btD_exists_powHom_quotient ℚ v (R := f.range ⧸ J) (by
      rw [show algebraMap (𝓞 ℚ) (f.range ⧸ J) = π.comp (algebraMap (𝓞 ℚ) f.range) from rfl,
        ← Ideal.map_map]
      exact Ideal.map_quotient_self J)
    have key : π.comp ((φ (primeIdeal v)).comp g).toRingHom = P.comp (π.comp g.toRingHom) := by
      apply Polynomial.ringHom_ext
      · intro r
        change π (φ (primeIdeal v) (g (C r))) = P (π (g (C r)))
        rw [hP, ← map_pow, show g (C r) = algebraMap (𝓞 ℚ) f.range r from g.commutes r,
          AlgHom.commutes, ← map_pow]
        apply Ideal.Quotient.eq.mpr
        rw [← map_sub]
        exact Ideal.mem_map_of_mem (algebraMap (𝓞 ℚ) f.range)
          (btD_sub_pow_absNorm_mem ℚ v r)
      · change π (φ (primeIdeal v) (g X)) = P (π (g X))
        rw [hP, ← map_pow, hX]
        exact congrArg π (Subtype.ext (hψ (primeIdeal v)))
    obtain ⟨p, rfl⟩ := f.rangeRestrict_surjective y
    have hp : π (φ (primeIdeal v) (g p)) = P (π (g p)) := DFunLike.congr_fun key p
    rw [hP, ← map_pow] at hp
    exact Ideal.Quotient.eq.mp hp

/-- The cyclotomic coordinate is integral in the Λ-sense, at every finite level. -/
private theorem btR_coordinate (I : QIdeal) (ζ : Qbarˣ)
    (hz : IsPrimitiveRoot (ζ : Qbar) (Ideal.absNorm I.val)) :
    ∃ f : IntegralRayClassAlgebra ℚ Qbar I AllR,
      ∀ a : QIdeal, f.toGeneric.toFun (DeligneRibet.mk I AllR a) =
        (ζ : Qbar) ^ Ideal.absNorm a.val := by
  let g (x : DeligneRibet I AllR) : Qbar :=
    (ζ : Qbar) ^ Ideal.absNorm (DeligneRibet.mk_surjective I AllR x).choose.val
  have hg (a : QIdeal) : g (DeligneRibet.mk I AllR a) =
        (ζ : Qbar) ^ Ideal.absNorm a.val := by
    have h := DeligneRibet.mk_surjective I AllR (DeligneRibet.mk I AllR a)
    have hc := btG_absNorm_sub_mem ((DeligneRibet.mk_eq_mk_iff I AllR _ _).mp h.choose_spec)
    rw [btK_ideal_eq_span I.val] at hc
    have hz' : ζ ^ Ideal.absNorm I.val = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one, hz.pow_eq_one])
    exact congrArg Units.val (btG_pow_eq_pow hz' hc)
  have he (σ : Gal(Qbar/ℚ)) (x : DeligneRibet I AllR) :
      g ((deligneRibetGaloisHom ℚ Qbar I AllR σ : DeligneRibet I AllR) * x) = σ (g x) := by
    obtain ⟨a, ha, hσ⟩ := btR_action I hz σ
    obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective I AllR x
    rw [ha, ← map_mul, hg, hg, Submonoid.coe_mul, map_mul, pow_mul, map_pow, hσ]
  let f : GenericRayClassAlgebra ℚ Qbar I AllR := (⟨g, he⟩ : genericRayClassSubalgebra ℚ Qbar I AllR)
  have hpow (a : QIdeal) : genericRayClassPsi ℚ Qbar I AllR a f = f ^ Ideal.absNorm a.val := by
    refine Subtype.ext (funext fun x ↦ ?_)
    obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective I AllR x
    change g (DeligneRibet.mk I AllR a * DeligneRibet.mk I AllR b) =
      g (DeligneRibet.mk I AllR b) ^ Ideal.absNorm a.val
    rw [← map_mul, hg, hg, Submonoid.coe_mul, map_mul, mul_comm, pow_mul]
  have hi : IsIntegral (𝓞 ℚ) f := by
    have h1 : f ^ Ideal.absNorm I.val = 1 := by
      refine Subtype.ext (funext fun x ↦ ?_)
      obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective I AllR x
      change g (DeligneRibet.mk I AllR b) ^ Ideal.absNorm I.val = 1
      rw [hg, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    exact IsIntegral.of_pow (Nat.pos_of_ne_zero (btK_absNorm_ne_zero I))
      (by rw [h1]; exact isIntegral_one)
  have hle := (integralRayClassOrder_spec ℚ Qbar I AllR).2.2 _ (btR_power_order _ f hi hpow)
  exact ⟨(⟨f, hle (Algebra.subset_adjoin rfl)⟩ : integralRayClassOrder ℚ Qbar I AllR), hg⟩

/-- Compatible roots give a single element of the inverse limit. -/
private theorem btR_limit :
    ∃ x : RayClassInverseLimit ℚ Qbar AllR, ∀ I : QIdeal,
      ∃ ζ : Qbar, IsPrimitiveRoot ζ (Ideal.absNorm I.val) ∧
        ∀ a : QIdeal, (x.toFamily I).toGeneric.toFun (DeligneRibet.mk I AllR a) =
          ζ ^ Ideal.absNorm a.val := by
  obtain ⟨z, hz, hcomp⟩ := btK_exists_roots
  choose f hf using fun I : QIdeal ↦ btR_coordinate I _ (hz _ (btK_absNorm_ne_zero I))
  have h (I J : QIdeal) (hIJ : I.val ∣ J.val) :
      integralRayClassTransition ℚ Qbar hIJ AllR (f J) = f I := by
    let D := idealDiv J I hIJ
    have hn : Ideal.absNorm J.val = Ideal.absNorm I.val * Ideal.absNorm D.val :=
      (congrArg (fun a : QIdeal ↦ Ideal.absNorm a.val) (mul_idealDiv J I hIJ).symm).trans
        (map_mul Ideal.absNorm _ _)
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I AllR x
    change (f J).toGeneric.toFun (deligneRibetMulMap ℚ hIJ AllR (DeligneRibet.mk I AllR a)) =
      (f I).toGeneric.toFun (DeligneRibet.mk I AllR a)
    rw [deligneRibetMulMap_mk, hf, hf, Submonoid.coe_mul, map_mul, pow_mul, hn,
      ← Units.val_pow_eq_pow_val, hcomp _ _ (btK_absNorm_ne_zero I) (btK_absNorm_ne_zero D)]
  exact ⟨(⟨f, h⟩ : rayClassInverseLimitSubalgebra ℚ Qbar AllR),
    fun I ↦ ⟨_, hz _ (btK_absNorm_ne_zero I), hf I⟩⟩

private theorem btR_degree (I : QIdeal) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    Module.finrank ℚ (rayClassField ℚ Qbar I AllR) = 2 := by
  obtain ⟨-, -, -, -, -, h⟩ := rayDeltaRationalWitness I hI
  exact (rayClassField_finrank_eq_card ℚ Qbar I AllR).trans h

private theorem btR_nontrivial (I : QIdeal) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    ∃ σ, deligneRibetGaloisHom ℚ Qbar I AllR σ ≠ 1 := by
  by_contra! h
  have he : (rayClassField ℚ Qbar I AllR).fixingSubgroup = ⊤ := by
    rw [← (existsUnique_deligneRibetGaloisHom ℚ Qbar I AllR).exists.choose_spec.1]
    exact top_unique fun σ _ ↦ h σ
  have hd := btR_degree I hI
  rw [IntermediateField.fixingSubgroup_eq_top_iff.mp he, IntermediateField.finrank_bot] at hd
  exact absurd hd (by decide)

private theorem btR_three_norm (I : QIdeal) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    Ideal.absNorm I.val = 3 := by
  rw [hI]
  exact btK_absNorm_span 3

private theorem btR_psi_apply (I a : QIdeal) (x : IntegralRayClassAlgebra ℚ Qbar I AllR)
    (b : DeligneRibet I AllR) :
    ((integralRayClassLambda ℚ Qbar I AllR).psi a x).toGeneric.toFun b =
      x.toGeneric.toFun (DeligneRibet.mk I AllR a * b) := by
  have h : ((integralRayClassLambda ℚ Qbar I AllR).psi a x).toGeneric =
      genericRayClassPsi ℚ Qbar I AllR a x.toGeneric :=
    (integralRayClassOrder_spec ℚ Qbar I AllR).1.2.choose_spec a x
  rw [h]
  rfl

end RationalCoordinates

section LevelThreeHelpers

open LaurentPolynomial (C T)

/-- Ring homomorphisms out of `𝓞 ℚ` are unique. -/
private theorem btH_ringHom_ext {R : Type*} [NonAssocSemiring R] (f g : 𝓞 ℚ →+* R) : f = g := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  exact RingHom.congr_fun ((f.comp Rat.ringOfIntegersEquiv.symm.toRingHom).ext_int
    (g.comp Rat.ringOfIntegersEquiv.symm.toRingHom)) n

private theorem btH_appTop_bijective {X Y : Scheme} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.appTop.hom := by
  have : IsIso f.appTop := Scheme.Γ_map_op f ▸ inferInstanceAs (IsIso (Scheme.Γ.map f.op))
  exact ConcreteCategory.bijective_of_isIso f.appTop

private theorem btH_subscheme {B : Type u} [CommRing B] (J : Ideal B)
    (K : (Spec (CommRingCat.of B)).IdealSheafData) (hK : K = (btE_quot J).ker) :
    let r := ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ K.subschemeι.appTop).hom
    Function.Surjective r ∧ ∀ b, r b = 0 ↔ b ∈ J := by
  subst hK
  intro r
  have ht : (btE_quot J).toImage ≫ (btE_quot J).ker.subschemeι = btE_quot J :=
    (btE_quot J).toImage_imageι
  have hbij : Function.Bijective ((btE_quot J).toImage).appTop.hom :=
    btH_appTop_bijective _
  have h1 (b : B) : ((btE_quot J).toImage).appTop.hom (r b) =
      (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ J))).inv.hom (Ideal.Quotient.mk J b) := by
    have h2 : (btE_quot J).ker.subschemeι.appTop ≫ ((btE_quot J).toImage).appTop =
        (btE_quot J).appTop := by
      rw [← Scheme.Hom.comp_appTop, ht]
    refine (congrArg (fun g ↦ g.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b)) h2).trans ?_
    exact (congrArg (fun g ↦ g.hom b) (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Ideal.Quotient.mk J)))).symm
  have hinv : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ J))).inv.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of (B ⧸ J))).symm.commRingCatIsoToRingEquiv.bijective
  constructor
  · intro y
    obtain ⟨q, hq⟩ := hinv.2 (((btE_quot J).toImage).appTop.hom y)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨b, hbij.1 ((h1 b).trans hq)⟩
  · intro b
    rw [← map_eq_zero_iff _ hbij.1, h1, map_eq_zero_iff _ hinv.1, Ideal.Quotient.eq_zero_iff_mem]

/-- Functions on the periodic locus as a quotient of the Laurent polynomials. -/
private theorem btH_exists_res (I : (Ideal (𝓞 ℚ))⁰)
    (J : Ideal (LaurentPolynomial (𝓞 ℚ)))
    (he : periodicIdealSheaf ℚ (btD_gm ℚ).lambda I Set.univ = (btE_quot J).ker) :
    letI : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
    ∃ r : LaurentPolynomial (𝓞 ℚ) →+* PeriodicRing ℚ (btD_gm ℚ).lambda I Set.univ,
      r = ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv ≫
        (periodicLocusι ℚ (btD_gm ℚ).lambda I Set.univ).appTop).hom ∧
      Function.Surjective r ∧ (∀ b, r b = 0 ↔ b ∈ J) ∧
      ∀ (a : (Ideal (𝓞 ℚ))⁰) (b : LaurentPolynomial (𝓞 ℚ)),
        periodicRingPsi ℚ (btD_gm ℚ).lambda I Set.univ a (r b) =
          r (btD_gmPow (𝓞 ℚ) (Ideal.absNorm a.val) b) := by
  let : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
  obtain ⟨h1, h2⟩ := btH_subscheme J _ he
  refine ⟨_, rfl, h1, h2, fun a b ↦ ?_⟩
  have h3 := periodicLocusPsi_comp_ι ℚ (btD_gm ℚ).lambda I Set.univ a
  have h4 : (periodicLocusι ℚ (btD_gm ℚ).lambda I Set.univ).appTop ≫
      (periodicLocusPsi ℚ (btD_gm ℚ).lambda I Set.univ a).appTop =
      (Spec.map (CommRingCat.ofHom
        (btD_gmPow (𝓞 ℚ) (Ideal.absNorm a.val)).toRingHom)).appTop ≫
        (periodicLocusι ℚ (btD_gm ℚ).lambda I Set.univ).appTop := by
    rw [← Scheme.Hom.comp_appTop, h3]
    exact Scheme.Hom.comp_appTop _ _
  refine (congrArg (fun g ↦ g.hom
    ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv.hom b)) h4).trans ?_
  exact congrArg (periodicLocusι ℚ (btD_gm ℚ).lambda I Set.univ).appTop.hom
    (congrArg (fun g ↦ g.hom b) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (btD_gmPow (𝓞 ℚ) (Ideal.absNorm a.val)).toRingHom))).symm

private theorem btH_algEquiv {R R' : Type*} [CommRing R] [CommRing R'] [Algebra (𝓞 ℚ) R]
    [Algebra (𝓞 ℚ) R'] (e : R ≃+* R') : ∃ e' : R ≃ₐ[𝓞 ℚ] R', ∀ x, e' x = e x :=
  ⟨AlgEquiv.ofCommutes e fun a ↦ RingHom.congr_fun
    (btH_ringHom_ext (e.toRingHom.comp (algebraMap (𝓞 ℚ) R)) (algebraMap (𝓞 ℚ) R')) a,
    fun _ ↦ rfl⟩

/-- Two quotients of one ring with the same kernel are isomorphic. -/
private theorem btH_quotEquiv {G R R' : Type*} [CommRing G] [CommRing R] [CommRing R']
    (r : G →+* R) (s : G →+* R') (hr : Function.Surjective r) (hs : Function.Surjective s)
    (h : ∀ g, r g = 0 ↔ s g = 0) : ∃ e : R ≃+* R', ∀ g, e (r g) = s g := by
  have hk : RingHom.ker r = RingHom.ker s := Ideal.ext h
  refine ⟨(RingHom.quotientKerEquivOfSurjective hr).symm.trans
    ((Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective hs)), fun g ↦ ?_⟩
  have h1 : (RingHom.quotientKerEquivOfSurjective hr).symm (r g) = Ideal.Quotient.mk _ g :=
    (RingEquiv.symm_apply_eq _).mpr rfl
  rw [RingEquiv.trans_apply, h1]
  rfl

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

private theorem btH_eval_T (u : Ωˣ) (k : ℤ) : btG_eval u (T k) = ((u ^ k : Ωˣ) : Ω) := by
  have h := btG_eval_C_mul_T u 1 k
  rwa [map_one, one_mul, map_one, map_one, one_mul] at h

private theorem btH_point_injective : Function.Injective (btG_point (Ω := Ω)) := by
  intro u u' h
  have h1 := Spec.map_injective (congrArg Subtype.val h)
  have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom h1) (T 1)
  have h3 : btG_eval u (T 1) = btG_eval u' (T 1) := h2
  rw [btH_eval_T, btH_eval_T, zpow_one, zpow_one] at h3
  exact Units.ext h3

/-- A map from the Laurent ring to a field is evaluation at the image of T. -/
private theorem btH_point_eval (g : CommRingCat.of (LaurentPolynomial (𝓞 ℚ)) ⟶ CommRingCat.of Ω) :
    ∃ u : Ωˣ, (∀ k : ℤ, g.hom (T k) = ((u ^ k : Ωˣ) : Ω)) ∧ btG_eval u = g.hom := by
  have hmul : ∀ a b : ℤ, g.hom (T a) * g.hom (T b) = g.hom (T (a + b)) := by
    intro a b
    rw [← map_mul, ← LaurentPolynomial.T_add]
  let u : Ωˣ := ⟨g.hom (T 1), g.hom (T (-1)),
    by rw [hmul, show (1 : ℤ) + -1 = 0 from by ring, LaurentPolynomial.T_zero, map_one],
    by rw [hmul, show (-1 : ℤ) + 1 = 0 from by ring, LaurentPolynomial.T_zero, map_one]⟩
  have hT : ∀ k : ℤ, g.hom (T k) = ((u ^ k : Ωˣ) : Ω) := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, LaurentPolynomial.T_zero, map_one]
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ← ih]
      exact (hmul (n : ℤ) 1).symm
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ← ih, sub_eq_add_neg (-(n : ℤ)) 1]
      exact (hmul (-(n : ℤ)) (-1)).symm
  have hu : btG_eval u = g.hom := by
    have hC : (btG_eval u).comp LaurentPolynomial.C = g.hom.comp LaurentPolynomial.C :=
      btH_ringHom_ext _ _
    refine btD_laurent_ringHom_ext (R := 𝓞 ℚ) fun a k ↦ ?_
    have h5 := btG_eval_C_mul_T u a 0
    rw [LaurentPolynomial.T_zero, mul_one, zpow_zero, Units.val_one, mul_one] at h5
    have hCa : algebraMap ℚ Ω (algebraMap (𝓞 ℚ) ℚ a) = g.hom (C a) :=
      h5.symm.trans (RingHom.congr_fun hC a)
    rw [btG_eval_C_mul_T, map_mul, ← hT k, hCa]
  exact ⟨u, hT, hu⟩

private theorem btH_periodic_points (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (he : periodicIdealSheaf ℚ (btD_gm ℚ).lambda I Set.univ = (btE_quot btE_J).ker) :
    periodicGeomPoints ℚ Ω (btD_gm ℚ).lambda I Set.univ = btG_point '' {u : Ωˣ | u ^ 3 = 1} := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy⟩
    obtain ⟨r, hr, -, hr0, -⟩ := btH_exists_res I btE_J he
    let g : CommRingCat.of (LaurentPolynomial (𝓞 ℚ)) ⟶ CommRingCat.of Ω := Spec.preimage x.val
    have hg : Spec.map g = x.val := Spec.map_preimage _
    have h1 : g.hom (T 3 - 1) = 0 := by
      have h2 : g = (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv ≫
          (Spec.map g).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom := by
        rw [Iso.eq_inv_comp]
        exact (Scheme.ΓSpecIso_naturality g).symm
      have h3 : (Spec.map g).appTop =
          (periodicLocusι ℚ (btD_gm ℚ).lambda I Set.univ).appTop ≫ y.val.appTop := by
        rw [hg, ← hy]
        exact Scheme.Hom.comp_appTop _ _
      rw [h3] at h2
      have h4 : r (T 3 - 1) = 0 := (hr0 _).mpr (Ideal.mem_span_singleton_self _)
      rw [hr] at h4
      refine (congrArg (fun k ↦ k.hom (T 3 - 1)) h2).trans ?_
      refine (congrArg (fun z ↦ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom
        (y.val.appTop.hom z)) h4).trans ?_
      exact (congrArg (fun z ↦ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom z)
        (map_zero y.val.appTop.hom)).trans (map_zero _)
    obtain ⟨u, hT, hu⟩ := btH_point_eval g
    refine ⟨u, ?_, Subtype.ext ?_⟩
    · rw [map_sub, map_one, sub_eq_zero] at h1
      have h7 : u ^ (3 : ℤ) = 1 := Units.ext ((hT 3).symm.trans h1)
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from by norm_num, zpow_natCast] at h7
      exact h7
    · refine Eq.trans ?_ hg
      exact congrArg Spec.map (CommRingCat.hom_ext hu)
  · rintro _ ⟨u, hu, rfl⟩
    exact btG_point_mem hu I (by rw [hI, Nat.cast_ofNat])

/-- The residue field embedding of a point with values in a subfield lands in the subfield. -/
private theorem btH_residue_range {B : Type} [CommRing B] (f : B →+* Ω)
    (K : IntermediateField ℚ Ω) (h : ∀ b, f b ∈ K) :
    Set.range (Scheme.SpecToEquivOfField Ω (Spec (CommRingCat.of B))
      (Spec.map (CommRingCat.ofHom f))).2.hom ⊆ K := by
  let X := Spec (CommRingCat.of B)
  let f' : B →+* K := f.codRestrict K h
  let x' := Scheme.SpecToEquivOfField K X (Spec.map (CommRingCat.ofHom f'))
  have h1 : Spec.map x'.2 ≫ X.fromSpecResidueField x'.1 = Spec.map (CommRingCat.ofHom f') :=
    (Scheme.SpecToEquivOfField K X).symm_apply_apply _
  let i : CommRingCat.of K ⟶ CommRingCat.of Ω := CommRingCat.ofHom (algebraMap K Ω)
  have h2 : Spec.map (CommRingCat.ofHom f) =
      (Scheme.SpecToEquivOfField Ω X).symm ⟨x'.1, x'.2 ≫ i⟩ := by
    change _ = Spec.map (x'.2 ≫ i) ≫ X.fromSpecResidueField x'.1
    rw [Spec.map_comp, Category.assoc, h1, ← Spec.map_comp]
    rfl
  rw [h2, Equiv.apply_symm_apply]
  rintro _ ⟨z, rfl⟩
  exact (x'.2.hom z).property

private theorem btH_periodicFieldAt (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)})
    (he : periodicIdealSheaf ℚ (btD_gm ℚ).lambda I Set.univ = (btE_quot btE_J).ker)
    {z : Ωˣ} (hz : IsPrimitiveRoot (z : Ω) 3) :
    periodicFieldAt ℚ Ω (btD_gm ℚ).lambda I Set.univ = IntermediateField.adjoin ℚ {(z : Ω)} := by
  have hz3 : z ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one)
  rw [periodicFieldAt, btH_periodic_points I hI he]
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨u, hu, rfl⟩
    refine IntermediateField.adjoin_le_iff.mpr ?_
    refine btH_residue_range (btG_eval u) _ fun b ↦ ?_
    have hzK := IntermediateField.mem_adjoin_simple_self ℚ (z : Ω)
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := (u : Ω))
      (by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one])
    have huK : (u : Ω) ∈ IntermediateField.adjoin ℚ {(z : Ω)} := hi ▸ pow_mem hzK i
    induction b using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | C_mul_T n a =>
      rw [btG_eval_C_mul_T, Units.val_zpow_eq_zpow_val]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (zpow_mem huK n)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have h1 : (z : Ω) ∈ geomPointField ℚ (btG_point z) := by
      refine IntermediateField.subset_adjoin ℚ _ ?_
      have h := btG_mem_range_residue (btG_eval z) (T 1)
      rw [btH_eval_T, zpow_one] at h
      exact h
    exact le_iSup₂ (f := fun (x : GeomPoint ℚ Ω (btD_gm ℚ).scheme)
      (_ : x ∈ btG_point '' {u : Ωˣ | u ^ 3 = 1}) ↦ geomPointField ℚ x)
      (btG_point z) ⟨z, hz3, rfl⟩ h1

end LevelThreeHelpers

section RationalOrder

local notation "Qbar" => AlgebraicClosure ℚ
local notation "AllR" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})
local notation "QIdeal" => (Ideal (𝓞 ℚ))⁰
local notation "DR" I:arg => DeligneRibet I AllR
local notation "Ray" I:arg => IntegralRayClassAlgebra ℚ Qbar I AllR

variable {I : QIdeal}

private def btC_eval (i : DR I) : Ray I →+* Qbar where
  toFun f := f.toGeneric.toFun i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem btC_integral (i : DR I) (f : Ray I) : IsIntegral ℤ (btC_eval i f) := by
  let ev : GenericRayClassAlgebra ℚ Qbar I AllR →+* Qbar :=
    { toFun := fun g ↦ g.toFun i
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact IsIntegral.map_of_comp_eq Rat.ringOfIntegersEquiv.toRingHom ev (btH_ringHom_ext _ _)
    ((integralRayClassOrder_spec ℚ Qbar I AllR).1.1 f.toGeneric f.property)

/-- The nonzero ideal generated by a positive integer. -/
private def btK_idl (n : ℕ) (hn : n ≠ 0) : (Ideal (𝓞 ℚ))⁰ :=
  ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_iff_ne_zero.mpr (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hn)⟩

/-- Over `ℚ` with the real place, ideals prime to the level with congruent norms are related. -/
private theorem btK_rel_of_congr (I a b : (Ideal (𝓞 ℚ))⁰) (hb : IsCoprime b.val I.val)
    (h : (Ideal.absNorm a.val : 𝓞 ℚ) - (Ideal.absNorm b.val : 𝓞 ℚ) ∈ I.val) :
    DeligneRibetRel I Set.univ a b := by
  have ha' := btK_ideal_eq_span a.val
  have hb' := btK_ideal_eq_span b.val
  have hbu : IsUnit (Ideal.Quotient.mk I.val (Ideal.absNorm b.val : 𝓞 ℚ)) := by
    rw [hb', Ideal.isCoprime_iff_exists] at hb
    obtain ⟨x, hx, y, hy, hxy⟩ := hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ c) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq]
    have : (Ideal.absNorm b.val : 𝓞 ℚ) * c - 1 = -y := by rw [← hxy]; ring
    rw [this]
    exact neg_mem hy
  have ha : IsCoprime a.val I.val := by
    have hau : IsUnit (Ideal.Quotient.mk I.val (Ideal.absNorm a.val : 𝓞 ℚ)) := by
      rwa [Ideal.Quotient.eq.mpr h]
    obtain ⟨c', hc'⟩ := hau.exists_right_inv
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq] at hc'
    rw [ha', Ideal.isCoprime_iff_exists]
    exact ⟨_, Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self _), _, neg_mem hc', by ring⟩
  refine ⟨1, I, a, b, ?_, ?_, (one_mul _).symm, (one_mul _).symm, (one_mul _).symm, ?_⟩
  · exact (Ideal.isCoprime_iff_sup_eq.mp ha).symm ▸ Ideal.one_eq_top
  · exact (Ideal.isCoprime_iff_sup_eq.mp hb).symm ▸ Ideal.one_eq_top
  have ha0 : (Ideal.absNorm a.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (btK_absNorm_ne_zero a)
  have hb0 : (Ideal.absNorm b.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (btK_absNorm_ne_zero b)
  have hpr (c : (Ideal (𝓞 ℚ))⁰) (hc : (Ideal.absNorm c.val : ℚ) ≠ 0) :
      toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 _ hc) = FractionalIdeal.mk0 ℚ c := by
    rw [toPrincipalIdeal_eq_iff, Units.val_mk0, FractionalIdeal.coe_mk0]
    have h1 := FractionalIdeal.coeIdeal_span_singleton (S := (𝓞 ℚ)⁰) (P := ℚ)
      (Ideal.absNorm c.val : 𝓞 ℚ)
    rw [← btK_ideal_eq_span c.val, map_natCast] at h1
    exact h1.symm
  refine ⟨Units.mk0 _ ha0 / Units.mk0 _ hb0, ?_, fun τ _ ↦ ?_, (Ideal.absNorm a.val : 𝓞 ℚ),
    (Ideal.absNorm b.val : 𝓞 ℚ), Nat.cast_ne_zero.mpr (btK_absNorm_ne_zero b), hbu, ?_, h⟩
  · rw [map_div, hpr, hpr]
  · rw [eq_ratCast, Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, Rat.cast_pos]
    exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (btK_absNorm_ne_zero a)))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (btK_absNorm_ne_zero b)))
  · rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0]
    change algebraMap (𝓞 ℚ) ℚ _ = _ / _ * algebraMap (𝓞 ℚ) ℚ _
    rw [map_natCast, map_natCast, div_mul_cancel₀ _ hb0]

/-- Cancel the common ideal divisor of the level and the norm class, then use the
coprime ray relation. This also treats nonunits of the Deligne–Ribet monoid. -/
private theorem btR_mk_eq_of_modEq (I a b : QIdeal)
    (h : Ideal.absNorm a.val ≡ Ideal.absNorm b.val [MOD Ideal.absNorm I.val]) :
    DeligneRibet.mk I AllR a = DeligneRibet.mk I AllR b := by
  let D : QIdeal := ⟨b.val ⊔ I.val, mem_nonZeroDivisors_iff_ne_zero.mpr (fun he ↦
    nonZeroDivisors.coe_ne_zero b (le_bot_iff.mp (le_sup_left.trans_eq he)))⟩
  have hD : D.val = b.val ⊔ I.val := rfl
  have hmem : (Ideal.absNorm a.val : 𝓞 ℚ) - Ideal.absNorm b.val ∈ I.val := by
    rw [btK_ideal_eq_span I.val, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv,
      map_sub, map_natCast, map_natCast, map_natCast]
    exact Nat.modEq_iff_dvd.mp h.symm
  have hDa : D.val ∣ a.val := by
    rw [Ideal.dvd_iff_le, btK_ideal_eq_span a.val, Ideal.span_singleton_le_iff_mem]
    exact sub_add_cancel (Ideal.absNorm a.val : 𝓞 ℚ) (Ideal.absNorm b.val : 𝓞 ℚ) ▸
      D.val.add_mem ((le_sup_right : I.val ≤ D.val) hmem)
        ((le_sup_left : b.val ≤ D.val) (Ideal.absNorm_mem b.val))
  obtain ⟨A, ha⟩ := (existsUnique_idealDiv a D hDa).exists
  obtain ⟨B, hb⟩ := (existsUnique_idealDiv b D (Ideal.dvd_iff_le.mpr le_sup_left)).exists
  obtain ⟨J, hi⟩ := (existsUnique_idealDiv I D (Ideal.dvd_iff_le.mpr le_sup_right)).exists
  clear_value D
  subst a b I
  have hcop : IsCoprime B.val J.val := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Ideal.mul_sup] at hD
    exact Ideal.isCoprime_iff_sup_eq.mpr (mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero D)
      (hD.symm.trans (Ideal.mul_top _).symm))
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, map_mul] at h
  have hc := Nat.ModEq.mul_left_cancel' (btK_absNorm_ne_zero D) h
  have hJ : (Ideal.absNorm A.val : 𝓞 ℚ) - Ideal.absNorm B.val ∈ J.val := by
    rw [btK_ideal_eq_span J.val, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv,
      map_sub, map_natCast, map_natCast, map_natCast]
    exact Nat.modEq_iff_dvd.mp hc.symm
  have ht := deligneRibetRel_mul_cofactor ℚ (I := J) (I' := D * J)
    (show J.val ∣ (D * J).val from dvd_mul_left _ _) AllR (btK_rel_of_congr J A B hcop hJ)
  have hd : idealDiv (D * J) J (show J.val ∣ (D * J).val from dvd_mul_left _ _) = D :=
    (existsUnique_idealDiv (D * J) J (dvd_mul_left J.val D.val)).unique
      (mul_idealDiv (D * J) J (dvd_mul_left J.val D.val)) (mul_comm J D)
  rw [hd] at ht
  exact (DeligneRibet.mk_eq_mk_iff ..).mpr ht

/-- The cyclotomic coordinate separates all the Deligne–Ribet classes. -/
private theorem btR_separates {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val) :
    Function.Injective (fun i : DR I ↦ btC_eval i x) := by
  intro i j
  obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I AllR i
  obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective I AllR j
  intro h
  have ht := (hx a).symm.trans (h.trans (hx b))
  have hf : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.pos_of_ne_zero (btK_absNorm_ne_zero I), hz.pow_eq_one⟩
  apply btR_mk_eq_of_modEq
  exact hz.eq_orderOf.symm ▸ hf.pow_eq_pow_iff_modEq.mp ht

/-- If the values at exponents 1 through m − 1 vanish, the value at m is divisible
by every prime power dividing m. For m = pa, apply the induction hypothesis at a to
the integral element (ψₚ(f) − fᵖ)/p, which vanishes below a. -/
private theorem btR_div_prime_pow (i : ℕ → DR I)
    (hi : ∀ (p : ℕ) (hp : p.Prime) (a : ℕ), 0 < a →
      DeligneRibet.mk I AllR (btK_idl p hp.ne_zero) * i a = i (p * a))
    (p : ℕ) (hp : p.Prime) (k m : ℕ) (hm : 0 < m) (hk : p ^ k ∣ m) (f : Ray I)
    (hf : ∀ a, 0 < a → a < m → btC_eval (i a) f = 0) :
    IsIntegral ℤ (btC_eval (i m) f / ((p : Qbar) ^ k)) := by
  induction k generalizing m f with
  | zero => rw [pow_zero, div_one]; exact btC_integral _ _
  | succ k ih =>
    rw [pow_succ'] at hk
    obtain ⟨a, rfl⟩ := dvd_trans (dvd_mul_right _ _) hk
    have ha := Nat.pos_of_mul_pos_left hm
    have hlt := lt_mul_of_one_lt_left ha hp.one_lt
    have hN : Ideal.absNorm (btK_idl p hp.ne_zero).val = p := btK_absNorm_span p
    let v : HeightOneSpectrum (𝓞 ℚ) := ⟨(btK_idl p hp.ne_zero).val,
      Ideal.isPrime_of_irreducible_absNorm (by rw [hN]; exact hp),
      nonZeroDivisors.coe_ne_zero (btK_idl p hp.ne_zero)⟩
    have h := (integralRayClassLambda ℚ Qbar I AllR).frobenius v f
    rw [show Ideal.absNorm v.asIdeal = p from hN,
      show v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} from rfl, Ideal.map_span, Set.image_singleton,
      map_natCast, Ideal.mem_span_singleton] at h
    obtain ⟨g, hg⟩ := h
    have he (b : ℕ) (hb : 0 < b) (hle : b ≤ a) :
        btC_eval (i (p * b)) f = (p : Qbar) * btC_eval (i b) g := by
      have H := congrArg (btC_eval (i b)) hg
      rw [map_sub, map_pow, map_mul, map_natCast, hf _ hb (hle.trans_lt hlt),
        zero_pow hp.ne_zero, sub_zero] at H
      rw [← hi p hp b hb]
      exact (btR_psi_apply I (primeIdeal v) f (i b)).symm.trans H
    have hp0 : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [he a ha le_rfl, pow_succ', mul_div_mul_left _ _ hp0]
    apply ih a ha (Nat.dvd_of_mul_dvd_mul_left hp.pos hk) g
    intro b hb hba
    exact (mul_eq_zero.mp ((he b hb hba.le).symm.trans
      (hf _ (Nat.mul_pos hp.pos hb) (Nat.mul_lt_mul_of_pos_left hba hp.pos)))).resolve_left hp0

/-- Combine the prime power divisibilities by Bézout. -/
private theorem btR_integral_div (z : Qbar) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ m → IsIntegral ℤ (z / (p : Qbar) ^ k)) :
    IsIntegral ℤ (z / (m : Qbar)) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact (hm rfl).elim
  | prime_pow p k hp => rw [Nat.cast_pow]; exact h p k hp dvd_rfl
  | coprime a b ha hb hab ih jh =>
    obtain ⟨u, v, huv⟩ := hab.isCoprime
    have hu := ih (by omega) (fun p k hp hd ↦ h p k hp (dvd_mul_of_dvd_left hd _))
    have hv := jh (by omega) (fun p k hp hd ↦ h p k hp (dvd_mul_of_dvd_right hd _))
    have he : (u : Qbar) * a + v * b = 1 := by exact_mod_cast huv
    have ha' : (a : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb' : (b : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have H : z / ((a * b : ℕ) : Qbar) = u * (z / b) + v * (z / a) := by
      rw [Nat.cast_mul]
      field_simp
      linear_combination -z * he
    rw [H]
    exact ((isIntegral_intCast u).mul hv).add ((isIntegral_intCast v).mul hu)

open Polynomial

/-- An algebraic integer fixed by the stabilizer of a primitive root belongs to
the ring of integers of the cyclotomic field, hence is an integral polynomial in the root. -/
private theorem btR_cyclotomic_descent {d : ℕ} (hd : 0 < d) {u z : Qbar} (hu : IsPrimitiveRoot u d)
    (hi : IsIntegral ℤ z) (hf : ∀ σ : Gal(Qbar/ℚ), σ u = u → σ z = z) :
    ∃ P : ℤ[X], aeval u P = z := by
  let K := IntermediateField.adjoin ℚ ({u} : Set Qbar)
  have hK : z ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    exact fun σ hσ ↦ hf σ ((IntermediateField.mem_fixingSubgroup_iff K σ).mp hσ u
      (IntermediateField.mem_adjoin_simple_self ℚ u))
  have : NeZero d := ⟨hd.ne'⟩
  have : IsCyclotomicExtension {d} ℚ K := hu.intermediateField_adjoin_isCyclotomicExtension ℚ
  let v : K := ⟨u, IntermediateField.mem_adjoin_simple_self ℚ u⟩
  let w : K := ⟨z, hK⟩
  let j := K.val.restrictScalars ℤ
  have hv : IsPrimitiveRoot v d := IsPrimitiveRoot.of_map_of_injective (f := j) hu K.val.injective
  have hw : IsIntegral ℤ w := (isIntegral_algHom_iff j K.val.injective).mp hi
  obtain ⟨r, hr⟩ :=
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hv).isIntegral_iff.mp hw
  have hmem : w ∈ Algebra.adjoin ℤ {v} := hr ▸ r.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, (aeval_algHom_apply j v P).trans (congrArg j hP)⟩

/-- The action on a separating coordinate determines the action on every value. -/
private theorem btR_orbit (x f : Ray I) (hi : Function.Injective (fun i : DR I ↦ btC_eval i x))
    {i j : DR I} (σ : Gal(Qbar/ℚ)) (he : σ (btC_eval i x) = btC_eval j x) :
    σ (btC_eval i f) = btC_eval j f := by
  have h : (deligneRibetGaloisHom ℚ Qbar I AllR σ : DR I) * i = j :=
    hi ((x.toGeneric.property σ i).trans he)
  exact (f.toGeneric.property σ i).symm.trans (congrArg (fun t ↦ btC_eval t f) h)

/-- For N = md, interpolate at the primitive d-th roots. The sum of the first m
powers of Xᵈ takes value m there and vanishes on roots of order greater than d.
Galois equivariance propagates the interpolation from one primitive root to the others. -/
private theorem btR_interpolation_step {N d m : ℕ} (hN : 0 < N) (hm : N = m * d)
    (x f : Ray I) (hx : ∀ i, btC_eval i x ^ N = 1)
    (hin : Function.Injective (fun i : DR I ↦ btC_eval i x))
    (j : DR I) (hj : IsPrimitiveRoot (btC_eval j x) d)
    (hint : IsIntegral ℤ (btC_eval j f / m))
    (hf : ∀ i, d < orderOf (btC_eval i x) → btC_eval i f = 0) :
    ∃ y ∈ Algebra.adjoin ℤ {x}, ∀ i, d ≤ orderOf (btC_eval i x) → btC_eval i (f - y) = 0 := by
  have hd : 0 < d := Nat.pos_of_mul_pos_left (hm ▸ hN)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right (hm ▸ hN)
  obtain ⟨P, hP⟩ := btR_cyclotomic_descent hd hj hint fun σ he ↦ by
    rw [map_div₀, map_natCast, btR_orbit x f hin σ he]
  let y := (∑ l ∈ Finset.range m, (x ^ d) ^ l) * aeval x P
  have hval (i : DR I) : btC_eval i y =
      (∑ l ∈ Finset.range m, (btC_eval i x ^ d) ^ l) * aeval (btC_eval i x) P := by
    dsimp only [y]
    rw [map_mul, map_sum]
    simp only [map_pow]
    exact congrArg _ (aeval_algHom_apply (btC_eval i).toIntAlgHom x P).symm
  have hj0 : btC_eval j (f - y) = 0 := by
    rw [map_sub, hval, hP, hj.pow_eq_one]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_div_cancel₀ _ (show (m : Qbar) ≠ 0 from Nat.cast_ne_zero.mpr hm0.ne'), sub_self]
  have hxmem : x ∈ Algebra.adjoin ℤ {x} := Algebra.subset_adjoin rfl
  refine ⟨y, mul_mem (sum_mem fun _ _ ↦ pow_mem (pow_mem hxmem _) _)
    (aeval_mem_adjoin_singleton (R := ℤ) (x := x) (p := P)), fun i hi ↦ ?_⟩
  rcases hi.eq_or_lt with he | hl
  · have hi' : IsPrimitiveRoot (btC_eval i x) d := he.symm ▸ IsPrimitiveRoot.orderOf _
    have hc : IsConjRoot ℚ (btC_eval i x) (btC_eval j x) :=
      (cyclotomic_eq_minpoly_rat hi' hd).symm.trans (cyclotomic_eq_minpoly_rat hj hd)
    obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
    rw [← btR_orbit x (f - y) hin σ hσ, hj0, map_zero]
  · have hne : btC_eval i x ^ d ≠ 1 := fun h ↦ hl.not_ge (orderOf_le_of_pow_eq_one hd h)
    have h0 := geom_sum_mul (btC_eval i x ^ d) m
    rw [← pow_mul, mul_comm d, ← hm, hx, sub_self] at h0
    rw [map_sub, hf i hl, hval, (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne),
      zero_mul, sub_self]

/-- Represent exponents by positive integers, including the zero residue class. -/
private theorem btR_indices {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val) :
    ∃ i : ℕ → DR I, (∀ n, btC_eval (i n) x = ζ ^ n) ∧
      ∀ (p : ℕ) (hp : p.Prime) (a : ℕ), 0 < a →
        DeligneRibet.mk I AllR (btK_idl p hp.ne_zero) * i a = i (p * a) := by
  let N := Ideal.absNorm I.val
  have hN : 0 < N := Nat.pos_of_ne_zero (btK_absNorm_ne_zero I)
  have hin := btR_separates hz hx
  let i (n : ℕ) := DeligneRibet.mk I AllR (btK_idl (n + N) (by omega))
  have hi (n : ℕ) : btC_eval (i n) x = ζ ^ n := by
    rw [hx, show Ideal.absNorm (btK_idl (n + N) (by omega)).val = n + N from btK_absNorm_span _,
      pow_add, hz.pow_eq_one, mul_one]
  have hp (p : ℕ) (hp : p.Prime) (a : ℕ) (_ : 0 < a) :
      DeligneRibet.mk I AllR (btK_idl p hp.ne_zero) * i a = i (p * a) := by
    apply hin
    change btC_eval (DeligneRibet.mk I AllR _ * DeligneRibet.mk I AllR _) x = btC_eval (i (p * a)) x
    rw [← map_mul, hi, hx, Submonoid.coe_mul, map_mul,
      show Ideal.absNorm (btK_idl p hp.ne_zero).val = p from btK_absNorm_span _,
      show Ideal.absNorm (btK_idl (a + N) (by omega)).val = a + N from btK_absNorm_span _,
      mul_add, pow_add, mul_comm p N, pow_mul ζ N, hz.pow_eq_one, one_pow, mul_one]
  exact ⟨i, hi, hp⟩

/-- The integral ray class algebra of ℚ is generated by the cyclotomic coordinate.
Remove values in descending order of the orders of the roots. When d divides N, the
exponents below N/d all give roots of order greater than d, so the prime power argument
allows division by N/d in the interpolation step. -/
private theorem btR_generate {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val)
    (f : Ray I) : f ∈ Algebra.adjoin ℤ {x} := by
  let N := Ideal.absNorm I.val
  have hN : 0 < N := Nat.pos_of_ne_zero (btK_absNorm_ne_zero I)
  have hn (i : DR I) : btC_eval i x ^ N = 1 := by
    obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I AllR i
    rw [hx, pow_right_comm, hz.pow_eq_one, one_pow]
  have hin := btR_separates hz hx
  obtain ⟨i, hi, hp⟩ := btR_indices hz hx
  suffices h : ∀ d : ℕ, ∀ g : Ray I, (∀ j, d < orderOf (btC_eval j x) → btC_eval j g = 0) →
      g ∈ Algebra.adjoin ℤ {x} from
    h N f (fun j h ↦ (h.not_ge (orderOf_le_of_pow_eq_one hN (hn j))).elim)
  intro d
  induction d with
  | zero =>
    intro g hg
    have h0 : g = 0 := by
      refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
      exact hg j (Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (hn j)) hN)
    rw [h0]; exact zero_mem _
  | succ d ih =>
    intro g hg
    by_cases h : d + 1 ∣ N
    · obtain ⟨m, hm⟩ := h
      rw [mul_comm] at hm
      have hm0 := Nat.pos_of_mul_pos_right (hm ▸ hN)
      have hj : IsPrimitiveRoot (btC_eval (i m) x) (d + 1) := by
        rw [hi]; exact IsPrimitiveRoot.pow hN hz hm
      have hf (a : ℕ) (ha : 0 < a) (hlt : a < m) : btC_eval (i a) g = 0 := by
        apply hg
        rw [hi]
        by_contra! hle
        have h1 := Nat.mul_le_mul_left a hle
        have h2 := Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos d)
        have ho := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (hn (i a))) hN
        rw [hi] at ho
        exact (h1.trans_lt h2).not_ge (hm ▸ Nat.le_of_dvd (Nat.mul_pos ha ho)
          (hz.dvd_of_pow_eq_one _ (by rw [pow_mul, pow_orderOf_eq_one])))
      have hint := btR_integral_div (btC_eval (i m) g) m hm0.ne' (fun p k hpr hd ↦
        btR_div_prime_pow i hp p hpr k m hm0 hd g hf)
      obtain ⟨y, hy, he⟩ := btR_interpolation_step hN hm x g hn hin (i m) hj hint hg
      exact sub_add_cancel g y ▸ add_mem (ih (g - y) he) hy
    · apply ih
      intro j hj
      exact hg j (lt_of_le_of_ne hj (fun e ↦ h (e.symm ▸ orderOf_dvd_of_pow_eq_one (hn j))))

/-- At the unit level the cyclotomic generator is 1. -/
private theorem btR_unit :
    Nonempty (Ray 1 ≃ₐ[𝓞 ℚ] 𝓞 ℚ) := by
  let j := Algebra.ofId (𝓞 ℚ) (Ray 1)
  refine ⟨(AlgEquiv.ofBijective j ⟨?_, ?_⟩).symm⟩
  · intro a b h
    obtain ⟨m, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective b
    have he := congrArg (btC_eval 1) h
    have hint (m : ℤ) : Rat.ringOfIntegersEquiv.symm m = (m : 𝓞 ℚ) := by
      rw [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id]
    rw [hint, hint, map_intCast, map_intCast, map_intCast, map_intCast] at he
    rw [Int.cast_injective (α := Qbar) he]
  · intro y
    obtain ⟨u, hu⟩ := btR_limit
    obtain ⟨ζ, hz, h⟩ := hu 1
    have hζ := hz.pow_eq_one
    rw [Submonoid.coe_one, map_one, pow_one] at hζ
    have he : u.toFamily 1 = 1 := by
      refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
      obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective 1 AllR i
      exact (h a).trans (by rw [hζ, one_pow]; rfl)
    have hg := btR_generate (x := u.toFamily 1) hz h y
    have hle : Algebra.adjoin ℤ {u.toFamily 1} ≤ j.range.restrictScalars ℤ := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, he]
      exact one_mem _
    exact hle hg

/-- Evaluation identifies the classes with the points of the generic fibre. -/
private theorem btR_points {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val) :
    Nat.card (DR I) = Ideal.absNorm I.val ∧
      Nat.card ((ℚ ⊗[𝓞 ℚ] Ray I) →ₐ[ℚ] Qbar) = Ideal.absNorm I.val := by
  let N := Ideal.absNorm I.val
  have : NeZero N := ⟨btK_absNorm_ne_zero I⟩
  obtain ⟨i, hi, -⟩ := btR_indices hz hx
  have hn (j : DR I) : btC_eval j x ^ N = 1 := by
    obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I AllR j
    rw [hx, pow_right_comm, hz.pow_eq_one, one_pow]
  have hin := btR_separates hz hx
  have hcard : Nat.card (DR I) = N := by
    let d : Fin N → DR I := fun a ↦ i a.val
    have hd : Function.Bijective d := by
      refine ⟨fun a b h ↦ Fin.ext (hz.pow_inj a.isLt b.isLt ?_), fun j ↦ ?_⟩
      · exact (hi a.val).symm.trans ((congrArg (fun k ↦ btC_eval k x) h).trans (hi b.val))
      · obtain ⟨a, ha, he⟩ := hz.eq_pow_of_pow_eq_one (hn j)
        exact ⟨⟨a, ha⟩, hin ((hi a).trans he)⟩
    exact (Nat.card_congr (Equiv.ofBijective d hd).symm).trans (Nat.card_fin N)
  let e (j : DR I) : Ray I →ₐ[𝓞 ℚ] Qbar :=
    { btC_eval j with
      commutes' := fun a ↦ RingHom.congr_fun
        (btH_ringHom_ext ((btC_eval j).comp (algebraMap (𝓞 ℚ) (Ray I)))
          (algebraMap (𝓞 ℚ) Qbar)) a }
  let t (j : DR I) := Algebra.TensorProduct.lift (Algebra.ofId ℚ Qbar) (e j)
    (fun _ _ ↦ Commute.all _ _)
  let b := Algebra.TensorProduct.includeRight (R := 𝓞 ℚ) (A := ℚ) (B := Ray I)
  have he (j : DR I) (y : Ray I) : t j (b y) = btC_eval j y := by
    dsimp only [b, t]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  refine ⟨hcard, Eq.trans (Nat.card_congr (Equiv.ofBijective t ?_).symm) hcard⟩
  refine ⟨fun a c h ↦ hin ((he a x).symm.trans ((DFunLike.congr_fun h (b x)).trans (he c x))),
    fun φ ↦ ?_⟩
  have hp : φ (b x) ^ N = 1 := by
    have hN : x ^ N = 1 := by
      refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
      exact (map_pow (btC_eval j) x _).trans ((hn j).trans (map_one (btC_eval j)).symm)
    rw [← map_pow, ← map_pow, hN, map_one, map_one]
  obtain ⟨a, -, ha⟩ := hz.eq_pow_of_pow_eq_one hp
  refine ⟨i a, ?_⟩
  ext y
  let f := ((t (i a)).toRingHom.comp b.toRingHom).toIntAlgHom
  let g := (φ.toRingHom.comp b.toRingHom).toIntAlgHom
  have hfg : f x = g x := (he _ x).trans ((hi a).trans ha)
  have hy := btR_generate hz hx y
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  exact (aeval_algHom_apply f x P).symm.trans ((congrArg (fun z ↦ aeval z P) hfg).trans
    (aeval_algHom_apply g x P))

end RationalOrder

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Over `ℚ` with the real place, `R((1)∞) ≃ 𝓞_ℚ`.
At `I = (3)`, the Deligne–Ribet monoid and the geometric generic fibre each have three points.
Complex conjugation acts nontrivially, the integral cyclotomic coordinate separates `1` from
`[I]`, and the compatible cyclotomic coordinates are moved by `ψ_I` on the inverse limit. -/
theorem rational_rayClassAlgebra_witness :
    Nonempty (IntegralRayClassAlgebra ℚ (AlgebraicClosure ℚ) 1 Set.univ ≃ₐ[𝓞 ℚ] 𝓞 ℚ) ∧
    ∃ I : (Ideal (𝓞 ℚ))⁰, I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      (∃ (σ : Gal((AlgebraicClosure ℚ)/ℚ))
        (f : IntegralRayClassAlgebra ℚ (AlgebraicClosure ℚ) I Set.univ),
        deligneRibetGaloisHom ℚ (AlgebraicClosure ℚ) I Set.univ σ ≠ 1 ∧
        f.toGeneric.toFun 1 ≠ f.toGeneric.toFun (DeligneRibet.mk I Set.univ I)) ∧
      (∃ x : RayClassInverseLimit ℚ (AlgebraicClosure ℚ) Set.univ,
        rayClassInverseLimitPsi ℚ (AlgebraicClosure ℚ) Set.univ I x ≠ x) ∧
      Function.Surjective (integralRayClassAugmentation ℚ (AlgebraicClosure ℚ) I Set.univ) ∧
      Nat.card (DeligneRibet I Set.univ) = 3 ∧
      Nat.card ((ℚ ⊗[𝓞 ℚ] IntegralRayClassAlgebra ℚ (AlgebraicClosure ℚ) I Set.univ) →ₐ[ℚ]
        AlgebraicClosure ℚ) = 3 := by
  obtain ⟨v, -, hv, -, -⟩ := btE_exists_primes
  let I := towerModulus v 1
  have hI : I.val = Ideal.span {(3 : 𝓞 ℚ)} := (pow_one v.asIdeal).trans hv
  obtain ⟨σ, hσ⟩ := btR_nontrivial I hI
  obtain ⟨x, hx⟩ := btR_limit
  obtain ⟨ζ, hz, hf⟩ := hx I
  have hsep : (x.toFamily I).toGeneric.toFun 1 ≠
      (x.toFamily I).toGeneric.toFun (DeligneRibet.mk I Set.univ I) := by
    have h := hf 1
    rw [map_one, OneMemClass.coe_one, map_one, pow_one] at h
    rw [h, hf, hz.pow_eq_one]
    exact hz.ne_one (by rw [btR_three_norm I hI]; decide)
  refine ⟨btR_unit, I, hI,
    ⟨σ, x.toFamily I, hσ, hsep⟩, ⟨x, ?_⟩, integralRayClassAugmentation_surjective _ _ _ _, ?_⟩
  · intro heq
    have hy := congrArg (fun y ↦ (RayClassInverseLimit.toFamily y I).toGeneric.toFun 1) heq
    apply hsep
    exact hy.symm.trans ((btR_psi_apply I I _ 1).trans (by rw [mul_one]))
  · exact (btR_three_norm I hI) ▸ btR_points (x := x.toFamily I) hz hf

section RationalConormal

local notation "Qbar" => AlgebraicClosure ℚ
local notation "AllR" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})
local notation "QIdeal" => (Ideal (𝓞 ℚ))⁰
local notation "DR" I:arg => DeligneRibet I AllR
local notation "Ray" I:arg => IntegralRayClassAlgebra ℚ Qbar I AllR

variable {I : QIdeal}

open Polynomial

/-- The fibre of a principal conormal module has dimension one if the generator
and its annihilator map to zero. Sending the generator to 1 detects its nonzero class. -/
private theorem btC_principal_fibre {R k : Type} [CommRing R] [Field k] [Algebra R k]
    (J : Ideal R) (t : R) (hJ : J = Ideal.span {t}) (ht : algebraMap R k t = 0)
    (hann : ∀ a : R, a * t = 0 → algebraMap R k a = 0) :
    Module.finrank k (k ⊗[R] J.Cotangent) = 1 := by
  let t' : J := ⟨t, hJ.symm ▸ Ideal.mem_span_singleton_self t⟩
  let v := J.toCotangent t'
  let L : R →ₗ[R] J.Cotangent := (LinearMap.id : R →ₗ[R] R).smulRight v
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨b, rfl⟩ := J.toCotangent_surjective y
    have hb : (b : R) ∈ Ideal.span {t} := hJ ▸ b.property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hb
    exact ⟨a, (map_smul J.toCotangent a t').symm.trans (congrArg J.toCotangent (Subtype.ext ha))⟩
  let g := Algebra.linearMap R k
  have hk : LinearMap.ker L ≤ LinearMap.ker g := by
    intro a ha
    have h0 : J.toCotangent (a • t') = 0 := (map_smul _ _ _).trans (LinearMap.mem_ker.mp ha)
    have h : a * t ∈ J ^ 2 := (J.toCotangent_eq_zero _).mp h0
    rw [hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨b, hb⟩ := h
    have h1 := hann (a - t * b) (by linear_combination hb)
    rw [map_sub, map_mul, ht, zero_mul, sub_zero] at h1
    exact h1
  let u : J.Cotangent →ₗ[R] k := (LinearMap.liftOfSurjective hs) ⟨g, hk⟩
  have hu : u v = 1 := by
    have h : u (L 1) = g 1 := LinearMap.equivOfSurjective_apply hs hk
    rw [show L 1 = v from one_smul R v] at h
    exact h.trans (map_one (algebraMap R k))
  have hne : (1 : k) ⊗ₜ[R] v ≠ 0 := by
    intro he
    have hh := congrArg ((LinearMap.mul' R k).comp (TensorProduct.map LinearMap.id u)) he
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.id_apply, hu, one_mul, map_zero] at hh
    exact one_ne_zero hh
  apply (finrank_eq_one_iff_of_ne_zero' _ hne).mpr
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨r, rfl⟩ := hs b
    refine ⟨r • a, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
    rfl
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, add_smul _ _ _⟩

private theorem btC_unit_int (b : Ray 1) : ∃ n : ℤ, b = n := by
  obtain ⟨⟨e⟩, -⟩ := rational_rayClassAlgebra_witness
  refine ⟨Rat.ringOfIntegersEquiv (e b), e.injective (Rat.ringOfIntegersEquiv.injective ?_)⟩
  rw [map_intCast, map_intCast, Int.cast_id]

private theorem btC_eval_injective : Function.Injective (btC_eval (I := 1) 1) := by
  intro a b he
  obtain ⟨n, rfl⟩ := btC_unit_int a
  obtain ⟨m, rfl⟩ := btC_unit_int b
  rw [map_intCast, map_intCast] at he
  rw [Int.cast_injective (α := Qbar) he]

private theorem btC_augmentation_eval (f : Ray I) :
    btC_eval 1 (integralRayClassAugmentation ℚ Qbar I AllR f) =
      btC_eval (DeligneRibet.mk I AllR I) f := by
  have h : idealDiv I 1 (unitIdeal_dvd I) = I :=
    (existsUnique_idealDiv I 1 (unitIdeal_dvd I)).unique (mul_idealDiv _ _ _) (one_mul I)
  change btC_eval (deligneRibetMulMap ℚ (unitIdeal_dvd I) AllR 1) f = _
  have h1 := deligneRibetMulMap_mk ℚ (unitIdeal_dvd I) AllR 1
  rw [map_one, h, mul_one] at h1
  rw [h1]

/-- The augmentation sends the generating coordinate to 1 and has kernel (x − 1). -/
private theorem btC_kernel {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val) :
    augmentationIdeal ℚ Qbar AllR I = Ideal.span {x - 1} := by
  let φ := integralRayClassAugmentation ℚ Qbar I AllR
  have h1 : φ x = 1 := btC_eval_injective ((btC_augmentation_eval x).trans
    ((hx I).trans (hz.pow_eq_one.trans (map_one _).symm)))
  apply le_antisymm
  · intro f hf
    have h : f - (0 : Ray I) ∈ Ideal.span {x - 1} := by
      have hgen := btR_generate hz hx f
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hgen
      obtain ⟨P, hP⟩ := hgen
      have he : aeval x P = f := hP
      have h0 : aeval (1 : Ray 1) P = 0 := by
        rw [← h1]
        exact (aeval_algHom_apply φ.toRingHom.toIntAlgHom x P).trans ((congrArg φ he).trans hf)
      have heval (R : Type) [CommRing R] :
          aeval (1 : R) P = (P.eval 1 : ℤ) := by
        have h := eval₂_hom (p := P) (algebraMap ℤ R) 1
        rw [map_one] at h
        exact h
      rw [heval] at h0
      have hz0 := congrArg (btC_eval (I := 1) 1) h0
      rw [map_intCast, map_zero, Int.cast_eq_zero] at hz0
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (show IsRoot P 1 from hz0)
      rw [sub_zero, ← he, hQ, map_mul, map_sub, aeval_X, map_one, map_one, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    rwa [sub_zero] at h
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    change φ (x - 1) = 0
    rw [map_sub, h1, map_one, sub_self]

/-- At a multiple of three, an annihilator of x − 1 vanishes at a primitive cube
root. The Frobenius congruence at three then forces its augmentation to lie in (3). -/
private theorem btC_annihilator {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val)
    (hd : 3 ∣ Ideal.absNorm I.val) (f : Ray I) (hf : f * (x - 1) = 0) :
    (3 : Ray 1) ∣ integralRayClassAugmentation ℚ Qbar I AllR f := by
  obtain ⟨m, hm⟩ := hd
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ Nat.pos_of_ne_zero (btK_absNorm_ne_zero I))
  let J := btK_idl m hm0.ne'
  let j := DeligneRibet.mk I AllR J
  have hJ : Ideal.absNorm J.val = m := btK_absNorm_span _
  have hj : btC_eval j x ≠ 1 := by
    rw [show btC_eval j x = _ from hx J, hJ]
    exact hz.pow_ne_one_of_pos_of_lt hm0.ne' (by rw [hm]; omega)
  have h0 : btC_eval j f = 0 := by
    have h := congrArg (btC_eval j) hf
    rw [map_mul, map_sub, map_one, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hj)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨_, btE_three_isPrime, btE_three_ne_bot⟩
  have hv : v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} := rfl
  have hv3 : Ideal.absNorm (primeIdeal v).val = 3 := btR_three_norm _ hv
  have hmul : DeligneRibet.mk I AllR (primeIdeal v) * j = DeligneRibet.mk I AllR I := by
    rw [show j = DeligneRibet.mk I AllR J from rfl, ← map_mul]
    apply btR_mk_eq_of_modEq
    rw [Submonoid.coe_mul, map_mul, hv3, hJ, hm]
  have H := (integralRayClassLambda ℚ Qbar I AllR).frobenius v f
  rw [show Ideal.absNorm v.asIdeal = 3 from hv3, hv, Ideal.map_span, Set.image_singleton,
    map_ofNat, Ideal.mem_span_singleton] at H
  obtain ⟨g, hg⟩ := H
  have h := congrArg (btC_eval j) hg
  rw [map_sub, map_pow, h0, zero_pow (by decide : 3 ≠ 0), sub_zero, map_mul, map_ofNat] at h
  obtain ⟨n, hn⟩ := btC_unit_int (integralRayClassAugmentation ℚ Qbar I AllR f)
  have hng : (n : Qbar) = 3 * btC_eval j g := by
    rw [← map_intCast (btC_eval (I := 1) 1), ← hn, btC_augmentation_eval, ← hmul]
    exact (btR_psi_apply I (primeIdeal v) f j).symm.trans h
  have hr : btC_eval j g ∈ Set.range Rat.cast := by
    refine ⟨(n : ℚ) / 3, ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, hng, mul_div_cancel_left₀ _ (by norm_num)]
  obtain ⟨b, hb⟩ := (btC_integral j g).mem_range_ratCast_iff.mp hr
  refine ⟨b, btC_eval_injective ?_⟩
  rw [hn, map_intCast, map_mul, map_ofNat, map_intCast, hb, hng]

private theorem btC_dim (q : Ideal (Ray 1)) [q.IsMaximal] (hq : (3 : Ray 1) ∈ q)
    (I : QIdeal) (hd : 3 ∣ Ideal.absNorm I.val) :
    conormalDim ℚ Qbar AllR q I = 1 := by
  obtain ⟨y, hy⟩ := btR_limit
  obtain ⟨ζ, hz, hx⟩ := hy I
  let x := y.toFamily I
  let k := Ray 1 ⧸ q
  let : Field k := Ideal.Quotient.field q
  let α := integralRayClassAugmentation ℚ Qbar I AllR
  let : Algebra (Ray I) k := ((Ideal.Quotient.mk q).comp α.toRingHom).toAlgebra
  have he (a : Ray I) : algebraMap (Ray I) k a = 0 ↔ α a ∈ q := Ideal.Quotient.eq_zero_iff_mem
  have hk := btC_kernel hz (x := x) hx
  refine btC_principal_fibre (k := k) (augmentationIdeal ℚ Qbar AllR I) (x - 1) hk ((he _).mpr ?_)
    (fun f hf ↦ (he _).mpr ?_)
  · have h : x - 1 ∈ augmentationIdeal ℚ Qbar AllR I := hk.symm ▸ Ideal.mem_span_singleton_self _
    have h0 : α (x - 1) = 0 := h
    rw [h0]
    exact zero_mem q
  · exact Ideal.mem_of_dvd _ (btC_annihilator hz (x := x) hx hd f hf) hq

end RationalConormal

/-- Paper: Complete B.1.2, (Q7), (B.1.2.5), pp. 601–602. Nonzero witness for `conormalDim`: over
`ℚ` with the real place, at `a = (3)` and the maximal ideal `q` of `R((1)∞) ≃ 𝓞_ℚ` lying over
`(3)`, the augmentation ideal `I_{(3)} = ker(R((3)∞) → R((1)∞))` has cotangent module
`I_{(3)} / I_{(3)}^2 ≃ ℤ/3ℤ`, so `conormalDim ℚ (AlgebraicClosure ℚ) Set.univ q a = 1`.
Both versions of `(Q7)` hold at this same `q`, with dimension one at every multiple of `(3)`. -/
theorem rational_conormalDim_three_witness :
    ∃ (a : (Ideal (𝓞 ℚ))⁰)
      (q : Ideal (IntegralRayClassAlgebra ℚ (AlgebraicClosure ℚ) 1 Set.univ))
      (_ : q.IsMaximal),
      a.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      q.LiesOver (Ideal.span {(3 : 𝓞 ℚ)}) ∧
      conormalDim ℚ (AlgebraicClosure ℚ) Set.univ q a = 1 ∧
      QuestionQ7 ℚ (AlgebraicClosure ℚ) Set.univ q ∧
      QuestionQ7SuggestedValue ℚ (AlgebraicClosure ℚ) Set.univ q := by
  obtain ⟨⟨e⟩, a, ha, _⟩ := rational_rayClassAlgebra_witness
  let P := Ideal.span {(3 : 𝓞 ℚ)}
  have hp : P.IsMaximal := btE_three_isPrime.isMaximal btE_three_ne_bot
  let q := P.comap e
  have hq : q.IsMaximal := Ideal.comap_isMaximal_of_equiv e
  have h3 : (3 : IntegralRayClassAlgebra ℚ (AlgebraicClosure ℚ) 1 Set.univ) ∈ q := by
    rw [Ideal.mem_comap, map_ofNat]
    exact Ideal.mem_span_singleton_self _
  have hd (b : (Ideal (𝓞 ℚ))⁰) (h : a.val ∣ b.val) :
      conormalDim ℚ (AlgebraicClosure ℚ) Set.univ q b = 1 := by
    apply btC_dim q h3
    rw [← btR_three_norm a ha]
    exact map_dvd Ideal.absNorm h
  refine ⟨a, q, hq, ha, ⟨?_⟩, hd a dvd_rfl, ⟨a, 1, hd⟩, ⟨a, fun b h ↦ ?_⟩⟩
  · ext z
    change z ∈ P ↔ e (algebraMap (𝓞 ℚ) _ z) ∈ P
    rw [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [hd b h, Fintype.card_unique]

section RationalQuestions

local notation "Qbar" => AlgebraicClosure ℚ
local notation "AllR" => (Set.univ : Set {τ : InfinitePlace ℚ // τ.IsReal})
local notation "QIdeal" => (Ideal (𝓞 ℚ))⁰
local notation "DR" I:arg => DeligneRibet I AllR
local notation "Ray" I:arg => IntegralRayClassAlgebra ℚ Qbar I AllR

variable {I : QIdeal}

open LaurentPolynomial (T)
open Polynomial

open LaurentPolynomial in
private theorem btQ_sub (R : Type) [CommRing R] {N : ℕ} {m n : ℕ} (h : m ≡ n [MOD N]) (k : ℤ) :
    (T (m * k) - T (n * k) : R[T;T⁻¹]) ∈ Ideal.span {(T N - 1 : R[T;T⁻¹])} := by
  have h3 : ∀ j : ℤ, Ideal.Quotient.mk (Ideal.span {(T N - 1 : R[T;T⁻¹])}) (T ((N : ℤ) * j)) = 1 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {(T N - 1 : R[T;T⁻¹])}) (T N) = 1 :=
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
    have hn : ∀ j : ℕ, Ideal.Quotient.mk (Ideal.span {(T N - 1 : R[T;T⁻¹])}) (T ((N : ℤ) * j)) = 1 := by
      intro j
      rw [mul_comm, ← T_pow, map_pow, h1, one_pow]
    intro j
    obtain ⟨i, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact hn i
    · have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {(T N - 1 : R[T;T⁻¹])}))
        (T_add (R := R) ((N : ℤ) * (i : ℤ)) ((N : ℤ) * (-i : ℤ)))
      rw [map_mul, hn i, one_mul, ← mul_add, add_neg_cancel, mul_zero, T_zero, map_one] at h2
      exact h2.symm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd.mp h.symm)
  refine Ideal.Quotient.eq.mp ?_
  have e : (m : ℤ) * k = (N : ℤ) * (j * k) + n * k := by
    have : (m : ℤ) = (N : ℤ) * j + n := by linarith
    rw [this]; ring
  rw [e, T_add, map_mul, h3, one_mul]

private theorem btQ_mod {N : ℕ} (hn : 0 < N) (k : ℤ) {S : Type} [CommRing S]
    (r : LaurentPolynomial (𝓞 ℚ) →+* S) (h : r (T N) = 1) :
    r (T k) = r (T 1) ^ (k % N).toNat := by
  have h1 : (T k : LaurentPolynomial (𝓞 ℚ)) = T ((N : ℤ) * (k / N)) * T (k % N) := by
    rw [← LaurentPolynomial.T_add, Int.mul_ediv_add_emod]
  have h2 := btQ_sub (𝓞 ℚ) (N := N) (m := N) (n := 0) (Nat.modEq_zero_iff_dvd.mpr dvd_rfl) (k / N)
  rw [Nat.cast_zero, zero_mul, LaurentPolynomial.T_zero] at h2
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 := congrArg r hu
  rw [map_mul, map_sub, h, map_one, sub_self, mul_zero, map_sub, map_one, eq_comm, sub_eq_zero] at h3
  rw [h1, map_mul, h3, one_mul, ← map_pow, LaurentPolynomial.T_pow, mul_one,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]

open LaurentPolynomial in
private theorem btQ_zero (N : ℕ) {Z : Scheme.{0}}
    (h : Z ⟶ Spec (CommRingCat.of (LaurentPolynomial (𝓞 ℚ))))
    (H : h ≫ Spec.map (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) (N + 1)).toRingHom) = h)
    {c : LaurentPolynomial (𝓞 ℚ)} (hc : c ∈ Ideal.span {T N - 1}) :
    h.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv.hom c) = 0 := by
  let s : LaurentPolynomial (𝓞 ℚ) →+* Γ(Z, ⊤) :=
    h.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial (𝓞 ℚ)))).inv.hom
  change s c = 0
  have h1 : s (btD_gmPow (𝓞 ℚ) (N + 1) (LaurentPolynomial.C 1 * T 1)) = s (LaurentPolynomial.C 1 * T 1) :=
    btE_appTop_eq h (btD_gmPow (𝓞 ℚ) (N + 1)).toRingHom (RingHom.id _)
      (H.trans ((congrArg (h ≫ ·) (Spec.map_id _)).trans (Category.comp_id h)).symm)
      (LaurentPolynomial.C 1 * T 1)
  rw [btD_gmPow_C_mul_T, map_one, one_mul, one_mul] at h1
  have h2 : (T (((N + 1 : ℕ) : ℤ) * 1) : LaurentPolynomial (𝓞 ℚ)) = T 1 * T N := by
    rw [← T_add, mul_one, Nat.cast_add, Nat.cast_one, add_comm]
  have hu : IsUnit (s (T 1)) := (isUnit_T 1).map s
  have h3 : s (T N) = 1 := by
    rw [h2, map_mul] at h1
    exact hu.mul_left_cancel (h1.trans (mul_one _).symm)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  rw [map_mul, map_sub, h3, map_one, sub_self, mul_zero]

private def btQ_J (I : QIdeal) : Ideal (LaurentPolynomial (𝓞 ℚ)) :=
  Ideal.span {T (Ideal.absNorm I.val) - 1}

private theorem btQ_le (I : (Ideal (𝓞 ℚ))⁰) :
    periodicIdealSheaf ℚ (btD_gm ℚ).lambda I Set.univ ≤ (btE_quot (btQ_J I)).ker := by
  refine iSup_le fun p ↦ btE_equalizerIdealSheaf_le_ker ℚ
    (X := (btD_gm ℚ).scheme) _ _ (btE_quot (btQ_J I)) ?_
  have h := btG_absNorm_sub_mem p.property
  rw [btK_ideal_eq_span I.val, Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv,
    map_sub, map_natCast, map_natCast, map_natCast] at h
  have hp := (Nat.modEq_iff_dvd.mpr h).symm
  have hring : (Ideal.Quotient.mk (btQ_J I)).comp
        (btD_gmPow (𝓞 ℚ) (Ideal.absNorm p.val.1.val)).toRingHom =
      (Ideal.Quotient.mk (btQ_J I)).comp
        (btD_gmPow (𝓞 ℚ) (Ideal.absNorm p.val.2.val)).toRingHom := by
    refine btD_laurent_ringHom_ext (𝓞 ℚ) fun r k ↦ ?_
    refine (congrArg (Ideal.Quotient.mk (btQ_J I)) (btD_gmPow_C_mul_T _ _ r k)).trans
      (Eq.trans ?_ (congrArg (Ideal.Quotient.mk (btQ_J I)) (btD_gmPow_C_mul_T _ _ r k)).symm)
    rw [map_mul, map_mul]
    exact congrArg _ (Ideal.Quotient.eq.mpr (btQ_sub (𝓞 ℚ) hp k))
  have key (n : ℕ) : btE_quot (btQ_J I) ≫
      Spec.map (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) n).toRingHom) =
        Spec.map (CommRingCat.ofHom
          ((Ideal.Quotient.mk (btQ_J I)).comp (btD_gmPow (𝓞 ℚ) n).toRingHom)) :=
    (Spec.map_comp (CommRingCat.ofHom (btD_gmPow (𝓞 ℚ) n).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk (btQ_J I)))).symm
  exact (key _).trans
    ((congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hring).trans (key _).symm)

/-- The relation between N + 1 and 1 forces Tᴺ = 1 since T is invertible.
Conversely all related powers agree modulo this equation. -/
private theorem btQ_sheaf (I : QIdeal) :
    periodicIdealSheaf ℚ (btD_gm ℚ).lambda I Set.univ = (btE_quot (btQ_J I)).ker := by
  let N := Ideal.absNorm I.val
  let a := btK_idl (N + 1) (by omega)
  have ha : Ideal.absNorm a.val = N + 1 := btK_absNorm_span _
  have he := (DeligneRibet.mk_eq_mk_iff I AllR a 1).mp (btR_mk_eq_of_modEq I a 1 (by
    rw [ha, Submonoid.coe_one, map_one, add_comm]
    exact Nat.add_modEq_left_iff.mpr dvd_rfl))
  refine le_antisymm (btQ_le I) (le_trans ?_ (le_iSup_of_le ⟨(a, 1), he⟩ le_rfl))
  refine btE_quot_ker_le (btQ_J I) _ fun c hc ↦ btQ_zero N _ ?_ hc
  have h := btE_equalizer_condition ℚ ((btD_gm ℚ).lambda.psi a) ((btD_gm ℚ).lambda.psi 1)
  have e : ((btD_gm ℚ).lambda.psi 1).asHom.left = 𝟙 _ := by rw [map_one]; rfl
  rw [e, Category.comp_id] at h
  rw [← ha]
  exact h

/-- Reduce all Laurent exponents modulo N. The same polynomial represents the
section under any ring map sending Tᴺ to 1. -/
private theorem btQ_normal {N : ℕ} (hn : 0 < N) (p : LaurentPolynomial (𝓞 ℚ)) :
    ∃ P : ℤ[X], P.natDegree < N ∧
      ∀ {S : Type} [CommRing S] (r : LaurentPolynomial (𝓞 ℚ) →+* S),
        r (T N) = 1 → r p = aeval (r (T 1)) P := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP, h⟩ := hp
    obtain ⟨Q, hQ, h'⟩ := hq
    refine ⟨P + Q, (natDegree_add_le _ _).trans_lt (max_lt hP hQ), fun r hr ↦ ?_⟩
    rw [map_add, map_add, h r hr, h' r hr]
  | C_mul_T k a =>
    let m := Rat.ringOfIntegersEquiv a
    have ha : a = (m : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast, Int.cast_id])
    have h := Int.emod_lt_of_pos k (show 0 < (N : ℤ) by omega)
    refine ⟨C m * X ^ (k % N).toNat, (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega), fun r hr ↦ ?_⟩
    rw [ha, map_mul, map_intCast, map_intCast, btQ_mod hn _ r hr, map_mul, map_pow, aeval_X, aeval_C]
    rfl

/-- A relation of degree below N vanishes at all N distinct powers of the primitive root. -/
private theorem btQ_vanish {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val)
    (P : ℤ[X]) (hP : P.natDegree < Ideal.absNorm I.val) (he : aeval x P = 0) : P = 0 := by
  let N := Ideal.absNorm I.val
  have hN : 0 < N := Nat.pos_of_ne_zero (btK_absNorm_ne_zero I)
  let f : Fin N → Qbar := fun j ↦ ζ ^ j.val
  have hf : Function.Injective f := fun i j h ↦ Fin.ext (hz.pow_inj i.isLt j.isLt h)
  apply Polynomial.map_injective (algebraMap ℤ Qbar) (algebraMap ℤ Qbar).injective_int
  rw [Polynomial.map_zero]
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun j ↦ ?_) ?_
  · let a := btK_idl (j.val + N) (by omega)
    let ev := btC_eval (DeligneRibet.mk I AllR a)
    have hj : f j = ev x := by
      rw [show ev x = _ from hx a, show Ideal.absNorm a.val = j.val + N from btK_absNorm_span _,
        pow_add, hz.pow_eq_one, mul_one]
    rw [eval_map, hj]
    exact (aeval_algHom_apply ev.toIntAlgHom x P).trans ((congrArg ev he).trans (map_zero ev))
  · rw [Fintype.card_fin]
    exact natDegree_map_le.trans_lt hP

private theorem btQ_power {ζ : Qbar} {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val)
    (a : QIdeal) : (integralRayClassLambda ℚ Qbar I AllR).psi a x = x ^ Ideal.absNorm a.val := by
  refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
  refine (btR_psi_apply I a x i).trans (Eq.trans ?_ (map_pow (btC_eval i) x _).symm)
  obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective I AllR i
  change btC_eval (DeligneRibet.mk I AllR a * DeligneRibet.mk I AllR b) x = _
  rw [← map_mul, hx, hx, Submonoid.coe_mul, map_mul, mul_comm, pow_mul]

/-- Evaluation gives the presentation of the integral ray class algebra by Tᴺ − 1. -/
private theorem btQ_present {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val) :
    ∃ s : LaurentPolynomial (𝓞 ℚ) →+* Ray I, s (T 1) = x ∧ Function.Surjective s ∧
      ∀ p, s p = 0 ↔ p ∈ btQ_J I := by
  let N := Ideal.absNorm I.val
  have hn : 0 < N := Nat.pos_of_ne_zero (btK_absNorm_ne_zero I)
  have hN : x ^ N = 1 := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    refine (map_pow (btC_eval i) x N).trans (Eq.trans ?_ (map_one (btC_eval i)).symm)
    obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective I AllR i
    rw [hx, pow_right_comm, hz.pow_eq_one, one_pow]
  let u : (Ray I)ˣ := Units.mkOfMulEqOne x (x ^ (N - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hn, hN])
  let s := LaurentPolynomial.eval₂ (algebraMap (𝓞 ℚ) (Ray I)) u
  have h1 : s (T 1) = x := (LaurentPolynomial.eval₂_T_n _ u 1).trans (pow_one x)
  have hT : s (T N) = 1 := (LaurentPolynomial.eval₂_T_n _ u N).trans hN
  refine ⟨s, h1, fun y ↦ ?_, fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · have hg := btR_generate hz hx y
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, hP⟩ := hg
    exact ⟨aeval (T 1) P, (aeval_algHom_apply s.toIntAlgHom (T 1) P).symm.trans
      ((congrArg (fun z ↦ aeval z P) h1).trans hP)⟩
  · obtain ⟨P, hP, h⟩ := btQ_normal hn p
    rw [h s hT, h1] at hp
    have hk : Ideal.Quotient.mk (btQ_J I) (T N) = 1 :=
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
    rw [← Ideal.Quotient.eq_zero_iff_mem, h _ hk, btQ_vanish hz hx P hP hp, map_zero]
  · obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul, map_sub, hT, map_one, sub_self, mul_zero]

/-- Both rings are quotients of the Laurent ring by Tᴺ − 1. Their lifts agree on
the image of T, hence on all sections by polynomial reduction. -/
private theorem btQ_two (I : QIdeal) :
    letI : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
    ExistsLambdaAlgEquiv (periodicRingPsi ℚ (btD_gm ℚ).lambda I AllR)
      (integralRayClassLambda ℚ Qbar I AllR).psi := by
  let : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
  obtain ⟨y, hy⟩ := btR_limit
  obtain ⟨ζ, hz, hx⟩ := hy I
  obtain ⟨r, -, hr, hk, hψ⟩ := btH_exists_res I (btQ_J I) (btQ_sheaf I)
  obtain ⟨s, h1, hs, hk'⟩ := btQ_present (x := y.toFamily I) hz hx
  obtain ⟨e₀, he₀⟩ := btH_quotEquiv r s hr hs fun p ↦ (hk p).trans (hk' p).symm
  obtain ⟨e, he'⟩ := btH_algEquiv e₀
  have heT : e (r (T 1)) = y.toFamily I := (he' _).trans ((he₀ _).trans h1)
  have hrN : r (T (Ideal.absNorm I.val)) = 1 := by
    have h := (hk (T (Ideal.absNorm I.val) - 1)).mpr (Ideal.mem_span_singleton_self _)
    rwa [map_sub, map_one, sub_eq_zero] at h
  have hT (a : QIdeal) : periodicRingPsi ℚ (btD_gm ℚ).lambda I AllR a (r (T 1)) =
      r (T 1) ^ Ideal.absNorm a.val := by
    have h := btD_gmPow_C_mul_T (𝓞 ℚ) (Ideal.absNorm a.val) 1 1
    rw [map_one, one_mul, one_mul] at h
    rw [hψ, h, ← map_pow, LaurentPolynomial.T_pow]
  refine ⟨e, fun a z ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hr z
  obtain ⟨P, -, hp⟩ := btQ_normal (Nat.pos_of_ne_zero (btK_absNorm_ne_zero I)) p
  rw [hp r hrN]
  let f := (e.toAlgHom.comp (periodicRingPsi ℚ (btD_gm ℚ).lambda I AllR a)).toRingHom.toIntAlgHom
  let g := (((integralRayClassLambda ℚ Qbar I AllR).psi a).comp e.toAlgHom).toRingHom.toIntAlgHom
  have hfg : f (r (T 1)) = g (r (T 1)) := by
    exact (congrArg e (hT a)).trans ((map_pow e _ _).trans ((congrArg (· ^ Ideal.absNorm a.val)
      heT).trans ((btQ_power (x := y.toFamily I) hx a).symm.trans (congrArg _ heT.symm))))
  exact (aeval_algHom_apply f _ P).symm.trans ((congrArg (fun z ↦ aeval z P) hfg).trans
    (aeval_algHom_apply g _ P))

/-- Kronecker–Weber places each finite abelian subextension in the periodic field. -/
private theorem btQ_four : QuestionQ4For ℚ Qbar := by
  refine ⟨btD_gm ℚ, iSup_le fun L ↦ ?_⟩
  have : FiniteDimensional ℚ L.val := L.property.1
  have : IsAbelianGalois ℚ L.val := L.property.2
  have : NumberField L.val := {}
  obtain ⟨n, hn, ⟨f⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber L.val
  have : NeZero n := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar n
  let K := IntermediateField.adjoin ℚ ({ζ} : Set Qbar)
  have : IsCyclotomicExtension {n} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let g : L.val →ₐ[ℚ] Qbar := K.val.comp
    ((IsCyclotomicExtension.algEquiv {n} ℚ (CyclotomicField n ℚ) K).toAlgHom.comp f)
  have hle : L.val ≤ K := by
    rw [← AlgHom.fieldRange_of_normal g]
    rintro _ ⟨x, rfl⟩
    exact SetLike.coe_mem _
  apply hle.trans
  rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hu : (hζ.isUnit hn).unit ^ n = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hζ.pow_eq_one, Units.val_one])
  exact btG_mem_periodicField hn hu

/-- The single compatible coordinate generates a dense subalgebra. Norm powers
preserve it at each level, so the subalgebra is stable under all lifts. -/
private theorem btQ_six : QuestionQ6Stable ℚ Qbar AllR := by
  obtain ⟨x, hx⟩ := btR_limit
  let C := Algebra.adjoin (𝓞 ℚ) {x}
  have hxC : x ∈ C := Algebra.subset_adjoin rfl
  refine ⟨C, Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton x),
    fun I y ↦ ?_, fun a c hc ↦ ?_⟩
  · obtain ⟨ζ, hz, h⟩ := hx I
    let π := rayClassInverseLimitProj ℚ Qbar AllR I
    have hg := btR_generate (x := x.toFamily I) hz h (π y)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, hP⟩ := hg
    have hle : Algebra.adjoin ℤ {x} ≤ C.restrictScalars ℤ := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact hxC
    refine ⟨aeval x P, hle ?_, (aeval_algHom_apply π.toRingHom.toIntAlgHom x P).symm.trans hP⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨P, rfl⟩
  · let ψ := rayClassInverseLimitPsi ℚ Qbar AllR a
    have he : ψ x = x ^ Ideal.absNorm a.val := by
      refine Subtype.ext (funext fun I ↦ ?_)
      obtain ⟨ζ, -, h⟩ := hx I
      exact btQ_power (x := x.toFamily I) h a
    have hle : C ≤ C.comap ψ := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact show ψ x ∈ C from he.symm ▸ C.pow_mem hxC _
    exact hle hc

/-- The stabilizer of the root at the identity class is the kernel of the
Deligne–Ribet action. Its fixed field is the signed ray field. -/
private theorem btQ_field {ζ : Qbar} (hz : IsPrimitiveRoot ζ (Ideal.absNorm I.val)) {x : Ray I}
    (hx : ∀ a : QIdeal, btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val) :
    rayClassField ℚ Qbar I AllR = IntermediateField.adjoin ℚ {ζ} := by
  have h1 : btC_eval 1 x = ζ := by
    have h := hx 1
    rwa [map_one, Submonoid.coe_one, map_one, pow_one] at h
  have hker : (deligneRibetGaloisHom ℚ Qbar I AllR).ker =
      (rayClassField ℚ Qbar I AllR).fixingSubgroup :=
    (existsUnique_deligneRibetGaloisHom ℚ Qbar I AllR).exists.choose_spec.1
  refine le_antisymm ?_ ?_
  · intro z h
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ {ζ})]
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have he := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ ζ
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
    have hm : σ ∈ (deligneRibetGaloisHom ℚ Qbar I AllR).ker := by
      apply Units.ext
      have h := btR_separates hz hx ((x.toGeneric.property σ 1).trans
        ((congrArg σ h1).trans (he.trans h1.symm)))
      rw [mul_one] at h
      exact h
    rw [hker] at hm
    exact (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hm z h
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff,
      ← InfiniteGalois.fixedField_fixingSubgroup (rayClassField ℚ Qbar I AllR)]
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    rw [← hker, MonoidHom.mem_ker] at hσ
    have h := x.toGeneric.property σ 1
    rw [hσ, Units.val_one, one_mul] at h
    exact (congrArg σ h1.symm).trans (h.symm.trans h1)

/-- Each point sends the coordinate to an N-th root of unity. Evaluation at the
identity class attains a primitive root. -/
private theorem btQ_one (I : QIdeal) {A : Type} [CommRing A] [Algebra ℚ A]
    (e : A ≃ₐ[ℚ] GenericRayClassAlgebra ℚ Qbar I AllR) :
    allPointField ℚ A Qbar = rayClassField ℚ Qbar I AllR := by
  obtain ⟨u, hu⟩ := btR_limit
  obtain ⟨ζ, hz, h⟩ := hu I
  let x := u.toFamily I
  have hx (a : QIdeal) : btC_eval (DeligneRibet.mk I AllR a) x = ζ ^ Ideal.absNorm a.val := h a
  rw [btQ_field hz hx]
  let E := GenericRayClassAlgebra ℚ Qbar I AllR
  let K := IntermediateField.adjoin ℚ ({ζ} : Set Qbar)
  refine le_antisymm (iSup_le fun φ ↦ ?_) ?_
  · let g := φ.comp e.symm.toAlgHom
    have hn : NeZero (Ideal.absNorm I.val) := ⟨btK_absNorm_ne_zero I⟩
    have hpow : g x.toGeneric ^ Ideal.absNorm I.val = 1 := by
      rw [← map_pow, ← map_one g]
      apply congrArg g
      refine Subtype.ext (funext fun i ↦ ?_)
      obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I AllR i
      change btC_eval (DeligneRibet.mk I AllR a) x ^ Ideal.absNorm I.val = 1
      rw [hx, pow_right_comm, hz.pow_eq_one, one_pow]
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hpow
    have hg : g x.toGeneric ∈ K :=
      hi ▸ pow_mem (show ζ ∈ K from IntermediateField.mem_adjoin_simple_self ℚ ζ) i
    have hall (y : E) : g y ∈ K := by
      have hs : y ∈ Submodule.span ℚ (integralRayClassOrder ℚ Qbar I AllR : Set E) :=
        (integralRayClassOrder_spec ℚ Qbar I AllR).2.1.symm ▸ Submodule.mem_top
      induction hs using Submodule.span_induction with
      | zero => rw [map_zero]; exact K.zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact K.add_mem ha hb
      | smul c a _ ha => rw [map_smul, Algebra.smul_def]; exact K.mul_mem (K.algebraMap_mem c) ha
      | mem a ha =>
        let j : Ray I →+* Qbar := g.toRingHom.comp (integralRayClassOrder ℚ Qbar I AllR).val.toRingHom
        have hl : Algebra.adjoin ℤ {x} ≤ (K.toSubalgebra.restrictScalars ℤ).comap j.toIntAlgHom := by
          rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
          exact hg
        exact hl (btR_generate hz hx (⟨a, ha⟩ : integralRayClassOrder ℚ Qbar I AllR))
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a, rfl⟩
    exact show φ a ∈ K by rw [← e.symm_apply_apply a]; exact hall (e a)
  · let φ : E →ₐ[ℚ] Qbar :=
      (Pi.evalAlgHom ℚ (fun _ : DR I ↦ Qbar) 1).comp (genericRayClassSubalgebra ℚ Qbar I AllR).val
    apply le_trans _ (le_iSup (fun P : A →ₐ[ℚ] Qbar ↦ pointField P) (φ.comp e.toAlgHom))
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    refine IntermediateField.subset_adjoin ℚ _ ⟨e.symm x.toGeneric, ?_⟩
    have h1 := hx 1
    rw [map_one, Submonoid.coe_one, map_one, pow_one] at h1
    exact (congrArg φ (e.apply_symm_apply x.toGeneric)).trans h1

/-- The canonical scalar extension of a spanning order is an isomorphism.
Record the formula on pure tensors to compare the lifts. -/
private theorem btQ_tensor {A F E : Type u} [CommRing A] [Field F] [Algebra A F]
    [IsDomain A] [IsFractionRing A F] [CommRing E] [Algebra F E] [Algebra A E]
    [IsScalarTower A F E] (O : Subalgebra A E) (hO : Submodule.span F (O : Set E) = ⊤) :
    ∃ e : (F ⊗[A] O) ≃ₐ[F] E, ∀ x : O, e (1 ⊗ₜ[A] x) = x.val := by
  let g : (F ⊗[A] O) →ₐ[F] E := Algebra.TensorProduct.lift (Algebra.ofId F E) O.val
    fun _ _ ↦ Commute.all _ _
  have hg (x : O) : g (1 ⊗ₜ[A] x) = x.val := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj A⁰ (TensorProduct.mk A F O 1) z
    have he : algebraMap A F s • z = (1 : F) ⊗ₜ[A] x := (algebraMap_smul F (s : A) z).trans hx
    have h0 : x.val = 0 := by rw [← hg, ← he, map_smul, hz, smul_zero]
    have hx0 : x = 0 := Subtype.ext h0
    rw [hx0, TensorProduct.tmul_zero] at he
    exact (smul_eq_zero.mp he).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2)
  have hsurj : Function.Surjective g := by
    refine (LinearMap.range_eq_top (f := g.toLinearMap)).mp (top_unique ?_)
    rw [← hO, Submodule.span_le]
    exact fun x hx ↦ ⟨1 ⊗ₜ[A] (⟨x, hx⟩ : O), hg ⟨x, hx⟩⟩
  exact ⟨AlgEquiv.ofBijective g ⟨hinj, hsurj⟩, hg⟩

section IntegralImages

variable (F : Type u) [Field F] [NumberField F]

/-- The image of an integral lambda subring under a map commuting with the lifts
inherits the lambda structure. The Frobenius congruence maps down along the
surjection onto the image. -/
private theorem btQ_image {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Algebra (𝓞 F) A] [Algebra (𝓞 F) B]
    [IsScalarTower (𝓞 F) F A] [IsScalarTower (𝓞 F) F B]
    (ψA : (Ideal (𝓞 F))⁰ →* (A →ₐ[F] A)) (ψB : (Ideal (𝓞 F))⁰ →* (B →ₐ[F] B))
    (O : Subalgebra (𝓞 F) A) (hO : IsIntegralLambdaSubring F ψA O) (φ : A →ₐ[F] B)
    (hφ : ∀ a x, φ (ψA a x) = ψB a (φ x)) :
    IsIntegralLambdaSubring F ψB ((φ.restrictScalars (𝓞 F)).comp O.val).range := by
  obtain ⟨hint, L, hL⟩ := hO
  let f := (φ.restrictScalars (𝓞 F)).comp O.val
  let g := f.rangeRestrict
  have hg (a : (Ideal (𝓞 F))⁰) (x : O) :
      (g (L.psi a x) : B) = ψB a (g x : B) := (congrArg φ (hL a x)).trans (hφ a x)
  let ψ (a : (Ideal (𝓞 F))⁰) : f.range →ₐ[𝓞 F] f.range :=
    ((ψB a).restrictScalars (𝓞 F) |>.comp f.range.val).codRestrict f.range fun y ↦ by
      obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
      exact ⟨L.psi a x, hg a x⟩
  refine ⟨?_, ⟨{ toFun := ψ, map_one' := ?_, map_mul' := ?_ }, ?_⟩, fun _ _ ↦ rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact (hint x x.property).map (φ.restrictScalars (𝓞 F))
  · exact AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_one ψB) (y : B))
  · exact fun a b ↦ AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_mul ψB a b) (y : B))
  · intro v y
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
    have he : g (L.psi (primeIdeal v) x) = ψ (primeIdeal v) (g x) :=
      Subtype.ext (hg _ x)
    have hm := Ideal.mem_map_of_mem g.toRingHom (L.frobenius v x)
    have hcomp : g.toRingHom.comp (algebraMap (𝓞 F) O) = algebraMap (𝓞 F) f.range :=
      RingHom.ext g.commutes
    rw [Ideal.map_map] at hm
    have hm' : g.toRingHom (L.psi (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal) ∈
        v.asIdeal.map (algebraMap (𝓞 F) f.range) := hcomp ▸ hm
    show ψ (primeIdeal v) (g x) - g x ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (algebraMap (𝓞 F) f.range)
    rw [← he, ← map_pow, ← map_sub]
    exact hm'

end IntegralImages

private theorem btQ_extend {B : Type} [CommRing B] [Algebra (𝓞 ℚ) B]
    (ψ : QIdeal →* (B →ₐ[𝓞 ℚ] B)) (e : B ≃ₐ[𝓞 ℚ] Ray I)
    (he : ∀ a x, e (ψ a x) = (integralRayClassLambda ℚ Qbar I AllR).psi a (e x)) :
    ∃ t : (ℚ ⊗[𝓞 ℚ] B) ≃ₐ[ℚ] GenericRayClassAlgebra ℚ Qbar I AllR,
      (∀ b, t (1 ⊗ₜ[𝓞 ℚ] b) = (e b).toGeneric) ∧
      ∀ a z, t (baseChangeAlgHom ℚ (ψ a) z) = genericRayClassPsi ℚ Qbar I AllR a (t z) := by
  obtain ⟨s, hs⟩ := btQ_tensor (F := ℚ) _ (integralRayClassOrder_spec ℚ Qbar I AllR).2.1
  let t := (Algebra.TensorProduct.congr AlgEquiv.refl e).trans s
  have ht (b : B) : t (1 ⊗ₜ[𝓞 ℚ] b) = (e b).toGeneric := by
    change s (Algebra.TensorProduct.map (AlgHom.id (𝓞 ℚ) ℚ) e.toAlgHom (1 ⊗ₜ[𝓞 ℚ] b)) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact hs (e b)
  refine ⟨t, ht, fun a z ↦ ?_⟩
  have hg : t.toAlgHom.comp (baseChangeAlgHom ℚ (ψ a)) =
      (genericRayClassPsi ℚ Qbar I AllR a).comp t.toAlgHom := by
    ext b
    have hb : baseChangeAlgHom ℚ (ψ a) (1 ⊗ₜ[𝓞 ℚ] b) = (1 : ℚ) ⊗ₜ[𝓞 ℚ] ψ a b :=
      Algebra.TensorProduct.map_tmul (AlgHom.id (𝓞 ℚ) ℚ) (ψ a) 1 b
    change t (baseChangeAlgHom ℚ (ψ a) (1 ⊗ₜ[𝓞 ℚ] b)) =
      genericRayClassPsi ℚ Qbar I AllR a (t (1 ⊗ₜ[𝓞 ℚ] b))
    rw [hb, ht, ht, he]
    exact (integralRayClassOrder_spec ℚ Qbar I AllR).1.2.choose_spec a (e b)
  exact DFunLike.congr_fun hg z

/-- Transfer maximality across the generic comparison in both directions. -/
private theorem btQ_order {B : Type} [CommRing B] [Algebra (𝓞 ℚ) B]
    (ψ : QIdeal →* ((ℚ ⊗[𝓞 ℚ] B) →ₐ[ℚ] (ℚ ⊗[𝓞 ℚ] B)))
    (e : B ≃ₐ[𝓞 ℚ] Ray I)
    (t : (ℚ ⊗[𝓞 ℚ] B) ≃ₐ[ℚ] GenericRayClassAlgebra ℚ Qbar I AllR)
    (ht : ∀ b, t (1 ⊗ₜ[𝓞 ℚ] b) = (e b).toGeneric)
    (hc : ∀ a z, t (ψ a z) = genericRayClassPsi ℚ Qbar I AllR a (t z)) :
    IsMaximalIntegralLambdaOrder ℚ ψ
      (Algebra.TensorProduct.includeRight (R := 𝓞 ℚ) (A := ℚ) (B := B)).range := by
  let g := Algebra.TensorProduct.includeRight (R := 𝓞 ℚ) (A := ℚ) (B := B)
  let O := integralRayClassOrder ℚ Qbar I AllR
  let φ := genericRayClassPsi ℚ Qbar I AllR
  have hO := integralRayClassOrder_spec ℚ Qbar I AllR
  have hm (z : ℚ ⊗[𝓞 ℚ] B) : z ∈ g.range ↔ t z ∈ O := by
    constructor
    · rintro ⟨b, rfl⟩
      exact (ht b).symm ▸ (e b).property
    · intro h
      obtain ⟨b, hb⟩ := e.surjective (⟨t z, h⟩ : O)
      exact ⟨b, t.injective ((ht b).trans (congrArg IntegralRayClassAlgebra.toGeneric hb))⟩
  refine ⟨?_, top_unique (fun z _hz ↦ ?_), fun D hD z hz ↦ (hm z).mpr ?_⟩
  · have h : ∀ a z, t.symm (φ a z) = ψ a (t.symm z) := by
      intro a z
      apply t.injective
      rw [hc, t.apply_symm_apply, t.apply_symm_apply]
    have he : g.range = ((t.symm.toAlgHom.restrictScalars (𝓞 ℚ)).comp O.val).range := by
      ext z
      rw [hm]
      constructor
      · exact fun hz ↦ ⟨⟨t z, hz⟩, t.symm_apply_apply z⟩
      · rintro ⟨x, rfl⟩
        exact show t (t.symm x.val) ∈ O by rw [t.apply_symm_apply]; exact x.property
    rw [he]
    exact btQ_image ℚ φ ψ O hO.1 _ h
  · clear _hz
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul c b =>
      have h : (1 : ℚ) ⊗ₜ[𝓞 ℚ] b ∈ g.range := ⟨b, rfl⟩
      have h' := Submodule.smul_mem (Submodule.span ℚ (g.range : Set (ℚ ⊗[𝓞 ℚ] B))) c
        (Submodule.subset_span h)
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h'
  · exact hO.2.2 _ (btQ_image ℚ ψ φ D hD t.toAlgHom hc) ⟨⟨z, hz⟩, rfl⟩

/-- Use the image of the periodic ring in its generic fibre as the maximal order.
The maps are isomorphisms level by level, so the pro-ring triangles use the same level. -/
private theorem btQ_three (𝒳 : FullLambdaScheme ℚ)
    (h : letI : IsSeparated (𝒳.scheme ↘ specA ℚ) := 𝒳.separated
         ∀ I : QIdeal, ExistsLambdaAlgEquiv (periodicRingPsi ℚ 𝒳.lambda I AllR)
           (integralRayClassLambda ℚ Qbar I AllR).psi) : QuestionQ3 ℚ Qbar AllR := by
  let : IsSeparated (𝒳.scheme ↘ specA ℚ) := 𝒳.separated
  choose e he using h
  choose t ht hc using fun I ↦ btQ_extend _ (e I) (he I)
  let B (I : QIdeal) := PeriodicRing ℚ 𝒳.lambda I AllR
  let g (I : QIdeal) := Algebra.TensorProduct.includeRight (R := 𝓞 ℚ) (A := ℚ) (B := B I)
  let O (I : QIdeal) := (g I).range
  have hm (I : QIdeal) (b : B I) : (1 : ℚ) ⊗ₜ[𝓞 ℚ] b ∈ O I := ⟨b, rfl⟩
  have ho (I : QIdeal) : IsMaximalIntegralLambdaOrder ℚ
      (periodicRingBaseChangePsi ℚ 𝒳.lambda I AllR) (O I) :=
    btQ_order _ (e I) (t I) (ht I) (hc I)
  have hb (I : QIdeal) : Function.Bijective (toSubalgebraTensor (O I) (hm I)) := by
    refine ⟨fun x y hxy ↦ (e I).injective ?_, (g I).rangeRestrict_surjective⟩
    exact Subtype.ext ((ht I x).symm.trans ((congrArg (t I) (congrArg Subtype.val hxy)).trans (ht I y)))
  let d (I : QIdeal) := AlgEquiv.ofBijective _ (hb I)
  refine ⟨𝒳, O, ho, hm, fun I ↦ ⟨(hb I).1, ?_⟩, fun I ↦ ?_, fun I ↦ ?_⟩
  · rw [AddMonoidHom.range_eq_top.mpr (hb I).2]
    have : Subsingleton (O I ⧸ (⊤ : AddSubgroup (O I))) := QuotientAddGroup.subsingleton_quotient_top
    infer_instance
  · let f := periodicRingTransition ℚ 𝒳.lambda I I dvd_rfl AllR
    refine ⟨I, dvd_rfl, f.toRingHom.comp (d I).symm.toRingEquiv.toRingHom, fun y ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := (d I).surjective y
      exact (congrArg (fun z ↦ (1 : ℚ) ⊗ₜ[𝓞 ℚ] f z) ((d I).symm_apply_apply b)).trans
        (Algebra.TensorProduct.map_tmul (AlgHom.id (𝓞 ℚ) ℚ) f 1 b).symm
    · exact congrArg f ((d I).symm_apply_apply x)
  · obtain ⟨L, hL⟩ := (ho I).1.2
    let u := (d I).symm.trans (e I)
    have hu (y : O I) : (u y).toGeneric = t I y.val := by
      exact (ht I ((d I).symm y)).symm.trans
        (congrArg (fun z : O I ↦ t I z.val) ((d I).apply_symm_apply y))
    refine ⟨L, hL, u, fun a y ↦ ?_⟩
    have hl := (integralRayClassOrder_spec ℚ Qbar I AllR).1.2.choose_spec a (u y)
    exact Subtype.ext ((hu _).trans ((congrArg (t I) (hL a y)).trans ((hc I a y.val).trans
      ((congrArg (genericRayClassPsi ℚ Qbar I AllR a) (hu y).symm).trans hl.symm))))

end RationalQuestions

/-- Paper: Complete B.1.2, (B.1.2.1)–(B.1.2.3), (Q1)–(Q2), pp. 600–601. Non-vacuity and
nontriviality witness for `periodicLocus`, `PeriodicRing`, `periodicGeomPoints`,
`periodicRingPsi`, `periodicFieldAt`, and `ExistsLambdaAlgEquiv`: on `𝔾_m / Spec (𝓞_ℚ)` with
power lifts `ψ_𝔞(T) = T^{N𝔞}` at the modulus `𝔣 = (3)∞`, the periodic locus `𝔾_m((3)∞)` is
isomorphic to `Spec (𝓞_ℚ[X]/(X^3 - 1))`, its ring of global functions `PeriodicRing` is
isomorphic to `𝓞_ℚ[X]/(X^3 - 1)`, it has `3` geometric generic points (`1, ζ_3, ζ_3^2`), its
induced `Λ_A`-action `periodicRingPsi` is non-identity (at `I = (3)`, `ψ_{(3)}(X) = 1 ≠ X`) and
satisfies `ExistsLambdaAlgEquiv` with the integral ray class algebra `R((3)∞)`, and its periodic
field `periodicFieldAt` equals `ℚ((3)∞) = ℚ(ζ_3)` of degree `2` over `ℚ`. -/
theorem gm_rational_three_periodicLocus_witness :
    ∃ (𝒳 : FullLambdaScheme ℚ) (I : (Ideal (𝓞 ℚ))⁰),
      letI : IsSeparated (𝒳.scheme ↘ specA ℚ) := 𝒳.separated
      IsMultiplicativeGroupWithPowerLifts 𝒳 ∧
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      Nonempty (periodicLocus ℚ 𝒳.lambda I Set.univ ≅
        Spec (CommRingCat.of
          (Polynomial (𝓞 ℚ) ⧸ Ideal.span {(Polynomial.X : Polynomial (𝓞 ℚ)) ^ 3 - 1}))) ∧
      Nonempty (PeriodicRing ℚ 𝒳.lambda I Set.univ ≃ₐ[𝓞 ℚ]
        (Polynomial (𝓞 ℚ) ⧸ Ideal.span {(Polynomial.X : Polynomial (𝓞 ℚ)) ^ 3 - 1})) ∧
      (periodicGeomPoints ℚ (AlgebraicClosure ℚ) 𝒳.lambda I Set.univ).ncard = 3 ∧
      periodicRingPsi ℚ 𝒳.lambda I Set.univ I ≠ 1 ∧
      ExistsLambdaAlgEquiv (periodicRingPsi ℚ 𝒳.lambda I Set.univ)
        (integralRayClassLambda ℚ (AlgebraicClosure ℚ) I Set.univ).psi ∧
      periodicFieldAt ℚ (AlgebraicClosure ℚ) 𝒳.lambda I Set.univ =
        rayClassField ℚ (AlgebraicClosure ℚ) I Set.univ ∧
      Module.finrank ℚ (periodicFieldAt ℚ (AlgebraicClosure ℚ) 𝒳.lambda I Set.univ) = 2 := by
  obtain ⟨-, I, hI, ⟨-, f, -, hf⟩, -⟩ := rational_rayClassAlgebra_witness
  let : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
  have hJ : btQ_J I = btE_J := by
    rw [btQ_J, btR_three_norm I hI]
    rfl
  have he := btQ_sheaf I
  rw [hJ] at he
  have heq := btQ_two I
  have hne : periodicRingPsi ℚ (btD_gm ℚ).lambda I Set.univ I ≠ 1 := by
    intro h
    obtain ⟨e, he'⟩ := heq
    obtain ⟨b, rfl⟩ := e.surjective f
    have ht := he' I b
    rw [h, AlgHom.one_apply] at ht
    apply hf
    exact (congrArg (fun y ↦ y.toGeneric.toFun 1) ht).trans
      ((btR_psi_apply I I _ 1).trans (by rw [mul_one]))
  obtain ⟨u, hu⟩ := btR_limit
  obtain ⟨ζ, hz, hx⟩ := hu I
  have hfield := btQ_field (x := u.toFamily I) hz hx
  rw [btR_three_norm I hI] at hz
  let z := Units.mk0 ζ (hz.ne_zero (by decide))
  have hf := (btH_periodicFieldAt I hI he (z := z) hz).trans hfield.symm
  obtain ⟨j⟩ := btE_laurent_quot_equiv (𝓞 ℚ)
  refine ⟨btD_gm ℚ, I, btD_gm_isPower ℚ, hI, ?_, ?_, ?_, hne, heq, hf, ?_⟩
  · rw [periodicLocus, he]
    obtain ⟨i⟩ := btE_quot_subscheme btE_J
    exact ⟨i ≪≫ Scheme.Spec.mapIso j.symm.toCommRingCatIso.op⟩
  · obtain ⟨r, -, hr, hk, -⟩ := btH_exists_res I btE_J he
    obtain ⟨e, -⟩ := btH_quotEquiv r (Ideal.Quotient.mk btE_J) hr Ideal.Quotient.mk_surjective
      (fun p ↦ (hk p).trans Ideal.Quotient.eq_zero_iff_mem.symm)
    obtain ⟨e', -⟩ := btH_algEquiv (e.trans j)
    exact ⟨e'⟩
  · rw [btH_periodic_points I hI he, Set.ncard_image_of_injective _ btH_point_injective]
    exact hz.card_rootsOfUnity
  · rw [hf]
    exact btR_degree I hI

/-- Paper: Complete B.1.2, (Q1)–(Q4), (Q6), pp. 601–602. Non-vacuity witness for
`QuestionQ1`, `QuestionQ2`, `QuestionQ3`, `QuestionQ4For`, `IsLambdaGeometric`, `periodicField`, `QuestionQ6`,
and `QuestionQ6Stable` in unit rank zero: over `F = ℚ` with the real place `S = Set.univ`, the
multiplicative group `𝔾_m / Spec (𝓞_ℚ)` with power lifts `ψ_𝔞(T) = T^{N𝔞}` gives a positive
answer to `(Q1)`–`(Q3)` ([BdS3, Theorem 1.4(1)]), witnesses `QuestionQ4For` for `ℚ` via
Kronecker–Weber (`ℚ^ab ≤ ℚ_Per(𝔾_m)`), and yields a dense `ψ`-stable finitely generated
`𝓞_ℚ`-subalgebra of `varprojlim_𝔞 R(∞𝔞)` witnessing `(Q6)` in its strengthened stable form. -/
theorem gm_rational_questions_witness :
    QuestionQ1 ℚ (AlgebraicClosure ℚ) Set.univ ∧
    QuestionQ2 ℚ (AlgebraicClosure ℚ) Set.univ ∧
    QuestionQ3 ℚ (AlgebraicClosure ℚ) Set.univ ∧
    QuestionQ4For ℚ (AlgebraicClosure ℚ) ∧
    QuestionQ6Stable ℚ (AlgebraicClosure ℚ) Set.univ := by
  refine ⟨⟨btD_gm ℚ, fun I ↦ ?_⟩, ⟨btD_gm ℚ, btQ_two⟩,
    btQ_three (btD_gm ℚ) btQ_two, btQ_four, btQ_six⟩
  let : IsSeparated ((btD_gm ℚ).scheme ↘ specA ℚ) := (btD_gm ℚ).separated
  obtain ⟨e, he⟩ := btQ_two I
  obtain ⟨t, -, -⟩ := btQ_extend _ e he
  obtain ⟨u⟩ := periodicRing_baseChange_iso ℚ (btD_gm ℚ) I Set.univ
  exact btQ_one I (u.symm.trans t)

end Witnesses

end Masullo.AppendixB
