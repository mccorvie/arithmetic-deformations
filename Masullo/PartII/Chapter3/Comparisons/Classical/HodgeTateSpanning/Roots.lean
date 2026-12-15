module

public import Masullo.PartII.Chapter3.PrimewiseComparison.RootBasis
public import Mathlib.RingTheory.Derivation.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Roots
import Mathlib.Algebra.CharP.Lemmas

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Degree-one Cartier calculation
on a finite algebra obtained by adjoining p-th roots. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open TrivSqZeroExt MvPolynomial

universe u

section Roots

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "b" => algebraMap Z U
local notation "q" => Ideal.Quotient.mk (rootIdeal p y)
local notation "x" i:arg => (q (X i))

/-- Substitution of another family of roots. -/
theorem substitute {M : Type u} [CommRing M] (f : Z →+* M)
    (t : W → M) (ht : ∀ i, t i ^ p = f (y i)) :
    ∃ g : U →+* M, (∀ a, g (b a) = f a) ∧ ∀ i, g (x i) = t i := by
  let l := eval₂Hom f t
  have hl : rootIdeal p y ≤ RingHom.ker l := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub, map_pow]
    simp only [l, eval₂Hom_X', eval₂Hom_C, ht, sub_self]
  exact ⟨Ideal.Quotient.lift _ l hl, eval₂Hom_C _ _, eval₂Hom_X' _ _⟩

/-- Two substitutions are equal if they agree on coefficients and roots. -/
theorem root_ext {M : Type u} [CommRing M] (f g : U →+* M)
    (hb : ∀ a, f (b a) = g (b a)) (hx : ∀ i, f (x i) = g (x i)) : f = g := by
  have e : f.comp (q) = g.comp (q) := MvPolynomial.ringHom_ext hb hx
  exact RingHom.ext fun a => by
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact RingHom.congr_fun e w

/-- The coordinate vector fields exist because the defining equations
are p-th powers over the coefficients. -/
theorem root_partials [DecidableEq W] (hz : (p : Z) = 0) :
    ∃ D : W → Derivation Z U U, ∀ i j, D i (x j) = if j = i then 1 else 0 := by
  have hu : (p : U) = 0 := (map_natCast (b) p).symm.trans (by rw [hz, map_zero])
  suffices ∀ i, ∃ d : Derivation Z U U, ∀ j, d (x j) = if j = i then 1 else 0 by
    choose D hD using this
    exact ⟨D,hD⟩
  intro i
  let t (j : W) : DualNumber U := ⟨x j, if j = i then 1 else 0⟩
  let l := inlHom U U
  have ht (j) : t j ^ p = l (b (y j)) := by
    apply TrivSqZeroExt.ext
    · rw [fst_pow]
      exact (map_pow (q) _ p).symm.trans (rootBasis_mk_X_pow p y j)
    · rw [snd_pow, nsmul_eq_mul, hu, zero_mul]
      rfl
  obtain ⟨f,hb,hx⟩ := substitute p y (l.comp (b)) t ht
  have hf (a) : (f a).fst = a := RingHom.congr_fun
    (root_ext p y ((fstHom U U U).toRingHom.comp f) (RingHom.id _)
      (fun z => congrArg TrivSqZeroExt.fst (hb z))
      (fun j => congrArg TrivSqZeroExt.fst (hx j))) a
  let d : U →ₗ[Z] U :=
    { toFun := fun a => (f a).snd
      map_add' := fun a w => by rw [map_add, snd_add]
      map_smul' := fun z a => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, hb,
          DualNumber.snd_mul, RingHom.comp_apply]
        dsimp only [l]
        rw [inlHom_apply, fst_inl, snd_inl, zero_mul, add_zero] }
  refine ⟨Derivation.mk' d (fun a w => ?_), fun j => congrArg TrivSqZeroExt.snd (hx j)⟩
  change (f (a*w)).snd = a * (f w).snd + w * (f a).snd
  rw [map_mul, DualNumber.snd_mul, hf, hf, mul_comm (f a).snd]

variable [DecidableEq W]

private theorem root_induction (P : U → Prop) (hc : ∀ a, P (b a))
    (ha : ∀ a d, P a → P d → P (a+d)) (hm : ∀ a i, P a → P (a * x i)) (a : U) : P a := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  induction z using MvPolynomial.induction_on with
  | C c => exact hc c
  | add _ _ h₁ h₂ => rw [map_add]; exact ha _ _ h₁ h₂
  | mul_X _ i h => rw [map_mul]; exact hm _ i h

/-- The coordinate partials commute on the entire algebra. -/
theorem root_commute (D : W → Derivation Z U U) (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (i j : W) : Function.Commute (D i) (D j) := by
  intro a
  induction a using root_induction p y with
  | hc a => simp only [Derivation.map_algebraMap, map_zero]
  | ha a d h k => rw [map_add, map_add, map_add, map_add, h, k]
  | hm a k h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, h, hx]
    split_ifs <;> simp only [map_zero, Derivation.map_one_eq_zero] <;> ring

private theorem iterate_mul (d : Derivation Z U U) (z : U) (hz : d (d z) = 0)
    (a : U) (n : ℕ) :
    d^[n+1] (a * z) = d^[n+1] a * z + ((n+1 : ℕ) : U) * d^[n] a * d z := by
  induction n with
  | zero => simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      Derivation.leibniz, smul_eq_mul]; ring
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_add]
    simp only [Derivation.leibniz, smul_eq_mul, hz, map_add, Derivation.map_natCast,
      Derivation.map_one_eq_zero, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
    ring

private theorem nilpotent (D : W → Derivation Z U U) (hz : (p : Z) = 0)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0) (i : W) (a : U) :
    (D i)^[p] a = 0 := by
  have hu : (p : U) = 0 := (map_natCast (b) p).symm.trans (by rw [hz, map_zero])
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
  induction a using root_induction p y with
  | hc a =>
    have e : ∀ n : ℕ, (D i)^[n+1] (b a) = 0 := fun n => by
      rw [Function.iterate_succ_apply, Derivation.map_algebraMap]
      exact Function.iterate_fixed (map_zero _) _
    have h := e (p-1)
    rwa [he] at h
  | ha a d h k =>
    have e (n : ℕ) : (D i)^[n] (a+d) = (D i)^[n] a + (D i)^[n] d := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [e, h, k, add_zero]
  | hm a j h =>
    have h' : D i (D i (x j)) = 0 := by
      rw [hx]; split <;> simp
    have e := iterate_mul p y (D i) (x j) h' a (p-1)
    rw [he, hu, h, zero_mul, zero_mul, zero_mul, add_zero] at e
    exact e

private theorem constants [Fintype W] (D : W → Derivation Z U U) (hz : (p : Z) = 0)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (a : U) (ha : ∀ i, D i a = 0) : a ∈ Set.range (b) := by
  apply HodgeTateZero.root_constants p y hz
  intro f hb hf
  have h (w : U) : (f w).snd = ∑ i, D i w * (f (x i)).snd := by
    induction w using root_induction p y with
    | hc a => simp only [hb, inlHom_apply, snd_inl, Derivation.map_algebraMap, zero_mul,
        Finset.sum_const_zero]
    | ha _ _ h k => rw [map_add, snd_add, h, k, ← Finset.sum_add_distrib]
                    simp only [map_add, add_mul]
    | hm w j h =>
      rw [map_mul, DualNumber.snd_mul, hf, hf, h, Finset.sum_mul]
      simp only [Derivation.leibniz, smul_eq_mul, hx, mul_ite, mul_one, mul_zero,
        add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  refine TrivSqZeroExt.ext (hf a) ?_
  rw [h, inlHom_apply, snd_inl]
  simp only [ha, zero_mul, Finset.sum_const_zero]


variable [Fintype W]

-- Integrate by parts until the last power. The primitive preserves
-- independence of the coordinates already processed.
private theorem integrate_one (D : W → Derivation Z U U) (hz : (p : Z) = 0)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (i : W) (a : U) (ht : ∀ j, D j ((D i)^[p-1] a) = 0) :
    ∃ (g : U) (z : Z), a = D i g + b z * (x i)^(p-1) ∧
      ∀ j, i ≠ j → D j a = 0 → D j g = 0 := by
  have step (k : ℕ) (hk : k ≤ p-1) :
      ∃ (g : U) (z : Z), (x i)^k * (D i)^[k] a = D i g + b z * (x i)^(p-1) ∧
        ∀ j, i ≠ j → D j a = 0 → D j g = 0 := by
    induction hk using Nat.decreasingInduction with
    | self =>
      obtain ⟨z,hz⟩ := constants p y D hz hx _ ht
      exact ⟨0,z,by rw [map_zero, zero_add, hz, mul_comm],fun _ _ _ => map_zero _⟩
    | of_succ k hk ih =>
      obtain ⟨g,z,hg,hd⟩ := ih
      have hu : IsUnit ((k+1 : ℕ) : Z) := by
        have hc := hp.out.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (show k+1 < p by omega))
        have he : IsCoprime (p : Z) ((k+1 : ℕ) : Z) := by
          simpa only [Int.cast_natCast, eq_intCast] using hc.isCoprime.map (Int.castRingHom Z)
        rw [hz] at he
        exact isCoprime_zero_left.mp he
      obtain ⟨v,hv⟩ := hu.exists_left_inv
      refine ⟨v • ((x i)^(k+1) * (D i)^[k] a - g), -(v*z), ?_, fun j hij hj => ?_⟩
      · have hv' := congrArg (b) hv
        rw [map_mul, map_natCast, map_one] at hv'
        rw [Derivation.map_smul_of_tower, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
          Nat.add_sub_cancel, hx, ite_eq_left rfl, ← Function.iterate_succ_apply' (D i) k a,
          Nat.succ_eq_add_one, smul_eq_mul, hg,
          Algebra.smul_def, smul_eq_mul, nsmul_eq_mul, smul_eq_mul, map_neg, map_mul]
        linear_combination - ((x i)^k * (D i)^[k] a) * hv'
      · have e : D j ((D i)^[k] a) = 0 := by
          rw [(root_commute p y D hx j i).iterate_right k a, hj]
          exact Function.iterate_fixed (map_zero _) _
        rw [Derivation.map_smul_of_tower, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hx,
          ite_eq_right hij, e, hd j hij hj, smul_zero, smul_zero, smul_zero, smul_zero,
          add_zero, sub_zero, smul_zero]
  simpa only [pow_zero, one_mul, Function.iterate_zero_apply] using step 0 (Nat.zero_le _)

/-- Integrate a closed form on the root algebra. Only the exponents p−1
remain and their coefficients lie in the original ring. -/
theorem root_integrate (D : W → Derivation Z U U) (hz : (p : Z) = 0)
    (hx : ∀ i j, D i (x j) = if j = i then 1 else 0)
    (a : W → U) (ha : ∀ i j, D i (a j) = D j (a i)) :
    ∃ (g : U) (z : W → Z), ∀ i, a i = D i g + b (z i) * (x i)^(p-1) := by
  suffices ∀ s : Finset W, (∀ j, j ∉ s → a j = 0) →
      ∃ (g : U) (z : W → Z), ∀ i, a i = D i g + b (z i) * (x i)^(p-1) from
    this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing a with
  | empty =>
    intro he
    exact ⟨0,fun _ => 0,fun i => by rw [he i (Finset.notMem_empty _), map_zero, map_zero,
      zero_mul, add_zero]⟩
  | @insert i s _hi ih =>
    intro hs
    have ht (j) : D j ((D i)^[p-1] (a i)) = 0 := by
      rw [(root_commute p y D hx j i).iterate_right _ _, ha, ← Function.iterate_succ_apply,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos]
      exact nilpotent p y D hz hx i _
    obtain ⟨g,z,hg,hg'⟩ := integrate_one p y D hz hx i (a i) ht
    let c (j : W) := if i = j then b z * (x i)^(p-1) else 0
    have hc (j k) : D j (c k) = D k (c j) := by
      by_cases e : j = k
      · rw [e]
      unfold c
      split_ifs with h h' h'
      · exact (e (h'.symm.trans h)).elim
      · simp [Derivation.leibniz, hx, h']
      · simp [Derivation.leibniz, hx, h]
      · rw [map_zero, map_zero]
    let a' (j : W) := a j - D j g - c j
    have ha' (j k) : D j (a' k) = D k (a' j) := by
      unfold a'
      rw [map_sub, map_sub, map_sub, map_sub, ha, root_commute p y D hx j k g, hc]
    have hs' (j) (hj : j ∉ s) : a' j = 0 := by
      unfold a' c
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, hg, add_sub_cancel_left, sub_self]
      have e := hs j (by simp [hj, Ne.symm h])
      rw [ite_eq_right h, hg' j h (by rw [ha,e,map_zero]), e, sub_zero, sub_zero]
    obtain ⟨w,v,hw⟩ := ih a' ha' hs'
    refine ⟨g+w,fun j => v j + if i = j then z else 0,fun j => ?_⟩
    have e := hw j
    unfold a' c at e
    rw [map_add, map_add]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl] at e ⊢
      rw [add_mul]
      exact sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp e) |>.trans (by abel)
    rw [ite_eq_right h, map_zero, add_zero]
    rw [ite_eq_right h, sub_zero] at e
    exact (sub_eq_iff_eq_add.mp e).trans (by abel)

end Roots

end Masullo.ADIV.PrimeComparison.HodgeTateForms
