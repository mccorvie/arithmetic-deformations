module

public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations

/-! Complete, Part I, Chapter 3.

ADII v1, §6.2, Proposition 6.2.1. Integration on the special fibre.

We eliminate auxiliary coordinates in descending order, in the original ordered
wedge basis. After removing the wedges ending in a given variable, the cocycle
equation forces all remaining coefficients into the kernel of its derivative.
Thus only the normal derivatives need to be computed in the coordinates of (6.2.2).
-/

noncomputable section
namespace Masullo.ADII.NormalComparison

open CategoryTheory Limits
open scoped Pointwise

section Coefficients

open PDPoly
variable {A : Type} [CommRing A] {k : ℕ}
local notation "E" => Fin k →₀ ℕ
local notation "W" => PDPoly A k
local notation "B" => PDPoly.basis A k
local notation "N" => pdSystem (PDPoly.gamma A k)

private theorem filtration_iff (n : ℕ) (p : W) :
    p ∈ (gamma A k).pdFiltration n ↔ ∀ a : E, a.degree < n → (B).repr p a = 0 := by
  change p ∈ ((gamma A k).pdFiltration n).restrictScalars A ↔ _
  rw [pdFiltration_eq_span, Module.Basis.mem_span_image, Finsupp.support_subset_iff]
  simp only [Set.mem_ofPred_eq, not_le]

-- A residue remembers the exact coefficients below degree n and all the
-- higher coefficients modulo n!. The second condition matters for separation.
private theorem congr_iff (n : ℕ) (p q : W) :
    Ideal.Quotient.mk ((N).level n) p = Ideal.Quotient.mk _ q ↔
      (∀ a : E, a.degree < n → (B).repr p a = (B).repr q a) ∧
      ∀ a : E, (n.factorial : A) ∣ (B).repr p a - (B).repr q a := by
  rw [Ideal.Quotient.eq]
  change p - q ∈ (n.factorial : W) • (gamma A k).pdFiltration n ↔ _
  rw [Submodule.mem_smul_pointwise_iff_exists]
  have scale (t : W) (a : E) :
      (B).repr ((n.factorial : W) • t) a = (n.factorial : A) * (B).repr t a := by
    rw [smul_eq_mul, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  constructor
  · rintro ⟨t, ht, he⟩
    have hs (a : E) : (B).repr p a - (B).repr q a = (n.factorial : A) * (B).repr t a := by
      rw [← Finsupp.sub_apply, ← map_sub, ← he, scale]
    refine ⟨fun a ha => sub_eq_zero.mp ?_, fun a => ⟨_, hs a⟩⟩
    rw [hs, (filtration_iff n t).mp ht a ha, mul_zero]
  · rintro ⟨hl, hd⟩
    classical
    choose r hr using hd
    let s := ((B).repr (p - q)).support
    let v := Finsupp.onFinset s (fun a => if a ∈ s then r a else 0)
      (fun a h => by by_contra ha; exact h (ite_eq_right ha))
    have hv (a : E) (ha : a ∉ s) : (B).repr p a - (B).repr q a = 0 := by
      rw [← Finsupp.sub_apply, ← map_sub]
      exact Finsupp.notMem_support_iff.mp ha
    refine ⟨(B).repr.symm v, (filtration_iff _ _).mpr ?_, (B).ext_elem_iff.mpr ?_⟩
    · intro a ha
      have h : a ∉ s := Finsupp.notMem_support_iff.mpr (by
        rw [map_sub, Finsupp.sub_apply, hl a ha, sub_self])
      rw [LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, ite_eq_right h]
    · intro a
      rw [scale, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply, map_sub, Finsupp.sub_apply]
      split
      · exact (hr a).symm
      · next h => rw [hv a h, mul_zero]

private def coeff (x : (N).limit) (a : E) : A :=
  (B).repr (Quotient.out (x.val (a.degree + 1))) a

private theorem coeff_agrees (x : (N).limit) (n : ℕ) (p : W)
    (hp : x.val n = Ideal.Quotient.mk _ p) (a : E) (ha : a.degree < n) :
    coeff x a = (B).repr p a := by
  have h := (N).compat x (Nat.succ_le_of_lt ha)
  rw [hp, Ideal.Quotient.factor_mk, ← Quotient.out_eq (x.val (a.degree+1))] at h
  exact (((congr_iff _ _ _).mp h).1 a (Nat.lt_succ_self _)).symm

private theorem coeff_ext {x y : (N).limit} (h : ∀ a, coeff x a = coeff y a) : x = y := by
  apply Subtype.ext
  funext n
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val n)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (y.val n)
  rw [← hp, ← hq, congr_iff]
  refine ⟨fun a ha => by rw [← coeff_agrees x _ _ hp.symm a ha,
    ← coeff_agrees y _ _ hq.symm a ha, h], fun a => ?_⟩
  let m := n + a.degree + 1
  have hm : n ≤ m := by dsimp [m]; omega
  have ha : a.degree < m := by dsimp [m]; omega
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val m)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y.val m)
  have hx := (N).compat x hm
  have hy := (N).compat y hm
  rw [← hr, Ideal.Quotient.factor_mk, ← hp, congr_iff] at hx
  rw [← hs, Ideal.Quotient.factor_mk, ← hq, congr_iff] at hy
  have he := h a
  rw [coeff_agrees x _ _ hr.symm a ha, coeff_agrees y _ _ hs.symm a ha] at he
  simpa only [he, sub_sub_sub_cancel_left] using dvd_sub (hy.2 a) (hx.2 a)

private theorem coeff_of (p : W) (a : E) : coeff ((N).of p) a = (B).repr p a :=
  coeff_agrees _ (a.degree + 1) p rfl _ (Nat.lt_succ_self _)

private theorem coeff_zero (a : E) : coeff (0 : (N).limit) a = 0 := by
  rw [← map_zero (N).of, coeff_of, map_zero, Finsupp.zero_apply]

private theorem limit_torsionFree [IsAddTorsionFree A] : IsAddTorsionFree (N).limit := by
  have scale (n : ℕ) (x : (N).limit) (a : E) : coeff (n • x) a = n • coeff x a := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val (a.degree+1))
    have hn : (n • x).val (a.degree+1) = Ideal.Quotient.mk _ (n • p) := by
      rw [map_nsmul, hp]
      rfl
    rw [coeff_agrees _ _ _ hn a (Nat.lt_succ_self _),
      coeff_agrees _ _ _ hp.symm a (Nat.lt_succ_self _), map_nsmul, Finsupp.smul_apply]
  refine ⟨fun n hn x y _ h => coeff_ext fun a =>
    eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) ?_⟩
  rw [← scale, ← scale, h]

private def raiseIndex (i : Fin k) : (E) ↪ (E) :=
  ⟨fun a => a + Finsupp.single i 1, add_left_injective _⟩

private theorem index_cases (i : Fin k) (a : E) :
    a i = 0 ∨ ∃ b, raiseIndex i b = a := by
  by_cases h : a i = 0
  · exact Or.inl h
  · exact Or.inr ⟨a - Finsupp.single i 1, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))⟩

private def raisePoly (i : Fin k) (p : W) : W :=
  (B).repr.symm (Finsupp.embDomain (raiseIndex i) ((B).repr p))

private theorem raisePoly_apply (i : Fin k) (p : W) (a : E) :
    (B).repr (raisePoly i p) (raiseIndex i a) = (B).repr p a := by
  rw [raisePoly, LinearEquiv.apply_symm_apply, Finsupp.embDomain_apply_self]

private theorem raisePoly_zero (i : Fin k) (p : W) (a : E) (ha : a i = 0) :
    (B).repr (raisePoly i p) a = 0 := by
  rw [raisePoly, LinearEquiv.apply_symm_apply]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨b, rfl⟩
  change (b + Finsupp.single i 1 : E) i = 0 at ha
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_one_ne_zero] at ha

private theorem raisePoly_congr (i : Fin k) (n : ℕ) (p q : W)
    (h : Ideal.Quotient.mk ((N).level n) p = Ideal.Quotient.mk _ q) :
    Ideal.Quotient.mk ((N).level n) (raisePoly i p) = Ideal.Quotient.mk _ (raisePoly i q) := by
  rw [congr_iff] at h ⊢
  constructor
  · intro a ha
    rcases index_cases i a with hz | ⟨b, rfl⟩
    · rw [raisePoly_zero i p a hz, raisePoly_zero i q a hz]
    · rw [raisePoly_apply, raisePoly_apply]
      change (b + Finsupp.single i 1).degree < n at ha
      rw [map_add, Finsupp.degree_single] at ha
      exact h.1 b (by omega)
  · intro a
    rcases index_cases i a with hz | ⟨b, rfl⟩
    · rw [raisePoly_zero i p a hz, raisePoly_zero i q a hz, sub_zero]
      exact dvd_zero _
    · rw [raisePoly_apply, raisePoly_apply]
      exact h.2 b

-- Raising one exponent integrates in this coordinate with zero integration constant.
private theorem integral (i : Fin k) (x : (N).limit) :
    ∃ y : (N).limit, (∀ a, coeff y (raiseIndex i a) = coeff x a) ∧
      ∀ a : E, a i = 0 → coeff y a = 0 := by
  choose p hp using fun n => Ideal.Quotient.mk_surjective (x.val n)
  let y : (N).limit := ⟨fun n => Ideal.Quotient.mk _ (raisePoly i (p n)), by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro n
    apply raisePoly_congr
    exact (congrArg (Ideal.Quotient.factor ((N).anti (Nat.le_succ n))) (hp (n+1))).trans
      (((N).compat x (Nat.le_succ n)).trans (hp n).symm)⟩
  refine ⟨y, fun a => ?_, fun a ha => ?_⟩
  · let n := (raiseIndex i a).degree + 1
    have ha : a.degree < n := by
      change a.degree < (a + Finsupp.single i 1).degree + 1
      rw [map_add, Finsupp.degree_single]
      omega
    rw [coeff_agrees y n (raisePoly i (p n)) rfl _ (Nat.lt_succ_self _),
      raisePoly_apply, coeff_agrees _ _ _ (hp n).symm a ha]
  · rw [coeff_agrees y (a.degree+1) (raisePoly i (p _)) rfl _ (Nat.lt_succ_self _),
      raisePoly_zero i _ a ha]

local notation "ι" => System.of (N)
local notation "cst" => RingHom.comp (ι) (algebraMap A W)

private theorem coeff_const (r : A) (a : E) :
    coeff (cst r) a = if (0 : E) = a then r else 0 := by
  have hz : B 0 = 1 := by
    rw [basis_apply]
    simp only [Finsupp.coe_zero, Pi.zero_apply, (gamma A k).dpow_zero (X_mem_augIdeal A k _),
      Finset.prod_const_one]
  rw [RingHom.comp_apply, coeff_of, Algebra.algebraMap_eq_smul_one, ← hz, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split <;> simp

-- The completed derivation obeys the PD rule by factorial cancellation.
private theorem dpow_deriv [IsAddTorsionFree A] (D : Derivation ℤ (N).limit (N).limit)
    (j : Fin k) (n : ℕ) :
    D (ι ((gamma A k).dpow (n+1) (X A k j))) =
      ι ((gamma A k).dpow n (X A k j)) * D (ι (X A k j)) := by
  let : IsAddTorsionFree (N).limit := limit_torsionFree
  have h (m : ℕ) : (m.factorial : (N).limit) * ι ((gamma A k).dpow m (X A k j)) =
      (ι (X A k j)) ^ m := by
    rw [← map_natCast (ι), ← map_mul, (gamma A k).factorial_mul_dpow_eq_pow (X_mem_augIdeal A k j),
      map_pow]
  apply eq_of_nsmul_eq_nsmul_of_addCommute (Nat.factorial_ne_zero (n+1)) (AddCommute.all _ _)
  rw [← map_nsmul D, nsmul_eq_mul, h, D.leibniz_pow, Nat.add_sub_cancel,
    nsmul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, ← h n]
  ring

private def lower (i : Fin k) : W →ₗ[A] W :=
  (B).repr.symm.toLinearMap.comp
    ((Finsupp.lcomapDomain (raiseIndex i) (raiseIndex i).injective).comp (B).repr.toLinearMap)

private theorem lower_coeff (i : Fin k) (p : W) (a : E) :
    (B).repr (lower i p) a = (B).repr p (raiseIndex i a) := by
  simp only [lower, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

private theorem lower_basis_zero (i : Fin k) (a : E) (ha : a i = 0) :
    lower i (B a) = 0 := by
  apply (B).ext_elem_iff.mpr
  intro b
  have h : a ≠ raiseIndex i b := by
    rintro rfl
    change (b + Finsupp.single i 1 : E) i = 0 at ha
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_one_ne_zero] at ha
  rw [lower_coeff, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right h,
    map_zero, Finsupp.zero_apply]

private theorem lower_basis_succ (i : Fin k) (b : E) :
    lower i (B (raiseIndex i b)) = B b := by
  apply (B).ext_elem_iff.mpr
  intro a
  simp only [lower_coeff, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply, (raiseIndex i).injective.eq_iff]

private theorem deriv_monomial [IsAddTorsionFree A] (i : Fin k)
    (D : Derivation ℤ (N).limit (N).limit)
    (hv : ∀ j, D (ι (X A k j)) = if j = i then 1 else 0) (a : E) :
    D (ι (B a)) = ι (lower i (B a)) := by
  let f (b : E) (j : Fin k) := ι ((gamma A k).dpow (b j) (X A k j))
  let s := Finset.univ.erase i
  have expand (b : E) : ι (B b) = f b i * ∏ j ∈ s, f b j := by
    rw [basis_apply, map_prod, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hz (t : Finset (Fin k)) (ht : i ∉ t) : D (∏ j ∈ t, f a j) = 0 := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, D.map_one_eq_zero]
    | @insert j t hj ih =>
      have hji : j ≠ i := fun h => ht (h ▸ Finset.mem_insert_self j t)
      have hj' : D (f a j) = 0 := by
        dsimp only [f]
        cases a j with
        | zero => rw [(gamma A k).dpow_zero (X_mem_augIdeal A k j), map_one, D.map_one_eq_zero]
        | succ n => rw [dpow_deriv, hv, ite_eq_right hji, mul_zero]
      rw [Finset.prod_insert hj, D.leibniz, ih (fun h => ht (Finset.mem_insert_of_mem h)),
        hj', smul_zero, smul_zero, add_zero]
  rw [expand, D.leibniz, hz s (Finset.notMem_erase _ _), smul_zero, zero_add, smul_eq_mul]
  rcases index_cases i a with ha | ⟨b, rfl⟩
  · rw [lower_basis_zero i a ha, map_zero]
    dsimp only [f]
    rw [ha, (gamma A k).dpow_zero (X_mem_augIdeal A k i), map_one, D.map_one_eq_zero, mul_zero]
  · have he : (∏ j ∈ s, f (raiseIndex i b) j) = ∏ j ∈ s, f b j := by
      apply Finset.prod_congr rfl
      intro j hj
      have h : raiseIndex i b j = b j := by
        change (b + Finsupp.single i 1 : E) j = b j
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]
      dsimp only [f]
      rw [h]
    have hi : raiseIndex i b i = b i + 1 := by
      change (b + Finsupp.single i 1 : E) i = b i + 1
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [lower_basis_succ, expand, he, mul_comm]
    dsimp only [f]
    rw [hi, dpow_deriv, hv, ite_eq_left rfl, mul_one]

private theorem deriv_polynomial [IsAddTorsionFree A] (i : Fin k)
    (D : Derivation ℤ (N).limit (N).limit)
    (hc : ∀ r, D (cst r) = 0)
    (hv : ∀ j, D (ι (X A k j)) = if j = i then 1 else 0) (p : W) :
    D (ι p) = ι (lower i p) := by
  have hp : p ∈ Submodule.span A (Set.range (B)) := by rw [Module.Basis.span_eq]; trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact deriv_monomial i D hv a
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x _ hx =>
    have hr : D (ι (algebraMap A W r)) = 0 := hc r
    rw [map_smul (lower i), Algebra.smul_def, Algebra.smul_def, map_mul, D.leibniz,
      hr, smul_zero, add_zero, hx, smul_eq_mul, map_mul]

private theorem coeff_deriv [IsAddTorsionFree A] (i : Fin k)
    (D : Derivation ℤ (N).limit (N).limit)
    (hc : ∀ r, D (cst r) = 0)
    (hv : ∀ j, D (ι (X A k j)) = if j = i then 1 else 0)
    (hD : ∀ n, ∃ m, ∀ x : (N).limit, x.val m = 0 → (D x).val n = 0)
    (x : (N).limit) (a : E) : coeff (D x) a = coeff x (raiseIndex i a) := by
  let n := a.degree + 1
  obtain ⟨m, hm⟩ := hD n
  let l := m + (raiseIndex i a).degree + 1
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (x.val l)
  have he : (x - ι p).val m = 0 := by
    change x.val m - Ideal.Quotient.mk _ p = 0
    have h := (N).compat x (show m ≤ l by dsimp [l]; omega)
    rw [← hp, Ideal.Quotient.factor_mk] at h
    exact sub_eq_zero.mpr h.symm
  have hd := hm _ he
  rw [map_sub, deriv_polynomial i D hc hv] at hd
  have hd' : (D x).val n = Ideal.Quotient.mk _ (lower i p) := sub_eq_zero.mp hd
  rw [coeff_agrees _ _ _ hd' a (Nat.lt_succ_self _), lower_coeff,
    coeff_agrees _ _ _ hp.symm _ (by dsimp [l]; omega)]

private theorem joint_kernel (D : Fin k → Derivation ℤ (N).limit (N).limit)
    (hd : ∀ i x a, coeff (D i x) a = coeff x (raiseIndex i a))
    (x : (N).limit) (hx : ∀ i, D i x = 0) :
    ∃ r : A, x = cst r := by
  refine ⟨coeff x 0, coeff_ext fun a => ?_⟩
  rw [coeff_const]
  split
  · next h => rw [h]
  · next h =>
    have hne : ∃ i, a i ≠ 0 := by
      by_contra! he
      exact h (Finsupp.ext fun i => (he i).symm)
    obtain ⟨i, hi⟩ := hne
    rcases index_cases i a with hz | ⟨b, rfl⟩
    · exact (hi hz).elim
    · rw [← hd, hx, coeff_zero]

private theorem primitive (D : Fin k → Derivation ℤ (N).limit (N).limit)
    (hd : ∀ i x a, coeff (D i x) a = coeff x (raiseIndex i a))
    (i : Fin k) (x : (N).limit) (hx : ∀ j, i < j → D j x = 0) :
    ∃ y : (N).limit, D i y = x ∧ ∀ j, i < j → D j y = 0 := by
  obtain ⟨y, hy, hz⟩ := integral i x
  refine ⟨y, coeff_ext (fun a => (hd i y a).trans (hy a)), fun j hj => coeff_ext fun a => ?_⟩
  rw [hd, coeff_zero]
  rcases index_cases i a with ha | ⟨b, rfl⟩
  · apply hz
    change (a + Finsupp.single j 1 : E) i = 0
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.ne, ha, add_zero]
  · have he : raiseIndex j (raiseIndex i b) = raiseIndex i (raiseIndex j b) :=
      add_right_comm b (Finsupp.single i 1) (Finsupp.single j 1)
    rw [he, hy, ← hd, hx j hj, coeff_zero]

end Coefficients

section Transport

variable {C T M : Type} [CommRing C] [CommRing T] [CommRing M]

-- Read the derivative at level n from a representative at n+1. This makes
-- it independent of the lift and continuous after the change of coordinates.
private theorem transfer_derivation (G : System C) (N : System T)
    (φ : G.limit ≃+* N.limit)
    (hf : ∀ n, ∃ m, ∀ x : G.limit, x.val m = 0 → (φ x).val n = 0)
    (hg : ∀ n, ∃ m, ∀ x : N.limit, x.val m = 0 → (φ.symm x).val n = 0)
    (π : M →+* G.limit) (hs : Function.Surjective π)
    (L : M →+ M) (δ : Derivation ℤ C C)
    (h : ∀ x n a, (π x).val (n+1) = Ideal.Quotient.mk _ a →
      (π (L x)).val n = Ideal.Quotient.mk _ (δ a)) :
    ∃ D : Derivation ℤ N.limit N.limit,
      (∀ x, D (φ (π x)) = φ (π (L x))) ∧
      (∀ a, D (φ (G.of a)) = φ (G.of (δ a))) ∧
      ∀ n, ∃ m, ∀ x : N.limit, x.val m = 0 → (D x).val n = 0 := by
  choose s hs' using (show ∀ x, ∃ a, π a = x from hs)
  let d (x : G.limit) := π (L (s x))
  have hd (x : G.limit) (n : ℕ) (a : C) (ha : x.val (n+1) = Ideal.Quotient.mk _ a) :
      (d x).val n = Ideal.Quotient.mk _ (δ a) :=
    h _ _ _ ((congrArg (fun y : G.limit => y.val (n+1)) (hs' x)).trans ha)
  have hdπ (x : M) : d (π x) = π (L x) := by
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((π x).val (n+1))
    exact (hd _ n a ha.symm).trans (h x n a ha.symm).symm
  have add (x y : G.limit) : d (x+y) = d x + d y := by
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    rw [← map_add, hdπ, hdπ, hdπ, map_add, map_add]
  have mul (x y : G.limit) : d (x*y) = x * d y + y * d x := by
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (n+1))
    have hab : (x*y).val (n+1) = Ideal.Quotient.mk _ (a*b) := by
      rw [map_mul, ha, hb]
      rfl
    have hx := G.compat x (Nat.le_succ n)
    have hy := G.compat y (Nat.le_succ n)
    change (d (x*y)).val n = x.val n * (d y).val n + y.val n * (d x).val n
    rw [hd _ _ _ hab, hd y _ _ hb.symm, hd x _ _ ha.symm, ← hx, ← hy, ← ha, ← hb,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, δ.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
  let D : Derivation ℤ N.limit N.limit := Derivation.mk'
    (AddMonoidHom.mk' (fun x => φ (d (φ.symm x))) (fun x y => by
      rw [map_add, add, map_add])).toIntLinearMap (by
        intro x y
        change φ (d (φ.symm (x*y))) = x * φ (d (φ.symm y)) + y * φ (d (φ.symm x))
        rw [map_mul, mul, map_add, map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply])
  have hD (x : G.limit) : D (φ x) = φ (d x) := congrArg (φ ∘ d) (φ.symm_apply_apply x)
  refine ⟨D, fun x => (hD _).trans (congrArg φ (hdπ x)), fun a => ?_, fun n => ?_⟩
  · rw [hD]
    exact congrArg φ (Subtype.ext (funext fun n => hd (G.of a) n a rfl))
  · obtain ⟨r, hr⟩ := hf n
    obtain ⟨m, hm⟩ := hg (r+1)
    refine ⟨m, fun x hx => hr (d (φ.symm x)) ?_⟩
    rw [hd _ _ 0 ((hm x hx).trans (map_zero _).symm), map_zero, map_zero]

end Transport

local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S

section Jackson

variable {d k : ℕ} {R A : Type} [CommRing R] [Algebra S R] [CommRing A]
variable (U : ToricPresentation (d+k) R)
private def fiber : System U.C := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
local notation "G" => fiber U
local notation "N" => pdSystem (PDPoly.gamma A k)
local notation "cst" => RingHom.comp (System.of (N)) (algebraMap A (PDPoly A k))

private def fiberIso : (U.coeff ⧸ Ideal.span {algebraMap S U.coeff h}) ≃+* (G).limit :=
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  letI := (F.of.comp (algebraMap P[d+k] U.C)).toAlgebra
  (OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩).specialFiberEquiv.toRingEquiv

private def reduction : U.coeff →+* (G).limit :=
  (fiberIso U).toRingHom.comp (Ideal.Quotient.mk _)

private theorem reduction_surjective : Function.Surjective (reduction U) :=
  (fiberIso U).surjective.comp Ideal.Quotient.mk_surjective

private theorem reduction_zero (x : U.coeff) :
    reduction U x = 0 ↔ ∃ y : U.coeff, h • y = x := by
  change fiberIso U (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (fiberIso U).injective, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact exists_congr fun y => by rw [Algebra.smul_def, eq_comm]

private theorem jackson_deriv (φ : (G).limit ≃+* (N).limit)
    (hf : ∀ n, ∃ m, ∀ x : (G).limit, x.val m = 0 → (φ x).val n = 0)
    (hg : ∀ n, ∃ m, ∀ x : (N).limit, x.val m = 0 → (φ.symm x).val n = 0)
    (hc : ∀ r : A, ∃ x : U.coeff, φ (reduction U x) = cst r ∧
      ∀ j : Fin k, U.partialOp (Fin.natAdd d j) x = 0)
    (hy : ∀ j : Fin k, ∃ r : A,
      φ ((G).of (algebraMap P[d+k] U.C (MvPolynomial.X (Fin.natAdd d j)))) =
        (N).of (algebraMap A _ r + PDPoly.X A k j)) (i : Fin k) :
    ∃ D : Derivation ℤ (N).limit (N).limit,
      (∀ x, D (φ (reduction U x)) = φ (reduction U (U.partialOp (Fin.natAdd d i) x))) ∧
      (∀ r, D (cst r) = 0) ∧
      (∀ j, D ((N).of (PDPoly.X A k j)) = if j = i then 1 else 0) ∧
      ∀ n, ∃ m, ∀ x : (N).limit, x.val m = 0 → (D x).val n = 0 := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  let δ := (c.jackson_specialFiber U.toric (Fin.natAdd d i)).choose
  obtain ⟨D, hD, hp, ht⟩ := transfer_derivation (G) (N) φ hf hg (reduction U)
    (reduction_surjective U) (U.partialOp (Fin.natAdd d i)).toAddMonoidHom δ
    (fun x n a => c.jackson_completedFiber U.toric (Fin.natAdd d i) x n a)
  have hconst (r : A) : D (cst r) = 0 := by
    obtain ⟨x, hx, hd⟩ := hc r
    rw [← hx, hD, LinearMap.toAddMonoidHom_coe, hd, map_zero, map_zero]
  refine ⟨D, hD, hconst, fun j => ?_, ht⟩
  obtain ⟨r, hr⟩ := hy j
  have H := hp (algebraMap P[d+k] U.C (MvPolynomial.X (Fin.natAdd d j)))
  have hδ := (c.jackson_specialFiber U.toric (Fin.natAdd d i)).choose_spec.2.1
  rw [hr, map_add, map_add, show D ((N).of (algebraMap A _ r)) = 0 from hconst r,
    zero_add, hδ] at H
  by_cases hj : j = i
  · subst j
    simpa only [MvPolynomial.pderiv_X_self, map_one, ite_true] using H
  · have hne : Fin.natAdd d j ≠ Fin.natAdd d i := fun h => hj (Fin.natAdd_injective k d h)
    rw [MvPolynomial.pderiv_X_of_ne hne, map_zero, map_zero, map_zero] at H
    exact H.trans (ite_eq_right hj).symm

end Jackson

section Wedges

variable {e n : ℕ} {M T : Type} [CommRing M] [Algebra S M] [CommRing T]
variable (D : Fin e → M →ₗ[S] M) (ρ : M →+* T)

-- Modulo h, every nonzero wedge coefficient uses only indices below p.
private def below (p : ℕ) (z : (Fin n ↪o Fin e) → M) : Prop :=
  ∀ J, (∃ u, p ≤ (J u).val) → ρ (z J) = 0

-- Integration in coordinate i preserves the kernels already imposed for j > i.
private def integrable (d : ℕ) : Prop :=
  ∀ i : Fin e, d ≤ i.val → ∀ x : M, (∀ j, i < j → ρ (D j x) = 0) →
    ∃ y : M, ρ (D i y) = ρ x ∧ ∀ j, i < j → ρ (D j y) = 0

private def initialWedge (J : Fin (n+1) ↪o Fin e) : Fin n ↪o Fin e :=
  (Fin.last n).succAboveOrderEmb.trans J

private theorem initialWedge_apply (J : Fin (n+1) ↪o Fin e) (u : Fin n) :
    initialWedge J u = J u.castSucc := by
  rw [initialWedge, RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, Fin.succAbove_last_apply]

private def appendIndex (I : Fin n ↪o Fin e) (j : Fin e) (hj : ∀ u, I u < j) :
    Fin (n+1) ↪o Fin e :=
  OrderEmbedding.ofStrictMono (Fin.snoc I j) (by
    intro a b h
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt h)
    rcases b.eq_castSucc_or_eq_last with ⟨b, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact I.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)
    · rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact hj a)

private theorem initialWedge_append (I : Fin n ↪o Fin e) (j : Fin e) (hj : ∀ u, I u < j) :
    initialWedge (appendIndex I j hj) = I := by
  apply DFunLike.ext
  intro u
  rw [initialWedge_apply]
  change Fin.snoc (α := fun _ => Fin e) I j u.castSucc = I u
  rw [Fin.snoc_castSucc]

private theorem append_last (I : Fin n ↪o Fin e) (j : Fin e) (hj : ∀ u, I u < j) :
    appendIndex I j hj (Fin.last n) = j := by
  change Fin.snoc (α := fun _ => Fin e) I j (Fin.last n) = j
  rw [Fin.snoc_last]

private theorem append_initialWedge (J : Fin (n+1) ↪o Fin e) (j : Fin e)
    (hj : ∀ u, initialWedge J u < j) (he : j = J (Fin.last n)) : appendIndex (initialWedge J) j hj = J := by
  apply DFunLike.ext
  intro u
  rcases u.eq_castSucc_or_eq_last with ⟨u, rfl⟩ | rfl
  · change Fin.snoc (α := fun _ => Fin e) (initialWedge J) j u.castSucc = J u.castSucc
    rw [Fin.snoc_castSucc, initialWedge_apply]
  · rw [append_last, he]

private theorem sign_twice (n : ℕ) (x : T) :
    (-1 : ℤ)^n • (-1 : ℤ)^n • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

-- Above the support of a form, only deletion of the final index can contribute.
private theorem last_term (hρ : ∀ i x, ρ x = 0 → ρ (D i x) = 0)
    {p : ℕ} {x : (Fin n ↪o Fin e) → M} (hx : below ρ p x)
    (J : Fin (n+1) ↪o Fin e) (hJ : p ≤ (J (Fin.last n)).val) :
    ρ (jacksonDifferential D n x J) =
      (-1 : ℤ)^n • ρ (D (J (Fin.last n)) (x (initialWedge J))) := by
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rfl
  · intro j _ hj
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hj.symm
    have hh : ∃ u, p ≤ ((j.succAboveOrderEmb.trans J) u).val :=
      ⟨v, by rw [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, hv]; exact hJ⟩
    rw [hρ _ _ (hx _ hh), smul_zero]

private theorem closed_above (hρ : ∀ i x, ρ x = 0 → ρ (D i x) = 0)
    {d p : ℕ} (hle : d ≤ p) {z : (Fin n ↪o Fin e) → M}
    (hz : below ρ p z) (hdz : below ρ d (jacksonDifferential D n z))
    (I : Fin n ↪o Fin e) (j : Fin e) (hj : p ≤ j.val) : ρ (D j (z I)) = 0 := by
  by_cases hI : ∃ u, p ≤ (I u).val
  · exact hρ _ _ (hz I hI)
  push Not at hI
  have h : ∀ u, I u < j := fun u => Nat.lt_of_lt_of_le (hI u) hj
  let J := appendIndex I j h
  have hJ : p ≤ (J (Fin.last n)).val := by rw [append_last]; exact hj
  have he := hdz J ⟨Fin.last n, hle.trans hJ⟩
  rw [last_term D ρ hρ hz J hJ, append_last, initialWedge_append] at he
  rw [← sign_twice n (ρ (D j (z I))), he, smul_zero]

private theorem remove_index (hρ : ∀ i x, ρ x = 0 → ρ (D i x) = 0)
    {d : ℕ} (hint : integrable D ρ d) (i : Fin e) (hi : d ≤ i.val)
    {z : (Fin (n+1) ↪o Fin e) → M}
    (hz : below ρ (i.val+1) z) (hdz : below ρ d (jacksonDifferential D (n+1) z)) :
    ∃ y, below ρ i.val (z - jacksonDifferential D n y) := by
  have single (I : Fin n ↪o Fin e) :
      ∃ t : M, ((∃ u, i.val ≤ (I u).val) → ρ t = 0) ∧
        (∀ h : ∀ u, I u < i, ρ (D i t) = (-1 : ℤ)^n • ρ (z (appendIndex I i h))) ∧
        ∀ j, i < j → ρ (D j t) = 0 := by
    by_cases h : ∀ u, I u < i
    · let J := appendIndex I i h
      obtain ⟨t, ht, ht'⟩ := hint i hi (z J)
        (fun j hj => closed_above D ρ hρ (Nat.le_succ_of_le hi) hz hdz J j hj)
      refine ⟨(-1 : ℤ)^n • t, ?_, fun _ => ?_, fun j hj => ?_⟩
      · rintro ⟨u, hu⟩
        exact (not_lt_of_ge hu (h u)).elim
      · rw [map_zsmul, map_zsmul, ht]
      · rw [map_zsmul, map_zsmul, ht' j hj, smul_zero]
    · exact ⟨0, fun _ => map_zero _, fun h' => (h h').elim, fun _ _ => by rw [map_zero, map_zero]⟩
  choose y hy using single
  have hlow : below ρ i.val y := fun I => (hy I).1
  refine ⟨y, fun J hJ => ?_⟩
  obtain ⟨u, hu⟩ := hJ
  have hle : i ≤ J (Fin.last n) := le_trans (show i ≤ J u from hu) (J.monotone (Fin.le_last u))
  rw [Pi.sub_apply, map_sub, last_term D ρ hρ hlow J hle]
  rcases hle.eq_or_lt with he | ht
  · have hI : ∀ v, initialWedge J v < i := by
      intro v
      rw [he, initialWedge_apply]
      exact J.strictMono (Fin.castSucc_lt_last v)
    rw [← he, (hy _).2.1 hI, append_initialWedge J i hI he, sign_twice, sub_self]
  · rw [(hy _).2.2 _ ht, smul_zero, hz J ⟨_, ht⟩, sub_zero]

private theorem differential_sub_boundary (comm : ∀ i j, Function.Commute (D i) (D j))
    (z : (Fin (n+1) ↪o Fin e) → M) (y : (Fin n ↪o Fin e) → M) :
    jacksonDifferential D (n+1) (z - jacksonDifferential D n y) =
      jacksonDifferential D (n+1) z := by
  have hs : jacksonDifferential D (n+1) (jacksonDifferential D n y) = 0 :=
    LinearMap.congr_fun (jacksonDifferential_sq D comm n) y
  rw [map_sub, hs, sub_zero]

-- Subtracting a boundary leaves the entire differential unchanged, including
-- all horizontal terms arising from the dependence of ȳ on the étale coordinates.
private theorem remove_aux (hρ : ∀ i x, ρ x = 0 → ρ (D i x) = 0)
    {d : ℕ} (hint : integrable D ρ d) (hle : d ≤ e)
    (comm : ∀ i j, Function.Commute (D i) (D j))
    (z : (Fin (n+1) ↪o Fin e) → M) (hdz : below ρ d (jacksonDifferential D (n+1) z)) :
    ∃ y, below ρ d (z - jacksonDifferential D n y) := by
  suffices ∀ p, d ≤ p → p ≤ e → ∃ y, below ρ p (z - jacksonDifferential D n y) from
    this d le_rfl hle
  intro p hp hpe
  induction hpe using Nat.decreasingInduction with
  | self =>
    refine ⟨0, fun J hJ => ?_⟩
    obtain ⟨u, hu⟩ := hJ
    exact (not_le_of_gt (J u).isLt hu).elim
  | of_succ p hlt ih =>
    obtain ⟨y, hy⟩ := ih (Nat.le_succ_of_le hp)
    have hd : below ρ d (jacksonDifferential D (n+1) (z - jacksonDifferential D n y)) := by
      rw [differential_sub_boundary D comm]
      exact hdz
    obtain ⟨t, ht⟩ := remove_index D ρ hρ hint ⟨p, hlt⟩ hp hy hd
    exact ⟨y+t, by rw [map_add, ← sub_sub]; exact ht⟩

end Wedges

section Quotient

open HomologicalComplex
local notation "qev" => Polynomial.evalRingHom (1 : ℤ)
local notation "qmod(" M ")" => NatTrans.app (Adjunction.unit (ModuleCat.extendRestrictScalarsAdj qev)) M
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars qev) (ComplexShape.up ℕ)

variable {C K : CochainComplex (ModuleCat.{0} S) ℕ} (f : C ⟶ K)

private def inImage (n : ℕ) (z : K.X n) : Prop :=
  ∃ (x : C.X n) (t : K.X n), z - f.f n x = h • t

private def project (n : ℕ) : K.X n →+ (cokernel ((red).map f)).X n :=
  ((cokernel.π ((red).map f)).f n).hom.toAddMonoidHom.comp (qmod(K.X n)).hom.toAddMonoidHom

private theorem project_d (m n : ℕ) (z : K.X m) :
    project f n (K.d m n z) = (cokernel ((red).map f)).d m n (project f m z) := by
  let π := cokernel.π ((red).map f)
  have hn : ((red).obj K).d m n (qmod(K.X m) z) = qmod(K.X n) (K.d m n z) :=
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      ((ModuleCat.extendRestrictScalarsAdj qev).unit.naturality (K.d m n))) z).symm
  change π.f n (qmod(K.X n) (K.d m n z)) = _
  rw [← hn]
  exact (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (π.comm m n)) _).symm

private theorem project_zero
    (hq : ∀ M : ModuleCat.{0} S, Function.Surjective qmod(M) ∧
      ∀ x, qmod(M) x = 0 → ∃ y : M, h • y = x)
    (hh : ∀ (M : ModuleCat.{0} S) (x : M), qmod(M) (h • x) = 0)
    (n : ℕ) (z : K.X n) : project f n z = 0 ↔ inImage f n z := by
  let g := (red).map f
  let π := cokernel.π g
  have hn (x : C.X n) : g.f n (qmod(C.X n) x) = qmod(K.X n) (f.f n x) :=
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      ((ModuleCat.extendRestrictScalarsAdj qev).unit.naturality (f.f n))) x).symm
  change π.f n (qmod(K.X n) z) = 0 ↔ _
  constructor
  · intro hz
    have he := (ShortComplex.exact_cokernel g).map (eval _ _ n)
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp he _ hz
    obtain ⟨x, rfl⟩ := (hq (C.X n)).1 w
    have eq : qmod(K.X n) (z - f.f n x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hw.symm.trans (hn x)
    obtain ⟨t, ht⟩ := (hq (K.X n)).2 _ eq
    exact ⟨x, t, ht.symm⟩
  · rintro ⟨x, t, ht⟩
    have eq : qmod(K.X n) z = g.f n (qmod(C.X n) x) := by
      rw [hn, ← sub_eq_zero, ← map_sub, ht, hh]
    rw [eq]
    have hπ : g.f n ≫ π.f n = 0 := HomologicalComplex.congr_hom (cokernel.condition g) n
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hπ) _

-- Test exactness on representatives before specialization. A zero in the
-- cokernel is precisely an element of the comparison image modulo h.
private theorem cokernel_acyclic_of_lifts
    (hq : ∀ M : ModuleCat.{0} S, Function.Surjective qmod(M) ∧
      ∀ x, qmod(M) x = 0 → ∃ y : M, h • y = x)
    (hh : ∀ (M : ModuleCat.{0} S) (x : M), qmod(M) (h • x) = 0)
    (lift : ∀ n (z : K.X n), inImage f (n+1) (K.d n (n+1) z) →
      ∃ y : K.X (n-1), inImage f n (z - K.d (n-1) n y)) :
    (cokernel ((red).map f)).Acyclic := by
  let g := (red).map f
  let Q := cokernel g
  intro n
  rw [Q.exactAt_iff' (n-1) n (n+1) (by cases n <;> simp) (by simp), ShortComplex.moduleCat_exact_iff]
  intro w hw
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π g).f n)).mp inferInstance w
  obtain ⟨z, rfl⟩ := (hq (K.X n)).1 a
  have hd : project f (n+1) (K.d n (n+1) z) = 0 := (project_d f _ _ _).trans hw
  obtain ⟨y, hy⟩ := lift n z ((project_zero f hq hh _ _).mp hd)
  have he := (project_zero f hq hh _ _).mpr hy
  rw [map_sub, project_d, sub_eq_zero] at he
  exact ⟨project f (n-1) y, he.symm⟩

end Quotient

section Lifting

variable {d k : ℕ} {M T A : Type} [CommRing M] [Algebra S M] [CommRing T]
variable (D : Fin (d+k) → M →ₗ[S] M)
variable {C : CochainComplex (ModuleCat.{0} S) ℕ}

private theorem preserves_zero (ρ : M →+* T) (hker : ∀ x, ρ x = 0 ↔ ∃ y : M, h • y = x)
    (i : Fin (d+k)) (x : M) (hx : ρ x = 0) : ρ (D i x) = 0 := by
  obtain ⟨y, rfl⟩ := (hker _).mp hx
  exact (hker _).mpr ⟨D i y, (map_smul (D i) h y).symm⟩

private theorem jackson_d (comm : ∀ i j, Function.Commute (D i) (D j))
    (n : ℕ) (z : (jacksonComplex D comm).X n) :
    (jacksonComplex D comm).d n (n+1) z = jacksonDifferential D n z := by
  have hd : (jacksonComplex D comm).d n (n+1) = ModuleCat.ofHom (jacksonDifferential D n) :=
    CochainComplex.of_d (fun b => ModuleCat.of S ((Fin b ↪o Fin (d+k)) → M))
      (fun b => ModuleCat.ofHom (jacksonDifferential D b)) n
  rw [hd]
  rfl

private theorem supported_image (comm : ∀ i j, Function.Commute (D i) (D j))
    (ρ : M →+* T) (f : C ⟶ jacksonComplex D comm)
    (hker : ∀ x, ρ x = 0 ↔ ∃ y : M, h • y = x)
    (haux : ∀ n x (J : Fin n ↪o Fin (d+k)), (∃ i, d ≤ (J i).val) → f.f n x J = 0)
    {n : ℕ} {z : (jacksonComplex D comm).X n} (hz : inImage f n z) : below ρ d z := by
  obtain ⟨x, t, ht⟩ := hz
  intro J hJ
  have he : z J - f.f n x J = h • t J := congrFun ht J
  rw [haux _ _ _ hJ, sub_zero] at he
  exact (hker _).mpr ⟨_, he.symm⟩

-- The surviving coefficients are constant in every normal variable.
private theorem supported_closed (comm : ∀ i j, Function.Commute (D i) (D j))
    (ρ : M →+* T) (f : C ⟶ jacksonComplex D comm)
    (c : A → T)
    (hker : ∀ x, ρ x = 0 ↔ ∃ y : M, h • y = x)
    (hconst : ∀ x, (∀ j : Fin k, ρ (D (Fin.natAdd d j) x) = 0) → ∃ a, ρ x = c a)
    (hpure : ∀ n (r : (Fin n ↪o Fin d) → A), ∃ x : C.X n, ∀ I : Fin n ↪o Fin d,
      ρ (f.f n x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k)))) = c (r I))
    (haux : ∀ n x (J : Fin n ↪o Fin (d+k)), (∃ i, d ≤ (J i).val) → f.f n x J = 0)
    {n : ℕ} (z : (jacksonComplex D comm).X n) (hz : below ρ d z)
    (hdz : below ρ d (jacksonDifferential D n z)) : inImage f n z := by
  have hc (I : Fin n ↪o Fin d) :
      ∃ a, ρ (z (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k)))) = c a :=
    hconst _ fun j => closed_above D ρ (preserves_zero D ρ hker) le_rfl hz hdz _ _
      (Nat.le_add_right d j.val)
  choose r hr using hc
  obtain ⟨x, hx⟩ := hpure n r
  have eq (J : Fin n ↪o Fin (d+k)) : ρ (z J - f.f n x J) = 0 := by
    rw [map_sub, sub_eq_zero]
    by_cases hJ : ∃ i, d ≤ (J i).val
    · rw [hz J hJ, haux n x J hJ, map_zero]
    push Not at hJ
    let I : Fin n ↪o Fin d := OrderEmbedding.ofStrictMono (fun i => (J i).castLT (hJ i))
      (fun _ _ h => J.strictMono h)
    have he : I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k)) = J :=
      DFunLike.ext _ _ fun _ => Fin.ext rfl
    rw [← he, hr, hx]
  choose t ht using fun J => (hker _).mp (eq J)
  exact ⟨x, t, (funext ht).symm⟩

private theorem lift_jackson (comm : ∀ i j, Function.Commute (D i) (D j))
    (ρ : M →+* T) (f : C ⟶ jacksonComplex D comm)
    (c : A → T)
    (hker : ∀ x, ρ x = 0 ↔ ∃ y : M, h • y = x)
    (hconst : ∀ x, (∀ j : Fin k, ρ (D (Fin.natAdd d j) x) = 0) → ∃ a, ρ x = c a)
    (hint : integrable D ρ d)
    (hpure : ∀ n (r : (Fin n ↪o Fin d) → A), ∃ x : C.X n, ∀ I : Fin n ↪o Fin d,
      ρ (f.f n x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k)))) = c (r I))
    (haux : ∀ n x (J : Fin n ↪o Fin (d+k)), (∃ i, d ≤ (J i).val) → f.f n x J = 0)
    (n : ℕ) (z : (jacksonComplex D comm).X n)
    (hz : inImage f (n+1) ((jacksonComplex D comm).d n (n+1) z)) :
    ∃ y : (jacksonComplex D comm).X (n-1),
      inImage f n (z - (jacksonComplex D comm).d (n-1) n y) := by
  have hd := supported_image D comm ρ f hker haux hz
  rw [jackson_d] at hd
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact supported_closed D comm ρ f c hker hconst hpure haux z
      (fun _ hJ => by obtain ⟨u, _⟩ := hJ; exact Fin.elim0 u) hd
  | succ n =>
    obtain ⟨y, hy⟩ := remove_aux D ρ (preserves_zero D ρ hker) hint (Nat.le_add_right _ _) comm z hd
    refine ⟨y, ?_⟩
    change inImage f (n+1) (z - (jacksonComplex D comm).d n (n+1) y)
    rw [jackson_d D comm n y]
    apply supported_closed D comm ρ f c hker hconst hpure haux _ hy
    exact (congrArg (below ρ d) (differential_sub_boundary D comm z y)).mpr hd

end Lifting

section Normal

variable {d k : ℕ} {A M : Type} [CommRing A] [CommRing M] [Algebra S M]
local notation "N" => pdSystem (PDPoly.gamma A k)

private theorem normal_integrable (L : Fin (d+k) → M →ₗ[S] M)
    (ρ : M →+* (N).limit) (hs : Function.Surjective ρ)
    (D : Fin k → Derivation ℤ (N).limit (N).limit)
    (hD : ∀ i x, D i (ρ x) = ρ (L (Fin.natAdd d i) x))
    (hd : ∀ i x a, coeff (D i x) a = coeff x (raiseIndex i a)) :
    integrable L ρ d := by
  have aux (i : Fin (d+k)) (hi : d ≤ i.val) : ∃ j : Fin k, i = Fin.natAdd d j :=
    ⟨⟨i.val - d, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  intro i hi x hx
  obtain ⟨i, rfl⟩ := aux i hi
  have h (j : Fin k) (hj : i < j) : D j (ρ x) = 0 := by
    rw [hD]
    exact hx _ (show d + i.val < d + j.val from Nat.add_lt_add_left hj _)
  obtain ⟨y, hy, hy'⟩ := primitive D hd i (ρ x) h
  obtain ⟨t, rfl⟩ := hs y
  refine ⟨t, (hD i t).symm.trans hy, fun j hj => ?_⟩
  obtain ⟨j, rfl⟩ := aux j (hi.trans hj.le)
  exact (hD j t).symm.trans (hy' j (Nat.lt_of_add_lt_add_left hj))

end Normal

section Comparison

variable {d k : ℕ} {R : Type} [CommRing R] [Algebra S R]
local notation "qev" => Polynomial.evalRingHom (1 : ℤ)
local notation "qmod(" M ")" => NatTrans.app (Adjunction.unit (ModuleCat.extendRestrictScalarsAdj qev)) M

/-- Paper: Complete Proposition I.3.2.3.1, p. 86. A comparison supported on the pure coordinate
wedges has acyclic special-fibre cokernel if (6.2.2) identifies the section with
the constants and the auxiliary variables with translates of the PD coordinates. -/
public theorem acyclic (U : ToricPresentation (d+k) R)
    {C : CochainComplex (ModuleCat.{0} S) ℕ} (f : C ⟶ U.K) (A : Type) [CommRing A]
    [IsAddTorsionFree A]
    (hq : ∀ M : ModuleCat.{0} S, Function.Surjective qmod(M) ∧
      ∀ x, qmod(M) x = 0 → ∃ y : M, h • y = x)
    (hh : ∀ (M : ModuleCat.{0} S) (x : M), qmod(M) (h • x) = 0)
    (haux : ∀ n x (J : Fin n ↪o Fin (d+k)), (∃ i, d ≤ (J i).val) → f.f n x J = 0) :
    let G := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    let N := pdSystem (PDPoly.gamma A k)
    let Y := OrderRing.localD U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
    let π := fun x : U.coeff => Y.specialFiberEquiv (Ideal.Quotient.mk _ x)
    let c := N.of.comp (algebraMap A (PDPoly A k))
    ∀ φ : G.limit ≃+* N.limit,
      (∀ n, ∃ m, ∀ x : G.limit, x.val m = 0 → (φ x).val n = 0) →
      (∀ n, ∃ m, ∀ x : N.limit, x.val m = 0 → (φ.symm x).val n = 0) →
      (∀ r : A, ∃ x : U.coeff, φ (π x) = c r ∧
        ∀ j : Fin k, U.partialOp (Fin.natAdd d j) x = 0) →
      (∀ j : Fin k, ∃ r : A,
        φ (G.of (algebraMap P[d+k] U.C (MvPolynomial.X (Fin.natAdd d j)))) =
          N.of (algebraMap A _ r + PDPoly.X A k j)) →
      (∀ n (r : (Fin n ↪o Fin d) → A), ∃ x : C.X n, ∀ I : Fin n ↪o Fin d,
        φ (π (f.f n x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))))) = c (r I)) →
      (cokernel (((ModuleCat.extendScalars qev).mapHomologicalComplex (.up ℕ)).map f)).Acyclic := by
  intro G N Y π c φ hf hg hc hy hpure
  let ρ := φ.toRingHom.comp (reduction U)
  have hker (x : U.coeff) : ρ x = 0 ↔ ∃ y : U.coeff, h • y = x :=
    (map_eq_zero_iff φ φ.injective).trans (reduction_zero U x)
  choose D hD using jackson_deriv U φ hf hg hc hy
  have hd (i : Fin k) (x : N.limit) (a : Fin k →₀ ℕ) :
      coeff (D i x) a = coeff x (raiseIndex i a) :=
    coeff_deriv i (D i) (hD i).2.1 (hD i).2.2.1 (hD i).2.2.2 x a
  have hconst (x : U.coeff) (hx : ∀ j : Fin k, ρ (U.partialOp (Fin.natAdd d j) x) = 0) :
      ∃ a, ρ x = c a :=
    joint_kernel D hd _ fun i => ((hD i).1 x).trans (hx i)
  have hint := normal_integrable U.partialOp ρ (φ.surjective.comp (reduction_surjective U))
    D (fun i => (hD i).1) hd
  let b := CompletionPair.localPolynomial U.toPresentation ⟨d+k, ⟨AlgEquiv.refl⟩⟩
  exact cokernel_acyclic_of_lifts f hq hh
    (lift_jackson U.partialOp (b.jacksonCcD_commute U.toric) ρ f c hker hconst hint hpure haux)

end Comparison

end Masullo.ADII.NormalComparison
