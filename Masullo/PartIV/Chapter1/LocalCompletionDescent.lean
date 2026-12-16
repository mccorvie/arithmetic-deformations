module

public import Masullo.PartIV.Chapter1.LocalCompletionGeometry
import Masullo.PartIV.Chapter1.LocalCompletionDescent_Imports

/-! Complete IV.1.6 (2026-12-13), standardization and the Lubin–Tate action (p. 392). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

/-- Paper: Complete IV.1.6.3, p. 392. Standard Lubin–Tate module over
the downstairs integers, choosing the polynomial πX + X^q. -/
structure StandardModule (D : Place g) where
  law : FormalGroup (D.v.adicCompletionIntegers F)
  action : FormalModule (D.v.adicCompletionIntegers F) law
  uniformizer : (action.act D.π).toPowerSeries =
    PowerSeries.C D.π * PowerSeries.X + PowerSeries.X ^ D.q

/-- The specified choice of standard Lubin–Tate module exists. -/
theorem standardModule_nonempty (D : Place g) : Nonempty (StandardModule D) := by
  have hcard : Nat.card (IsLocalRing.ResidueField (D.v.adicCompletionIntegers F)) = D.q :=
    D.v.natCard_residueField_adicCompletionIntegers_eq_absNorm
  have hq : 2 ≤ D.q := NumberField.HeightOneSpectrum.one_lt_absNorm D.v
  have hπ : D.π ∈ IsLocalRing.maximalIdeal (D.v.adicCompletionIntegers F) :=
    D.prime.not_isUnit
  have hseries : IsLubinTateSeries D.π (Nat.card (IsLocalRing.ResidueField
      (D.v.adicCompletionIntegers F))) (PowerSeries.C D.π * PowerSeries.X + PowerSeries.X ^ D.q) :=
    hcard.symm ▸ isLubinTateSeries_C_mul_X_add_X_pow hπ hq
  obtain ⟨law, action, haction, _⟩ := exists_formalModule_of_isLubinTateSeries D.prime hseries
  exact ⟨⟨law, action, haction⟩⟩

variable (A : ClosureData D) (S : StandardModule D)

/-- Paper: Complete IV.1.6.3, p. 392. Integers of the completed maximal
unramified extension inside C, using the actual inertia subgroup. -/
@[expose] def unramifiedIntegers : Set A.C :=
  closure {y | ‖y‖ ≤ 1 ∧ ∃ x : AlgebraicClosure K, A.emb x = y ∧
    ∀ σ ∈ inertia A, σ x = x}

/-- Paper: Complete IV.1.6.3, p. 392. A formal isomorphism to the standard
module over the completed unramified extension. We record coefficients in
𝓞_C with the unramified condition on both series. -/
structure Standardization (M : IntegralModel c) where
  equiv : FormalGroupIso
    (M.law.map (A.integers.comp (algebraMap (𝓞 H) V)))
    (S.law.map (A.integers.comp D.loc.intMap))
  forward : ∀ n, (PowerSeries.coeff n equiv.toHom.toPowerSeries).val ∈ unramifiedIntegers A
  backward : ∀ n, (PowerSeries.coeff n equiv.invHom.toPowerSeries).val ∈ unramifiedIntegers A
  linear : ∀ b : O, equiv.toHom.toPowerSeries.subst ((series D M b).map A.integers) =
    ((S.action.act b).toPowerSeries.map (A.integers.comp D.loc.intMap)).subst equiv.toHom.toPowerSeries

/-- Paper: Complete IV.1.6.3, p. 392. The height-one deformation input
applied to the given model, citing [WeiLT, §§2.1, 2.3]. -/
theorem standardize (M : IntegralModel c) : Nonempty (Standardization A S M) := by sorry

section

open PowerSeries

private theorem descent_hom_ext {G J : FormalGroup (normedFieldPlus A.C)}
    (a b : FormalGroupHom G J) (h : coeff 1 a.toPowerSeries = coeff 1 b.toPowerSeries) :
    a = b := by
  have : CharZero A.C := ⟨fun m n h ↦ Nat.cast_injective (R := K)
    (A.inc.injective (by rw [map_natCast, map_natCast, h]))⟩
  let j := (normedFieldPlus A.C).subtype
  have he : a.map j = b.map j := by
    apply FormalGroupHom.coeff_one_injective
    simp only [FormalGroupHom.map_toPowerSeries, coeff_map, h]
  apply FormalGroupHom.ext
  apply PowerSeries.map_injective j (normedFieldPlus A.C).subtype_injective
  simpa only [FormalGroupHom.map_toPowerSeries] using congrArg FormalGroupHom.toPowerSeries he

end

section

open PowerSeries IsLocalRing

private theorem descent_fixed {B R : Type*} [Field B] [Fintype B] [CommRing R] [IsLocalRing R]
    (i : B →+* R) (x : R) (hx : x ^ Fintype.card B = x) : ∃ b, i b = x := by
  let p := ringChar B
  have : Fact p.Prime := ⟨CharP.char_is_prime B p⟩
  have : CharP R p := charP_of_injective_ringHom i.injective p
  obtain ⟨n, _, hn⟩ := FiniteField.card B p
  have hq := Fintype.one_lt_card (α := B)
  let j := (residue R).comp i
  let P := (Polynomial.X ^ Fintype.card B - Polynomial.X : Polynomial B)
  have hs : P.Splits := by
    rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      Finset.card_val, Finset.card_univ, Polynomial.natDegree_X_pow_sub_X hq]
  have hp : P.map j = Polynomial.X ^ Fintype.card B - Polynomial.X := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
  have hne : P.map j ≠ 0 := by
    rw [hp]
    intro he
    have hd := Polynomial.natDegree_X_pow_sub_X (R := ResidueField R) hq
    rw [he, Polynomial.natDegree_zero] at hd
    omega
  have hr : residue R x ∈ (P.map j).roots := by
    rw [Polynomial.mem_roots hne, hp, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, hx, sub_self]
  rw [hs.roots_map] at hr
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp hr
  refine ⟨b, sub_eq_zero.mp ?_⟩
  let z := i b - x
  have hz : residue R z = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr hb)
  have he : z ^ Fintype.card B = z := by
    dsimp only [z]
    rw [hn, sub_pow_char_pow, ← hn, ← map_pow, FiniteField.pow_card, hx]
  have hu : IsUnit (1 - z ^ (Fintype.card B - 1)) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, map_one, map_pow, hz, zero_pow (by omega), sub_zero]
    exact one_ne_zero
  apply hu.mul_right_cancel
  rw [zero_mul, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), he, sub_self]

private theorem descent_dvd_map {R : Type*} [CommRing R] (a : R) (x : PowerSeries R) :
    C a ∣ x ↔ x.map (Ideal.Quotient.mk (Ideal.span {a})) = 0 := by
  rw [C_dvd_iff_dvd_coeff, PowerSeries.ext_iff]
  simp only [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem descent_map_ps {B R : Type*} [CommRing B] [CommRing R] (i : B →+* R)
    {P : PowerSeries B} (hP : HasSubst P) (g : PowerSeries B) :
    PowerSeries.map i (g.subst P) = (g.map i).subst (P.map i) :=
  PowerSeries.map_subst hP (h := i) g

-- Reduce modulo π, where commutation gives the q-power fixed point equation.
private theorem descent_approx_one {B R : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Fintype (ResidueField B)] [CommRing R] [IsLocalRing R]
    {π : B} (hπ : Irreducible π) (i : B →+* R) (hi : ¬IsUnit (i π))
    {q : ℕ} (hq : q = Fintype.card (ResidueField B)) (g : PowerSeries R)
    {P : PowerSeries R} (hP : HasSubst P) (hdef : P = C (i π) * PowerSeries.X + PowerSeries.X ^ q)
    (he : g.subst P = C (i π) * g + g ^ q) :
    ∃ a : PowerSeries B, C (i π) ∣ g - a.map i := by
  let I := Ideal.span {i π}
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (fun h ↦ hi (Ideal.span_singleton_eq_top.mp h))
  let r := Ideal.Quotient.mk I
  have : IsLocalRing (R ⧸ I) := .of_surjective' r Ideal.Quotient.mk_surjective
  have hr : r (i π) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let j : ResidueField B →+* R ⧸ I := Ideal.Quotient.lift (maximalIdeal B) (r.comp i)
    (by rw [hπ.maximalIdeal_eq]; intro a ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [RingHom.comp_apply, map_mul, map_mul, hr, zero_mul])
  let p := ringChar (ResidueField B)
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField B) p⟩
  have : CharP (R ⧸ I) p := charP_of_injective_ringHom j.injective p
  obtain ⟨n, hp, hn⟩ := FiniteField.card (ResidueField B) p
  have h := congrArg (PowerSeries.map r) he
  rw [descent_map_ps r hP, hdef, map_add, map_mul, map_C, hr, map_zero,
    zero_mul, zero_add, map_pow, map_X, map_add, map_mul, map_C, hr, map_zero, zero_mul,
    zero_add, map_pow, hq, hn, ← map_iterateFrobenius_expand p hp.ne_zero (g.map r)] at h
  have step (m : ℕ) : ∃ b : B, r (i b) = r (coeff m g) := by
    have hc := congrArg (coeff (p ^ (n : ℕ) * m)) h
    rw [coeff_subst_X_pow (pow_ne_zero _ hp.ne_zero), ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (pow_pos hp.pos _), Algebra.algebraMap_self_apply, coeff_map,
      coeff_map, coeff_expand_mul, coeff_map, iterateFrobenius_def, ← hn] at hc
    obtain ⟨b, hb⟩ := descent_fixed j _ hc.symm
    obtain ⟨a, rfl⟩ := residue_surjective b
    exact ⟨a, hb⟩
  choose b hb using step
  refine ⟨PowerSeries.mk b, (descent_dvd_map _ _).mpr ?_⟩
  rw [map_sub, sub_eq_zero]
  ext m
  rw [coeff_map, coeff_map, coeff_map, coeff_mk]
  exact (hb m).symm

end

section

open PowerSeries

private theorem descent_dvd_pow_sub {R : Type*} [CommRing R] (q : ℕ) {x y a : R}
    (hq : a ∣ (q : R)) {n : ℕ} (h : a ^ (n + 1) ∣ x - y) :
    a ^ (n + 1 + 1) ∣ x ^ q - y ^ q := by
  let r := Ideal.Quotient.mk (Ideal.span {a})
  have he : r x = r y := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ((dvd_pow_self a (Nat.succ_ne_zero n)).trans h))
  have hz : r (q : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr hq)
  rw [← geom_sum₂_mul, pow_succ']
  apply mul_dvd_mul _ h
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sum r]
  simp only [map_mul, map_pow, he, geom_sum₂_self, ← map_natCast r, hz, zero_mul]

-- Replace g by its approximation t in P(g) − (g(P) − g(X^q)). Both errors gain a factor π.
private theorem descent_improve {R : Type*} [CommRing R] {a : R} {q : ℕ}
    (hq : q ≠ 0) (ha : a ∣ (q : R)) {P : PowerSeries R} (hp : HasSubst P)
    (hd : P = C a * PowerSeries.X + PowerSeries.X ^ q)
    {g t : PowerSeries R} (he : g.subst P = C a * g + g ^ q)
    {n : ℕ} (h : C a ^ (n + 1) ∣ g - t) :
    C a ^ (n + 1 + 1) ∣ g.subst (PowerSeries.X ^ q : PowerSeries R) -
      (C a * t + t ^ q - t.subst P + t.subst (PowerSeries.X ^ q : PowerSeries R)) := by
  let Y := (PowerSeries.X ^ q : PowerSeries R)
  have hy : HasSubst Y := .X_pow hq
  have hpow := descent_dvd_pow_sub q (by simpa only [map_natCast] using map_dvd (C (R := R)) ha) h
  have hlin : C a ^ (n + 1 + 1) ∣ C a * (g - t) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ h
  have herr : C a ^ (n + 1 + 1) ∣ (g - t).subst Y - (g - t).subst P := by
    obtain ⟨b, hb⟩ := h
    rw [hb, subst_mul hy, subst_mul hp, subst_pow hy, subst_pow hp, subst_C, subst_C,
      ← mul_sub, pow_succ]
    apply mul_dvd_mul_left
    apply (descent_dvd_map a _).mpr
    let r := Ideal.Quotient.mk (Ideal.span {a})
    have hr : r a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_sub, descent_map_ps r hy, descent_map_ps r hp, hd, map_add, map_mul,
      map_C, hr, map_zero, zero_mul, zero_add, sub_eq_zero]
  rw [subst_sub hy, subst_sub hp, he] at herr
  convert dvd_add (dvd_add hlin hpow) herr using 1
  dsimp only [Y]
  ring

private theorem descent_approx_all {B R : Type*} [CommRing B] [CommRing R]
    (i : B →+* R) (π : B) {q : ℕ} (hq : q ≠ 0) (ha : i π ∣ (q : R))
    {P : PowerSeries B} (hp : HasSubst P) (hd : P = C π * PowerSeries.X + PowerSeries.X ^ q)
    (g : PowerSeries R) (he : g.subst (P.map i) = C (i π) * g + g ^ q)
    (h₀ : ∃ a : PowerSeries B, C (i π) ∣ g - a.map i) (n : ℕ) :
    ∃ a : PowerSeries B, C (i π) ^ (n + 1) ∣ g - a.map i := by
  induction n with
  | zero => simpa only [zero_add, pow_one] using h₀
  | succ n ih =>
    obtain ⟨a, ha'⟩ := ih
    have hd' : P.map i = C (i π) * PowerSeries.X + PowerSeries.X ^ q := by
      rw [hd, map_add, map_mul, map_C, map_pow, map_X]
    have h := descent_improve hq ha (hp.map i) hd' he ha'
    let t := C π * a + a ^ q - a.subst P + a.subst (PowerSeries.X ^ q : PowerSeries B)
    refine ⟨PowerSeries.mk (fun m ↦ coeff (q * m) t), ?_⟩
    rw [← map_pow, C_dvd_iff_dvd_coeff]
    rw [← map_pow, C_dvd_iff_dvd_coeff] at h
    intro m
    specialize h (q * m)
    rw [map_sub, coeff_subst_X_pow hq, ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hq.bot_lt, Algebra.algebraMap_self_apply] at h
    rw [map_sub, coeff_map, coeff_mk, ← coeff_map, map_add (PowerSeries.map i),
      map_sub (PowerSeries.map i), map_add (PowerSeries.map i), map_mul, map_C,
      map_pow, descent_map_ps i hp, descent_map_ps i (.X_pow hq), map_pow, map_X]
    exact h

end

section

open PowerSeries IsLocalRing

private theorem descent_range_limit {B L : Type*} [CommRing B] [TopologicalSpace B]
    [CompactSpace B] [NormedField L] [IsUltrametricDist L] (i : B →+* normedFieldPlus L)
    (hi : Continuous i) {π : B} (hp : ‖(i π : L)‖ < 1)
    (g : PowerSeries (normedFieldPlus L))
    (ha : ∀ n : ℕ, ∃ a : PowerSeries B, C (i π) ^ (n + 1) ∣ g - a.map i) :
    ∃ b : B, i b = coeff 1 g := by
  let j := (normedFieldPlus L).subtype
  have hc : IsClosed (Set.range (j ∘ i)) :=
    (isCompact_range (continuous_subtypeVal.comp hi)).isClosed
  have hm : j (coeff 1 g) ∈ closure (Set.range (j ∘ i)) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp
    obtain ⟨a, b, hb⟩ := ha n
    refine ⟨j (i (coeff 1 a)), ⟨_, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← map_sub, ← coeff_map, ← map_sub, hb, ← map_pow,
      coeff_C_mul, map_mul, map_pow, norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (coeff 1 b).property)
      ((pow_le_pow_of_le_one (norm_nonneg _) hp.le (Nat.le_succ n)).trans_lt hn)
  rw [hc.closure_eq] at hm
  obtain ⟨b, hb⟩ := hm
  exact ⟨b, (normedFieldPlus L).subtype_injective hb⟩

private theorem descent_int_map :
    Function.Injective (A.integers.comp D.loc.intMap) ∧
    ¬IsUnit (A.integers (D.loc.intMap D.π)) ∧ ‖(A.integers (D.loc.intMap D.π) : A.C)‖ < 1 := by
  let i := A.integers.comp D.loc.intMap
  have hz : A.red (i D.π) = 0 := by
    have hm : D.loc.intMap D.π ∈ maximalIdeal V := by
      rw [← localUniformizer_span_eq_maximalIdeal D.loc D.π D.prime]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact (DFunLike.congr_fun A.residue (D.loc.intMap D.π)).trans (by
      rw [RingHom.comp_apply, (residue_eq_zero_iff _).mpr hm, map_zero])
  have hn : i D.π ≠ 0 := by
    intro h
    have hv := D.w.uniformizer
    have he := DFunLike.congr_fun A.over (D.loc.intMap D.π)
    rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply A.integers D.loc.intMap,
      h, map_zero, D.common, eq_comm, map_eq_zero_iff _ A.inc.injective] at he
    rw [show (D.w.π : K) = 0 from he, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine ⟨?_, fun h ↦ (h.map A.red).ne_zero hz, (A.kernel _).mp hz⟩
  apply (injective_iff_map_eq_zero i).mpr
  intro x hx
  by_contra h
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h D.prime
  rw [map_mul, map_pow] at hx
  exact (mul_ne_zero (u.isUnit.map i).ne_zero (pow_ne_zero _ hn)) hx

open scoped NormedField in
private theorem descent_scalar (l : FormalGroupIso (S.law.map (A.integers.comp D.loc.intMap))
    (S.law.map (A.integers.comp D.loc.intMap))) :
    ∃ u : Oˣ, (A.integers.comp D.loc.intMap) u.val = coeff 1 l.toHom.toPowerSeries := by
  let i := A.integers.comp D.loc.intMap
  let g' := l.toHom.toPowerSeries
  let P := (S.action.act D.π).toPowerSeries
  have hp : HasSubst P := (S.action.act D.π).hasSubst
  have hd : P.map i = C (i D.π) * PowerSeries.X + PowerSeries.X ^ D.q := by
    dsimp only [P]
    rw [S.uniformizer, map_add, map_mul, map_C, map_pow, map_X]
  have he : g'.subst (P.map i) = C (i D.π) * g' + g' ^ D.q := by
    let r := (S.action.act D.π).map i
    have h := descent_hom_ext A (l.toHom.comp r) (r.comp l.toHom) (by
      rw [FormalGroupHom.coeff_one_comp, FormalGroupHom.coeff_one_comp, mul_comm])
    have hc : g'.subst (P.map i) = (P.map i).subst g' := by
      simpa only [FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries, r]
        using congrArg FormalGroupHom.toPowerSeries h
    rw [hc, hd, subst_add l.toHom.hasSubst, subst_mul l.toHom.hasSubst, subst_C,
      subst_pow l.toHom.hasSubst, subst_X l.toHom.hasSubst]
    rfl
  let _ := Fintype.ofFinite (ResidueField O)
  have hq : D.q = Fintype.card (ResidueField O) := D.q_spec.2.1.trans Nat.card_eq_fintype_card
  have hdiv : D.π ∣ (D.q : O) := by
    rw [← Ideal.mem_span_singleton, ← D.prime.maximalIdeal_eq, ← residue_eq_zero_iff,
      map_natCast, hq, FiniteField.cast_card_eq_zero]
  obtain ⟨_, hi, hn⟩ := descent_int_map A
  have : IsLocalRing (normedFieldPlus A.C) := by
    have h : normedFieldPlus A.C = Valued.integer A.C :=
      SetLike.ext fun _ ↦ Valued.integer.mem_iff_norm_le_one.symm
    rw [h]
    infer_instance
  have h₀ := descent_approx_one D.prime i hi hq g' (hp.map i) hd he
  have ha := descent_approx_all i D.π (Nat.ne_of_gt (zero_lt_one.trans D.q_spec.1))
    (by rw [← map_natCast i]; exact map_dvd i hdiv) hp S.uniformizer g' he h₀
  obtain ⟨b, hb⟩ := descent_range_limit i ((continuous_integers A).comp D.loc.intMap_continuous)
    hn g' ha
  have hu : IsUnit b := by
    by_contra h
    have hm : b ∈ maximalIdeal O := h
    rw [D.prime.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    exact hi (isUnit_of_dvd_unit (map_dvd i hm) (hb.symm ▸ l.isUnit_coeff_one))
  exact ⟨hu.unit, hb⟩

end

/-- Paper: Complete IV.1.6.3, p. 392. The ambiguity between two choices
is exactly a scalar unit. -/
theorem standardization_units (f h : Standardization A S M) :
    ∃! u : Oˣ, h.equiv.toHom.toPowerSeries =
      ((S.action.act u.val).toPowerSeries.map (A.integers.comp D.loc.intMap)).subst
        f.equiv.toHom.toPowerSeries := by
  let i := A.integers.comp D.loc.intMap
  let l := f.equiv.symm.trans h.equiv
  obtain ⟨u, hu⟩ := descent_scalar A S l
  have he : h.equiv.toHom = l.toHom.comp f.equiv.toHom := by
    rw [FormalGroupIso.trans_toHom, FormalGroupIso.symm_toHom, FormalGroupHom.comp_assoc,
      f.equiv.invHom_comp_toHom, FormalGroupHom.comp_id]
  have hl : l.toHom = (S.action.act u.val).map i := by
    apply descent_hom_ext A
    rw [FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map,
      S.action.coeff_one_act, Algebra.algebraMap_self_apply]
    exact hu.symm
  refine ⟨u, ?_, ?_⟩
  · rw [he, hl, FormalGroupHom.comp_toPowerSeries, FormalGroupHom.map_toPowerSeries]
  · intro v hv
    have hc := congrArg (PowerSeries.coeff 1) hv
    rw [he, hl, FormalGroupHom.coeff_one_comp, FormalGroupHom.map_toPowerSeries,
      PowerSeries.coeff_one_subst f.equiv.toHom.zero_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_map, S.action.coeff_one_act, S.action.coeff_one_act,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply] at hc
    exact Units.ext ((descent_int_map A).1 (f.equiv.isUnit_coeff_one.mul_right_cancel hc.symm))

section

open PowerSeries Filter Topology

-- Preservation of the unit ball and one fixed small scalar suffice for extension.
private theorem descent_extend_bounded {L C : Type*} [Field L] [NormedField C]
    [IsUltrametricDist C] [CompleteSpace C] (j f : L →+* C) (hd : DenseRange j)
    (hb : ∀ x, ‖j x‖ ≤ 1 → ‖f x‖ ≤ 1)
    (z : L) (hz0 : j z ≠ 0) (hz' : ‖j z‖ < 1) (hfix : f z = j z) :
    ∃ t : C →+* C, Continuous t ∧ (∀ x, t (j x) = f x) ∧
      ∀ x : C, ‖x‖ ≤ 1 → ‖t x‖ ≤ 1 := by
  let _ := MetricSpace.induced j j.injective inferInstance
  have hj : Isometry j := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hf : UniformContinuous f := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hz'
    refine ⟨‖j z‖ ^ n, pow_pos (norm_pos_iff.mpr hz0) _, fun x y hxy ↦ ?_⟩
    rw [← hj.dist_eq, dist_eq_norm, ← map_sub] at hxy
    have h := hb ((x - y) / z ^ n) (by
      rw [map_div₀, map_pow, norm_div, norm_pow]
      exact (div_le_one (pow_pos (norm_pos_iff.mpr hz0) _)).mpr hxy.le)
    rw [map_div₀, map_pow, hfix, norm_div, norm_pow, div_le_one
      (pow_pos (norm_pos_iff.mpr hz0) _)] at h
    rw [dist_eq_norm, ← map_sub]
    exact h.trans_lt hn
  let t := IsDenseInducing.extendRingHom hj.isUniformInducing hd hf
  have ht : Continuous t := IsDenseInducing.continuous_extendRingHom _ _ _
  have he (x : L) : t (j x) = f x := IsDenseInducing.extendRingHom_eq _ _ _ _
  refine ⟨t, ht, he, fun x ↦ ?_⟩
  refine hd.induction_on x (p := fun y ↦ ‖y‖ ≤ 1 → ‖t y‖ ≤ 1)
    (isClosed_imp (normedFieldPlus_isOpen _) (isClosed_le ht.norm continuous_const)) ?_
  intro y hy
  rw [he]
  exact hb y hy

private theorem descent_extend (σ : GK) :
    ∃ t : A.C →+* A.C, Continuous t ∧ (∀ x, t (A.emb x) = A.emb (σ x)) ∧
      ∀ x : A.C, ‖x‖ ≤ 1 → ‖t x‖ ≤ 1 := by
  let L := AlgebraicClosure K
  let j := A.emb
  let f := j.comp σ.toRingHom
  have hb (x : L) (hx : ‖j x‖ ≤ 1) : ‖f x‖ ≤ 1 := by
    obtain ⟨y, hy, _⟩ := res_spec A σ x ⟨j x, hx⟩ rfl
    exact hy.symm ▸ y.property
  let z := algebraMap K L (D.w.π : K)
  have hz : j z = (A.integers (D.loc.intMap D.π) : A.C) := by
    rw [D.common]
    exact (RingHom.congr_fun A.extendsK _).trans (RingHom.congr_fun A.over _).symm
  have hz' : ‖j z‖ < 1 := hz.symm ▸ (descent_int_map A).2.2
  have hz0 : j z ≠ 0 := by
    rw [hz]
    exact fun h ↦ D.prime.ne_zero ((descent_int_map A).1
      (by rw [map_zero]; exact Subtype.ext h))
  exact descent_extend_bounded j f A.dense hb z hz0 hz' (congrArg j (σ.commutes _))

private theorem descent_orbit_continuous (t : GK → A.C →+* A.C)
    (he : ∀ σ x, t σ (A.emb x) = A.emb (σ x))
    (hb : ∀ σ x, ‖x‖ ≤ 1 → ‖t σ x‖ ≤ 1) (x : A.C) :
    Continuous (fun σ ↦ t σ x) := by
  let p : A.C := A.integers (D.loc.intMap D.π)
  have hp : p ≠ 0 := fun h ↦ D.prime.ne_zero ((descent_int_map A).1
    (by rw [map_zero]; exact Subtype.ext h))
  have hfix (σ : GK) : t σ p = p := by
    have h : A.emb (algebraMap K (AlgebraicClosure K) (D.loc.intMap D.π : K)) = p :=
      (RingHom.congr_fun A.extendsK _).trans (RingHom.congr_fun A.over _).symm
    rw [← h, he, σ.commutes]
  apply continuous_iff_continuousAt.mpr
  intro σ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (descent_int_map A).2.2
  have hpos : 0 < ‖p‖ ^ n := pow_pos (norm_pos_iff.mpr hp) _
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (A.dense x) _ hpos
  rw [dist_eq_norm] at hy
  have hdist (τ : GK) : dist (t τ x) (A.emb (τ y)) < ε := by
    have h := hb τ ((x - A.emb y) / p ^ n) (by
      rw [norm_div, norm_pow, div_le_one hpos]
      exact hy.le)
    rw [map_div₀, map_pow, hfix, norm_div, norm_pow, div_le_one hpos, map_sub, he] at h
    rw [dist_eq_norm]
    exact h.trans_lt hn
  have hl := (Algebra.IsIntegral.isIntegral (R := K) y).isLocallyConstant_apply
  filter_upwards [hl.eventually_eq σ] with τ hτ
  have h : τ y = σ y := hτ
  apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (A.emb (τ y)) _)
  exact max_lt (hdist τ) (by rw [h, dist_comm]; exact hdist σ)

end

section

open PowerSeries

private theorem descent_map_iso {R : Type*} [CommRing R] {G J : FormalGroup R}
    (e : FormalGroupIso G J) (t : R →+* R) (hG : G.map t = G) (hJ : J.map t = J) :
    ∃ l : FormalGroupIso G J, l.toHom.toPowerSeries = e.toHom.toPowerSeries.map t := by
  refine ⟨((FormalGroupIso.ofEq hG.symm).trans (e.map t)).trans (FormalGroupIso.ofEq hJ), ?_⟩
  rw [FormalGroupIso.trans_toHom, FormalGroupIso.trans_toHom,
    FormalGroupHom.comp_toPowerSeries, FormalGroupHom.comp_toPowerSeries,
    FormalGroupIso.ofEq_toHom_toPowerSeries, FormalGroupIso.ofEq_toHom_toPowerSeries,
    PowerSeries.X_subst, PowerSeries.subst_X (e.map t).toHom.hasSubst,
    FormalGroupIso.map_toHom, FormalGroupHom.map_toPowerSeries]

private theorem descent_unit_of_conjugate (f : Standardization A S M) (σ : GK)
    (t : A.C →+* A.C) (he : ∀ x, t (A.emb x) = A.emb (σ x))
    (hb : ∀ x, ‖x‖ ≤ 1 → ‖t x‖ ≤ 1) :
    let j := (normedFieldPlus A.C).subtype
    let s := f.equiv.toHom.toPowerSeries.map j
    let i := j.comp (A.integers.comp D.loc.intMap)
    ∃ u : Oˣ, s.map t = ((S.action.act u.val).toPowerSeries.map i).subst s ∧
      t (coeff 1 s) = i u.val * coeff 1 s := by
  intro j s i
  let r := t.restrict (normedFieldPlus A.C) (normedFieldPlus A.C) hb
  have hr : r.comp A.integers = A.integers := by
    ext b
    have h : A.emb (algebraMap K (AlgebraicClosure K) (b : K)) = (A.integers b : A.C) :=
      (RingHom.congr_fun A.extendsK _).trans (RingHom.congr_fun A.over _).symm
    show t (A.integers b : A.C) = (A.integers b : A.C)
    rw [← h, he, σ.commutes]
  obtain ⟨l, hl⟩ := descent_map_iso f.equiv r
    (by rw [FormalGroup.map_comp, ← RingHom.comp_assoc, hr])
    (by rw [FormalGroup.map_comp, ← RingHom.comp_assoc, hr])
  let a := f.equiv.symm.trans l
  obtain ⟨u, hu⟩ := descent_scalar A S a
  have ha : a.toHom = (S.action.act u.val).map (A.integers.comp D.loc.intMap) := by
    apply descent_hom_ext A
    rw [FormalGroupHom.map_toPowerSeries, coeff_map, S.action.coeff_one_act,
      Algebra.algebraMap_self_apply]
    exact hu.symm
  have hcomp : l.toHom = a.toHom.comp f.equiv.toHom := by
    rw [FormalGroupIso.trans_toHom, FormalGroupIso.symm_toHom, FormalGroupHom.comp_assoc,
      f.equiv.invHom_comp_toHom, FormalGroupHom.comp_id]
  have hs : s.map t = ((S.action.act u.val).toPowerSeries.map i).subst s := by
    have hm : s.map t = l.toHom.toPowerSeries.map j := by
      rw [hl]
      ext n
      rw [coeff_map, coeff_map, coeff_map, coeff_map]
      rfl
    rw [hm, hcomp, ha, FormalGroupHom.comp_toPowerSeries, descent_map_ps j f.equiv.toHom.hasSubst,
      FormalGroupHom.map_toPowerSeries]
    dsimp only [i]
    rw [PowerSeries.map_comp _ j, RingHom.comp_apply]
  refine ⟨u, hs, ?_⟩
  have h₀ : s.constantCoeff = 0 := by
    rw [constantCoeff_map, f.equiv.toHom.zero_constantCoeff, map_zero]
  have hc := congrArg (coeff 1) hs
  simpa only [coeff_map, coeff_one_subst h₀, S.action.coeff_one_act,
    Algebra.algebraMap_self_apply] using hc

end

section

private theorem descent_factor {B G J : Type*} [CommRing B] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group J] [TopologicalSpace J] [T2Space J]
    (r : G →ₜ* J) (hr : Function.Surjective r) (u : G → Bˣ)
    (hm : ∀ x y, u (x * y) = u x * u y)
    (hc : Continuous (fun x ↦ (u x).val))
    (hk : ∀ x, r x = 1 → u x = 1) :
    ∃ χ : J →ₜ* Bˣ, ∀ x, χ (r x) = u x := by
  let f : G →* Bˣ := ⟨⟨u, hk 1 (map_one r)⟩, hm⟩
  have cf : Continuous f := by
    apply Units.continuous_iff.mpr
    refine ⟨hc, ?_⟩
    simp_rw [← map_inv]
    exact hc.comp continuous_inv
  let v := u ∘ Function.surjInv hr
  have hv (x : G) : v (r x) = u x := by
    have h := hk (Function.surjInv hr (r x) * x⁻¹) (by
      rw [map_mul, Function.surjInv_eq hr, map_inv, mul_inv_cancel])
    have h' : f (Function.surjInv hr (r x) * x⁻¹) = 1 := h
    rw [map_mul, map_inv, mul_inv_eq_one] at h'
    exact h'
  have cv : Continuous v := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hr r.continuous).continuous_iff.mpr
    rw [show v ∘ r = f from funext hv]
    exact cf
  have h1 : v 1 = 1 := by rw [← map_one r, hv, hk 1 (map_one r)]
  have hmul (x y : J) : v (x * y) = v x * v y := by
    obtain ⟨a, rfl⟩ := hr x
    obtain ⟨b, rfl⟩ := hr y
    rw [← map_mul, hv, hv, hv, hm]
  exact ⟨⟨⟨⟨v, h1⟩, hmul⟩, cv⟩, hv⟩

private theorem descent_character (t : GK → A.C →+* A.C) (ht : ∀ σ, Continuous (t σ))
    (he : ∀ σ x, t σ (A.emb x) = A.emb (σ x))
    (hb : ∀ σ x, ‖x‖ ≤ 1 → ‖t σ x‖ ≤ 1)
    (z : A.C) (hz : z ≠ 0) (hu : z ∈ unramifiedIntegers A)
    (u : GK → Oˣ)
    (hc : ∀ σ, t σ z = (A.integers (D.loc.intMap (u σ).val) : A.C) * z) :
    ∃ χ : Gk →ₜ* Oˣ, ∀ σ, χ (res A σ) = u σ := by
  let i := (normedFieldPlus A.C).subtype.comp (A.integers.comp D.loc.intMap)
  have hi : Function.Injective i :=
    (normedFieldPlus A.C).subtype_injective.comp (descent_int_map A).1
  have hfix (σ : GK) (b : O) : t σ (i b) = i b := by
    have h : A.emb (algebraMap K (AlgebraicClosure K) (D.loc.intMap b : K)) = i b :=
      (RingHom.congr_fun A.extendsK _).trans (RingHom.congr_fun A.over _).symm
    rw [← h, he, σ.commutes]
  have : T2Space Gk := krullTopology_t2
  refine descent_factor (res A) (res_surjective A) u ?_ ?_ ?_
  · intro σ τ
    have hm : ⇑(t (σ * τ)) = t σ ∘ t τ := by
      apply A.dense.equalizer (ht _) ((ht σ).comp (ht τ))
      funext x
      simp only [Function.comp_apply, he, AlgEquiv.mul_apply]
    have h (s : GK) : t s z = i (u s).val * z := hc s
    apply Units.ext
    apply hi
    apply mul_right_cancel₀ hz
    rw [Units.val_mul, map_mul, ← h, congrFun hm z, Function.comp_apply, h, map_mul,
      hfix, h, mul_left_comm, mul_assoc]
  · have ci : Continuous i := continuous_subtypeVal.comp
      ((continuous_integers A).comp D.loc.intMap_continuous)
    apply (ci.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    have h : i ∘ (fun σ ↦ (u σ).val) = fun σ ↦ t σ z / z :=
      funext fun σ ↦ (eq_div_iff hz).mpr (hc σ).symm
    rw [h]
    exact (descent_orbit_continuous A t he hb z).div_const z
  · intro σ hσ
    have hf : t σ z = z := by
      refine closure_minimal (t := {x | t σ x = x}) ?_ (isClosed_eq (ht σ) continuous_id) hu
      rintro _ ⟨_, x, rfl, hx⟩
      exact (he σ x).trans (congrArg A.emb (hx σ hσ))
    apply Units.ext
    apply hi
    apply mul_right_cancel₀ hz
    rw [Units.val_one, map_one, one_mul]
    exact (hc σ).symm.trans hf

end

/-- Paper: Complete IV.1.6.3, p. 392. The descent cocycle of a chosen
standardization is continuous, unramified and unit valued. The equality
compares the conjugated series to postcomposition by the unit. -/
theorem descent_cocycle (f : Standardization A S M) :
    ∃ χ : Gk →ₜ* Oˣ, ∀ (σ : GK) (τ : A.C ≃+* A.C), Continuous τ →
      (∀ x, τ (A.emb x) = A.emb (σ x)) →
      let t := f.equiv.toHom.toPowerSeries.map (normedFieldPlus A.C).subtype
      t.map τ.toRingHom =
        ((S.action.act (χ (res A σ)).val).toPowerSeries.map
          ((normedFieldPlus A.C).subtype.comp (A.integers.comp D.loc.intMap))).subst t := by
  choose t ht he hb using descent_extend A
  let j := (normedFieldPlus A.C).subtype
  let s := f.equiv.toHom.toPowerSeries.map j
  let z := PowerSeries.coeff 1 s
  have hz : z ≠ 0 := by
    dsimp only [z, s]
    rw [PowerSeries.coeff_map]
    exact (f.equiv.isUnit_coeff_one.map j).ne_zero
  have hu : z ∈ unramifiedIntegers A := by
    dsimp only [z, s]
    rw [PowerSeries.coeff_map]
    exact f.forward 1
  choose u hs hc using fun σ ↦ descent_unit_of_conjugate A S f σ (t σ) (he σ) (hb σ)
  obtain ⟨χ, hχ⟩ := descent_character A t ht he hb z hz hu u hc
  refine ⟨χ, fun σ τ hτ hσ ↦ ?_⟩
  have h : τ.toRingHom = t σ := by
    apply RingHom.ext
    exact congrFun (A.dense.equalizer hτ (ht σ)
      (funext fun x ↦ (hσ x).trans (he σ x).symm))
  dsimp only
  rw [h, hχ]
  exact hs σ

/-- Paper: Complete IV.1.6.3, p. 392. On the completed division field
the unit u is specified by x ↦ [u](x) on every torsion point. This convention
avoids assigning a sign to an unspecified reciprocity isomorphism. -/
@[expose] def ActsOnDivision (u : Oˣ) (σ : ltIntegers A ≃+* ltIntegers A) : Prop :=
  Continuous σ ∧ Continuous σ.symm ∧
  (∀ (b : O) (x : ltIntegers A), (x : A.C) = A.integers (D.loc.intMap b) → σ x = x) ∧
  ∀ x : ltIntegers A, (∃ n : ℕ, (ltStep A)^[n] (x : A.C) = 0) →
    HasSum (fun i : ℕ ↦ (A.integers (D.loc.intMap
      (PowerSeries.coeff i (S.action.act u.val).toPowerSeries)) : A.C) * (x : A.C) ^ i)
      (σ x : A.C)

section

private theorem division_root_small {x : A.C} (hx : ∃ n : ℕ, (ltStep A)^[n] x = 0) :
    ‖x‖ < 1 := by
  obtain ⟨n, hn⟩ := hx
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at hn
    rw [hn, norm_zero]
    exact zero_lt_one
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have h := ih hn
    have hp := (descent_int_map A).2.2
    rw [D.common] at hp
    by_contra! hge
    have hle : ‖x‖ ≤ ‖x ^ D.q‖ := by
      rw [norm_pow]
      exact le_self_pow₀ hge (Nat.ne_of_gt (zero_lt_one.trans D.q_spec.1))
    have hlt : ‖(A.integers D.w.π : A.C) * x‖ < ‖x ^ D.q‖ := by
      rw [norm_mul]
      exact (mul_lt_of_lt_one_left (zero_lt_one.trans_le hge) hp).trans_le hle
    rw [ltStep, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,
      max_eq_right hlt.le] at h
    exact (hge.trans hle).not_gt h

-- Equality on the generating ring passes to its integral fractions and then to limits.
private theorem division_ext {L : Type*} [NormedField L] [IsUltrametricDist L]
    {s : Set L} (hs : s ⊆ normedFieldPlus L)
    {R : Subring L} (hR : R = (Subfield.closure s).topologicalClosure.toSubring ⊓ normedFieldPlus L)
    {f g : R ≃+* R} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x : R, (x : L) ∈ s → f x = g x) : f = g := by
  let T := (f.toRingHom.eqLocus g.toRingHom).map R.subtype
  have hc : IsClosed (T : Set L) := by
    have hclosed : IsClosed (R : Set L) := by
      rw [hR]
      exact isClosed_closure.inter (isClosed_le continuous_norm continuous_const)
    exact hclosed.isClosedMap_subtypeVal _ (isClosed_eq hf hg)
  have hle : Subring.closure s ≤ T := by
    apply Subring.closure_le.mpr
    intro x hx
    have h : x ∈ R := by
      rw [hR]
      exact ⟨subset_closure (Subfield.subset_closure hx), hs hx⟩
    exact ⟨⟨x, h⟩, he _ hx, rfl⟩
  have hm : closure (Subfield.closure s : Set L) ⊆ {x | x ∈ normedFieldPlus L → x ∈ T} := by
    refine closure_minimal ?_ (isClosed_imp (normedFieldPlus_isOpen L) hc)
    intro x hx h
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.mp hx
    by_cases hz0 : z = 0
    · rw [hz0, div_zero]
      exact T.zero_mem
    obtain ⟨a, ha, rfl⟩ := hle hy
    obtain ⟨b, hb, rfl⟩ := hle hz
    have hxR : R.subtype a / R.subtype b ∈ R := by
      exact (congrArg (fun U : Subring L ↦ R.subtype a / R.subtype b ∈ U) hR).mpr
        ⟨subset_closure hx, h⟩
    let v : R := ⟨_, hxR⟩
    have hv : v * b = a := R.subtype_injective (div_mul_cancel₀ _ hz0)
    refine ⟨v, RingHom.mem_eqLocus.mpr ?_, rfl⟩
    have hb0 : f.toRingHom b ≠ 0 := by
      rw [Ne, map_eq_zero_iff f.toRingHom f.injective]
      exact fun h ↦ hz0 (by rw [h, map_zero])
    apply mul_right_cancel₀ hb0
    rw [← map_mul, hv, RingHom.mem_eqLocus.mp ha, RingHom.mem_eqLocus.mp hb, ← map_mul, hv]
  ext x
  have hx := x.property
  have hmem : (x : L) ∈ (Subfield.closure s).topologicalClosure.toSubring ⊓ normedFieldPlus L :=
    by rw [← hR]; exact hx
  obtain ⟨a, ha, heq⟩ := hm hmem.1 hmem.2
  have hax : a = x := Subtype.ext heq
  subst a
  exact congrArg Subtype.val (show f x = g x from ha)

private theorem division_unique (u : Oˣ) {σ τ : ltIntegers A ≃+* ltIntegers A}
    (hσ : ActsOnDivision A S u σ) (hτ : ActsOnDivision A S u τ) : σ = τ := by
  let s := Set.range (fun b : O ↦ (A.integers (D.loc.intMap b) : A.C)) ∪
    {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0}
  refine division_ext (s := s) ?_ rfl hσ.1 hτ.1 ?_
  · rintro x (⟨b, rfl⟩ | hx)
    · exact (A.integers _).property
    · exact (division_root_small A hx).le
  · rintro x (⟨b, hb⟩ | hx)
    · exact (hσ.2.2.1 b x hb.symm).trans (hτ.2.2.1 b x hb.symm).symm
    · exact Subtype.ext ((hσ.2.2.2 x hx).unique (hτ.2.2.2 x hx))

end

section

open Polynomial IsLocalRing IntermediateField
open scoped IntermediateField

-- Compactness selects one lift satisfying the finite-level formulas simultaneously.
private theorem division_galois {B L W : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [IsAdicComplete (maximalIdeal B) B]
    [Field L] [Algebra B L] [IsFractionRing B L]
    [Field W] [Algebra B W] [Algebra L W] [IsScalarTower B L W]
    [FaithfulSMul B W] [IsAlgClosed W] [IsGalois L W]
    {π : B} (hπ : Irreducible π) {P : Polynomial B}
    (hp : IsLubinTatePolynomial π (Nat.card (ResidueField B)) P) (u : Bˣ) :
    ∃ σ : Gal(W/L), ∀ (n : ℕ) (x : W) (hx : aeval x (P.comp^[n] Polynomial.X) = 0),
      σ x = (hp.isDistinguishedAt_iterate n).aevalRoot hx
        ((hp.isLubinTateSeries.formalModule hπ).act u.val).toPowerSeries := by
  let a := ((hp.isLubinTateSeries.formalModule hπ).act u.val).toPowerSeries
  let U (m : ℕ) : Set Gal(W/L) := {σ | ∀ n ≤ m, ∀ x : W,
    ∀ hx : aeval x (P.comp^[n] Polynomial.X) = 0,
      σ x = (hp.isDistinguishedAt_iterate n).aevalRoot hx a}
  have hc (m : ℕ) : IsClosed (U m) := by
    simp only [U, Set.ofPred_forall]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun _ ↦
        (Algebra.IsIntegral.isIntegral (R := L) x).isLocallyConstant_apply.isClosed_fiber _
  have hn (m : ℕ) : (U m).Nonempty := by
    obtain ⟨t, ht, ht'⟩ := hp.exists_aeval_iterate_succ_eq_zero_and_ne_zero (L := W) hπ m
    let v := Units.map (Ideal.Quotient.mk (maximalIdeal B ^ (m + 1))).toMonoidHom u
    let φ := (hp.autAdjoinEquivUnits L hπ ht ht').symm v
    refine ⟨φ.liftNormal W, ?_⟩
    intro n hnm x hx
    have hx' := hp.aeval_iterate_eq_zero_of_le (hnm.trans (Nat.le_succ m)) hx
    let y : L⟮t⟯ := ⟨x, hp.mem_adjoin_simple_of_aeval_iterate_eq_zero hπ ht ht' hx'⟩
    have hy : aeval y (P.comp^[m + 1] Polynomial.X) = 0 := Subtype.val_injective (by
      rw [← IntermediateField.aeval_coe]; exact hx')
    have hφ : φ y = (hp.isDistinguishedAt_iterate (m + 1)).aevalRoot hy a :=
      hp.autAdjoinEquivUnits_symm_apply L hπ ht ht' v (a := (u : B)) rfl hy
    refine (φ.liftNormal_commutes W y).trans ?_
    rw [hφ]
    let ψ := (L⟮t⟯.val.restrictScalars B).comp
      ((hp.isDistinguishedAt_iterate (m + 1)).aevalRoot hy)
    have hψ : ψ = (hp.isDistinguishedAt_iterate n).aevalRoot hx :=
      (hp.isDistinguishedAt_iterate n).eq_aevalRoot hx (by
        rw [AlgHom.comp_apply, Polynomial.IsDistinguishedAt.aevalRoot_X]; rfl)
    exact DFunLike.congr_fun hψ a
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U
    (fun _ _ h n hn ↦ h n (hn.trans (Nat.le_succ _))) hn (hc 0).isCompact hc
  exact ⟨σ, fun n ↦ Set.mem_iInter.mp hσ n n le_rfl⟩

private theorem division_iterate [Algebra O A.C]
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C)) (x : A.C) (n : ℕ) :
    aeval x ((LubinTate.uniformizerPolynomial D.π D.q).comp^[n] Polynomial.X) =
      (ltStep A)^[n] x := by
  induction n with
  | zero => exact aeval_X x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aeval_comp, ih,
      LubinTate.uniformizerPolynomial_def, map_add, map_pow, map_mul, aeval_C, aeval_X,
      hi, D.common, add_comm, ltStep]

private theorem division_eval [Algebra O A.C]
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C))
    (x : A.C) (hx : ‖x‖ < 1) :
    ∃ φ : PowerSeries O →ₐ[O] A.C, φ PowerSeries.X = x ∧
      ∀ a : PowerSeries O, HasSum (fun n : ℕ ↦
        (A.integers (D.loc.intMap (PowerSeries.coeff n a)) : A.C) * x ^ n) (φ a) := by
  let R := normedFieldPlus A.C
  let i := A.integers.comp D.loc.intMap
  have : CompleteSpace R := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have : IsUltrametricDist R :=
    ⟨fun a b c ↦ IsUltrametricDist.dist_triangle_max (a : A.C) (b : A.C) (c : A.C)⟩
  have : IsLinearTopology R R := isLinearTopology_of_norm_le_one (fun x : R ↦ x.property)
  let y : R := ⟨x, hx.le⟩
  have hy : PowerSeries.HasEval y := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  have ci : Continuous i := (continuous_integers A).comp D.loc.intMap_continuous
  let φ := PowerSeries.eval₂Hom ci hy
  have ev (a : PowerSeries O) : φ a = PowerSeries.eval₂ i y a :=
    congrFun (PowerSeries.coe_eval₂Hom ci hy) a
  let ψ : PowerSeries O →ₐ[O] A.C :=
    { R.subtype.comp φ with
      commutes' := fun b ↦ by
        rw [hi, ← PowerSeries.C_eq_algebraMap]
        exact congrArg R.subtype ((ev _).trans (PowerSeries.eval₂_C i y b)) }
  have hψ (a : PowerSeries O) : ψ a = R.subtype (PowerSeries.eval₂ i y a) :=
    congrArg R.subtype (ev a)
  refine ⟨ψ, by rw [hψ, PowerSeries.eval₂_X]; rfl, fun a ↦ ?_⟩
  rw [hψ]
  have h := (PowerSeries.hasSum_eval₂ ci hy a).map R.subtype continuous_subtypeVal
  simp only [Function.comp_def, map_mul, map_pow] at h
  exact h

end

section

private theorem division_dense {C : Type*} [NormedField C] (T : Subfield C) :
    DenseRange (T.inclusion T.le_topologicalClosure) := by
  let j := T.inclusion T.le_topologicalClosure
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (show (x : C) ∈ closure (T : Set C)
    from x.property) ε hε
  exact ⟨j ⟨y, hy⟩, ⟨_, rfl⟩, hxy⟩

private theorem division_extend_one {C : Type*} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (T : Subfield C) (e : T →+* T) (he : ∀ x : T, ‖(x : C)‖ ≤ 1 → ‖(e x : C)‖ ≤ 1)
    (p : T) (hp : (p : C) ≠ 0) (hn : ‖(p : C)‖ < 1) (hfix : e p = p) :
    let j := T.inclusion T.le_topologicalClosure
    ∃ f : T.topologicalClosure →+* T.topologicalClosure, Continuous f ∧
      (∀ x, f (j x) = j (e x)) ∧ ∀ x : T.topologicalClosure, ‖(x : C)‖ ≤ 1 → ‖(f x : C)‖ ≤ 1 := by
  intro j
  let B := T.topologicalClosure
  have : CompleteSpace B := T.isClosed_topologicalClosure.completeSpace_coe
  have : IsUltrametricDist B :=
    ⟨fun a b c ↦ IsUltrametricDist.dist_triangle_max (a : C) (b : C) (c : C)⟩
  exact descent_extend_bounded j (j.comp e) (division_dense T) he p
    (fun h ↦ hp (congrArg B.subtype h)) hn (congrArg j hfix)

-- Extend both maps before restricting them to the unit ball.
private theorem division_complete {C : Type*} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (T : Subfield C) (e : T ≃+* T) (he : ∀ x : T, ‖(e x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1)
    (p : T) (hp : (p : C) ≠ 0) (hn : ‖(p : C)‖ < 1) (hfix : e p = p)
    (R : Subring C) (hR : R = T.topologicalClosure.toSubring ⊓ normedFieldPlus C) :
    ∃ f : R ≃+* R, Continuous f ∧ Continuous f.symm ∧
      ∀ (x : R) (y : T), (x : C) = y → (f x : C) = e y := by
  obtain ⟨f, cf, hf, bf⟩ := division_extend_one T e.toRingHom (fun x ↦ (he x).mpr) p hp hn hfix
  obtain ⟨g, cg, hg, bg⟩ := division_extend_one T e.symm.toRingHom (fun x hx ↦
    (he (e.symm x)).mp (by rw [e.apply_symm_apply]; exact hx)) p hp hn (e.symm_apply_eq.mpr hfix.symm)
  let B := T.topologicalClosure
  let b : R →+* B := R.subtype.codRestrict B fun x ↦
    (show (x : C) ∈ T.topologicalClosure.toSubring ⊓ normedFieldPlus C from
      (congrArg (fun U : Subring C ↦ (x : C) ∈ U) hR).mp x.property).1
  have cb : Continuous b := continuous_subtypeVal.subtype_mk _
  have ib : Function.Injective b := fun _ _ h ↦ Subtype.ext (congrArg B.subtype h)
  have lift (t : B →+* B) (ct : Continuous t) (bt : ∀ x : B, ‖(x : C)‖ ≤ 1 → ‖(t x : C)‖ ≤ 1) :
      ∃ l : R →+* R, Continuous l ∧ ∀ x, b (l x) = t (b x) := by
    let l := (B.subtype.comp (t.comp b)).codRestrict R (fun x ↦ by
      have h := (congrArg (fun U : Subring C ↦ (x : C) ∈ U) hR).mp x.property
      refine (congrArg (fun U : Subring C ↦ (t (b x) : C) ∈ U) hR).mpr ?_
      exact ⟨(t (b x)).property, bt _ h.2⟩)
    exact ⟨l, (continuous_subtypeVal.comp (ct.comp cb)).subtype_mk _, fun _ ↦ rfl⟩
  obtain ⟨l, cl, hl⟩ := lift f cf bf
  obtain ⟨r, cr, hr⟩ := lift g cg bg
  have hd := division_dense T
  have hgf : g ∘ f = id := hd.equalizer (cg.comp cf) continuous_id (funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, hf, hg]
    exact congrArg (T.inclusion T.le_topologicalClosure) (e.symm_apply_apply x))
  have hfg : f ∘ g = id := hd.equalizer (cf.comp cg) continuous_id (funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, hg, hf]
    exact congrArg (T.inclusion T.le_topologicalClosure) (e.apply_symm_apply x))
  let φ := RingEquiv.ofRingHom l r (by
    ext1 x
    apply ib
    rw [RingHom.comp_apply, hl, hr]
    exact congrFun hfg _) (by
    ext1 x
    apply ib
    rw [RingHom.comp_apply, hr, hl]
    exact congrFun hgf _)
  refine ⟨φ, cl, cr, fun x y hxy ↦ ?_⟩
  have hy : b x = T.inclusion T.le_topologicalClosure y := Subtype.ext hxy
  exact congrArg Subtype.val ((hl x).trans ((congrArg f hy).trans (hf y)))

end

section

open ValuativeRel

private theorem division_base_bound [Algebra E A.C]
    (hi : ∀ b : O, algebraMap E A.C (b : E) = (A.integers (D.loc.intMap b) : A.C))
    (x : E) : ‖algebraMap E A.C x‖ ≤ 1 ↔ valuation E x ≤ 1 := by
  rw [← D.v.mem_adicCompletionIntegers_iff_valuation_le_one]
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx
    have hx0 : x ≠ 0 := fun h ↦ hx (h.symm ▸ zero_mem _)
    let b : O := ⟨x⁻¹, ((O).mem_or_inv_mem x).resolve_left hx⟩
    have hm : b ∈ IsLocalRing.maximalIdeal O := by
      intro hb
      obtain ⟨u, hu⟩ := hb
      have hv : (↑(u⁻¹ : Oˣ) : O).val = x := by
        apply mul_left_cancel₀ (inv_ne_zero hx0)
        rw [inv_mul_cancel₀ hx0]
        exact (show (b : E) * ((↑(u⁻¹ : Oˣ) : O) : E) = 1 from
          by rw [← hu]; exact congrArg (O).subtype u.mul_inv)
      exact hx (hv ▸ (↑(u⁻¹ : Oˣ) : O).property)
    rw [D.prime.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨a, ha⟩ := hm
    have hl : ‖algebraMap E A.C (b : E)‖ < 1 := by
      rw [hi, ha, map_mul, map_mul, Subring.coe_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (A.integers _).property)
        (descent_int_map A).2.2
    have hone : (b : E) * x = 1 := inv_mul_cancel₀ hx0
    have hh := (mul_le_of_le_one_right (norm_nonneg _) h).trans_lt hl
    rw [← norm_mul, ← map_mul, hone, map_one, norm_one] at hh
    exact lt_irrefl _ hh
  · rw [show algebraMap E A.C x = _ from hi ⟨x, hx⟩]
    exact (A.integers _).property

private theorem division_bound {B L C : Type*} [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] [Field L] [Algebra B L]
    [Algebra.IsAlgebraic B L] [NormedField C] [IsUltrametricDist C]
    (j : L →+* C) (hj : ∀ x, ‖j (algebraMap B L x)‖ ≤ 1 ↔ valuation B x ≤ 1)
    (σ : Gal(L/B)) (x : L) : ‖j (σ x)‖ ≤ 1 ↔ ‖j x‖ ≤ 1 := by
  let v := NormedField.valuation.comap j
  have hle (y : L) : v y ≤ 1 ↔ ‖j y‖ ≤ 1 := by
    simp only [v, Valuation.comap_apply, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
  have hv : (v.comap (algebraMap B L)).IsEquiv (valuation B) :=
    Valuation.isEquiv_of_val_le_one fun y ↦ (hle _).trans (hj y)
  let w := v.comap σ.toRingHom
  have hw : (w.comap (algebraMap B L)).IsEquiv (valuation B) :=
    Valuation.isEquiv_of_val_le_one fun y ↦ by
      show v (σ (algebraMap B L y)) ≤ 1 ↔ valuation B y ≤ 1
      rw [σ.commutes]
      exact hv.le_one_iff_le_one
  exact (hle _).symm.trans ((algebraicExtensionValuation_isEquiv hw hv).le_one_iff_le_one.trans
    (hle x))

-- Restrict the algebraic Galois action to the field generated by the specified set.
private theorem division_restrict {C : Type*} [Field C] (L : Subfield C) (s : Set C)
    (hs : s ⊆ L) (e : L ≃+* L) (he : ∀ x : L, (e x : C) ∈ s ↔ (x : C) ∈ s) :
    ∃ f : Subfield.closure s ≃+* Subfield.closure s, ∀ (x : Subfield.closure s) (y : L),
      (x : C) = y → (f x : C) = e y := by
  let T := Subfield.closure s
  let j := Subfield.inclusion (Subfield.closure_le.mpr hs)
  have lift (t : L ≃+* L) (ht : ∀ x : L, (x : C) ∈ s → (t x : C) ∈ s) :
      ∃ f : T →+* T, ∀ x, j (f x) = t (j x) := by
    let U := (T.comap (L.subtype.comp t.toRingHom)).map L.subtype
    have h : T ≤ U := by
      apply Subfield.closure_le.mpr
      intro x hx
      exact ⟨⟨x, hs hx⟩, Subfield.subset_closure (ht ⟨x, hs hx⟩ hx), rfl⟩
    have hm (x : T) : L.subtype (t (j x)) ∈ T := by
      obtain ⟨y, hy, hxy⟩ := h x.property
      have heq : y = j x := Subtype.ext hxy
      subst y
      exact hy
    exact ⟨(L.subtype.comp (t.toRingHom.comp j)).codRestrict T hm, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ := lift e (fun x ↦ (he x).mpr)
  obtain ⟨g, hg⟩ := lift e.symm (fun x h ↦ (he _).mp (by rw [e.apply_symm_apply]; exact h))
  let φ := RingEquiv.ofRingHom f g (by
    ext1 x
    apply j.injective
    rw [RingHom.comp_apply, hf, hg, e.apply_symm_apply, RingHom.id_apply]) (by
    ext1 x
    apply j.injective
    rw [RingHom.comp_apply, hg, hf, e.symm_apply_apply, RingHom.id_apply])
  exact ⟨φ, fun x y h ↦ congrArg L.subtype ((hf x).trans (congrArg e (Subtype.ext h)))⟩

end

section

open Polynomial IsLocalRing

local notation "P₀" => LubinTate.uniformizerPolynomial D.π D.q

private theorem division_polynomial :
    IsLubinTatePolynomial D.π (Nat.card (ResidueField O)) P₀ := by
  rw [← D.q_spec.2.1]
  exact isLubinTatePolynomial_uniformizerPolynomial D.prime.not_isUnit D.q_spec.1

private theorem division_action_series (u : Oˣ) :
    (((division_polynomial (D := D)).isLubinTateSeries.formalModule D.prime).act u.val).toPowerSeries =
      (S.action.act u.val).toPowerSeries := by
  apply ((division_polynomial (D := D)).isLubinTateSeries.formalModule_act_eq_iff D.prime _ _).mpr
  refine ⟨(S.action.act _).zero_constantCoeff, S.action.coeff_one_act _, ?_⟩
  rw [LubinTate.coe_uniformizerPolynomial, ← S.uniformizer]
  simpa only [FormalGroupHom.comp_toPowerSeries] using
    congrArg FormalGroupHom.toPowerSeries (S.action.act_comp_act_comm D.π u.val)

local notation "W" => algebraicClosure E A.C

private theorem division_tower [Algebra O A.C] [Algebra E A.C] [IsScalarTower O E A.C] (b : O) :
    algebraMap O A.C b = (algebraMap O W b : A.C) := by
  rw [IsScalarTower.algebraMap_apply O E W, IsScalarTower.algebraMap_apply O E A.C]
  rfl

private theorem division_alg_action [Algebra O A.C] [Algebra E A.C] [IsScalarTower O E A.C] (u : Oˣ)
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C)) :
    ∃ σ : Gal(W/E), ∀ (x : W), (∃ n : ℕ, (ltStep A)^[n] (x : A.C) = 0) →
      HasSum (fun m : ℕ ↦ (A.integers (D.loc.intMap
        (PowerSeries.coeff m (S.action.act u.val).toPowerSeries)) : A.C) * (x : A.C) ^ m)
        (σ x : A.C) := by
  have : IsAlgClosed W := IsAlgClosure.isAlgClosed E
  have : IsGalois E W := { }
  have : FaithfulSMul O W := (faithfulSMul_iff_algebraMap_injective O W).mpr (by
    rw [IsScalarTower.algebraMap_eq O E W]
    exact (algebraMap E W).injective.comp (IsFractionRing.injective O E))
  have hp := division_polynomial (D := D)
  obtain ⟨σ, hσ⟩ := division_galois (L := E) («W» := W) D.prime hp u
  refine ⟨σ, fun x hx ↦ ?_⟩
  obtain ⟨φ, hφ, hsum⟩ := division_eval A hi _ (division_root_small A hx)
  obtain ⟨n, hn⟩ := hx
  have hroot : aeval x ((P₀).comp^[n] Polynomial.X) = 0 := Subtype.val_injective (by
    rw [← IntermediateField.aeval_coe, division_iterate A hi]; exact hn)
  let ψ := ((W).val.restrictScalars O).comp ((hp.isDistinguishedAt_iterate n).aevalRoot hroot)
  have hx' : aeval (x : A.C) ((P₀).comp^[n] Polynomial.X) = 0 := by
    rw [division_iterate A hi, hn]
  have he : ψ = φ := by
    rw [(hp.isDistinguishedAt_iterate n).eq_aevalRoot hx' hφ]
    apply (hp.isDistinguishedAt_iterate n).eq_aevalRoot hx'
    rw [AlgHom.comp_apply, Polynomial.IsDistinguishedAt.aevalRoot_X]
    rfl
  have h : (σ x : A.C) = φ (S.action.act u.val).toPowerSeries := by
    rw [hσ n x hroot, division_action_series S, ← he]
    rfl
  rw [h]
  exact hsum _

private theorem division_generators [Algebra O A.C] [Algebra E A.C] [IsScalarTower O E A.C]
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C))
    (s : Set A.C) (hs : s = Set.range (fun b : O ↦ (A.integers (D.loc.intMap b) : A.C)) ∪
      {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0}) :
    s ⊆ (W).toSubfield ∧ ∀ (σ : Gal(W/E)) (x : W), (σ x : A.C) ∈ s ↔ (x : A.C) ∈ s := by
  subst s
  have hm (σ : Gal(W/E)) (x : W) (hx : (x : A.C) ∈ Set.range
      (fun b : O ↦ (A.integers (D.loc.intMap b) : A.C)) ∪
      {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0}) :
      (σ x : A.C) ∈ Set.range (fun b : O ↦ (A.integers (D.loc.intMap b) : A.C)) ∪
      {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0} := by
    rcases hx with ⟨b, hb⟩ | ⟨n, hn⟩
    · have h : algebraMap O W b = x := Subtype.ext (by
        exact (division_tower A b).symm.trans ((hi b).trans hb))
      rw [← h, show σ (algebraMap O W b) = _ from (σ.restrictScalars O).commutes b]
      exact Or.inl ⟨b, (hi b).symm.trans (division_tower A b)⟩
    · right
      refine ⟨n, ?_⟩
      have h : aeval x ((P₀).comp^[n] Polynomial.X) = 0 := Subtype.val_injective (by
        rw [← IntermediateField.aeval_coe, division_iterate A hi]; exact hn)
      rw [← division_iterate A hi, IntermediateField.aeval_coe]
      have he := Polynomial.aeval_algHom_apply (σ.toAlgHom.restrictScalars O) x
        ((P₀).comp^[n] Polynomial.X)
      rw [h, map_zero] at he
      exact congrArg (W).val he
  refine ⟨?_, fun σ x ↦ ⟨fun h ↦ by simpa only [σ.symm_apply_apply] using hm σ.symm _ h, hm σ x⟩⟩
  rintro x (⟨b, rfl⟩ | ⟨n, hn⟩)
  · dsimp only
    rw [← hi, IsScalarTower.algebraMap_apply O E A.C]
    exact (W).algebraMap_mem _
  · apply mem_algebraicClosure_iff.mpr
    exact ⟨_, (((division_polynomial (D := D)).isMonicOfDegree_iterate n).monic.map
      (algebraMap O E)).ne_zero, by rw [aeval_map_algebraMap, division_iterate A hi, hn]⟩

end

section

private theorem division_exists (u : Oˣ) [Algebra O A.C] [Algebra E A.C] [IsScalarTower O E A.C]
    (hi : ∀ b : O, algebraMap O A.C b = (A.integers (D.loc.intMap b) : A.C)) :
    ∃ f, ActsOnDivision A S u f := by
  let L := algebraicClosure E A.C
  let s := Set.range (fun b : O ↦ (A.integers (D.loc.intMap b) : A.C)) ∪
    {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0}
  let T := Subfield.closure s
  have hE (b : O) : algebraMap E A.C (b : E) = (A.integers (D.loc.intMap b) : A.C) :=
    (IsScalarTower.algebraMap_apply O E A.C b).symm.trans (hi b)
  obtain ⟨σ, hσ⟩ := division_alg_action A S u hi
  obtain ⟨hs, hm⟩ := division_generators A hi s rfl
  obtain ⟨e, he⟩ := division_restrict L.toSubfield s hs σ.toRingEquiv (hm σ)
  have hfix (b : O) (x : T) (h : (x : A.C) = A.integers (D.loc.intMap b)) :
      (e x : A.C) = x := by
    have hy : (x : A.C) = algebraMap E L (b : E) := h.trans (hE b).symm
    exact (he x _ hy).trans ((congrArg L.val (σ.commutes _)).trans hy.symm)
  have hb (x : T) : ‖(e x : A.C)‖ ≤ 1 ↔ ‖(x : A.C)‖ ≤ 1 := by
    let y : L := ⟨x, Subfield.closure_le.mpr hs x.property⟩
    rw [he x y rfl]
    exact division_bound (L := L) L.val.toRingHom (division_base_bound A hE) σ y
  let p : T := ⟨A.integers (D.loc.intMap D.π), Subfield.subset_closure (Or.inl ⟨D.π, rfl⟩)⟩
  have hp : (p : A.C) ≠ 0 := fun h ↦ D.prime.ne_zero ((descent_int_map A).1
    (by rw [map_zero]; exact Subtype.ext h))
  obtain ⟨f, cf, cg, hf⟩ := division_complete T e hb p hp (descent_int_map A).2.2
    (Subtype.ext (hfix _ _ rfl)) (ltIntegers A) rfl
  refine ⟨f, cf, cg, ?_, ?_⟩
  · intro b x hx
    let y : T := ⟨x, Subfield.subset_closure (Or.inl ⟨b, hx.symm⟩)⟩
    exact Subtype.ext ((hf x y rfl).trans (hfix b y hx))
  · intro x hx
    let y : T := ⟨x, Subfield.subset_closure (Or.inr hx)⟩
    let z : L := ⟨x, hs (Or.inr hx)⟩
    rw [hf x y rfl, he y z rfl]
    exact hσ z hx

end

/-- Paper: Complete IV.1.6.3, p. 392. The action on all division points determines a unique
automorphism of the completed integers. -/
theorem division_automorphism (u : Oˣ) :
    ∃! σ, ActsOnDivision A S u σ := by
  let i := (normedFieldPlus A.C).subtype.comp (A.integers.comp D.loc.intMap)
  have hi : Function.Injective i := (normedFieldPlus A.C).subtype_injective.comp
    (descent_int_map A).1
  let _ : Algebra O A.C := i.toAlgebra
  let _ : Algebra E A.C := (IsFractionRing.lift («K» := E) hi).toAlgebra
  have : IsScalarTower O E A.C := IsScalarTower.of_algebraMap_eq
    (fun b ↦ (IsFractionRing.lift_algebraMap («K» := E) hi b).symm)
  obtain ⟨f, hf⟩ := division_exists A S u (fun _ ↦ rfl)
  exact ⟨f, hf, fun _ h ↦ division_unique A S u h hf⟩

local instance instLocalDescentPrime : Fact D.w.p.Prime := ⟨D.w.prime⟩
local instance instLocalDescentNonunit : Fact (¬IsUnit (D.w.p : ltIntegers A)) :=
  ⟨lt_nonunit A⟩

/-- Paper: Complete IV.1.6.3, p. 392. The equivariant field-of-norms
input from [W′, Proposition 4.0.7]. In the same parameter for every unit,
the action on t is substitution of the reduced Lubin–Tate series.
The formula is tested on every component of the inverse limit modulo p. -/
theorem tilt_units :
    ∃ e : CompletedTower (0 : IsLocalRing.ResidueField O) (PowerSeries.X ^ D.w.p) ≃+*
        PreTilt (ltIntegers A) D.w.p,
      ∀ (u : Oˣ) (σ : ltIntegers A ≃+* ltIntegers A), ActsOnDivision A S u σ →
      ∀ (n : ℕ) (x : ltIntegers A),
        Ideal.Quotient.mk _ x = PreTilt.coeff n (e (residueStage D PowerSeries.X)) →
        Ideal.Quotient.mk _ (σ x) = PreTilt.coeff n
          (e (residueStage D ((S.action.act u.val).toPowerSeries.map
            (IsLocalRing.residue O)))) := by sorry

section

private theorem descent_uniformizer_norm_lt_one :
    ‖(A.integers D.w.π : A.C)‖ < 1 := by
  apply (A.kernel _).mp
  have h := DFunLike.congr_fun A.residue D.w.π
  have hmem : D.w.π ∈ IsLocalRing.maximalIdeal V := by
    rw [← D.common, ← localUniformizer_span_eq_maximalIdeal D.loc D.π D.prime]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [RingHom.comp_apply, RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).mpr
      hmem, map_zero] at h
  exact h

private theorem descent_uniformizer_ne_zero :
    A.integers D.w.π ≠ 0 := by
  have hπ : (D.w.π : K) ≠ 0 := by
    intro h
    have hv := D.w.uniformizer
    rw [h, Valuation.map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  intro h
  have hi := DFunLike.congr_fun A.over D.w.π
  rw [RingHom.comp_apply, RingHom.comp_apply, h, map_zero, eq_comm,
    map_eq_zero_iff _ A.inc.injective] at hi
  exact hπ hi

private theorem descent_exists_second_level_point :
    ∃ x : ltIntegers A, ‖(x : A.C)‖ < 1 ∧ ltStep A (x : A.C) ≠ 0 ∧
      (ltStep A)^[2] (x : A.C) = 0 := by
  let p : A.C := A.integers D.w.π
  have hp : ‖p‖ < 1 := descent_uniformizer_norm_lt_one A
  have hp0 : p ≠ 0 := fun h ↦ descent_uniformizer_ne_zero A (Subtype.val_injective h)
  have hq : 1 < D.q := NumberField.HeightOneSpectrum.one_lt_absNorm D.v
  have hq0 : D.q ≠ 0 := by omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (-p) (n := D.q - 1) (by omega)
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega), zero_eq_neg] at hy
    exact hp0 hy
  let step := ltStep A
  have hyStep : step y = 0 := by
    have eq : D.q = D.q - 1 + 1 := by omega
    rw [show step y = p * y + y ^ D.q from rfl]
    nth_rw 1 [eq]
    rw [pow_succ, hy, neg_mul, add_neg_cancel]
  have norm_lt_of_step {z : A.C} (hz : ‖step z‖ < 1) : ‖z‖ < 1 := by
    by_contra! h
    have hle : ‖z‖ ≤ ‖z ^ D.q‖ := by
      rw [norm_pow]
      exact le_self_pow₀ h hq0
    have hlt : ‖p * z‖ < ‖z ^ D.q‖ := by
      rw [norm_mul]
      exact (mul_lt_of_lt_one_left (zero_lt_one.trans_le h) hp).trans_le hle
    rw [show step z = p * z + z ^ D.q from rfl,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le] at hz
    exact (h.trans hle).not_gt hz
  have hyn : ‖y‖ < 1 := norm_lt_of_step (by rw [hyStep, norm_zero]; exact zero_lt_one)
  let P : Polynomial A.C := Polynomial.C p * Polynomial.X + Polynomial.X ^ D.q -
    Polynomial.C y
  have hP : P.degree ≠ 0 := by
    intro h
    have hz : P.coeff D.q = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      (by rw [h]; exact_mod_cast (Nat.pos_of_ne_zero hq0))
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_X_pow_self, Polynomial.coeff_C, ite_eq_right (ne_of_gt hq),
      ite_eq_right hq0, zero_add, sub_zero, one_ne_zero] at hz
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hP
  have hxStep : step x = y := by
    apply sub_eq_zero.mp
    rw [show step x = p * x + x ^ D.q from rfl]
    simpa only [Polynomial.IsRoot, P, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hx
  have hxn : ‖x‖ < 1 := norm_lt_of_step (hxStep ▸ hyn)
  have hx2 : step^[2] x = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hxStep, hyStep]
  have hxmem : x ∈ ltIntegers A := by
    refine ⟨subset_closure (Subfield.subset_closure ?_), hxn.le⟩
    exact Or.inr ⟨2, hx2⟩
  exact ⟨⟨x, hxmem⟩, hxn, fun h ↦ hy0 (hxStep.symm.trans h), hx2⟩

end

section

open PowerSeries

private theorem descent_map_subst {R U : Type*} [CommRing R] [CommRing U]
    (i : R →+* U) {b : PowerSeries R} (hb : HasSubst b) (a : PowerSeries R) :
    PowerSeries.map i (a.subst b) = (a.map i).subst (b.map i) :=
  PowerSeries.map_subst hb (h := i) a

private theorem descent_subst_coeff_mem {R : Type*} [CommRing R]
    (T : Subring R) {a b : PowerSeries R}
    (ha : ∀ n, coeff n a ∈ T) (hb : ∀ n, coeff n b ∈ T)
    (hb₀ : b.constantCoeff = 0) (n : ℕ) : coeff n (a.subst b) ∈ T := by
  let a' : PowerSeries T := PowerSeries.mk fun i ↦ ⟨coeff i a, ha i⟩
  let b' : PowerSeries T := PowerSeries.mk fun i ↦ ⟨coeff i b, hb i⟩
  have ha' : a'.map T.subtype = a := by
    ext i
    rw [coeff_map, coeff_mk]
    rfl
  have hb' : b'.map T.subtype = b := by
    ext i
    rw [coeff_map, coeff_mk]
    rfl
  have hb₀' : b'.constantCoeff = 0 := T.subtype_injective <| by
    rw [← constantCoeff_map, hb', hb₀, map_zero]
  have he := descent_map_subst T.subtype (HasSubst.of_constantCoeff_zero' hb₀') a'
  rw [ha', hb'] at he
  rw [← he, coeff_map]
  exact (coeff n (a'.subst b')).property

private theorem descent_unramified_subring :
    ∃ T : Subring A.C, (T : Set A.C) = unramifiedIntegers A ∧
      ∀ b : V, (A.integers b : A.C) ∈ T := by
  let fixed : Subring (AlgebraicClosure K) :=
    { carrier := {x | ∀ σ ∈ inertia A, σ x = x}
      zero_mem' := fun σ _ ↦ map_zero σ
      one_mem' := fun σ _ ↦ map_one σ
      add_mem' := fun hx hy σ hσ ↦ by rw [map_add, hx σ hσ, hy σ hσ]
      mul_mem' := fun hx hy σ hσ ↦ by rw [map_mul, hx σ hσ, hy σ hσ]
      neg_mem' := fun hx σ hσ ↦ by rw [map_neg, hx σ hσ] }
  let B := fixed.map A.emb ⊓ normedFieldPlus A.C
  refine ⟨B.topologicalClosure, ?_, ?_⟩
  · rw [Subring.topologicalClosure_coe, unramifiedIntegers]
    congr 1
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨hy, x, rfl, hx⟩
    · rintro ⟨hy, x, rfl, hx⟩
      exact ⟨⟨x, hx, rfl⟩, hy⟩
  · intro b
    apply subset_closure
    refine ⟨⟨algebraMap K (AlgebraicClosure K) (b : K), ?_, ?_⟩, (A.integers b).property⟩
    · exact fun σ _ ↦ σ.commutes (b : K)
    · exact (DFunLike.congr_fun A.extendsK (b : K)).trans
        (DFunLike.congr_fun A.over b).symm

private theorem descent_unit_iso {R : Type*} [CommRing R] {G : FormalGroup R}
    (ρ : FormalModule R G) (u : Rˣ) :
    ∃ e : FormalGroupIso G G, e.toHom = ρ.act u ∧ e.invHom = ρ.act (↑(u⁻¹ : Rˣ)) := by
  let a := ρ.act (u : R)
  let b := ρ.act ((u⁻¹ : Rˣ) : R)
  have hab : a.comp b = FormalGroupHom.id G := by
    rw [← ρ.act_mul, u.mul_inv, ρ.act_one]
  have hba : b.comp a = FormalGroupHom.id G := by
    rw [← ρ.act_mul, u.inv_mul, ρ.act_one]
  have h1 : a.toPowerSeries.subst b.toPowerSeries = PowerSeries.X := by
    rw [← FormalGroupHom.comp_toPowerSeries, hab, FormalGroupHom.id_toPowerSeries]
  have h2 : b.toPowerSeries.subst a.toPowerSeries = PowerSeries.X := by
    rw [← FormalGroupHom.comp_toPowerSeries, hba, FormalGroupHom.id_toPowerSeries]
  exact ⟨FormalGroupIso.ofSubstEqX a b h1 h2, FormalGroupIso.ofSubstEqX_toHom a b h1 h2,
    FormalGroupIso.ofSubstEqX_invHom a b h1 h2⟩

private theorem descent_exists_distinct_standardization (f : Standardization A S M) (u : Oˣ)
    (hu : A.integers (D.loc.intMap u.val) ≠ 1) :
    ∃ h : Standardization A S M, f.equiv ≠ h.equiv := by
  let i := A.integers.comp D.loc.intMap
  let j := (normedFieldPlus A.C).subtype
  let a := S.action.act (u : O)
  let b := S.action.act ((u⁻¹ : Oˣ) : O)
  obtain ⟨e, he, he'⟩ := descent_unit_iso S.action u
  let e' := e.map i
  obtain ⟨T, hT, hTV⟩ := descent_unramified_subring A
  have ht (z : O) (n : ℕ) :
      coeff n (((S.action.act z).toPowerSeries.map i).map j) ∈ T := by
    rw [coeff_map, coeff_map]
    exact hTV (D.loc.intMap (coeff n (S.action.act z).toPowerSeries))
  have hf (n : ℕ) : coeff n (f.equiv.toHom.toPowerSeries.map j) ∈ T := by
    rw [coeff_map, ← SetLike.mem_coe, hT]
    exact f.forward n
  have hg (n : ℕ) : coeff n (f.equiv.invHom.toPowerSeries.map j) ∈ T := by
    rw [coeff_map, ← SetLike.mem_coe, hT]
    exact f.backward n
  have eTo : e'.toHom = a.map i :=
    (FormalGroupIso.map_toHom e i).trans (congrArg (fun l ↦ l.map i) he)
  have eInv : e'.invHom = b.map i :=
    (FormalGroupIso.map_invHom e i).trans (congrArg (fun l ↦ l.map i) he')
  let h : Standardization A S M :=
    { equiv := f.equiv.trans e'
      forward := fun n ↦ by
        rw [FormalGroupIso.trans_toHom, eTo, FormalGroupHom.comp_toPowerSeries,
          FormalGroupHom.map_toPowerSeries, ← hT, ← Subring.coe_subtype,
          ← coeff_map, descent_map_subst j f.equiv.toHom.hasSubst]
        exact descent_subst_coeff_mem T (ht u) hf (by
          rw [constantCoeff_map, f.equiv.toHom.zero_constantCoeff, map_zero]) n
      backward := fun n ↦ by
        rw [FormalGroupIso.trans_invHom, eInv, FormalGroupHom.comp_toPowerSeries,
          FormalGroupHom.map_toPowerSeries, ← hT, ← Subring.coe_subtype,
          ← coeff_map, descent_map_subst j (b.hasSubst.map i)]
        exact descent_subst_coeff_mem T hg (ht (↑(u⁻¹ : Oˣ))) (by
          rw [constantCoeff_map, constantCoeff_map, b.zero_constantCoeff, map_zero, map_zero]) n
      linear := fun z ↦ by
        let _ : Algebra O V := D.loc.intMap.toAlgebra
        let l := (S.action.act z).map i
        have hl : (e'.toHom.comp l).toPowerSeries = (l.comp e'.toHom).toPowerSeries := by
          rw [eTo, ← FormalGroupHom.map_comp, ← FormalGroupHom.map_comp,
            S.action.act_comp_act_comm]
        rw [FormalGroupIso.trans_toHom, FormalGroupHom.comp_toPowerSeries,
          PowerSeries.subst_comp_subst_apply f.equiv.toHom.hasSubst
            (((completedAction D M).act z).hasSubst.map A.integers)]
        rw [f.linear z]
        rw [← FormalGroupHom.map_toPowerSeries,
          ← PowerSeries.subst_comp_subst_apply l.hasSubst f.equiv.toHom.hasSubst,
          ← FormalGroupHom.comp_toPowerSeries, hl, FormalGroupHom.comp_toPowerSeries,
          PowerSeries.subst_comp_subst_apply e'.toHom.hasSubst f.equiv.toHom.hasSubst,
          FormalGroupHom.map_toPowerSeries] }
  refine ⟨h, fun he ↦ hu ?_⟩
  have hc := congrArg (fun t : FormalGroupIso _ _ ↦ coeff 1 t.toHom.toPowerSeries) he
  rw [show h.equiv = f.equiv.trans e' from rfl, FormalGroupIso.trans_toHom,
    FormalGroupHom.coeff_one_comp, eTo, FormalGroupHom.map_toPowerSeries, coeff_map,
    S.action.coeff_one_act, Algebra.algebraMap_self_apply] at hc
  apply f.equiv.isUnit_coeff_one.mul_left_cancel
  rw [mul_one, mul_comm]
  exact hc.symm

private theorem descent_unit_moves_point (u : Oˣ) (hu : (u : O) = 1 + D.π)
    (σ : ltIntegers A ≃+* ltIntegers A) (hσ : ActsOnDivision A S u σ) :
    ∃ x, σ x ≠ x := by
  obtain ⟨x, hxn, hxπ, hx2⟩ := descent_exists_second_level_point A
  refine ⟨x, fun hfix ↦ hxπ ?_⟩
  let R := normedFieldPlus A.C
  let i := A.integers.comp D.loc.intMap
  let _ : Algebra O R := i.toAlgebra
  have hmap (b : O) : algebraMap O R b = A.integers (D.loc.intMap b) := rfl
  have : CompleteSpace R := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have : IsUltrametricDist R :=
    ⟨fun a b c ↦ IsUltrametricDist.dist_triangle_max (a : A.C) (b : A.C) (c : A.C)⟩
  have : IsLinearTopology R R := isLinearTopology_of_norm_le_one (fun x : R ↦ x.property)
  have : S.law.IsComm := S.action.isComm
  let p : S.law.TopNilpotentPoint R :=
    ⟨⟨x, hxn.le⟩, tendsto_pow_atTop_nhds_zero_of_norm_lt_one hxn⟩
  let eval (z : O) := (S.action.act z).toTopNilpotentPointHom R p
  have hpval : (p.val : A.C) = (x : A.C) := rfl
  have hv : eval u = p := by
    apply FormalGroup.TopNilpotentPoint.ext
    apply R.subtype_injective
    have hsum := ((S.action.act (u : O)).hasSum_val_toTopNilpotentPointHom p).map
      R.subtype continuous_subtypeVal
    have heq : HasSum (fun n : ℕ ↦
        (A.integers (D.loc.intMap (coeff n (S.action.act (u : O)).toPowerSeries)) : A.C) *
          (x : A.C) ^ n) ((eval u).val : A.C) := by
      simpa only [Algebra.smul_def, Function.comp_def, map_mul, map_pow, hmap,
        Subring.coe_subtype, Subring.coe_mul, Subring.coe_pow, hpval, eval] using hsum
    have hs := hσ.2.2.2 x ⟨2, hx2⟩
    rw [hfix] at hs
    exact heq.unique hs
  have hone : eval 1 = p := by
    dsimp only [eval]
    rw [S.action.act_one, FormalGroupHom.toTopNilpotentPointHom_id, AddMonoidHom.id_apply]
  have hadd : eval (1 + D.π) = eval 1 + eval D.π := by
    let _ : UniformSpace O := ⊥
    apply FormalGroup.TopNilpotentPoint.ext
    simp only [eval, FormalGroup.TopNilpotentPoint.val_add_eq_eval₂,
      FormalGroupHom.val_toTopNilpotentPointHom, S.action.act_add, PowerSeries.eval₂]
    exact MvPowerSeries.eval₂_subst_finTwo (S.action.act 1).hasSubst
      (S.action.act D.π).hasSubst (PowerSeries.hasEval p.hasEval) S.law.toPowerSeries
  have hzero : eval D.π = 0 := by
    rw [← add_zero p, hu, hadd, hone, add_left_cancel_iff] at hv
    exact hv
  have hcoord := congrArg (fun y : S.law.TopNilpotentPoint R ↦ (y.val : A.C)) hzero
  have hval : ((eval D.π).val : A.C) = ltStep A (x : A.C) := by
    let _ : UniformSpace O := ⊥
    have hp : (S.action.act D.π).toPowerSeries =
        ((Polynomial.C D.π * Polynomial.X + Polynomial.X ^ D.q : Polynomial O) : PowerSeries O) := by
      rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_pow, Polynomial.coe_X, S.uniformizer]
    have he := (S.action.act D.π).val_toTopNilpotentPointHom p
    rw [hp, PowerSeries.eval₂_coe, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at he
    rw [hmap, D.common] at he
    exact congrArg (fun v : R ↦ (v : A.C)) he
  exact hval.symm.trans hcoord

end

/-- Joint descent witness with two distinct choices and a unit acting
nontrivially on the division ring. -/
theorem descent_example (M : IntegralModel c) :
    ∃ (f h : Standardization A S M) (u : Oˣ) (σ : ltIntegers A ≃+* ltIntegers A)
      (x : ltIntegers A),
      f.equiv ≠ h.equiv ∧ u ≠ 1 ∧ ActsOnDivision A S u σ ∧ σ x ≠ x ∧
      (1 : A.C) ∈ unramifiedIntegers A := by
  let r := IsLocalRing.residue O
  have hr : r D.π = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr D.prime.not_isUnit
  have hu : IsUnit (1 + D.π) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by rw [map_add, map_one, hr, add_zero]; exact one_ne_zero)
  let u := hu.unit
  have huval : (u : O) = 1 + D.π := hu.unit_spec
  have hni : A.integers (D.loc.intMap u.val) ≠ 1 := by
    rw [huval, map_add, map_one, D.common, map_add, map_one]
    intro h
    apply descent_uniformizer_ne_zero A
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hun : u ≠ 1 := fun h ↦ hni (by rw [h, Units.val_one, map_one, map_one])
  obtain ⟨f⟩ := standardize A S M
  obtain ⟨h, hne⟩ := descent_exists_distinct_standardization A S f u hni
  obtain ⟨σ, hσ, _⟩ := division_automorphism A S u
  obtain ⟨x, hmove⟩ := descent_unit_moves_point A S u huval σ hσ
  obtain ⟨T, hT, _⟩ := descent_unramified_subring A
  exact ⟨f, h, u, σ, x, hne, hun, hσ, hmove, hT ▸ T.one_mem⟩


end Masullo.PartIV.Chapter1.LocalCompletion
