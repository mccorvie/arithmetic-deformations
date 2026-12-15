module

public import Masullo.AppendixA.CorrectedPowers.RecursiveLaws
public import Masullo.Bridges.Stacks.Envelope
import Masullo.AppendixA.Envelopes.WeightedFiltration_Imports

/-! Complete, Appendix A.

ADI v1, §3.3.1. Both completions are limits of modules. The diagonal is
cofinal in the product of the two positive precision indices. -/

public section
noncomputable section
namespace Masullo.ADI.Presentation
open Masullo.ADII (h qInt d)
open scoped Classical Pointwise
local notation "S" => Polynomial ℤ
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : Presentation A R)
local notation "A₀" => A ⧸ hIdeal A
local notation "hA" => algebraMap S A h
local notation "D" => U.mixedSpan
local notation "V" => (Fin U.arity → ℕ) →₀ A

/-- Paper: Complete Definition A.3.3.1, p. 470. The ordinary PD envelope of the reduced
kernel with zero base PD ideal. -/
@[expose] def classicalEnvelope :=
  ordinaryEnvelope (Crystalline.botDPRing A₀) (RingHom.id A₀)
    ((RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A)))
    ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)

/-- Paper: Complete Definition A.3.3.1, p. 470. A mixed symbol, as an element of the algebraic module D. -/
@[expose] def generator (ν : Fin U.arity → ℕ) : D :=
  ⟨U.mixed ν, Submodule.subset_span ⟨ν, rfl⟩⟩

/-- Paper: Complete Definition A.3.3.1, p. 470. Span of the mixed symbols of total index at least N. -/
@[expose] def tail (N : ℕ) : Submodule A D :=
  Submodule.span A (U.generator '' {ν | N ≤ ∑ i, ν i})

/-- Paper: Complete Definition A.3.3.1, p. 470. At precision (m,N) the denominator is
the sum of the h-power submodule and the q-factorial multiple of the tail. -/
@[expose] def level (m N : ℕ) : Submodule A D :=
  (hA ^ m) • (⊤ : Submodule A D) ⊔ (algebraMap S A (d N)) • U.tail N

section

private theorem scalarSubmodule_le_of_dvd {M : Type*} [AddCommGroup M] [Module A M]
    {a b : A} (hab : a ∣ b) (W : Submodule A M) : b • W ≤ a • W := by
  obtain ⟨c, rfl⟩ := hab
  rw [mul_smul]
  exact smul_mono_right a (W.smul_le_self_of_tower c)

private theorem qFactorial_dvd {n k : ℕ} (hnk : n ≤ k) : d n ∣ d k := by
  simp only [Masullo.ADII.d_eq_prod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hnk)

end

/-- Paper: Complete Definition A.3.3.1, p. 470. Refining either precision decreases the denominator. -/
theorem level_anti {m m' N N' : ℕ} (hm : m ≤ m') (hN : N ≤ N') :
    U.level m' N' ≤ U.level m N := by
  have ht : U.tail N' ≤ U.tail N :=
    Submodule.span_mono (Set.image_mono fun _ hν ↦ hN.trans hν)
  simp only [level]
  exact sup_le_sup (scalarSubmodule_le_of_dvd (pow_dvd_pow hA hm) _)
    ((scalarSubmodule_le_of_dvd (map_dvd (algebraMap S A) (qFactorial_dvd hN)) _).trans
      (smul_mono_right _ ht))

/-- Paper: Complete Definition A.3.3.1, p. 470. The doubly completed module as compatible
residues along the cofinal positive diagonal in (3.3.3). -/
@[expose] def completedModule :=
  System.sections (fun n ↦ U.level (n+1) (n+1))
    (fun _ _ hle ↦ U.level_anti (Nat.succ_le_succ hle) (Nat.succ_le_succ hle))

/-- Paper: Complete Definition A.3.3.1, p. 470. Canonical dense map into the two-precision limit. -/
@[expose] def toCompleted : D →ₗ[A] U.completedModule :=
  LinearMap.codRestrict _ (LinearMap.pi fun n ↦ (U.level (n+1) (n+1)).mkQ) (fun _ _ ↦ rfl)

/-- Paper: Complete Definition A.3.3.2, p. 470. The free symbol of index ν maps to the actual mixed product. -/
@[expose] def realize : V →ₗ[A] D := Finsupp.linearCombination A U.generator

/-- Paper: Complete Definition A.3.3.2, p. 470. The free submodule supported in total degree ≥ k. -/
@[expose] def symbolTail (k : ℕ) : Submodule A V :=
  Finsupp.supported A A {ν | k ≤ ∑ i, ν i}

/-- Paper: Complete Definition A.3.3.2, p. 470. The relation operator (A.3.3.4) extended A-linearly
from basis vectors. Only the ith component of each shifted multi-index changes. -/
@[expose] def relation (i : Fin U.arity) : V →ₗ[A] V :=
  Finsupp.linearCombination A fun ν ↦
    Finsupp.single ν (U.equation i) -
    Finsupp.single (Function.update ν i (ν i + 1)) (algebraMap S A (qInt (ν i + 1))) +
    ∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
      (hA ^ r * U.lambda.lambda (r+1) (U.equation i))

/-- Paper: Complete Definition A.3.3.2, p. 470. The kernel imposed to form the simultaneous cokernel C. -/
@[expose] def relations : Submodule A V := ⨆ i, LinearMap.range (U.relation i)

section

private def relationTerms (a : ℕ) : Finset (Bool ⊕ ℕ) :=
  Finset.univ.disjSum (Finset.Icc 1 a)

private def shiftedIndex (a : ℕ) : Bool ⊕ ℕ → ℕ :=
  Sum.elim (fun b ↦ if b then a else a + 1) (fun r ↦ a - r)

private def relationCoeff (i : Fin U.arity) (a : ℕ) : Bool ⊕ ℕ → A :=
  Sum.elim (fun b ↦ if b then U.equation i else -algebraMap S A (qInt (a + 1)))
    (fun r ↦ hA ^ r * U.lambda.lambda (r+1) (U.equation i))

private theorem relation_single_sum (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    U.relation i (Finsupp.single ν b) =
      ∑ r ∈ relationTerms (ν i), Finsupp.single (Function.update ν i (shiftedIndex (ν i) r))
        (b * relationCoeff U i (ν i) r) := by
  simp only [relation, Finsupp.linearCombination_single, relationTerms, Finset.sum_disjSum,
    Fintype.sum_bool, shiftedIndex, relationCoeff, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false,
    Function.update_eq_self, smul_add, smul_neg, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul,
    mul_neg, Finsupp.single_neg, sub_eq_add_neg]

end

/-- Paper: Complete Lemma A.3.3.3, p. 470. Relation operators in different indices commute. -/
theorem relation_commute (i j : Fin U.arity) : Function.Commute (U.relation i) (U.relation j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  have heq : (U.relation i).comp (U.relation j) = (U.relation j).comp (U.relation i) := by
    apply Finsupp.lhom_ext
    intro ν b
    have hji : j ≠ i := Ne.symm hij
    simp only [LinearMap.comp_apply, relation_single_sum, map_sum,
      Function.update_of_ne hij, Function.update_of_ne hji]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    rw [Function.update_comm hji, mul_right_comm b]
  exact DFunLike.congr_fun heq

section

local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L

private theorem power_rec_shift (x : A) (hx : x ∈ RingHom.ker U.ε.toRingHom) (a : ℕ) :
    ι (algebraMap S A (qInt (a+1))) * U.power (a+1) (ι x) =
      ι x * U.power a (ι x) +
      ∑ r ∈ Finset.Icc 1 a, ι (hA ^ r * U.lambda.lambda (r+1) x) * U.power (a-r) (ι x) := by
  have hI : insert 1 (Finset.Icc 2 (a+1)) = Finset.Icc 1 (a+1) :=
    Finset.insert_Icc_succ_left_eq_Icc (Nat.succ_pos a)
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (a+1) := fun hmem ↦ Nat.not_ofNat_le_one (Finset.mem_Icc.mp hmem).1
  rw [U.power_rec x hx (Nat.succ_pos a), ← hI, Finset.sum_insert hnot]
  simp only [Nat.sub_self, pow_zero, one_mul, U.lambda.lambda_one]
  congr 1
  rw [← show (Finset.Icc 1 a).map (addRightEmbedding 1) = Finset.Icc 2 (a+1) from
    Finset.map_add_right_Icc 1 a 1, Finset.sum_map]
  simp only [addRightEmbedding_apply, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem realize_relation (i : Fin U.arity) : U.realize.comp (U.relation i) = 0 := by
  apply Finsupp.lhom_ext
  intro ν b
  have hfactor (a : ℕ) :
      U.mixed (Function.update ν i a) = U.power a (ι (U.equation i)) *
        ∏ j ∈ Finset.univ.erase i, U.power (ν j) (ι (U.equation j)) := by
    rw [mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hmix := hfactor (ν i)
  rw [Function.update_eq_self] at hmix
  have hxi : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
    U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
  have hrec := power_rec_shift U (U.equation i) hxi (ν i)
  apply Subtype.ext
  simp only [LinearMap.comp_apply, relation, Finsupp.linearCombination_single, map_smul,
    map_add, map_sub, map_sum, LinearMap.zero_apply, Submodule.coe_smul, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_zero, Submodule.coe_sum, Algebra.smul_def, realize,
    generator, hmix, hfactor, ← mul_assoc, ← Finset.sum_mul]
  rw [hrec, add_mul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel, mul_zero]

private theorem realize_ker_relations : U.relations ≤ LinearMap.ker U.realize := by
  rw [relations]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨v, rfl⟩
  exact DFunLike.congr_fun (realize_relation U i) v

end

section

open Masullo.Koszul

private theorem flat_symbols : Module.Flat S V := by
  let : Module.Flat S A := U.flat
  exact Module.Flat.trans S A V

private theorem torsion_mod_h {M : Type*} [AddCommGroup M] [Module A M] [Module S M]
    [IsScalarTower S A M] [Module.Flat S M] {n : ℕ} (hn : 0 < n) {w y : M}
    (H : (n : A) • w = hA • y) : ∃ z, w = hA • z := by
  have H' : (n : S) • w = (Polynomial.X - 1 : S) • y := by
    rw [← algebraMap_smul A (n : S) w, map_natCast, H, algebraMap_smul A h y]
    rfl
  obtain ⟨z, hz⟩ := Masullo.IntPolynomialFlat.flat_torsion hn H'
  exact ⟨z, by rw [hz, algebraMap_smul A h z]; rfl⟩

private theorem qInt_sub_dvd (n : ℕ) : hA ∣ algebraMap S A (qInt n) - n := by
  have hS : h ∣ qInt n - (n : S) := by
    simpa only [h, map_one, qInt_eval_one, Polynomial.C_eq_natCast] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p := qInt n) (a := (1 : ℤ)))
  simpa only [map_sub, map_natCast] using map_dvd (algebraMap S A) hS

private theorem mem_relations_iff (r : V) :
    r ∈ U.relations ↔ ∃ u : Fin U.arity → V, r = ∑ i, U.relation i (u i) := by
  constructor
  · intro hr
    rw [relations] at hr
    refine Submodule.iSup_induction _ (motive := fun r ↦ ∃ u : Fin U.arity → V,
      r = ∑ i, U.relation i (u i)) hr ?_ ?_ ?_
    · rintro i _ ⟨v, rfl⟩
      refine ⟨Pi.single i v, ?_⟩
      rw [Fintype.sum_eq_single i (fun l hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero]),
        Pi.single_eq_same]
    · exact ⟨0, by simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
      exact ⟨u + u', by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  · rintro ⟨u, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      (le_iSup (fun j ↦ LinearMap.range (U.relation j)) i) ⟨u i, rfl⟩

private theorem relation_single_decomp (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    ∃ X : V, U.relation i (Finsupp.single ν b) = U.equation i • Finsupp.single ν b -
      algebraMap S A (qInt (ν i + 1)) • Finsupp.single (Function.update ν i (ν i + 1)) b +
        hA • X := by
  refine ⟨∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
    (b * (hA ^ (r - 1) * U.lambda.lambda (r+1) (U.equation i))), ?_⟩
  rw [relation, Finsupp.linearCombination_single, smul_add, smul_sub, Finset.smul_sum,
    Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]
  congr 1
  · rw [mul_comm b, mul_comm b]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    congr 1
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring

private theorem decomp_pair {a b : A} (v : V) (hv : ∀ μ, v μ ∈ Ideal.span {a, b}) :
    ∃ s t : V, v = a • s + b • t := by
  choose s t hst using fun μ ↦ Ideal.mem_span_pair.mp (hv μ)
  refine ⟨∑ μ ∈ v.support, Finsupp.single μ (s μ), ∑ μ ∈ v.support, Finsupp.single μ (t μ), ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← Finsupp.sum_single v]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul, smul_eq_mul,
    mul_comm a, mul_comm b, hst μ]

/-- Coefficientwise reduction of free symbols modulo an ideal. -/
private def red (I : Ideal A) : V →+ ((Fin U.arity → ℕ) →₀ A ⧸ I) :=
  Finsupp.mapRange.addMonoidHom (Ideal.Quotient.mk I).toAddMonoidHom

private theorem red_apply (I : Ideal A) (v : V) (μ : Fin U.arity → ℕ) :
    U.red I v μ = Ideal.Quotient.mk I (v μ) := rfl

private theorem red_single (I : Ideal A) (ν : Fin U.arity → ℕ) (b : A) :
    U.red I (Finsupp.single ν b) = Finsupp.single ν (Ideal.Quotient.mk I b) := by
  ext μ
  rw [red_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp only [map_zero]

private theorem red_smul (I : Ideal A) (a : A) (v : V) :
    U.red I (a • v) = Ideal.Quotient.mk I a • U.red I v := by
  ext μ
  rw [red_apply, Finsupp.smul_apply, Finsupp.smul_apply, red_apply, smul_eq_mul, smul_eq_mul,
    map_mul]

private theorem red_surjective (I : Ideal A) : Function.Surjective (U.red I) := by
  intro w
  let g : A ⧸ I → A := fun x ↦ if x = 0 then 0 else (Ideal.Quotient.mk_surjective x).choose
  have hg (x : A ⧸ I) : Ideal.Quotient.mk I (g x) = x := by
    by_cases hx : x = 0
    · simp only [g, hx, ite_true, map_zero]
    · simp only [g, hx, ite_false]
      exact (Ideal.Quotient.mk_surjective x).choose_spec
  refine ⟨Finsupp.mapRange g (by simp only [g, ite_true]) w, ?_⟩
  ext μ
  rw [red_apply, Finsupp.mapRange_apply, hg]

private theorem reduce_relation (I : Ideal A) (hI : hA ∈ I) (i : Fin U.arity) (v : V) :
    U.red I (U.relation i v) =
      bbar (fun l ↦ Ideal.Quotient.mk I (U.equation l)) i (U.red I v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single ν b =>
    obtain ⟨X, hX⟩ := U.relation_single_decomp i ν b
    have hq : Ideal.Quotient.mk I (algebraMap S A (qInt (ν i + 1))) = ((ν i + 1 : ℕ) : A ⧸ I) := by
      obtain ⟨c, hc⟩ := qInt_sub_dvd (A := A) (ν i + 1)
      rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk I), ← map_sub, hc,
        Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right _ hI
    rw [hX, map_add, map_sub, red_smul, red_smul, red_smul, Ideal.Quotient.eq_zero_iff_mem.mpr hI,
      zero_smul, add_zero, red_single, red_single, bbar_apply, tau_single, hq,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      mul_comm (((ν i + 1 : ℕ) : A ⧸ I))]

private theorem reduced_h1 (hr : U.RegularEquations) {p : ℕ} (hp : p.Prime) (I : Ideal A)
    (hI : I = Ideal.span {hA, (p : A)}) (a : Fin U.arity → A ⧸ I)
    (ha : ∑ i, Ideal.Quotient.mk I (U.equation i) * a i = 0) :
    ∃ c : Fin U.arity → Fin U.arity → A ⧸ I,
      ∀ i, a i = ∑ l, Ideal.Quotient.mk I (U.equation l) * alt c i l := by
  let : Algebra.Smooth S R := U.smooth
  choose a' ha' using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (a i)
  have hsum : ∑ i, U.equation i * a' i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa only [map_mul, ha'] using ha
  rw [hI] at hsum
  obtain ⟨β, γ, hβγ⟩ := Ideal.mem_span_pair.mp hsum
  have hε (i : Fin U.arity) : U.ε (U.equation i) = 0 := by
    have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    exact hmem
  have hR : (Polynomial.X - 1 : S) • U.ε β + (p : S) • U.ε γ = 0 := by
    have := congrArg U.ε hβγ
    simp only [map_sum, map_mul, hε, zero_mul, Finset.sum_const_zero, map_add,
      AlgHom.commutes, map_natCast] at this
    rw [Algebra.smul_def, Algebra.smul_def, map_natCast, mul_comm, mul_comm (p : R)]
    exact this
  obtain ⟨y, hy1, hy2⟩ := Masullo.IntPolynomialFlat.flat_pair hp hR
  obtain ⟨y', rfl⟩ := U.onto y
  have hker (x : A) (hx : U.ε x = 0) : ∃ c : Fin U.arity → A, ∑ i, c i * U.equation i = x := by
    have hmem : x ∈ Ideal.span (Set.range U.equation) := U.generates ▸ hx
    exact (Ideal.mem_span_range_iff_exists_fun).mp hmem
  obtain ⟨cβ, hcβ⟩ := hker (β - p * y') (by
    rw [map_sub, hy1, map_mul, map_natCast, Algebra.smul_def, map_natCast, sub_self])
  obtain ⟨cγ, hcγ⟩ := hker (γ + hA * y') (by
    rw [map_add, hy2, map_mul, AlgHom.commutes, Algebra.smul_def, map_neg, neg_mul]
    rw [show (Polynomial.X - 1 : S) = h from rfl, neg_add_cancel])
  have hrel : ∑ i, U.equation i • (a' i - cβ i * hA - cγ i * p) = 0 := by
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i, U.equation i * (cβ i * hA) = (β - p * y') * hA := by
      rw [← hcβ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i, U.equation i * (cγ i * p) = (γ + hA * y') * p := by
      rw [← hcγ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e0 : ∑ i, U.equation i * a' i = β * hA + γ * p := hβγ.symm
    rw [e0, e1, e2]
    ring
  obtain ⟨c, hc⟩ := koszul_h1 U.equation hr.toIsWeaklyRegular _ hrel
  refine ⟨fun x y ↦ Ideal.Quotient.mk I (c x y), fun i ↦ ?_⟩
  have h1 : Ideal.Quotient.mk I hA = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.subset_span (Set.mem_insert _ _))
  have h2 : Ideal.Quotient.mk I (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hI ▸ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hmk : Ideal.Quotient.mk I (a' i - cβ i * hA - cγ i * p) = a i := by
    rw [map_sub, map_sub, ha', map_mul, map_mul, h1, h2,
      mul_zero, mul_zero, sub_zero, sub_zero]
  rw [← hmk, hc i, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_eq_mul, map_mul]
  congr 1
  exact alt_map (Ideal.Quotient.mk I).toAddMonoidHom c i l

private theorem prime_step (hr : U.RegularEquations) {p : ℕ} (hp : p.Prime) {w : V}
    (hw : (p : A) • w ∈ hA • (⊤ : Submodule A V) ⊔ U.relations) :
    w ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  let I : Ideal A := Ideal.span {hA, (p : A)}
  have h1 : Ideal.Quotient.mk I hA = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have h2 : Ideal.Quotient.mk I (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let fb : Fin U.arity → A ⧸ I := fun l ↦ Ideal.Quotient.mk I (U.equation l)
  obtain ⟨x, hx, r, hr', hxr⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨u, rfl⟩ := (U.mem_relations_iff r).mp hr'
  have hcyc : ∑ i, bbar fb i (U.red I (u i)) = 0 := by
    have := congrArg (U.red I) hxr
    rw [map_add, red_smul, red_smul, h1, h2, zero_smul, zero_smul, zero_add, map_sum] at this
    simpa only [reduce_relation U I (Ideal.subset_span (Set.mem_insert _ _))] using this
  have hpk : ((p : ℕ) : A ⧸ I) = 0 := by rw [← map_natCast (Ideal.Quotient.mk I), h2]
  obtain ⟨C, hC⟩ := graded_h1 p hp.one_lt hpk fb (U.reduced_h1 hr hp I rfl) _ hcyc
  choose c hc using fun a b ↦ U.red_surjective I (C a b)
  have hdiff (i : Fin U.arity) :
      ∃ s t : V, u i - ∑ l, U.relation l (alt c i l) = hA • s + (p : A) • t := by
    apply decomp_pair
    intro μ
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← red_apply]
    have hz : U.red I (u i - ∑ l, U.relation l (alt c i l)) = 0 := by
      rw [map_sub, map_sum, hC i, sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [reduce_relation U I (Ideal.subset_span (Set.mem_insert _ _))]
      congr 1
      rw [alt_map (U.red I) c i l]
      simp only [hc]
    rw [hz, Finsupp.coe_zero, Pi.zero_apply]
  choose s t hst using hdiff
  have hzero := sum_sum_alt (fun i ↦ (U.relation i).toAddMonoidHom)
    (fun i l x ↦ U.relation_commute i l x) c
  simp only [LinearMap.toAddMonoidHom_coe] at hzero
  have hsum : ∑ i, U.relation i (u i) =
      hA • ∑ i, U.relation i (s i) + (p : A) • ∑ i, U.relation i (t i) := by
    have hu (i : Fin U.arity) : u i = ∑ l, U.relation l (alt c i l) + (hA • s i + (p : A) • t i) :=
      eq_add_of_sub_eq' (hst i)
    simp only [hu, map_add, map_smul, Finset.sum_add_distrib, hzero, zero_add, Finset.smul_sum]
  have key : (p : A) • (w - ∑ i, U.relation i (t i)) = hA • (a + ∑ i, U.relation i (s i)) := by
    rw [smul_sub, smul_add, ← hxr, hsum]
    abel
  let : Module.Flat S V := U.flat_symbols
  obtain ⟨z, hz⟩ := torsion_mod_h (M := V) hp.pos key
  rw [sub_eq_iff_eq_add] at hz
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right ((U.mem_relations_iff _).mpr ⟨t, rfl⟩))

private theorem nat_step (hr : U.RegularEquations) {n : ℕ} (hn : 0 < n) {w : V}
    (hw : (n : A) • w ∈ hA • (⊤ : Submodule A V) ⊔ U.relations) :
    w ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  induction n using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      simpa only [Nat.cast_one, one_smul] using hw
    have hp := Nat.minFac_prime h1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
    have hmlt : m < n := by nlinarith [hm, hp.two_le]
    apply ih m hmlt hm0
    apply U.prime_step hr hp
    rwa [← mul_smul, ← Nat.cast_mul, ← hm]

private theorem raise_mem (i : Fin U.arity) (ν : Fin U.arity → ℕ) (b : A) :
    ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) b -
      U.equation i • Finsupp.single ν b ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  obtain ⟨X, hX⟩ := U.relation_single_decomp i ν b
  obtain ⟨c, hc⟩ := qInt_sub_dvd (A := A) (ν i + 1)
  have hq : algebraMap S A (qInt (ν i + 1)) = hA * c + ((ν i + 1 : ℕ) : A) :=
    sub_eq_iff_eq_add.mp hc
  have e : ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) b -
      U.equation i • Finsupp.single ν b =
      hA • (X - c • Finsupp.single (Function.update ν i (ν i + 1)) b) -
        U.relation i (Finsupp.single ν b) := by
    rw [hX, hq, add_smul, mul_smul, smul_sub]
    abel
  rw [e]
  exact Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right ((U.mem_relations_iff _).mpr
      ⟨Pi.single i (Finsupp.single ν b), by
        rw [Fintype.sum_eq_single i (fun l hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero]),
          Pi.single_eq_same]⟩))

private theorem prod_update {M : Type*} [CommMonoid M] (g : ℕ → M) (μ : Fin U.arity → ℕ)
    (i : Fin U.arity) (x : ℕ) :
    ∏ k, g (Function.update μ i x k) = g x * ∏ k ∈ Finset.univ.erase i, g (μ k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem factorial_mem : ∀ n (ν : Fin U.arity → ℕ), ∑ i, ν i = n → ∀ b : A,
    ((∏ i, (ν i).factorial : ℕ) : A) • Finsupp.single ν b -
      Finsupp.single (fun _ ↦ 0) (b * ∏ i, U.equation i ^ ν i) ∈
        hA • (⊤ : Submodule A V) ⊔ U.relations := by
  intro n
  induction n with
  | zero =>
    intro ν hν b
    have h0 : ν = fun _ ↦ 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hν) i (Finset.mem_univ i)
    subst h0
    simp only [Nat.factorial_zero, Finset.prod_const_one, Nat.cast_one, one_smul, pow_zero,
      mul_one, sub_self, Submodule.zero_mem]
  | succ n ih =>
    intro ν hν b
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      simp only [hz, Finset.sum_const_zero] at hν
      omega
    set μ := Function.update ν i (ν i - 1) with hμdef
    have hνμ : ν = Function.update μ i (μ i + 1) := by
      rw [hμdef, Function.update_self, Function.update_idem, Nat.sub_add_cancel
        (Nat.pos_of_ne_zero hi), Function.update_eq_self]
    have hμsum : ∑ k, μ k = n := by
      rw [hμdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hν
      have : ∑ k ∈ Finset.univ.erase i, Function.update ν i (ν i - 1) k =
          ∑ k ∈ Finset.univ.erase i, ν k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [this]
      omega
    rw [hνμ]
    have hfact : (∏ k, (Function.update μ i (μ i + 1) k).factorial : ℕ) =
        (∏ k, (μ k).factorial) * (μ i + 1) := by
      rw [prod_update U (fun t ↦ t.factorial), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        Nat.factorial_succ]
      ring
    have hpow : (∏ k, U.equation k ^ Function.update μ i (μ i + 1) k) =
        U.equation i * ∏ k, U.equation k ^ μ k := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _
        (Finset.mem_univ i), Function.update_self, pow_succ]
      have : ∏ k ∈ Finset.univ.erase i, U.equation k ^ Function.update μ i (μ i + 1) k =
          ∏ k ∈ Finset.univ.erase i, U.equation k ^ μ k :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [this]
      ring
    have e : ((∏ k, (Function.update μ i (μ i + 1) k).factorial : ℕ) : A) •
        Finsupp.single (Function.update μ i (μ i + 1)) b -
          Finsupp.single (fun _ ↦ 0) (b * ∏ k, U.equation k ^ Function.update μ i (μ i + 1) k) =
        ((∏ k, (μ k).factorial : ℕ) : A) • (((μ i + 1 : ℕ) : A) •
          Finsupp.single (Function.update μ i (μ i + 1)) b - U.equation i • Finsupp.single μ b) +
        (((∏ k, (μ k).factorial : ℕ) : A) • Finsupp.single μ (U.equation i * b) -
          Finsupp.single (fun _ ↦ 0) ((U.equation i * b) * ∏ k, U.equation k ^ μ k)) := by
      rw [hfact, hpow, Nat.cast_mul, mul_smul, Finsupp.smul_single (U.equation i), smul_eq_mul,
        smul_sub, show b * (U.equation i * ∏ k, U.equation k ^ μ k) =
          U.equation i * b * ∏ k, U.equation k ^ μ k by ring]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (U.raise_mem i μ b)) (ih μ hμsum _)

private theorem clear_denominators (v : V) : ∃ c : ℕ, 0 < c ∧ ∃ x : A,
    (c : A) • v - Finsupp.single (fun _ ↦ 0) x ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨1, Nat.one_pos, 0, by
      simp only [smul_zero, Finsupp.single_zero, sub_zero, Submodule.zero_mem]⟩
  | add v₁ v₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁, x₁, hx₁⟩ := h₁
    obtain ⟨c₂, hc₂, x₂, hx₂⟩ := h₂
    refine ⟨c₁ * c₂, Nat.mul_pos hc₁ hc₂, (c₂ : A) * x₁ + (c₁ : A) * x₂, ?_⟩
    have e : ((c₁ * c₂ : ℕ) : A) • (v₁ + v₂) -
        Finsupp.single (fun _ ↦ 0) ((c₂ : A) * x₁ + (c₁ : A) * x₂) =
        (c₂ : A) • ((c₁ : A) • v₁ - Finsupp.single (fun _ ↦ 0) x₁) +
          (c₁ : A) • ((c₂ : A) • v₂ - Finsupp.single (fun _ ↦ 0) x₂) := by
      rw [Finsupp.single_add, ← smul_eq_mul (c₂ : A), ← smul_eq_mul (c₁ : A),
        ← Finsupp.smul_single, ← Finsupp.smul_single, Nat.cast_mul, smul_add, smul_sub, smul_sub,
        smul_smul, smul_smul, mul_comm (c₂ : A)]
      abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx₁) (Submodule.smul_mem _ _ hx₂)
  | single ν b =>
    exact ⟨_, Finset.prod_pos fun i _ ↦ Nat.factorial_pos _, _,
      U.factorial_mem _ ν rfl b⟩

private theorem scalarDenoms_mod {u : A} (hu : u ∈ scalarDenoms A) :
    ∃ n : ℕ, 0 < n ∧ hA ∣ u - n := by
  rw [scalarDenoms] at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨m + 1, Nat.succ_pos m, qInt_sub_dvd (m + 1)⟩
  | one => exact ⟨1, Nat.one_pos, by rw [Nat.cast_one, sub_self]; exact dvd_zero _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n₁, hn₁, c₁, hc₁⟩ := hx
    obtain ⟨n₂, hn₂, c₂, hc₂⟩ := hy
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, x * c₂ + n₂ * c₁, ?_⟩
    rw [Nat.cast_mul]
    linear_combination x * hc₂ + (n₂ : A) * hc₁

private theorem dvd_of_local (hflat : Module.Flat S A) (x : A) (z : Localization (scalarDenoms A))
    (hz : algebraMap A _ x = algebraMap A _ hA * z) : hA ∣ x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms A) z
  have h1 : algebraMap A (Localization (scalarDenoms A)) (x * s) =
      algebraMap A (Localization (scalarDenoms A)) (hA * a) := by
    rw [map_mul, hz, map_mul, mul_assoc, IsLocalization.mk'_spec]
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (scalarDenoms A) _).mp h1
  obtain ⟨n, hn, c, hc⟩ := scalarDenoms_mod (A := A) (mul_mem t.2 s.2)
  have hn' : (n : A) • x = hA • ((t : A) * a - c * x) := by
    rw [smul_eq_mul, smul_eq_mul]
    linear_combination (-x) * hc + ht
  obtain ⟨y, hy⟩ := torsion_mod_h (M := A) hn hn'
  exact ⟨y, hy⟩

private theorem realize_le (q : V) (hq : q ∈ hA • (⊤ : Submodule A V) ⊔ U.relations) :
    ∃ d : D, U.realize q = hA • d := by
  obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  refine ⟨U.realize a, ?_⟩
  rw [map_add, map_smul, LinearMap.mem_ker.mp (realize_ker_relations U hr), add_zero]

private theorem ker_realize_le (hr : U.RegularEquations) (v : V) (hv : U.realize v = 0) :
    v ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  obtain ⟨c, hc, x, hx⟩ := U.clear_denominators v
  obtain ⟨d, hd⟩ := U.realize_le _ hx
  have hd2 : -(x • U.generator (fun _ ↦ 0)) = hA • d := by
    rw [← hd, map_sub, map_smul, hv, smul_zero, zero_sub, realize,
      Finsupp.linearCombination_single]
  have hgen : (U.generator (fun _ ↦ 0) : Localization (scalarDenoms A)) = 1 := U.mixed_zero
  have hd3 := congrArg (fun t : D ↦ (t : Localization (scalarDenoms A))) hd2
  simp only [Submodule.coe_neg, Submodule.coe_smul, hgen, Algebra.smul_def, mul_one] at hd3
  have hx' : hA ∣ x := dvd_of_local U.flat x (-(d : Localization (scalarDenoms A))) (by
    rw [mul_neg, ← hd3, neg_neg])
  obtain ⟨y, rfl⟩ := hx'
  apply U.nat_step hr hc
  have hs : Finsupp.single (fun _ ↦ 0) (hA * y) ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
    rw [← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  simpa only [sub_add_cancel] using Submodule.add_mem _ hx hs

private theorem ker_realize_le_pow (hr : U.RegularEquations) :
    ∀ m : ℕ, ∀ v : V, U.realize v = 0 → v ∈ (hA ^ m) • (⊤ : Submodule A V) ⊔ U.relations := by
  intro m
  induction m with
  | zero =>
    intro v _
    exact Submodule.mem_sup_left (by
      rw [pow_zero, one_smul]
      exact Submodule.mem_top)
  | succ m ih =>
    intro v hv
    obtain ⟨x, hx, r, hr', rfl⟩ := Submodule.mem_sup.mp (U.ker_realize_le hr v hv)
    obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    have hw : U.realize w = 0 := by
      apply U.regular_span
      show hA • U.realize w = hA • 0
      rw [smul_zero, ← map_smul, ← add_zero (U.realize (hA • w)),
        ← LinearMap.mem_ker.mp (realize_ker_relations U hr'), ← map_add, hv]
      exact (LinearMap.mem_ker.mp (realize_ker_relations U hr')).symm
    obtain ⟨y, hy, r', hr'', rfl⟩ := Submodule.mem_sup.mp (ih w hw)
    obtain ⟨z, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [smul_add, smul_smul, ← pow_succ', add_assoc]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
      (Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.smul_mem _ _ hr'') hr'))

private theorem realize_surjective : Function.Surjective U.realize := by
  rw [← LinearMap.range_eq_top, realize, Finsupp.range_linearCombination]
  have : Set.range U.generator = ((↑) : D → Localization (scalarDenoms A)) ⁻¹' Set.range U.mixed := by
    ext x
    constructor
    · rintro ⟨ν, rfl⟩
      exact ⟨ν, rfl⟩
    · rintro ⟨ν, hν⟩
      exact ⟨ν, Subtype.ext hν⟩
  rw [this]
  exact Submodule.span_span_coe_preimage

end

/-- Paper: Complete Lemma A.3.3.3, p. 470. Evaluation induces the isomorphism C/hᵐC → D/hᵐD. -/
theorem relations_mod (_hr : U.RegularEquations) (m : ℕ+) :
    let N := (hA ^ (m : ℕ)) • (⊤ : Submodule A V) ⊔ U.relations
    let M := (hA ^ (m : ℕ)) • (⊤ : Submodule A D)
    ∃ e : (V ⧸ N) ≃ₗ[A] (D ⧸ M), ∀ v, e (N.mkQ v) = M.mkQ (U.realize v) := by
  intro N M
  let φ := M.mkQ ∘ₗ U.realize
  have hsurj : Function.Surjective φ := M.mkQ_surjective.comp U.realize_surjective
  have hker : LinearMap.ker φ = N := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hv
      obtain ⟨d, _, hd⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
      obtain ⟨w, rfl⟩ := U.realize_surjective d
      have h0 : U.realize (v - (hA ^ (m : ℕ)) • w) = 0 := by rw [map_sub, map_smul, hd, sub_self]
      rw [show v = (hA ^ (m : ℕ)) • w + (v - (hA ^ (m : ℕ)) • w) by abel]
      exact N.add_mem
        (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
        (U.ker_realize_le_pow _hr m _ h0)
    · refine sup_le ?_ ?_
      · intro x hx
        obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
      · intro r hr
        rw [LinearMap.mem_ker, LinearMap.comp_apply,
          LinearMap.mem_ker.mp (realize_ker_relations U hr), map_zero]
  exact ⟨(Submodule.quotEquivOfEq N (LinearMap.ker φ) hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj), fun v ↦ rfl⟩

section

open Crystalline

/-- The image in the classical envelope of the ith reduced equation. -/
private def cx (i : Fin U.arity) : U.classicalEnvelope.object :=
  U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) (U.equation i))

/-- The divided power monomial in the reduced equations. -/
private def mon (ν : Fin U.arity → ℕ) : U.classicalEnvelope.object :=
  ∏ i, U.classicalEnvelope.object.dividedPowers.dpow (ν i) (U.cx i)

private theorem cx_mem (i : Fin U.arity) : U.cx i ∈ U.classicalEnvelope.object.ideal := by
  have hJ := (dividedPowerEnvelope_factorization _ _ _ _ U.classicalEnvelope).1
  apply hJ
  apply Ideal.mem_map_of_mem
  apply Ideal.mem_map_of_mem
  exact U.generates ▸ Ideal.subset_span (Set.mem_range_self i)

private theorem mon_zero : U.mon (fun _ ↦ 0) = 1 := by
  simp only [mon, U.classicalEnvelope.object.dividedPowers.dpow_zero (U.cx_mem _),
    Finset.prod_const_one]

private theorem mon_mul (μ ν : Fin U.arity → ℕ) :
    U.mon μ * U.mon ν = ((∏ i, (μ i + ν i).choose (μ i) : ℕ) : U.classicalEnvelope.object) *
      U.mon (μ + ν) := by
  simp only [mon, ← Finset.prod_mul_distrib,
    U.classicalEnvelope.object.dividedPowers.mul_dpow (U.cx_mem _), Nat.cast_prod, Pi.add_apply]

private theorem cx_mul_mon (i : Fin U.arity) (ν : Fin U.arity → ℕ) :
    U.cx i * U.mon ν = ((ν i + 1 : ℕ) : U.classicalEnvelope.object) *
      U.mon (Function.update ν i (ν i + 1)) := by
  have h1 : U.cx i = U.mon (Function.update (fun _ ↦ 0) i 1) := by
    rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      U.classicalEnvelope.object.dividedPowers.dpow_one (U.cx_mem _)]
    have : ∏ k ∈ Finset.univ.erase i, U.classicalEnvelope.object.dividedPowers.dpow
        (Function.update (fun _ ↦ 0) i 1 k) (U.cx k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
          U.classicalEnvelope.object.dividedPowers.dpow_zero (U.cx_mem _)]
    rw [this, mul_one]
  rw [h1, mon_mul]
  have hsum : Function.update (fun _ ↦ 0) i 1 + ν = Function.update ν i (ν i + 1) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, Function.update_self]
      ring
    · simp only [Pi.add_apply, Function.update_of_ne hk, zero_add]
  have hprod : (∏ k, (Function.update (fun _ ↦ 0) i 1 k + ν k).choose
      (Function.update (fun _ ↦ 0) i 1 k) : ℕ) = ν i + 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_eq_one fun k hk ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Nat.choose_zero_right]]
    rw [mul_one, add_comm, Nat.choose_one_right]
  rw [hsum, hprod]

end

section

open Crystalline

/-- Evaluation of free symbols in the classical envelope. -/
private def phi : V →+ U.classicalEnvelope.object :=
  Finsupp.liftAddHom fun ν ↦ (AddMonoidHom.mulRight (U.mon ν)).comp
    (U.classicalEnvelope.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A))).toAddMonoidHom

private theorem phi_single (ν : Fin U.arity → ℕ) (b : A) :
    U.phi (Finsupp.single ν b) =
      U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) b) * U.mon ν := by
  rw [phi, Finsupp.liftAddHom_apply_single]
  rfl

private theorem phi_smul (a : A) (v : V) :
    U.phi (a • v) =
      U.classicalEnvelope.algebraMap.toRingHom (Ideal.Quotient.mk (hIdeal A) a) * U.phi v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | single ν b => rw [Finsupp.smul_single, smul_eq_mul, phi_single, phi_single, map_mul, map_mul,
      mul_assoc]

private theorem mk_h : Ideal.Quotient.mk (hIdeal A) hA = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private theorem phi_relation (i : Fin U.arity) (v : V) : U.phi (U.relation i v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single ν b =>
    obtain ⟨X, hX⟩ := U.relation_single_decomp i ν b
    have hq : Ideal.Quotient.mk (hIdeal A) (algebraMap S A (qInt (ν i + 1))) =
        ((ν i + 1 : ℕ) : A ⧸ hIdeal A) := by
      obtain ⟨c, hc⟩ := qInt_sub_dvd (A := A) (ν i + 1)
      rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk (hIdeal A)), ← map_sub, hc, map_mul,
        mk_h, zero_mul]
    rw [hX, map_add, map_sub, phi_smul, phi_smul, phi_smul, mk_h, map_zero, zero_mul, add_zero,
      phi_single, phi_single, hq, map_natCast]
    have hc := U.cx_mul_mon i ν
    rw [cx] at hc
    rw [mul_left_comm, hc]
    ring

private theorem phi_kills (v : V) (hv : v ∈ hA • (⊤ : Submodule A V) ⊔ U.relations) :
    U.phi v = 0 := by
  obtain ⟨x, hx, r, hr, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨u, rfl⟩ := (U.mem_relations_iff r).mp hr
  rw [map_add, phi_smul, mk_h, map_zero, zero_mul, zero_add, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ U.phi_relation i (u i)

private theorem phi_surjective : Function.Surjective U.phi := by
  let J₀ := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A))
  have hf' : J₀ = ⊥ ⊔
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) := by
    rw [bot_sup_eq]
    show Ideal.map _ (RingHom.ker U.ε.toRingHom) = _
    rw [← U.generates, Ideal.map_span, ← Set.range_comp]
    rfl
  have hf : J₀ = (botDPRing (A ⧸ hIdeal A)).ideal ⊔
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) := hf'
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := surjectiveDividedPowerPolynomialMap (botDPRing (A ⧸ hIdeal A))
    (Fin U.arity) J₀ ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le)
    (fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) hf U.classicalEnvelope
  have halg (a : botDPRing (A ⧸ hIdeal A)) : ψ.toRingHom (algebraMap _ _ a) =
      U.classicalEnvelope.algebraMap.toRingHom a := by
    have h1 := congrArg (fun q ↦ DividedPowers.DPMorphism.toRingHom q a) hψ1
    have h2 := congrArg (fun q : _ →+* _ ↦ q a) U.classicalEnvelope.algebraMap_comp
    exact h1.trans h2.symm
  have hmon (n : Fin U.arity →₀ ℕ) :
      ψ.toRingHom (DividedPowers.dividedPowerPolynomialMonomial (botDPRing (A ⧸ hIdeal A)) n) =
        U.mon n := by
    rw [DividedPowers.dividedPowerPolynomialMonomial, map_finsuppProd]
    have hstep (i : Fin U.arity) (m : ℕ) :
        ψ.toRingHom (DividedPowerAlgebra.dp _ m (Finsupp.single i 1)) =
        U.classicalEnvelope.object.dividedPowers.dpow m (U.cx i) := by
      have hv := DividedPowers.setIndexedDividedPowerPolynomialDividedPowers_dpow_variable
        (botDPRing (A ⧸ hIdeal A)) i m
      rw [DividedPowers.dividedPowerPolynomialVariableMonomial] at hv
      rw [← hv, ← ψ.dpow_comp _ (DividedPowers.variable_mem_polynomialIdeal _ i)]
      exact congrArg _ (hψ2 i)
    simp only [hstep]
    rw [Finsupp.prod_fintype _ _ (by
      intro i
      exact U.classicalEnvelope.object.dividedPowers.dpow_zero (U.cx_mem i))]
    rfl
  intro y
  obtain ⟨p, rfl⟩ := hψ3 y
  change ∃ v, U.phi v = ψ.toRingHom p
  have hp : p ∈ Submodule.span (botDPRing (A ⧸ hIdeal A))
      (Set.range (DividedPowers.dividedPowerPolynomialMonomial
      (botDPRing (A ⧸ hIdeal A)) (ι := Fin U.arity))) := by
    rw [DividedPowers.monomial_span_eq_top]
    trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨Finsupp.single (⇑n) 1, ?_⟩
    rw [phi_single, map_one, map_one, one_mul, hmon]
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [map_add, hv, hw, map_add]⟩
  | smul a x _ hx =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨a' • v, ?_⟩
    rw [phi_smul, hv]
    refine (congrArg (· * ψ.toRingHom x) (halg (Ideal.Quotient.mk (hIdeal A) a')).symm).trans ?_
    rw [← map_mul]
    exact congrArg ψ.toRingHom (Algebra.smul_def _ _).symm

open scoped TensorProduct

private theorem ratIncl_injective (hflat : Module.Flat S A) :
    Function.Injective (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : TensorProduct.mk ℤ ℚ A₀ 1 x = 0 := hx
  obtain ⟨s, hs⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A₀ 1)).mp h1
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs0 : (s : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have h2 : ((s : ℤ) : A) * y ∈ hIdeal A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_intCast, ← zsmul_eq_mul]
    exact hs
  have h3 : ((s : ℤ).natAbs : A) * y ∈ hIdeal A := by
    rcases Int.natAbs_eq (s : ℤ) with h | h
    · rw [h, Int.cast_natCast] at h2
      exact h2
    · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at h2
      have h2' := (hIdeal A).neg_mem h2
      rwa [neg_neg] at h2'
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h3
  obtain ⟨w, hw⟩ := torsion_mod_h (M := A) (Int.natAbs_pos.mpr hs0)
    (w := y) (y := z) (by rw [smul_eq_mul, smul_eq_mul, mul_comm hA, hz])
  rw [Ideal.Quotient.eq_zero_iff_mem, hw, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

private theorem envelope_to_rat : ∃ g : U.classicalEnvelope.object →+* (ℚ ⊗[ℤ] A₀),
    ∀ x, g (U.classicalEnvelope.algebraMap.toRingHom x) =
      (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀) x := by
  let E := U.classicalEnvelope
  let b : A₀ →+* ℚ ⊗[ℤ] A₀ := (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀).toRingHom
  let J := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A))
  let C : DividedPowerRing := .of (ℚ ⊗[ℤ] A₀) (J.map b)
    (DividedPowers.RatAlgebra.dividedPowers _)
  have ha : (botDPRing A₀).dividedPowers.IsDPMorphism C.dividedPowers
      (b.comp (RingHom.id A₀)) := by
    refine ⟨?_, fun {n} x hx ↦ ?_⟩
    · change Ideal.map _ ⊥ ≤ _
      rw [Ideal.map_bot]
      exact bot_le
    · have hx0 : x = 0 := hx
      subst hx0
      rcases eq_or_ne n 0 with rfl | hn
      · rw [C.dividedPowers.dpow_zero (by rw [map_zero]; exact Submodule.zero_mem _),
          (botDPRing A₀).dividedPowers.dpow_zero hx, map_one]
      · rw [map_zero, C.dividedPowers.dpow_eval_zero hn,
          (botDPRing A₀).dividedPowers.dpow_eval_zero hn, map_zero]
  let a := DividedPowers.DPMorphism.mk' ha
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom (RingHom.id A₀)
      ((Ideal.map_bot (f := RingHom.id _)).le.trans bot_le))
      (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom (J := C.ideal) b le_rfl, IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  let q := (E.homEquiv C a).symm t
  refine ⟨q.val.toRingHom, fun x ↦ ?_⟩
  have h := congrArg Subtype.val ((E.homEquiv C a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact DFunLike.congr_fun (congrArg IdealPair.Hom.toRingHom h) x

private theorem ker_phi_le (hr : U.RegularEquations) (v : V) (hv : U.phi v = 0) :
    v ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
  obtain ⟨c, hc, x, hx⟩ := U.clear_denominators v
  have h1 := U.phi_kills _ hx
  rw [map_sub, phi_smul, hv, mul_zero, zero_sub, neg_eq_zero, phi_single, mon_zero,
    mul_one] at h1
  obtain ⟨g, hg⟩ := U.envelope_to_rat
  have h2 := hg (Ideal.Quotient.mk (hIdeal A) x)
  rw [h1, map_zero, eq_comm, ← map_zero (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℤ] ℚ ⊗[ℤ] A₀)] at h2
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mp (ratIncl_injective U.flat h2)
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp h3
  refine U.nat_step hr hc ?_
  have h4 : Finsupp.single (fun _ ↦ 0) (y * hA) ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
    rw [mul_comm, ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  simpa only [sub_add_cancel] using Submodule.add_mem _ hx h4

private theorem mon_single (i : Fin U.arity) (m : ℕ) :
    U.mon (Function.update (fun _ ↦ 0) i m) =
      U.classicalEnvelope.object.dividedPowers.dpow m (U.cx i) := by
  rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have : ∏ k ∈ Finset.univ.erase i, U.classicalEnvelope.object.dividedPowers.dpow
      (Function.update (fun _ ↦ 0) i m k) (U.cx k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        U.classicalEnvelope.object.dividedPowers.dpow_zero (U.cx_mem _)]
  rw [this, mul_one]

private theorem mon_split (ν : Fin U.arity → ℕ) (i : Fin U.arity) :
    U.mon ν = U.classicalEnvelope.object.dividedPowers.dpow (ν i) (U.cx i) *
      ∏ k ∈ Finset.univ.erase i, U.classicalEnvelope.object.dividedPowers.dpow (ν k) (U.cx k) := by
  rw [mon, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem sum_update_zero (i : Fin U.arity) (m : ℕ) :
    ∑ j, Function.update (fun _ ↦ (0 : ℕ)) i m j = m := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sum_const_zero, add_zero]

private theorem phi_mul_mem {a b : ℕ} {v w : V} (hv : v ∈ U.symbolTail a)
    (hw : w ∈ U.symbolTail b) :
    ∃ u ∈ U.symbolTail (a + b), U.phi u = U.phi v * U.phi w := by
  rw [symbolTail, Finsupp.supported_eq_span_single] at hv hw
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, zero_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u₁, h₁, e₁⟩ := hx
    obtain ⟨u₂, h₂, e₂⟩ := hy
    exact ⟨u₁ + u₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, e₁, e₂, map_add, add_mul]⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, e⟩ := hx
    exact ⟨c • u, Submodule.smul_mem _ c hu, by rw [phi_smul, e, phi_smul, mul_assoc]⟩
  | mem x hx =>
    obtain ⟨μ, hμ, rfl⟩ := hx
    induction hw using Submodule.span_induction with
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, mul_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u₁, h₁, e₁⟩ := hx
      obtain ⟨u₂, h₂, e₂⟩ := hy
      exact ⟨u₁ + u₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, e₁, e₂, map_add, mul_add]⟩
    | smul c y _ hy =>
      obtain ⟨u, hu, e⟩ := hy
      exact ⟨c • u, Submodule.smul_mem _ c hu, by rw [phi_smul, e, phi_smul, mul_left_comm]⟩
    | mem y hy =>
      obtain ⟨ν, hν, rfl⟩ := hy
      refine ⟨Finsupp.single (μ + ν) ((∏ i, (μ i + ν i).choose (μ i) : ℕ) : A), ?_, ?_⟩
      · refine Finsupp.single_mem_supported A _ ?_
        change a + b ≤ ∑ i, (μ + ν) i
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        exact Nat.add_le_add hμ hν
      · rw [phi_single, phi_single, phi_single, map_one, map_one, one_mul, one_mul, mon_mul,
          map_natCast, map_natCast]

private theorem mem_symbolTail_zero (v : V) : v ∈ U.symbolTail 0 :=
  (Finsupp.mem_supported A v).mpr fun _ _ ↦ Nat.zero_le _

/-- The image of a degree tail in the classical envelope, as an ideal. -/
private def tailIdeal (k : ℕ) : Ideal U.classicalEnvelope.object where
  carrier := U.phi '' (U.symbolTail k : Set V)
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨v + w, Submodule.add_mem _ hv hw, map_add _ _ _⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ := U.phi_surjective c
    obtain ⟨u, hu, e⟩ := U.phi_mul_mem (U.mem_symbolTail_zero w) hv
    exact ⟨u, by rwa [zero_add] at hu, e⟩

private theorem mem_tailIdeal {k : ℕ} {y : U.classicalEnvelope.object} :
    y ∈ U.tailIdeal k ↔ ∃ v ∈ U.symbolTail k, U.phi v = y :=
  Iff.rfl

private theorem tailIdeal_anti {j k : ℕ} (h : j ≤ k) : U.tailIdeal k ≤ U.tailIdeal j := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, Finsupp.supported_mono (fun ν hν ↦ le_trans h hν) hv, rfl⟩

private theorem tailIdeal_mul {a b : ℕ} {x y : U.classicalEnvelope.object}
    (hx : x ∈ U.tailIdeal a) (hy : y ∈ U.tailIdeal b) : x * y ∈ U.tailIdeal (a + b) := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact U.phi_mul_mem hv hw

private theorem mon_mem_tailIdeal (ν : Fin U.arity → ℕ) : U.mon ν ∈ U.tailIdeal (∑ i, ν i) :=
  ⟨Finsupp.single ν 1, Finsupp.single_mem_supported A _
    (show ∑ i, ν i ≤ ∑ i, ν i from le_rfl), by
    rw [phi_single, map_one, map_one, one_mul]⟩

private theorem dpow_mon_mem {ν : Fin U.arity → ℕ} (hν : ν ≠ 0) (n : ℕ) :
    U.classicalEnvelope.object.dividedPowers.dpow n (U.mon ν) ∈ U.tailIdeal n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
  have hi' : ν i ≠ 0 := hi
  rw [U.mon_split ν i, mul_comm,
    U.classicalEnvelope.object.dividedPowers.dpow_mul
      (U.classicalEnvelope.object.dividedPowers.dpow_mem hi' (U.cx_mem i)),
    U.classicalEnvelope.object.dividedPowers.dpow_comp hi' (U.cx_mem i), ← U.mon_single]
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
  refine U.tailIdeal_anti (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hi')) ?_
  have := U.mon_mem_tailIdeal (Function.update (fun _ ↦ 0) i (n * ν i))
  rwa [sum_update_zero] at this

private theorem phi_supported_mem (v : V)
    (hv : v ∈ Finsupp.supported A A {ν : Fin U.arity → ℕ | ν ≠ 0}) :
    U.phi v ∈ Ideal.span {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.mon ν = y} := by
  rw [Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [phi_smul]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
    obtain ⟨ν, hν, rfl⟩ := hx
    rw [phi_single, map_one, map_one, one_mul]
    exact Ideal.subset_span ⟨ν, hν, rfl⟩

private theorem ideal_eq_span :
    U.classicalEnvelope.object.ideal =
      Ideal.span {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.mon ν = y} := by
  let Sg := {y | ∃ ν : Fin U.arity → ℕ, ν ≠ 0 ∧ U.mon ν = y}
  have hle : Ideal.span Sg ≤ U.classicalEnvelope.object.ideal := by
    rw [Ideal.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
    rw [U.mon_split ν i]
    exact Ideal.mul_mem_right _ _
      (U.classicalEnvelope.object.dividedPowers.dpow_mem hi (U.cx_mem i))
  refine le_antisymm (fun y hy ↦ ?_) hle
  obtain ⟨v, rfl⟩ := U.phi_surjective y
  let v₀ := v - Finsupp.single (fun _ ↦ 0) (v (fun _ ↦ 0))
  have hv₀ : v₀ ∈ Finsupp.supported A A {ν : Fin U.arity → ℕ | ν ≠ 0} := by
    rw [Finsupp.mem_supported']
    intro x hx
    have hx0 : x = fun _ ↦ 0 := not_not.mp hx
    subst hx0
    simp only [v₀, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, sub_self]
  have h1 := U.phi_supported_mem v₀ hv₀
  have hsplit : U.phi v = U.phi v₀ +
      U.classicalEnvelope.algebraMap.toRingHom
        (Ideal.Quotient.mk (hIdeal A) (v (fun _ ↦ 0))) := by
    conv_lhs => rw [show v = v₀ + Finsupp.single (fun _ ↦ 0) (v (fun _ ↦ 0)) from
      (sub_add_cancel _ _).symm]
    rw [map_add, phi_single, mon_zero, mul_one]
  have h2 : U.classicalEnvelope.algebraMap.toRingHom
      (Ideal.Quotient.mk (hIdeal A) (v (fun _ ↦ 0))) ∈ U.classicalEnvelope.object.ideal := by
    have h := Ideal.sub_mem _ hy (hle h1)
    rwa [hsplit, add_sub_cancel_left] at h
  obtain ⟨_, p, hp_alg, _, _, hker, _⟩ :=
    dividedPowerEnvelope_factorization _ _ _ _ U.classicalEnvelope
  have h2' : p (U.classicalEnvelope.algebraMap.toRingHom
      (Ideal.Quotient.mk (hIdeal A) (v (fun _ ↦ 0)))) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact h2
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun hp_alg _).symm.trans h2')
  have hJ : (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A)) =
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk (hIdeal A) (U.equation i)) := by
    rw [← U.generates, Ideal.map_span, ← Set.range_comp]
    rfl
  have hJS : ((RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal A))).map
      U.classicalEnvelope.algebraMap.toRingHom ≤ Ideal.span Sg := by
    refine Ideal.map_le_iff_le_comap.mpr (hJ.le.trans ?_)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ?_)
    refine ⟨Function.update (fun _ ↦ 0) i 1, fun h ↦ ?_, ?_⟩
    · have h' := congrFun h i
      simp only [Function.update_self, Pi.zero_apply, one_ne_zero] at h'
    · rw [U.mon_single, U.classicalEnvelope.object.dividedPowers.dpow_one (U.cx_mem i)]
      rfl
  rw [hsplit]
  exact Submodule.add_mem _ h1 (hJS (Ideal.mem_map_of_mem _ h3))

private theorem tailIdeal_eq (k : ℕ) :
    U.tailIdeal k = U.classicalEnvelope.object.dividedPowers.pdFiltration k := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, symbolTail, Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [phi_smul]; exact Ideal.mul_mem_left _ _ hx
    | mem x hx =>
      obtain ⟨ν, hν, rfl⟩ := hx
      rw [phi_single, map_one, map_one, one_mul]
      exact U.classicalEnvelope.object.dividedPowers.prod_dpow_mem_pdFiltration
        (fun i _ ↦ U.cx_mem i) hν
  · rw [U.classicalEnvelope.object.dividedPowers.pdFiltration_le_iff_of_eq_span U.ideal_eq_span]
    intro l hl hn
    induction l generalizing k with
    | nil =>
      have hk : k ≤ 0 := by simpa only [List.map_nil, List.sum_nil] using hn
      rw [List.map_nil, List.prod_nil]
      exact U.tailIdeal_anti hk ⟨Finsupp.single (fun _ ↦ 0) 1, U.mem_symbolTail_zero _, by
        rw [phi_single, map_one, map_one, one_mul, mon_zero]⟩
    | cons q l ih =>
      obtain ⟨ν, hν, hq⟩ := hl q List.mem_cons_self
      rw [List.map_cons, List.prod_cons]
      have h1 : U.classicalEnvelope.object.dividedPowers.dpow q.1 q.2 ∈ U.tailIdeal q.1 :=
        hq ▸ U.dpow_mon_mem hν q.1
      have h2 := ih ((l.map Prod.fst).sum) (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) le_rfl
      refine U.tailIdeal_anti ?_ (U.tailIdeal_mul h1 h2)
      simpa only [List.map_cons, List.sum_cons] using hn

end

/-- Paper: Complete Lemma A.3.3.3, p. 470. At h=0 evaluation is the ordinary envelope, with every degree
tail mapping onto the corresponding divided power filtration ideal. -/
theorem relations_classical (_hr : U.RegularEquations) :
    let E := U.classicalEnvelope
    let N := hA • (⊤ : Submodule A V) ⊔ U.relations
    ∃ e : (V ⧸ N) ≃+ E.object,
      (∀ (ν : Fin U.arity → ℕ) (b : A), e (N.mkQ (Finsupp.single ν b)) =
        E.algebraMap.toRingHom (Ideal.Quotient.mk _ b) *
        ∏ i, E.object.dividedPowers.dpow (ν i) (E.algebraMap.toRingHom (Ideal.Quotient.mk _ (U.equation i)))) ∧
      ∀ k, (fun v ↦ e (N.mkQ v)) '' (U.symbolTail k : Set V) =
        (E.object.dividedPowers.pdFiltration k : Set E.object) := by
  intro E N
  let : Module A E.object :=
    Module.compHom E.object (E.algebraMap.toRingHom.comp (Ideal.Quotient.mk (hIdeal A)))
  let φ : V →ₗ[A] E.object :=
    { toFun := U.phi
      map_add' := map_add U.phi
      map_smul' := fun a v ↦ U.phi_smul a v }
  have hker : N = LinearMap.ker φ :=
    le_antisymm (fun v hv ↦ U.phi_kills v hv) (fun v hv ↦ U.ker_phi_le _hr v hv)
  let e := ((Submodule.quotEquivOfEq N _ hker).trans
    (φ.quotKerEquivOfSurjective U.phi_surjective)).toAddEquiv
  have he : (fun v ↦ e (N.mkQ v)) = U.phi := rfl
  refine ⟨e, fun ν b ↦ ?_, fun k ↦ ?_⟩
  · exact U.phi_single ν b
  · rw [he]
    exact congrArg (fun I : Ideal E.object ↦ (I : Set E.object)) (U.tailIdeal_eq k)

/-- Paper: Complete Definition A.3.3.4, p. 471. The inverse image of G in V includes hᵐV.
Truncated subtraction gives the whole degree tail once j ≥ N. -/
@[expose] def weighted (m N : ℕ) : Submodule A V :=
  (hA ^ m) • (⊤ : Submodule A V) ⊔
    ⨆ j : Fin m, (hA ^ j.val) • U.symbolTail (N-j.val)

/-- Paper: Complete Definition A.3.3.4, p. 471. Kernel in V for the simultaneous cokernel
H at precision (m,ℓ,N), formed after imposing ℓ!G modulo hᵐ. -/
@[expose] def weightedLevel (m ℓ N : ℕ) : Submodule A V :=
  (hA ^ m) • (⊤ : Submodule A V) ⊔ (ℓ.factorial : A) • U.weighted m N ⊔ U.relations

section

private theorem sum_update (ν : Fin U.arity → ℕ) (i : Fin U.arity) (a : ℕ) :
    (∑ j, Function.update ν i a j) = a + ∑ j ∈ Finset.univ.erase i, ν j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]

private theorem weighted_single (m N j : ℕ) (ν : Fin U.arity → ℕ) (b : A)
    (hν : N ≤ j + ∑ i, ν i) :
    hA ^ j • Finsupp.single ν b ∈ U.weighted m N := by
  rw [weighted]
  by_cases hj : j < m
  · exact Submodule.mem_sup_right (le_iSup (fun t : Fin m ↦ hA ^ t.val • U.symbolTail (N-t.val))
      ⟨j, hj⟩ (Submodule.smul_mem_pointwise_smul _ _ _
        (Finsupp.single_mem_supported A b (show N - j ≤ ∑ i, ν i by omega))))
  · exact Submodule.mem_sup_left (scalarSubmodule_le_of_dvd (pow_dvd_pow hA (Nat.le_of_not_gt hj)) _
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

private theorem relation_weighted_single (m N j : ℕ) (i : Fin U.arity)
    (ν : Fin U.arity → ℕ) (hν : N ≤ j + ∑ t, ν t) :
    U.relation i (hA ^ j • Finsupp.single ν 1) ∈ U.weighted m N := by
  simp only [map_smul, relation, Finsupp.linearCombination_single, one_smul,
    smul_add, smul_sub, Finset.smul_sum]
  have hsum := sum_update U ν i (ν i)
  rw [Function.update_eq_self] at hsum
  have hweight := hν
  rw [hsum] at hweight
  refine Submodule.add_mem _ (Submodule.sub_mem _ (weighted_single U _ _ _ _ _ hν) ?_) ?_
  · apply weighted_single
    rw [sum_update U]
    omega
  · apply Submodule.sum_mem
    intro r hr
    have hrν := (Finset.mem_Icc.mp hr).2
    rw [← smul_eq_mul (hA ^ r), ← Finsupp.smul_single, ← mul_smul, ← pow_add]
    apply weighted_single
    rw [sum_update U]
    omega

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. Each relation operator preserves the weighted cutoff. -/
theorem relation_preserves_weight (m : ℕ+) (N : ℕ) (i : Fin U.arity) :
    (U.weighted m N).map (U.relation i) ≤ U.weighted m N := by
  rw [Submodule.map_le_iff_le_comap]
  change (hA ^ (m : ℕ)) • (⊤ : Submodule A V) ⊔
    (⨆ j : Fin (m : ℕ), hA ^ j.val • U.symbolTail (N-j.val)) ≤ _
  refine sup_le ?_ (iSup_le fun j ↦ ?_)
  · intro w hw
    obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    rw [Submodule.mem_comap, map_smul, weighted]
    exact Submodule.mem_sup_left
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · rw [symbolTail, Finsupp.supported_eq_span_single, Submodule.pointwise_smul_def,
      Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    have hdegree : N - j.val ≤ ∑ t, ν t := hν
    exact relation_weighted_single U _ _ _ _ _ (by omega)

section

private theorem symbolTail_anti : Antitone U.symbolTail :=
  fun _ _ hle ↦ Finsupp.supported_mono (fun _ hν ↦ hle.trans hν)

private theorem symbolTail_le_weighted {m N : ℕ} (hm : 0 < m) :
    U.symbolTail N ≤ U.weighted m N := by
  have hj := le_iSup (fun j : Fin m ↦ hA ^ j.val • U.symbolTail (N - j.val)) ⟨0, hm⟩
  rw [weighted]
  exact (by simpa only [pow_zero, Nat.sub_zero, one_smul] using hj : _ ≤ _).trans le_sup_right

private theorem weighted_le_symbolTail {m N k : ℕ} (hNk : k + m ≤ N) :
    U.weighted m N ≤ (hA ^ m) • (⊤ : Submodule A V) ⊔ U.symbolTail k := by
  rw [weighted]
  refine sup_le_sup_left (iSup_le fun j ↦ ?_) _
  exact (Submodule.smul_le_self_of_tower _ _).trans (symbolTail_anti U (by omega))

private theorem qInt_eval_one (a : ℕ) : (qInt a).eval 1 = (a : ℤ) := by
  simp only [Masullo.ADII.qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]

private theorem qFactorial_eval_one (a : ℕ) : (d a).eval 1 = (a.factorial : ℤ) := by
  rw [Masullo.ADII.d_eq_prod, Polynomial.eval_prod, Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ qInt_eval_one (i + 1))

private theorem qInt_dvd_multiple (a b : ℕ) : qInt a ∣ qInt (a * b) := by
  let c := TauCeti.QCrys.qInteger (Polynomial.X ^ a : S) b
  refine ⟨c, ?_⟩
  have hh : h ≠ 0 := by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hbase (n : ℕ) : qInt n * h = Polynomial.X ^ n - 1 := by
    rw [Masullo.ADII.qInt_eq_sum, h]
    exact geom_sum_mul _ _
  apply mul_right_cancel₀ hh
  rw [mul_right_comm, hbase, hbase, mul_comm _ c]
  symm
  rw [pow_mul]
  exact TauCeti.QCrys.qInteger_mul_sub_one _ _

private theorem qInt_pow_dvd_qFactorial (a m : ℕ) (ha : 0 < a) :
    qInt a ^ m ∣ d (m * a) := by
  induction m with
  | zero => simp only [pow_zero, one_dvd]
  | succ m ih =>
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos (Nat.succ_pos m) ha).ne'
    have hs : d (m.succ * a) = d t * qInt (m.succ * a) := by
      rw [ht, Masullo.ADII.d_eq_prod, Finset.prod_range_succ, ← Masullo.ADII.d_eq_prod]
    have hle : m * a ≤ t := by
      rw [Nat.succ_mul] at ht
      omega
    rw [pow_succ, hs]
    exact mul_dvd_mul (ih.trans (qFactorial_dvd hle))
      (by simpa only [Nat.mul_comm a m.succ] using qInt_dvd_multiple a m.succ)

private theorem factorial_pow_dvd_factorial_mul (a m : ℕ) :
    a.factorial ^ m ∣ (m * a).factorial := by
  induction m with
  | zero => exact one_dvd _
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul ih (dvd_refl _)).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem power_decomposition {a b z : A} (hab : z ∣ a - b) (m : ℕ) :
    ∃ c t, a ^ m = b * c + z ^ m * t := by
  obtain ⟨u, hu⟩ := hab
  have he : a - z * u = b := by linear_combination hu
  obtain ⟨c, hc⟩ := he ▸ sub_dvd_pow_sub_pow a (z * u) m
  rw [mul_pow] at hc
  exact ⟨c, u ^ m, by linear_combination hc⟩

private theorem le_sup_scalar_of_decomposition {M : Type*} [AddCommGroup M] [Module A M]
    {a b z c t : A} (ha : a = b * c + z * t) {W T : Submodule A M} (hWT : W ≤ T) :
    a • W ≤ z • (⊤ : Submodule A M) ⊔ b • T := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  rw [ha, add_smul, mul_smul, mul_smul]
  exact Submodule.add_mem _
    (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ (T.smul_mem c (hWT hx))))
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. The two systems of neighborhoods are cofinal at fixed h-precision. -/
theorem weighted_cofinal (m : ℕ+) :
    let Hm := (hA ^ (m : ℕ)) • (⊤ : Submodule A V)
    let F := fun k ↦ Hm ⊔ algebraMap S A (d k) • U.symbolTail k
    let G := fun (ℓ N : ℕ) ↦ Hm ⊔ (ℓ.factorial : A) • U.weighted m N
    (∀ ℓ N : ℕ+, ∃ k : ℕ+, F k ≤ G ℓ N) ∧
      (∀ k : ℕ+, ∃ ℓ N : ℕ+, G ℓ N ≤ F k) := by
  dsimp only
  constructor
  · intro ℓ N
    let a := (ℓ : ℕ).factorial
    let k : ℕ+ := ⟨max (N : ℕ) ((m : ℕ) * a), N.pos.trans_le (le_max_left _ _)⟩
    have ha : h ∣ qInt a - (a : S) := by
      simpa only [h, map_one, qInt_eval_one, Polynomial.C_eq_natCast] using
        (Polynomial.X_sub_C_dvd_sub_C_eval (p := qInt a) (a := (1 : ℤ)))
    have haA := map_dvd (algebraMap S A) ha
    rw [map_sub, map_natCast] at haA
    obtain ⟨c, t, ht⟩ := power_decomposition haA (m : ℕ)
    have hq := (qInt_pow_dvd_qFactorial a m (Nat.factorial_pos _)).trans
      (qFactorial_dvd (show (m : ℕ) * a ≤ (k : ℕ) from le_max_right _ _))
    obtain ⟨u, hu⟩ := map_dvd (algebraMap S A) hq
    refine ⟨k, sup_le le_sup_left ?_⟩
    apply le_sup_scalar_of_decomposition (c := c * u) (t := t * u)
    · rw [hu, map_pow, ht]
      ring
    · exact (symbolTail_anti U (show (N : ℕ) ≤ k from le_max_left _ _)).trans
        (symbolTail_le_weighted U m.pos)
  · intro k
    let ℓ : ℕ+ := ⟨(m : ℕ) * (k : ℕ), Nat.mul_pos m.pos k.pos⟩
    let N : ℕ+ := ⟨(k : ℕ) + (m : ℕ), Nat.add_pos_left k.pos _⟩
    have ha : h ∣ ((k : ℕ).factorial : S) - d k := by
      rw [dvd_sub_comm]
      simpa only [h, map_one, qFactorial_eval_one, Polynomial.C_eq_natCast] using
        (Polynomial.X_sub_C_dvd_sub_C_eval (p := d k) (a := (1 : ℤ)))
    have haA := map_dvd (algebraMap S A) ha
    rw [map_sub, map_natCast] at haA
    obtain ⟨c, t, ht⟩ := power_decomposition haA (m : ℕ)
    obtain ⟨u, hu⟩ := map_dvd (Nat.castRingHom A) (factorial_pow_dvd_factorial_mul k m)
    rw [map_pow] at hu
    change (((m : ℕ) * (k : ℕ)).factorial : A) = (((k : ℕ).factorial : A) ^ (m : ℕ)) * u at hu
    refine ⟨ℓ, N, sup_le le_sup_left ?_⟩
    refine (smul_mono_right _ (weighted_le_symbolTail U (m := m) (N := N) (k := k) le_rfl)).trans ?_
    rw [Submodule.smul_sup']
    refine sup_le ((Submodule.smul_le_self_of_tower _ _).trans le_sup_left) ?_
    apply le_sup_scalar_of_decomposition (c := c * u) (t := t * u)
    · change (((m : ℕ) * (k : ℕ)).factorial : A) = _
      rw [hu, ht]
      ring
    · exact le_rfl

/-- Paper: Complete Definition A.3.3.4, p. 471. Transition quotients for the ℓ,N limit. -/
theorem weightedLevel_anti (m : ℕ) :
    Antitone (fun n ↦ U.weightedLevel m (n+1) (n+1)) := by
  intro n n' hnn'
  have hs := Nat.succ_le_succ hnn'
  have hw : U.weighted m (n'+1) ≤ U.weighted m (n+1) := by
    simp only [weighted]
    refine sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _ ?_) _
    exact symbolTail_anti U (Nat.sub_le_sub_right hs _)
  have hd := map_dvd (Nat.castRingHom A) (Nat.factorial_dvd_factorial hs)
  change ((n+1).factorial : A) ∣ ((n'+1).factorial : A) at hd
  simp only [weightedLevel]
  exact sup_le_sup_right (sup_le_sup_left
    ((scalarSubmodule_le_of_dvd hd _).trans (smul_mono_right _ hw)) _) _

/-- Paper: Complete Definition A.3.3.4, p. 471. The layer Mₘ is the compatible families of
zeroth Koszul homology classes at the ordinary factorial precisions. -/
@[expose] def layer (m : ℕ) :=
  System.sections (fun n ↦ U.weightedLevel m (n+1) (n+1)) (U.weightedLevel_anti m)

section

variable {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']

private theorem sec_factor_of_le {K : ℕ → Submodule A M} {hK : Antitone K}
    (x : System.sections K hK) {a b : ℕ} (hab : a ≤ b) :
    Submodule.factor (hK hab) (x.val b) = x.val a := by
  induction b, hab using Nat.le_induction with
  | base =>
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val a)
    rw [← hv, Submodule.factor_mk]
  | succ b hab ih =>
    rw [← ih, ← x.2 b, Submodule.factor_comp_apply]

private theorem sec_factor {K : ℕ → Submodule A M} {hK : Antitone K}
    (x : System.sections K hK) (a b : ℕ) (hab : K b ≤ K a) :
    Submodule.factor hab (x.val b) = x.val a := by
  rw [← sec_factor_of_le x (le_max_right a b), ← sec_factor_of_le x (le_max_left a b),
    Submodule.factor_comp_apply]

/-- Transport compatible residues along a linear map and a choice of finer levels. -/
private def secMap {K : ℕ → Submodule A M} (hK : Antitone K) {K' : ℕ → Submodule A M'}
    (hK' : Antitone K') (f : M →ₗ[A] M') (u : ℕ → ℕ) (hu : ∀ n, K (u n) ≤ (K' n).comap f) :
    System.sections K hK →ₗ[A] System.sections K' hK' :=
  LinearMap.codRestrict _
    ((LinearMap.pi fun n ↦ ((K (u n)).mapQ (K' n) f (hu n)) ∘ₗ LinearMap.proj (u n)) ∘ₗ
      (System.sections K hK).subtype) (by
    intro x n
    have h1 := sec_factor x (u n) (max (u n) (u (n+1))) (hK (le_max_left _ _))
    have h2 := sec_factor x (u (n+1)) (max (u n) (u (n+1))) (hK (le_max_right _ _))
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val (max (u n) (u (n+1))))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply,
      LinearMap.proj_apply]
    rw [← h1, ← h2, ← hv, Submodule.factor_mk, Submodule.factor_mk]
    rfl)

private theorem secMap_val {K : ℕ → Submodule A M} (hK : Antitone K) {K' : ℕ → Submodule A M'}
    (hK' : Antitone K') (f : M →ₗ[A] M') (u : ℕ → ℕ) (hu : ∀ n, K (u n) ≤ (K' n).comap f)
    (x : System.sections K hK) (n : ℕ) :
    (secMap hK hK' f u hu x).val n = (K (u n)).mapQ (K' n) f (hu n) (x.val (u n)) := rfl

/-- Mutually cofinal filtrations of one module have the same compatible residues. -/
private def secCofinal {K₁ K₂ : ℕ → Submodule A M} (h₁ : Antitone K₁) (h₂ : Antitone K₂)
    (u v : ℕ → ℕ) (hu : ∀ n, K₁ (u n) ≤ K₂ n) (hv : ∀ n, K₂ (v n) ≤ K₁ n) :
    System.sections K₁ h₁ ≃ₗ[A] System.sections K₂ h₂ :=
  LinearEquiv.ofLinearMap (secMap h₁ h₂ LinearMap.id u hu) (secMap h₂ h₁ LinearMap.id v hv)
    (by
      ext y n : 3
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secMap_val]
      rw [← sec_factor y n (v (u n)) ((hv (u n)).trans (hu n))]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (y.val (v (u n)))
      rw [← hw]
      rfl)
    (by
      ext x n : 3
      simp only [LinearMap.comp_apply, LinearMap.id_apply, secMap_val]
      rw [← sec_factor x n (u (v n)) ((hu (v n)).trans (hv n))]
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ (x.val (u (v n)))
      rw [← hw]
      rfl)

private theorem secComap_bijective {K' : ℕ → Submodule A M'} (hK' : Antitone K')
    (f : M →ₗ[A] M') (hf : Function.Surjective f)
    (hK : Antitone fun n ↦ (K' n).comap f) :
    Function.Bijective (secMap hK hK' f id (fun _ ↦ le_rfl)) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext n
    have := congrArg (fun z : System.sections K' hK' ↦ z.val n) hxy
    simp only [secMap_val, id] at this
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x.val n)
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ (y.val n)
    rw [← ha, ← hb, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.mapQ_apply, Submodule.Quotient.eq, ← map_sub] at this
    rw [← ha, ← hb, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact this
  · intro y
    choose a ha using fun n ↦ Submodule.mkQ_surjective _ (y.val n)
    choose b hb using fun n ↦ hf (a n)
    refine ⟨⟨fun n ↦ Submodule.mkQ _ (b n), fun n ↦ ?_⟩, ?_⟩
    · dsimp only
      have hy := y.2 n
      rw [← ha, ← ha, Submodule.factor_mk, ← hb, ← hb, Submodule.mkQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub] at hy
      rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact hy
    · apply Subtype.ext
      funext n
      rw [secMap_val, ← ha, ← hb]
      rfl

end

section

private theorem tail_eq_map (k : ℕ) : U.tail k = (U.symbolTail k).map U.realize := by
  rw [tail, symbolTail, realize, Finsupp.span_image_eq_map_linearCombination]

private theorem weightedG_anti (m : ℕ) {ℓ ℓ' N N' : ℕ} (hℓ : ℓ ≤ ℓ') (hN : N ≤ N') :
    (hA ^ m) • (⊤ : Submodule A V) ⊔ (ℓ'.factorial : A) • U.weighted m N' ≤
      (hA ^ m) • (⊤ : Submodule A V) ⊔ (ℓ.factorial : A) • U.weighted m N := by
  have hw : U.weighted m N' ≤ U.weighted m N := by
    simp only [weighted]
    refine sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _ ?_) _
    exact symbolTail_anti U (Nat.sub_le_sub_right hN _)
  have hd : (ℓ.factorial : A) ∣ (ℓ'.factorial : A) :=
    Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hℓ)
  exact sup_le_sup_left ((scalarSubmodule_le_of_dvd hd _).trans (smul_mono_right _ hw)) _

private theorem F_le_comap (m k : ℕ) :
    (hA ^ m) • (⊤ : Submodule A V) ⊔ algebraMap S A (d k) • U.symbolTail k ≤
      (U.level m k).comap U.realize := by
  refine sup_le ?_ ?_
  · intro x hx
    obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [Submodule.mem_comap, map_smul, level]
    exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    rw [Submodule.mem_comap, map_smul, level]
    refine Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ ?_)
    rw [tail_eq_map]
    exact Submodule.mem_map_of_mem hs

private theorem comap_le_F (hr : U.RegularEquations) (m k : ℕ) :
    (U.level m k).comap U.realize ≤
      ((hA ^ m) • (⊤ : Submodule A V) ⊔ algebraMap S A (d k) • U.symbolTail k) ⊔
        U.relations := by
  intro v hv
  rw [Submodule.mem_comap, level] at hv
  obtain ⟨x, hx, t, ht, hxt⟩ := Submodule.mem_sup.mp hv
  obtain ⟨d', _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨t', ht', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
  rw [tail_eq_map] at ht'
  obtain ⟨s, hs, rfl⟩ := ht'
  obtain ⟨a, rfl⟩ := U.realize_surjective d'
  have h0 : U.realize (v - ((hA ^ m) • a + algebraMap S A (d k) • s)) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul, hxt, sub_self]
  obtain ⟨y, hy, r, hr', hyr⟩ := Submodule.mem_sup.mp (U.ker_realize_le_pow hr m _ h0)
  rw [show v = ((hA ^ m) • a + algebraMap S A (d k) • s) + (y + r) by rw [hyr]; abel]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hs))))
    (Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hy))
      (Submodule.mem_sup_right hr'))

private theorem relations_le_comap (m k : ℕ) : U.relations ≤ (U.level m k).comap U.realize :=
  fun r hr ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp (realize_ker_relations U hr)]
    exact Submodule.zero_mem _

end

/-- Paper: Complete Lemma A.3.3.5, p. 471. The cofinality identification at fixed positive h-precision
takes a free symbol to its mixed power at every q-factorial level. -/
theorem layer_equiv (_hr : U.RegularEquations) (m : ℕ+) :
    let T := System.sections (fun n ↦ U.level m (n+1))
      (fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle))
    ∃ e : U.layer m ≃ₗ[A] T, ∀ v : V, ∀ x : U.layer m,
      (∀ n, x.val n = (U.weightedLevel m (n+1) (n+1)).mkQ v) →
      ∀ n, (e x).val n = (U.level m (n+1)).mkQ (U.realize v) := by
  intro T
  obtain ⟨hc1, hc2⟩ := U.weighted_cofinal m
  choose kf hFG using hc1
  choose ℓf Nf hGF using hc2
  have hT : Antitone fun n ↦ U.level m (n+1) :=
    fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle)
  have hK₂ : Antitone fun n ↦ (U.level m (n+1)).comap U.realize :=
    fun _ _ hle ↦ Submodule.comap_mono (hT hle)
  let u : ℕ → ℕ := fun n ↦ max (ℓf ⟨n+1, n.succ_pos⟩ : ℕ) (Nf ⟨n+1, n.succ_pos⟩)
  have hu (n : ℕ) : U.weightedLevel m (u n + 1) (u n + 1) ≤
      (U.level m (n+1)).comap U.realize := by
    refine sup_le ((U.weightedG_anti m (Nat.le_succ_of_le (le_max_left _ _))
      (Nat.le_succ_of_le (le_max_right _ _))).trans ((hGF ⟨n+1, n.succ_pos⟩).trans
        (U.F_le_comap m (n+1)))) (U.relations_le_comap m (n+1))
  let v : ℕ → ℕ := fun n ↦ (kf ⟨n+1, n.succ_pos⟩ ⟨n+1, n.succ_pos⟩ : ℕ)
  have hv (n : ℕ) : (U.level m (v n + 1)).comap U.realize ≤
      U.weightedLevel m (n+1) (n+1) :=
    (Submodule.comap_mono (U.level_anti le_rfl (Nat.le_succ _))).trans
      ((U.comap_le_F _hr m (v n)).trans (sup_le_sup_right (hFG _ _) _))
  let e₁ := secCofinal (U.weightedLevel_anti m) hK₂ u v hu hv
  let e₂ := LinearEquiv.ofBijective (secMap hK₂ hT U.realize id (fun _ ↦ le_rfl))
    (secComap_bijective hT U.realize U.realize_surjective hK₂)
  refine ⟨e₁.trans e₂, fun w x hx n ↦ ?_⟩
  have h1 : ((e₁.trans e₂) x).val n =
      (secMap hK₂ hT U.realize id (fun _ ↦ le_rfl) (e₁ x)).val n := rfl
  have h2 : (e₁ x).val n = (secMap (U.weightedLevel_anti m) hK₂ LinearMap.id u hu x).val n := rfl
  have h3 : (e₁ x).val n = ((U.level m (n+1)).comap U.realize).mkQ w := by
    refine h2.trans ((secMap_val (U.weightedLevel_anti m) hK₂ LinearMap.id u hu x n).trans ?_)
    rw [hx]
    rfl
  refine h1.trans ?_
  rw [secMap_val]
  exact congrArg ((((U.level m (n+1)).comap U.realize)).mapQ (U.level m (n+1)) U.realize le_rfl) h3

section

local notation "P" => Polynomial S
local notation "f" => ((Polynomial.X : P) - 2)

private theorem two_presentation :
    ∃ U : Presentation P S, U.arity = 1 ∧ (∀ i, U.equation i = f) ∧
      U.ε = Polynomial.aeval (2 : S) ∧ U.lambda.IsLine Polynomial.X ∧
      List.ofFn U.equation = [f] ∧ U.RegularEquations := by
  obtain ⟨W, _, hline, _, _, _⟩ := nonLambdaKernel_witness
  let ε : P →ₐ[S] S := Polynomial.aeval (2 : S)
  have hker : RingHom.ker ε.toRingHom = Ideal.span {f} := by
    dsimp only [ε]
    rw [show (Polynomial.aeval (2 : S)).toRingHom = Polynomial.evalRingHom (2 : S)
      from Polynomial.coe_aeval_eq_evalRingHom _, Polynomial.ker_evalRingHom, map_ofNat]
  let U : Presentation P S :=
    { toAmbient := W.toAmbient
      finiteType := W.finiteType
      smooth := W.smooth
      ε := ε
      onto := fun s ↦ ⟨algebraMap S P s, ε.commutes s⟩
      arity := 1
      equation := fun _ ↦ f
      generates := by rw [Set.range_const, hker] }
  have heq : List.ofFn U.equation = [f] := by
    simp only [U, List.ofFn_succ, List.ofFn_zero]
  refine ⟨U, rfl, fun _ ↦ rfl, rfl, hline, heq, ?_⟩
  rw [RegularEquations, heq, RingTheory.Sequence.isRegular_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
    Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨?_, ?_⟩
  · simpa only [map_ofNat] using
      (Polynomial.monic_X_sub_C (2 : S)).isRegular.isSMulRegular
  · rw [← hker]
    intro ht
    have hm : (1 : P) ∈ RingHom.ker ε.toRingHom := ht ▸ Submodule.mem_top
    exact one_ne_zero (by simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom, map_one] using hm)

private theorem two_lambda_square (U : Presentation P S)
    (hline : U.lambda.IsLine Polynomial.X) : U.lambda.lambda 2 f = -1 - 2 * f := by
  have hneg := TauCeti.PreLambdaStructure.lambda_neg_natCast_sub_one_of_isLine_one
    U.special.isLine_one 2 1
  have hneg' : U.lambda.lambda 2 (-2) = 3 := by
    convert hneg using 1 <;> norm_num
  rw [sub_eq_add_neg (Polynomial.X : P), U.lambda.lambda_add]
  simp only [Finset.Nat.antidiagonal_succ_succ', Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, Function.Embedding.prodMap,
    Function.Embedding.coeFn_mk, Prod.map, U.lambda.lambda_zero, U.lambda.lambda_one,
    hline.lambda_eq_zero (show 2 ≤ 2 from le_rfl), hneg', mul_one, one_mul, zero_add]
  ring

private theorem two_parameter_mem_tail (U : Presentation P S)
    (hε : U.ε = Polynomial.aeval (2 : S)) (hline : U.lambda.IsLine Polynomial.X)
    (j : Fin U.arity) (heq : U.equation j = f) :
    algebraMap S P h • U.generator (fun _ ↦ 0) ∈ U.tail 1 := by
  let e : ℕ → Fin U.arity → ℕ := fun n ↦ Function.update (fun _ ↦ 0) j n
  let ι := algebraMap P (Localization (scalarDenoms P))
  let t := algebraMap S P h
  have htail (n : ℕ) (hn : 0 < n) : U.generator (e n) ∈ U.tail 1 :=
    Submodule.subset_span ⟨e n, by
      show 1 ≤ ∑ i, e n i
      dsimp only [e]
      rw [sum_update U]
      omega, rfl⟩
  have hmix (n : ℕ) : U.mixed (e n) = U.power n (ι f) := by
    rw [mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hprod : (∏ i ∈ Finset.univ.erase j, U.power (e n i) (ι (U.equation i))) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        dsimp only [e]
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), U.power_zero]
    rw [hprod, mul_one]
    dsimp only [e]
    rw [Function.update_self, heq]
  have hf : f ∈ RingHom.ker U.ε.toRingHom := by
    rw [RingHom.mem_ker, hε]
    show (Polynomial.aeval (2 : S)) f = 0
    rw [map_sub, Polynomial.aeval_X, map_ofNat, sub_self]
  have hpow := U.power_two f hf
  rw [two_lambda_square U hline] at hpow
  have hrel : t • U.generator (fun _ ↦ 0) =
      (f - 2 * t) • U.generator (e 1) -
        algebraMap S P (qInt 2) • U.generator (e 2) := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, Submodule.coe_sub, Algebra.smul_def, generator, hmix,
      U.mixed_zero, U.power_one, mul_one]
    change ι t = ι (f - 2 * t) * ι f - ι (algebraMap S P (qInt 2)) * U.power 2 (ι f)
    rw [hpow, ← map_mul, ← map_sub]
    congr 1
    change t = (f - 2 * t) * f - (f ^ 2 + t * (-1 - 2 * f))
    ring
  rw [hrel]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (htail 1 Nat.one_pos))
    (Submodule.smul_mem _ _ (htail 2 (by decide)))

private def twoEvaluation : P →+* ℤ :=
  (Polynomial.evalRingHom (1 : ℤ)).comp (Polynomial.aeval (2 : S)).toRingHom

private theorem twoEvaluation_h : twoEvaluation (algebraMap S P h) = 0 := by
  change (Polynomial.evalRingHom (1 : ℤ))
    ((Polynomial.aeval (2 : S)) (algebraMap S P h)) = 0
  rw [AlgHom.commutes]
  change h.eval 1 = 0
  simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]

private theorem twoEvaluation_equation : twoEvaluation f = 0 := by
  have hz : (Polynomial.aeval (2 : S)) f = 0 := by
    rw [map_sub, Polynomial.aeval_X, map_ofNat, sub_self]
  exact (congrArg (Polynomial.evalRingHom (1 : ℤ)) hz).trans (map_zero _)

open scoped TensorProduct in
private theorem two_mixed_evaluation (U : Presentation P S) (heq : ∀ i, U.equation i = f) :
    ∃ ρ : Localization (scalarDenoms P) →+* ℚ,
      (∀ b : P, ρ (algebraMap P _ b) = (twoEvaluation b : ℚ)) ∧
      ∀ ν : Fin U.arity → ℕ, ρ (U.mixed ν) = if ν = (fun _ ↦ 0) then 1 else 0 := by
  let ev := (Int.castRingHom ℚ).comp twoEvaluation
  have hker : hIdeal P ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [ev, RingHom.comp_apply, twoEvaluation_h, map_zero]
  let hg : ∀ b ∈ hIdeal P, ev b = 0 := fun b hb ↦ RingHom.mem_ker.mp (hker hb)
  let g := Ideal.Quotient.lift (hIdeal P) ev hg
  have hg_mk (b : P) : g (Ideal.Quotient.mk (hIdeal P) b) = (twoEvaluation b : ℚ) :=
    Ideal.Quotient.lift_mk (hIdeal P) ev hg
  let e := Algebra.TensorProduct.lift g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _)
  have heval (a : P ⧸ hIdeal P) (b : ℚ) : e (a ⊗ₜ[ℤ] b) = g a * b :=
    Algebra.TensorProduct.lift_tmul g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _) a b
  let ρ : Localization (scalarDenoms P) →+* ℚ :=
    e.toRingHom.comp ((specialize P).comp (algebraMap _ _))
  refine ⟨ρ, fun b ↦ ?_, fun ν ↦ ?_⟩
  · change e (specialize P (algebraMap _ _ (algebraMap P _ b))) = _
    rw [specialize_numerator, heval]
    rw [hg_mk, mul_one]
  · split_ifs with hν
    · rw [hν, U.mixed_zero, map_one]
    · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
        by_contra! hz
        exact hν (funext hz)
      rw [mixed, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hf : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
        U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
      change e (specialize P (algebraMap _ _ (U.power (ν i) (algebraMap P _ (U.equation i))))) = 0
      rw [U.specialize_power _ hf, rationalGamma, map_mul, map_pow, heval]
      rw [hg_mk, heq, twoEvaluation_equation, Int.cast_zero, mul_one, zero_pow hi, zero_mul]

private theorem two_symbol_evaluation (U : Presentation P S)
    (ρ : Localization (scalarDenoms P) →+* ℚ)
    (hρ : ∀ b : P, ρ (algebraMap P _ b) = (twoEvaluation b : ℚ))
    (hgen : ∀ ν : Fin U.arity → ℕ, ρ (U.mixed ν) = if ν = (fun _ ↦ 0) then 1 else 0) :
    let : Algebra P ℚ := ((Int.castRingHom ℚ).comp twoEvaluation).toAlgebra
    ∃ g : U.mixedSpan →ₗ[P] ℚ, g (U.generator (fun _ ↦ 0)) = 1 ∧
      U.tail 1 ≤ LinearMap.ker g ∧
      U.level 1 1 ≤ LinearMap.ker g ∧
      (∀ m : ℕ, 0 < m → U.weighted m 1 ≤ LinearMap.ker (g.comp U.realize)) ∧
      U.relations ≤ LinearMap.ker (g.comp U.realize) := by
  let : Algebra P ℚ := ((Int.castRingHom ℚ).comp twoEvaluation).toAlgebra
  let ρₐ : Localization (scalarDenoms P) →ₐ[P] ℚ :=
    { __ := ρ, commutes' := hρ }
  let g := ρₐ.toLinearMap.comp U.mixedSpan.subtype
  let σ := g.comp U.realize
  have gg (ν : Fin U.arity → ℕ) :
      g (U.generator ν) = if ν = (fun _ ↦ 0) then 1 else 0 := hgen ν
  have hs (ν : Fin U.arity → ℕ) (b : P) :
      σ (Finsupp.single ν b) = (twoEvaluation b : ℚ) * (if ν = (fun _ ↦ 0) then 1 else 0) := by
    simp only [σ, LinearMap.comp_apply, realize, Finsupp.linearCombination_single, map_smul, gg]
    rfl
  have hν (ν : Fin U.arity → ℕ) (hn : 1 ≤ ∑ i, ν i) : ν ≠ (fun _ ↦ 0) := by
    rintro rfl
    exact Nat.not_succ_le_zero 0 (by simpa only [Finset.sum_const_zero] using hn)
  have htail : U.tail 1 ≤ LinearMap.ker g := by
    rw [tail, Submodule.span_le]
    rintro _ ⟨ν, hν', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, gg, ite_eq_right (hν ν hν')]
  have hscalar : ∀ j : ℕ, 0 < j → algebraMap P ℚ ((algebraMap S P h) ^ j) = 0 := by
    intro j hj
    show ((twoEvaluation ((algebraMap S P h) ^ j) : ℤ) : ℚ) = 0
    rw [map_pow, twoEvaluation_h, zero_pow hj.ne', Int.cast_zero]
  have hsmul {M : Type} [AddCommGroup M] [Module P M] (l : M →ₗ[P] ℚ)
      (j : ℕ) (hj : 0 < j) :
      (algebraMap S P h ^ j) • (⊤ : Submodule P M) ≤ LinearMap.ker l := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, hscalar j hj, zero_mul]
  refine ⟨g, by rw [gg, ite_eq_left rfl], htail, ?_, ?_, ?_⟩
  · rw [level]
    exact sup_le (hsmul g 1 Nat.one_pos) ((Submodule.smul_le_self_of_tower _ _).trans htail)
  · intro m hm
    rw [weighted]
    refine sup_le (hsmul σ m hm) (iSup_le fun j ↦ ?_)
    by_cases hj : j.val = 0
    · rw [hj, pow_zero, one_smul, Nat.sub_zero, symbolTail,
        Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨ν, hν', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hs, ite_eq_right (hν ν hν'), mul_zero]
    · exact (smul_mono_right _ le_top).trans (hsmul σ _ (Nat.pos_of_ne_zero hj))
  · intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp (realize_ker_relations U hv),
      map_zero]

private theorem two_classical_nontrivial (U : Presentation P S)
    (hε : U.ε = Polynomial.aeval (2 : S)) : Nontrivial U.classicalEnvelope.object := by
  let J := (RingHom.ker U.ε.toRingHom).map (Ideal.Quotient.mk (hIdeal P))
  have hk : hIdeal P ≤ RingHom.ker twoEvaluation := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact twoEvaluation_h
  let hq : ∀ b ∈ hIdeal P, twoEvaluation b = 0 := fun b hb ↦ RingHom.mem_ker.mp (hk hb)
  let q := Ideal.Quotient.lift (hIdeal P) twoEvaluation hq
  have hJ : J ≤ RingHom.ker q := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    show q (Ideal.Quotient.mk (hIdeal P) b) = 0
    rw [show q (Ideal.Quotient.mk (hIdeal P) b) = twoEvaluation b from
      Ideal.Quotient.lift_mk _ _ hq]
    change (Polynomial.evalRingHom (1 : ℤ)) ((Polynomial.aeval (2 : S)) b) = 0
    have hb' := RingHom.mem_ker.mp hb
    rw [hε] at hb'
    exact (congrArg (Polynomial.evalRingHom (1 : ℤ)) hb').trans (map_zero _)
  obtain ⟨p, _, _, _, _, _⟩ :=
    (Crystalline.dividedPowerEnvelope_factorization _ _ _ _ U.classicalEnvelope).2
  exact ((Ideal.Quotient.lift J q fun _ hb ↦ RingHom.mem_ker.mp (hJ hb)).comp p).domain_nontrivial

end

/-- Paper: Complete Example A.3.3.6, p. 472. The presentation Y↦2 witnesses genuine dependence
on the two precisions. At factorial level one, h kills the surviving class of one. -/
theorem factorial_torsion_witness :
    let P := Polynomial S
    ∃ U : Presentation P S, U.ε Polynomial.X = 2 ∧
      U.lambda.IsLine Polynomial.X ∧ List.ofFn U.equation = [Polynomial.X-2] ∧ U.RegularEquations ∧
      let one := U.generator (fun _ ↦ 0)
      let z := Finsupp.single (fun _ : Fin U.arity ↦ 0) (1 : P)
      one ∉ U.tail 1 ∧ algebraMap S P h • one ∈ U.tail 1 ∧ U.toCompleted one ≠ 0 ∧
      U.realize z = one ∧ z ∉ U.weightedLevel 1 1 1 ∧ U.layer 1 ≠ ⊥ ∧
      (∃ i, U.relation i z ≠ 0) ∧ U.relations ≠ ⊥ ∧ U.symbolTail 1 ≠ ⊥ ∧
      U.weighted 2 1 ≠ ⊤ ∧ Nontrivial U.classicalEnvelope.object := by
  let P := Polynomial S
  obtain ⟨U, hU, heq, hε, hline, hlist, hregular⟩ := two_presentation
  let i : Fin U.arity := ⟨0, by rw [hU]; decide⟩
  refine ⟨U, hε ▸ Polynomial.aeval_X _, hline, hlist, hregular, ?_⟩
  dsimp only
  let z := Finsupp.single (fun _ : Fin U.arity ↦ 0) (1 : P)
  let one := U.generator (fun _ ↦ 0)
  have hzrealize : U.realize z = one := by
    simp only [z, one, realize, Finsupp.linearCombination_single, one_smul]
  obtain ⟨ρ, hρ, hgen⟩ := two_mixed_evaluation U heq
  let : Algebra P ℚ := ((Int.castRingHom ℚ).comp twoEvaluation).toAlgebra
  obtain ⟨g, hg, htail, hlevel, hweight, hrel⟩ := two_symbol_evaluation U ρ hρ hgen
  have hnz : g one ≠ 0 := by rw [hg]; exact one_ne_zero
  have hzweight : z ∉ U.weightedLevel 1 1 1 := by
    intro hz
    apply hnz
    rw [weightedLevel, pow_one, Nat.factorial_one, Nat.cast_one, one_smul] at hz
    have h₁ := hweight 1 Nat.one_pos
    rw [weighted, pow_one] at h₁
    have hh := (le_sup_left : _ ≤ _ ⊔ _).trans h₁
    have hw := hweight 1 Nat.one_pos
    have hle := sup_le (sup_le hh hw) hrel
    exact hzrealize ▸ hle hz
  have hrelation : U.relation i z ≠ 0 := by
    intro hh
    have hx := congrArg (fun v : (Fin U.arity → ℕ) →₀ P ↦ v (fun _ ↦ 0)) hh
    have hshift : Function.update (fun _ : Fin U.arity ↦ 0) i 1 ≠ (fun _ ↦ 0) := by
      intro h
      have hi := congrFun h i
      simp only [Function.update_self, Nat.one_ne_zero] at hi
    simp only [relation, z, Finsupp.linearCombination_single, one_smul,
      Nat.zero_add, Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, add_zero,
      Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hshift.symm,
      Finsupp.zero_apply, sub_zero, heq] at hx
    exact (Polynomial.X_sub_C_ne_zero (2 : S)) (by simpa only [map_ofNat] using hx)
  refine ⟨fun h ↦ hnz (htail h), two_parameter_mem_tail U hε hline i (heq i), ?_,
    hzrealize, hzweight, ?_, ⟨i, hrelation⟩, ?_, ?_, ?_, ?_⟩
  · intro hre
    have hh := congrArg (fun x : U.completedModule ↦ x.val 0) hre
    exact hnz (hlevel ((Submodule.Quotient.mk_eq_zero _).mp hh))
  · let x : U.layer 1 := ⟨fun n ↦ (U.weightedLevel 1 (n+1) (n+1)).mkQ z, fun _ ↦ rfl⟩
    intro hbot
    have hzero : x.val = 0 := (Submodule.mem_bot P).1 (hbot ▸ x.property)
    have hh : x = 0 := Subtype.ext hzero
    exact hzweight ((Submodule.Quotient.mk_eq_zero _).mp
      (congrArg (fun t : U.layer 1 ↦ t.val 0) hh))
  · intro hbot
    have hmem : U.relation i z ∈ U.relations :=
      (le_iSup (fun j ↦ LinearMap.range (U.relation j)) i) ⟨z, rfl⟩
    exact hrelation ((Submodule.mem_bot P).1 (hbot ▸ hmem))
  · intro hbot
    have hmem : Finsupp.single (Function.update (fun _ ↦ 0) i 1) (1 : P) ∈ U.symbolTail 1 :=
      Finsupp.single_mem_supported P 1 (by
        show 1 ≤ ∑ j, Function.update (fun _ ↦ 0) i 1 j
        rw [sum_update U]
        omega)
    have hh := (Submodule.mem_bot P).1 (hbot ▸ hmem)
    exact one_ne_zero (by
      simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using
        congrArg (fun v : (Fin U.arity → ℕ) →₀ P ↦ v (Function.update (fun _ ↦ 0) i 1)) hh)
  · intro htop
    have hh : z ∈ U.weighted 2 1 := htop ▸ Submodule.mem_top
    exact hnz (hzrealize ▸ hweight 2 (by decide) hh)
  · exact two_classical_nontrivial U hε

end Masullo.ADI.Presentation
