module

public import Masullo.AppendixA.Envelopes.WeightedFiltration
import Masullo.ForMathlib.RingTheory.Regular.KoszulOne
import Masullo.ForMathlib.RingTheory.Flat.IntPolynomial
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.Stability

/-! Complete, Appendix A.

ADI v1, Lemma 3.3.6, pp. 14–15. Cancellation at shifted weighted cutoffs
and the passage to compatible residues.

For the left end of (3.3.12) on cokernels, we separate the factorial and degree
conditions. Modulo (h, ℓ!) the digit filtration gives cancellation of ℓ! modulo
h and the relations. Modulo h the total-degree filtration lets us represent a
relation in the tail by relations on the tail. Together they give `level_cancel`.
We then use `sections_exact` twice, on the weighted layers and on the cofinal
q-factorial diagonal. -/

noncomputable section
namespace Masullo.ADI.Presentation
open Masullo.ADII (h qInt d)
open scoped Classical Pointwise
local notation "S" => Polynomial ℤ
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    (U : Presentation A R)
local notation "hA" => algebraMap S A h
local notation "D" => U.mixedSpan
local notation "V" => (Fin U.arity → ℕ) →₀ A

/-! The coefficient reductions and the torsion argument of Lemma 3.3.3
are private to Sec3c. We need them here also for a cycle supported above a cutoff. -/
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

/-- Lift coefficients without enlarging the support. -/
private theorem red_lift (I : Ideal A) (w : (Fin U.arity → ℕ) →₀ A ⧸ I) :
    ∃ v, U.red I v = w ∧ ∀ μ, w μ = 0 → v μ = 0 := by
  let g : A ⧸ I → A := fun x ↦ if x = 0 then 0 else (Ideal.Quotient.mk_surjective x).choose
  have hg (x : A ⧸ I) : Ideal.Quotient.mk I (g x) = x := by
    by_cases hx : x = 0
    · simp only [g, hx, ite_true, map_zero]
    · simp only [g, hx, ite_false]
      exact (Ideal.Quotient.mk_surjective x).choose_spec
  have hg0 : g 0 = 0 := by simp only [g, ite_true]
  refine ⟨Finsupp.mapRange g hg0 w, ?_, fun μ hμ ↦ ?_⟩
  · ext μ
    rw [red_apply, Finsupp.mapRange_apply, hg]
  · rw [Finsupp.mapRange_apply, hμ, hg0]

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

private theorem flat_h_regular (B : Type*) [CommRing B] [Algebra S B] [Module.Flat S B] :
    IsRegular (algebraMap S B h) := by
  refine isLeftRegular_iff_isRegular.mp (IsSMulRegular.of_flat (IsRegular.of_ne_zero ?_).left)
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)

/-- A scalar syzygy modulo (h,n) comes from an actual syzygy. The case n = 0
gives the syzygies needed for the degree filtration over A/h. -/
private theorem lift_syzygy (hr : U.RegularEquations) (n : ℕ) (a : Fin U.arity → A)
    (ha : ∑ i, U.equation i * a i ∈ Ideal.span {hA, (n : A)}) :
    ∃ c : Fin U.arity → Fin U.arity → A,
      ∀ i, a i - ∑ l, U.equation l * alt c i l ∈ Ideal.span {hA, (n : A)} := by
  let : Algebra.Smooth S R := U.smooth
  have hex : ∃ β γ : A, β * hA + γ * n = ∑ i, U.equation i * a i ∧
      U.ε β = 0 ∧ U.ε γ = 0 := by
    obtain ⟨β, γ, he⟩ := Ideal.mem_span_pair.mp ha
    have hε (i : Fin U.arity) : U.ε (U.equation i) = 0 := by
      have hmem : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
        U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
      exact hmem
    have hR := congrArg U.ε he
    simp only [map_sum, map_mul, hε, zero_mul, Finset.sum_const_zero, map_add,
      AlgHom.commutes, map_natCast] at hR
    have hreg := (flat_h_regular R).right
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, mul_zero, add_zero] at he hR
      exact ⟨β, 0, by simpa only [Nat.cast_zero, mul_zero, add_zero] using he,
        hreg (hR.trans (zero_mul _).symm), map_zero _⟩
    have hmul : (n : R) • U.ε γ = algebraMap S R h • (-U.ε β) := by
      rw [smul_eq_mul, smul_eq_mul, mul_neg, mul_comm, mul_comm _ (U.ε β)]
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hR)
    obtain ⟨y, hy⟩ := torsion_mod_h hn hmul
    obtain ⟨z, rfl⟩ := U.onto y
    refine ⟨β + z * n, γ - z * hA, by rw [← he]; ring, ?_, ?_⟩
    · apply hreg
      dsimp only
      rw [map_add, map_mul, map_natCast, add_mul, zero_mul, mul_right_comm _ (n : R),
        mul_comm (U.ε z), ← smul_eq_mul (algebraMap S R h) (U.ε z), ← hy]
      exact hR
    · rw [map_sub, map_mul, AlgHom.commutes, hy, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨β, γ, he, hβ, hγ⟩ := hex
  have hker (x : A) (hx : U.ε x = 0) : ∃ b : Fin U.arity → A, ∑ i, b i * U.equation i = x :=
    Ideal.mem_span_range_iff_exists_fun.mp (U.generates ▸ hx)
  obtain ⟨b, hb⟩ := hker β hβ
  obtain ⟨g, hg⟩ := hker γ hγ
  have hz : ∑ i, U.equation i • (a i - (b i * hA + g i * n)) = 0 := by
    simp only [smul_eq_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← he, ← hb, ← hg, Finset.sum_mul, Finset.sum_mul, sub_eq_zero]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨c, hc⟩ := koszul_h1 U.equation hr.toIsWeaklyRegular _ hz
  refine ⟨c, fun i ↦ Ideal.mem_span_pair.mpr ⟨b i, g i, ?_⟩⟩
  simp only [smul_eq_mul] at hc
  rw [← hc i, sub_sub_cancel]

private theorem reduced_h1 (hr : U.RegularEquations) (n : ℕ) (I : Ideal A)
    (hI : I = Ideal.span {hA, (n : A)}) (a : Fin U.arity → A ⧸ I)
    (ha : ∑ i, Ideal.Quotient.mk I (U.equation i) * a i = 0) :
    ∃ c : Fin U.arity → Fin U.arity → A ⧸ I,
      ∀ i, a i = ∑ l, Ideal.Quotient.mk I (U.equation l) * alt c i l := by
  choose a' ha' using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (a i)
  have hsum : ∑ i, U.equation i * a' i ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa only [map_mul, ha'] using ha
  obtain ⟨c, hc⟩ := U.lift_syzygy hr n a' (hI ▸ hsum)
  refine ⟨fun x y ↦ Ideal.Quotient.mk I (c x y), fun i ↦ ?_⟩
  have he : Ideal.Quotient.mk I (a' i - ∑ l, U.equation l * alt c i l) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ hc i)
  rw [map_sub, ha', map_sum, sub_eq_zero] at he
  rw [he]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul]
  congr 1
  exact alt_map (Ideal.Quotient.mk I).toAddMonoidHom c i l

/-- The digit argument works for any integer p > 1, including a factorial. -/
private theorem cancel_nat_mod_h (hr : U.RegularEquations) {p : ℕ} (hp : 1 < p) {w : V}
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
  obtain ⟨C, hC⟩ := graded_h1 p hp hpk fb (U.reduced_h1 hr p I rfl) _ hcyc
  choose c hc using fun a b ↦ (U.red_lift I (C a b)).imp fun _ hv ↦ hv.1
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
  obtain ⟨z, hz⟩ := torsion_mod_h (M := V) (by omega) key
  rw [sub_eq_iff_eq_add] at hz
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))
    (Submodule.mem_sup_right ((U.mem_relations_iff _).mpr ⟨t, rfl⟩))

section Degree
variable {k : Type*} [CommRing k] {e : ℕ}

private def deg (ν : Fin e → ℕ) := ∑ i, ν i

private theorem tau_vanish (i : Fin e) (j : ℕ)
    (y : (Fin e → ℕ) →₀ k) (hy : ∀ ν, y ν ≠ 0 → j ≤ deg ν) (μ : Fin e → ℕ)
    (hμ : deg μ ≤ j) : tau i y μ = 0 := by
  rw [tau, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ite_eq_right, mul_zero]
  rintro rfl
  have h1 := hy ν (Finsupp.mem_support_iff.mp hν)
  unfold deg at h1 hμ
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase] at hμ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
  omega

/-- Remove the lowest homogeneous component of a relation by a Koszul boundary.
This is the total-degree variant of the digit filtration argument in KoszulOne. -/
private theorem degree_step (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (j : ℕ) (y : Fin e → ((Fin e → ℕ) →₀ k)) (hy : ∀ i ν, y i ν ≠ 0 → j ≤ deg ν)
    (hcyc : ∀ μ, deg μ = j → (∑ i, bbar f i (y i)) μ = 0) :
    ∃ C : Fin e → Fin e → ((Fin e → ℕ) →₀ k),
      (∀ i ν, (y i - ∑ l, bbar f l (alt C i l)) ν ≠ 0 → j + 1 ≤ deg ν) := by
  have hloc (μ : Fin e → ℕ) : ∃ c : Fin e → Fin e → k,
      (deg μ = j → ∀ i, y i μ = ∑ l, f l * alt c i l) ∧ ((∀ i, y i μ = 0) → c = 0) := by
    by_cases hz : ∀ i, y i μ = 0
    · refine ⟨0, fun _ i ↦ ?_, fun _ ↦ rfl⟩
      rw [hz i]
      simp only [alt_zero, mul_zero, Finset.sum_const_zero]
    by_cases hd : deg μ = j
    · have hsum : ∑ i, f i * y i μ = 0 := by
        have h0 := hcyc μ hd
        simp only [Finset.sum_apply', bbar_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.smul_apply, smul_eq_mul,
          tau_vanish _ j _ (hy _) μ hd.le, sub_zero] at h0
        exact h0
      obtain ⟨c, hc⟩ := hf _ hsum
      exact ⟨c, fun _ ↦ hc, fun h ↦ absurd h hz⟩
    · exact ⟨0, fun h ↦ absurd h hd, fun _ ↦ rfl⟩
  choose c hc hc0 using hloc
  let supp : Finset (Fin e → ℕ) := Finset.univ.biUnion fun i ↦ (y i).support
  let g : Fin e → Fin e → (Fin e → ℕ) → k := fun a b μ ↦ if deg μ = j then c μ a b else 0
  have hgS (a b : Fin e) (μ : Fin e → ℕ) (hμ : g a b μ ≠ 0) : μ ∈ supp := by
    by_contra hS
    apply hμ
    have hz : ∀ i, y i μ = 0 := fun i ↦ by
      by_contra hne
      exact hS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hne⟩)
    simp only [g, hc0 μ hz, Pi.zero_apply, ite_self]
  let C : Fin e → Fin e → ((Fin e → ℕ) →₀ k) := fun a b ↦ Finsupp.onFinset supp (g a b) (hgS a b)
  have hCapp (i l : Fin e) (μ : Fin e → ℕ) :
      alt C i l μ = if deg μ = j then alt (c μ) i l else 0 := by
    have := alt_map (Finsupp.applyAddHom μ) C i l
    simp only [Finsupp.applyAddHom_apply] at this
    rw [this]
    simp only [C, Finsupp.onFinset_apply, g]
    split_ifs
    · rfl
    · exact alt_zero i l
  have hCsupp (i l : Fin e) (ν : Fin e → ℕ) (hν : alt C i l ν ≠ 0) : j ≤ deg ν := by
    rw [hCapp] at hν
    split_ifs at hν with h
    · exact h.ge
    · exact absurd rfl hν
  refine ⟨C, fun i ν hν ↦ ?_⟩
  by_contra hlt
  apply hν
  have hle : deg ν ≤ j := by omega
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finset.sum_apply', bbar_apply, Finsupp.smul_apply,
    smul_eq_mul, tau_vanish _ j _ (hCsupp i _) ν hle, sub_zero, hCapp]
  rcases hle.lt_or_eq with hlt' | heq
  · have hy0 : y i ν = 0 := by
      by_contra hne
      exact absurd (hy i ν hne) (by omega)
    simp only [hlt'.ne, ite_false, mul_zero, Finset.sum_const_zero, hy0, sub_zero]
  · simp only [heq, ite_true]
    rw [← hc ν heq i, sub_self]


private theorem strict_degree (f : Fin e → k)
    (hf : ∀ a : Fin e → k, ∑ i, f i * a i = 0 → ∃ c : Fin e → Fin e → k,
      ∀ i, a i = ∑ l, f l * alt c i l)
    (x : (Fin e → ℕ) →₀ k) (N : ℕ) (hx : ∀ ν, deg ν < N → x ν = 0)
    (hmem : ∃ y : Fin e → ((Fin e → ℕ) →₀ k), x = ∑ i, bbar f i (y i)) :
    ∃ y : Fin e → ((Fin e → ℕ) →₀ k), x = ∑ i, bbar f i (y i) ∧ ∀ i ν, y i ν ≠ 0 → N ≤ deg ν := by
  induction N with
  | zero =>
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, hy, fun _ _ _ ↦ Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨y, hy, hs⟩ := ih fun ν hν ↦ hx ν (by omega)
    obtain ⟨C, hC⟩ := degree_step f hf N y hs
      (fun μ hμ ↦ by rw [← hy]; exact hx μ (by omega))
    refine ⟨fun i ↦ y i - ∑ l, bbar f l (alt C i l), ?_, hC⟩
    have hz := sum_sum_alt (fun i ↦ (bbar f i).toAddMonoidHom)
      (fun i l v ↦ bbar_comm f i l v) C
    simp only [LinearMap.toAddMonoidHom_coe] at hz
    simp only [map_sub, Finset.sum_sub_distrib, hz, sub_zero, hy]

end Degree

/-- A symbol in the tail which is a relation modulo h already has a presentation
modulo h by relations on that tail. -/
private theorem strict_tail (hr : U.RegularEquations) {N : ℕ} (g : V)
    (hg : g ∈ U.symbolTail N) (hm : g ∈ hA • (⊤ : Submodule A V) ⊔ U.relations) :
    ∃ b : V, ∃ u : Fin U.arity → V, (∀ i, u i ∈ U.symbolTail N) ∧
      g - ∑ i, U.relation i (u i) = hA • b := by
  let I := hIdeal A
  have hI : hA ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hI0 : I = Ideal.span {hA, ((0 : ℕ) : A)} := by rw [Nat.cast_zero, Ideal.span_pair_zero]; rfl
  let f := fun i ↦ Ideal.Quotient.mk I (U.equation i)
  have hsum : ∃ y : Fin U.arity → ((Fin U.arity → ℕ) →₀ A ⧸ I),
      U.red I g = ∑ i, bbar f i (y i) := by
    obtain ⟨x, hx, r, hr', rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨u, rfl⟩ := (U.mem_relations_iff r).mp hr'
    refine ⟨fun i ↦ U.red I (u i), ?_⟩
    simp only [map_add, red_smul, Ideal.Quotient.eq_zero_iff_mem.mpr hI, zero_smul, zero_add,
      map_sum, U.reduce_relation I hI, f]
  have hz (ν : Fin U.arity → ℕ) (hν : deg ν < N) : U.red I g ν = 0 := by
    rw [red_apply, (Finsupp.mem_supported' A g).mp hg ν (not_le.mpr hν), map_zero]
  obtain ⟨y, hy, hs⟩ := strict_degree f (U.reduced_h1 hr 0 I hI0) (U.red I g) N hz hsum
  choose u hu hu0 using fun i ↦ U.red_lift I (y i)
  have hd : U.red I (g - ∑ i, U.relation i (u i)) = 0 := by
    simp only [map_sub, map_sum, U.reduce_relation I hI, hu, hy, f, sub_self]
  obtain ⟨b, c, hbc⟩ := U.decomp_pair (a := hA) (b := 0) (g - ∑ i, U.relation i (u i))
    (fun μ ↦ by
      rw [Ideal.span_pair_zero, ← Ideal.Quotient.eq_zero_iff_mem]
      change U.red I _ μ = 0
      rw [hd, Finsupp.zero_apply])
  rw [zero_smul, add_zero] at hbc
  exact ⟨b, u, fun i ↦ (Finsupp.mem_supported' A _).mpr fun ν hn ↦
    hu0 i ν (not_ne_iff.mp (mt (hs i ν) hn)), hbc⟩

end

section

private theorem split_fin_sup {α : Type*} [CompleteLattice α] {m : ℕ} (f : Fin (m+1) → α) :
    (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin m, f i.succ := by
  apply le_antisymm
  · refine iSup_le fun i ↦ Fin.cases le_sup_left (fun j ↦ ?_) i
    exact le_sup_of_le_right (le_iSup (fun i : Fin m ↦ f i.succ) j)
  · exact sup_le (le_iSup _ 0) (iSup_le fun i ↦ le_iSup _ i.succ)

private theorem weighted_succ (m N : ℕ) :
    U.weighted (m+1) (N+1) = U.symbolTail (N+1) ⊔ hA • U.weighted m N := by
  rw [weighted, weighted, split_fin_sup, Submodule.smul_sup', Submodule.smul_iSup']
  simp only [Fin.val_zero, pow_zero, one_smul, tsub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
    pow_succ', mul_smul]
  exact sup_left_comm _ _ _

private theorem tail_le_weighted {m N : ℕ} (hm : 0 < m) :
    U.symbolTail N ≤ U.weighted m N := by
  refine le_sup_of_le_right (le_iSup_of_le (⟨0, hm⟩ : Fin m) ?_)
  simp only [pow_zero, one_smul, tsub_zero, le_refl]

private theorem weighted_cancel (m N : ℕ) (v : V) (hv : hA • v ∈ U.weighted (m+1) (N+1)) :
    v ∈ U.weighted m N := by
  rw [weighted_succ] at hv
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hv
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  have hdiff : hA • (v - z) ∈ U.symbolTail (N+1) := by
    rw [smul_sub, ← hxy, add_sub_cancel_right]
    exact hx
  have ht : v - z ∈ U.symbolTail N := by
    refine (Finsupp.mem_supported' A _).mpr fun ν hν ↦ ?_
    let : Module.Flat S A := U.flat
    apply (flat_h_regular A).left
    have h0 := (Finsupp.mem_supported' A _).mp hdiff ν (fun h ↦ hν (Nat.le_of_succ_le h))
    rw [Finsupp.smul_apply, smul_eq_mul] at h0
    exact h0.trans (mul_zero _).symm
  cases m with
  | zero => simp only [weighted, pow_zero, one_smul, top_sup_eq, Submodule.mem_top]
  | succ m =>
    exact (sub_add_cancel v z) ▸ (U.weighted (m+1) N).add_mem
      (U.tail_le_weighted (Nat.succ_pos _) ht) hz


private theorem pow_rel_iff (hr : U.RegularEquations) (m : ℕ+) (v : V) :
    v ∈ hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.relations ↔
      U.realize v ∈ hA ^ (m : ℕ) • (⊤ : Submodule A D) := by
  obtain ⟨e, he⟩ := U.relations_mod hr m
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← e.map_eq_zero_iff, he,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem cancel_relation (hr : U.RegularEquations) (m : ℕ+) (v : V)
    (hv : hA • v ∈ U.relations) :
    v ∈ hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.relations := by
  have hpow := (U.pow_rel_iff hr (m+1) _).mp (Submodule.mem_sup_right hv)
  obtain ⟨x, _, hx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hpow
  rw [PNat.add_coe, PNat.val_ofNat, pow_succ', mul_smul, map_smul] at hx
  exact (U.pow_rel_iff hr m _).mpr ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨x, Submodule.mem_top, U.regular_span hx⟩)

private theorem level_succ (m ℓ N : ℕ) :
    U.weightedLevel (m+1) ℓ (N+1) = hA • U.weightedLevel m ℓ N ⊔
      (ℓ.factorial : A) • U.symbolTail (N+1) ⊔ U.relations := by
  rw [weightedLevel, weightedLevel, weighted_succ, pow_succ', mul_smul,
    Submodule.smul_sup', Submodule.smul_sup', Submodule.smul_sup', smul_comm (ℓ.factorial : A) hA]
  rw [sup_assoc (_ ⊔ _), sup_assoc _ (hA • U.relations),
    sup_eq_right.mpr (le_sup_of_le_right (U.relations.smul_le_self_of_tower hA))]
  ac_rfl

/-- The unshifted tail contributes, after division by h, a weighted tail one step lower. -/
private theorem cancel_tail (hr : U.RegularEquations) (m : ℕ+) (ℓ N : ℕ) (v g : V)
    (hg : g ∈ U.symbolTail (N+1))
    (hv : hA • v - (ℓ.factorial : A) • g ∈ U.relations) :
    v ∈ U.weightedLevel m ℓ N := by
  have hscale : (ℓ.factorial : A) • g ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
    have h1 : hA • v ∈ hA • (⊤ : Submodule A V) ⊔ U.relations :=
      Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    simpa only [sub_sub_cancel] using sub_mem h1 (Submodule.mem_sup_right hv)
  have hm : g ∈ hA • (⊤ : Submodule A V) ⊔ U.relations := by
    rcases eq_or_lt_of_le (show 1 ≤ ℓ.factorial from Nat.factorial_pos ℓ) with h1 | hlt
    · rwa [← h1, Nat.cast_one, one_smul] at hscale
    · exact U.cancel_nat_mod_h hr hlt hscale
  obtain ⟨b, u, hu, he⟩ := U.strict_tail hr g hg hm
  have hb : b ∈ U.weighted m N := by
    apply U.weighted_cancel
    rw [← he]
    have hin := U.tail_le_weighted (N := N+1) (Nat.succ_pos (m : ℕ))
    refine sub_mem (hin hg) (Submodule.sum_mem _ fun i _ ↦ ?_)
    exact U.relation_preserves_weight (m+1) _ i (Submodule.mem_map_of_mem (hin (hu i)))
  have hrel : hA • (v - (ℓ.factorial : A) • b) ∈ U.relations := by
    rw [smul_sub, smul_comm hA, ← he, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem hv (U.relations.smul_mem _ ((U.mem_relations_iff _).mpr ⟨u, rfl⟩))
  have hle : hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ U.relations ≤ U.weightedLevel m ℓ N :=
    sup_le_sup_right le_sup_left _
  have hsub := hle (U.cancel_relation hr m _ hrel)
  exact (sub_add_cancel v ((ℓ.factorial : A) • b)) ▸ add_mem hsub
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ hb)))

/-- Left exactness on the cokernels in (3.3.12), including the degree shift. -/
private theorem level_cancel (hr : U.RegularEquations) (m : ℕ+) (ℓ N : ℕ) (v : V)
    (hv : hA • v ∈ U.weightedLevel ((m : ℕ)+1) ℓ (N+1)) :
    v ∈ U.weightedLevel m ℓ N := by
  rw [level_succ] at hv
  obtain ⟨x, hx, r, hr', hxr⟩ := Submodule.mem_sup.mp hv
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hsub := U.cancel_tail hr m ℓ N (v - u) g hg (by
    rw [smul_sub, ← hxr, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    exact hr')
  exact (sub_add_cancel v u) ▸ add_mem hsub hu

private theorem realize_surjective : Function.Surjective U.realize := by
  rw [← LinearMap.range_eq_top, realize, Finsupp.range_linearCombination]
  have : Set.range U.generator =
      ((↑) : D → Localization (scalarDenoms A)) ⁻¹' Set.range U.mixed := by
    ext x
    constructor
    · rintro ⟨ν, rfl⟩
      exact ⟨ν, rfl⟩
    · rintro ⟨ν, hν⟩
      exact ⟨ν, Subtype.ext hν⟩
  rw [this]
  exact Submodule.span_span_coe_preimage

private theorem tail_eq_map (k : ℕ) : U.tail k = (U.symbolTail k).map U.realize := by
  rw [tail, symbolTail, realize, Finsupp.span_image_eq_map_linearCombination]

private theorem realize_level_iff (hr : U.RegularEquations) (m : ℕ+) (k : ℕ) (v : V) :
    U.realize v ∈ U.level m k ↔
      v ∈ (hA ^ (m : ℕ) • (⊤ : Submodule A V) ⊔ algebraMap S A (d k) • U.symbolTail k) ⊔
        U.relations := by
  rw [level, tail_eq_map, sup_right_comm]
  constructor
  · intro hmem
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨t, ht, rfl⟩ := hz
    refine Submodule.mem_sup.mpr ⟨v - algebraMap S A (d k) • t,
      (U.pow_rel_iff hr m _).mpr ?_, _, Submodule.smul_mem_pointwise_smul _ _ _ ht,
      sub_add_cancel _ _⟩
    rw [map_sub, map_smul, ← he, add_sub_cancel_right]
    exact hx
  · intro hmem
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [map_add, map_smul]
    exact add_mem (Submodule.mem_sup_left ((U.pow_rel_iff hr m x).mp hx))
      (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _
        (Submodule.mem_map_of_mem hz)))

/-- The two cofinality inclusions transfer shifted cancellation to the q-factorial
diagonal. Neither diagonal precision by itself is assumed h-regular. -/
private theorem diagonal_cancel (hr : U.RegularEquations) (n : ℕ) :
    ∃ k : ℕ, ∀ x : D, hA • x ∈ U.level (k+1) (k+1) → x ∈ U.level (n+1) (n+1) := by
  let m : ℕ+ := ⟨n+1, n.succ_pos⟩
  obtain ⟨ℓ, N, hout⟩ := (U.weighted_cofinal m).2 m
  obtain ⟨k, hin⟩ := (U.weighted_cofinal (m+1)).1 ℓ (N+1)
  refine ⟨(k : ℕ) + (m : ℕ), fun x hx ↦ ?_⟩
  obtain ⟨v, rfl⟩ := U.realize_surjective x
  have hle := U.level_anti (m := ((m+1 : ℕ+) : ℕ)) (m' := (k : ℕ) + m + 1)
    (N := k) (N' := (k : ℕ) + m + 1) (by rw [PNat.add_coe, PNat.val_ofNat]; omega) (by omega)
  rw [← map_smul] at hx
  apply (U.realize_level_iff hr m m v).mpr
  apply sup_le_sup_right hout U.relations
  exact U.level_cancel hr m ℓ N v
    ((sup_le_sup_right hin U.relations) ((U.realize_level_iff hr (m+1) k _).mp (hle hx)))

private theorem diagonal_cancel_pow (hr : U.RegularEquations) (m n : ℕ) :
    ∃ k : ℕ, ∀ x : D, hA ^ m • x ∈ U.level (k+1) (k+1) → x ∈ U.level (n+1) (n+1) := by
  induction m with
  | zero => exact ⟨n, fun x hx ↦ by rwa [pow_zero, one_smul] at hx⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := U.diagonal_cancel hr j
    exact ⟨k, fun x hx ↦ hj x (hk _ (by rwa [← mul_smul, ← pow_succ']))⟩

end

/-! Passage to the limit for a scalar map with a shift in the precision.
The source filtration is J, the middle filtration is K, and T describes the
quotient by the scalar. We allow a cofinal change of indices for the projection. -/
section Sections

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

/-- Transport compatible residues along a linear map and a choice of finer levels. -/
private def secMap {K : ℕ → Submodule A M} (hK : Antitone K) {K' : ℕ → Submodule A M'}
    (hK' : Antitone K') (f : M →ₗ[A] M') (u : ℕ → ℕ) (hu : ∀ n, K (u n) ≤ (K' n).comap f) :
    System.sections K hK →ₗ[A] System.sections K' hK' :=
  LinearMap.codRestrict _
    ((LinearMap.pi fun n ↦ ((K (u n)).mapQ (K' n) f (hu n)) ∘ₗ LinearMap.proj (u n)) ∘ₗ
      (System.sections K hK).subtype) (by
    intro x n
    have h1 := sec_factor_of_le x (le_max_left (u n) (u (n+1)))
    have h2 := sec_factor_of_le x (le_max_right (u n) (u (n+1)))
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective _ (x.val (max (u n) (u (n+1))))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply,
      LinearMap.proj_apply]
    rw [← h1, ← h2, ← hv, Submodule.factor_mk, Submodule.factor_mk]
    rfl)

variable {J K T : ℕ → Submodule A M} {hJ : Antitone J} {hK : Antitone K} {hT : Antitone T}

private theorem section_mk_of_le (x : System.sections K hK) {v : M} {n k : ℕ} (hle : n ≤ k)
    (hv : x.val k = (K k).mkQ v) : x.val n = (K n).mkQ v := by
  rw [← sec_factor_of_le x hle, hv, Submodule.factor_mk]

/-- Lift a compatible family through the projection by correcting its representatives
by successive multiples of the scalar. -/
private theorem projection_surj (a : A) (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n)
    (hs : ∀ n, a • (⊤ : Submodule A M) ≤ T n) (ht : ∀ n, T n ≤ K n ⊔ a • (⊤ : Submodule A M))
    (p : System.sections K hK →ₗ[A] System.sections T hT)
    (hp : ∀ x n v, x.val (u n) = (K (u n)).mkQ v → (p x).val n = (T n).mkQ v) :
    Function.Surjective p := by
  intro y
  choose v hv using fun n ↦ (T n).mkQ_surjective (y.val n)
  have hstep (n : ℕ) : v (n+1) - v n ∈ K n ⊔ a • (⊤ : Submodule A M) := by
    apply ht n
    exact (Submodule.Quotient.eq _).mp
      ((section_mk_of_le y (Nat.le_succ n) (hv _).symm).symm.trans (hv n).symm)
  choose w hw z hz he using fun n ↦ Submodule.mem_sup.mp (hstep n)
  let d := fun n ↦ v n - ∑ j ∈ Finset.range n, z j
  have hd (n : ℕ) : d (n+1) - d n ∈ K n := by
    have hdiff : d (n+1) - d n = w n := by
      dsimp only [d]
      rw [Finset.sum_range_succ, show v (n+1) = w n + z n + v n from
        (sub_eq_iff_eq_add.mp (he n).symm)]
      abel
    exact hdiff.symm ▸ hw n
  let x : System.sections K hK := ⟨fun n ↦ (K n).mkQ (d n), fun n ↦
    (Submodule.Quotient.eq _).mpr (hd n)⟩
  refine ⟨x, Subtype.ext (funext fun n ↦ ?_)⟩
  rw [hp x n (d (u n)) rfl, section_mk_of_le y (hu n) (hv _).symm]
  apply (Submodule.Quotient.eq _).mpr
  dsimp only [d]
  rw [sub_right_comm, sub_self, zero_sub]
  exact neg_mem (hs n (Submodule.sum_mem _ fun j _ ↦ hz j))

/-- If all coordinates are divisible by a, cancellation with a precision shift
makes the quotients compatible in the source filtration. -/
private theorem section_divide (a : A)
    (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n)
    (x : System.sections K hK) (hx : ∀ n, ∃ v, x.val n = (K n).mkQ (a • v)) :
    ∃ y : System.sections J hJ, ∀ n, ∃ v, y.val n = (J n).mkQ v ∧
      x.val n = (K n).mkQ (a • v) := by
  choose v hv using hx
  choose k hk using hc
  let t := fun n ↦ max n (k n)
  have he (n b : ℕ) (hb : k n ≤ b) : (J n).mkQ (v b) = (J n).mkQ (v (k n)) := by
    apply (Submodule.Quotient.eq _).mpr
    apply hk n
    rw [smul_sub]
    exact (Submodule.Quotient.eq _).mp
      ((section_mk_of_le x hb (hv b)).symm.trans (hv _))
  have hy : (fun n ↦ (J n).mkQ (v (t n))) ∈ System.sections J hJ := by
    intro n
    rw [Submodule.factor_mk]
    let b := max (t n) (t (n+1))
    have hb : (J (n+1)).mkQ (v b) = (J (n+1)).mkQ (v (t (n+1))) :=
      (he (n+1) b ((le_max_right _ _).trans (le_max_right _ _))).trans
        (he _ _ (le_max_right _ _)).symm
    have hb' := congrArg (Submodule.factor (hJ (Nat.le_succ n))) hb
    rw [Submodule.factor_mk, Submodule.factor_mk] at hb'
    exact hb'.symm.trans ((he n b ((le_max_right _ _).trans (le_max_left _ _))).trans
      (he _ _ (le_max_right _ _)).symm)
  exact ⟨⟨_, hy⟩, fun n ↦ ⟨v (t n), rfl, section_mk_of_le x (le_max_left _ _) (hv _)⟩⟩


private theorem scale_injective (a : A) (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n)
    (i : System.sections J hJ →ₗ[A] System.sections K hK)
    (hi : ∀ x n v, x.val n = (J n).mkQ v → (i x).val n = (K n).mkQ (a • v)) :
    Function.Injective i := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨k, hk⟩ := hc n
  obtain ⟨v, hv⟩ := (J (max n k)).mkQ_surjective (x.val (max n k))
  have hzero := hi x k v (section_mk_of_le x (le_max_right _ _) hv.symm)
  rw [hx] at hzero
  rw [section_mk_of_le x (le_max_left _ _) hv.symm]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (hk v ((Submodule.Quotient.mk_eq_zero _).mp hzero.symm))

private theorem scale_exact (a : A) (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n)
    (hs : ∀ n, a • (⊤ : Submodule A M) ≤ T n) (ht : ∀ n, T n ≤ K n ⊔ a • (⊤ : Submodule A M))
    (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n)
    (i : System.sections J hJ →ₗ[A] System.sections K hK)
    (hi : ∀ x n v, x.val n = (J n).mkQ v → (i x).val n = (K n).mkQ (a • v))
    (p : System.sections K hK →ₗ[A] System.sections T hT)
    (hp : ∀ x n v, x.val (u n) = (K (u n)).mkQ v → (p x).val n = (T n).mkQ v) :
    Function.Exact i p := by
  intro x
  constructor
  · intro hx
    have hd (n : ℕ) : ∃ v, x.val n = (K n).mkQ (a • v) := by
      obtain ⟨w, hw⟩ := (K (u n)).mkQ_surjective (x.val (u n))
      have hz := hp x n w hw.symm
      rw [hx] at hz
      obtain ⟨s, hs', t, ht', he⟩ :=
        Submodule.mem_sup.mp (ht n ((Submodule.Quotient.mk_eq_zero _).mp hz.symm))
      obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht'
      refine ⟨v, (section_mk_of_le x (hu n) hw.symm).trans ((Submodule.Quotient.eq _).mpr ?_)⟩
      rw [← he, add_sub_cancel_right]
      exact hs'
    obtain ⟨y, hy⟩ := section_divide (hJ := hJ) a hc x hd
    refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
    obtain ⟨v, hv, hw⟩ := hy n
    exact (hi y n v hv).trans hw.symm
  · rintro ⟨y, rfl⟩
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := (J (u n)).mkQ_surjective (y.val (u n))
    rw [hp (i y) n _ (hi y _ v hv.symm)]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (hs n (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top))

/-- A scalar exact sequence of towers. Cancellation may require going to a
finer level, and the projection may read a component farther along the diagonal. -/
private theorem sections_exact (hJ : Antitone J) (hK : Antitone K) (hT : Antitone T)
    (a : A) (u : ℕ → ℕ) (hu : ∀ n, n ≤ u n) (hKT : ∀ n, K (u n) ≤ T n)
    (hs : ∀ n, a • (⊤ : Submodule A M) ≤ T n) (ht : ∀ n, T n ≤ K n ⊔ a • (⊤ : Submodule A M))
    (hm : ∀ n, ∀ v ∈ J n, a • v ∈ K n)
    (hc : ∀ n, ∃ k, ∀ v, a • v ∈ K k → v ∈ J n) :
    ∃ (i : System.sections J hJ →ₗ[A] System.sections K hK)
      (p : System.sections K hK →ₗ[A] System.sections T hT),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
      (∀ x n v, x.val n = (J n).mkQ v → (i x).val n = (K n).mkQ (a • v)) ∧
      (∀ x n, (p x).val n = Submodule.factor (hKT n) (x.val (u n))) := by
  let f : M →ₗ[A] M := a • LinearMap.id
  have hmap : ∀ n, J n ≤ (K n).comap f := fun n v hv ↦ hm n v hv
  let i := secMap hJ hK f id hmap
  let p := secMap hK hT LinearMap.id u hKT
  have hi (x : System.sections J hJ) (n : ℕ) (v : M) (hv : x.val n = (J n).mkQ v) :
      (i x).val n = (K n).mkQ (a • v) := by
    change (J n).mapQ (K n) f (hmap n) (x.val n) = _
    rw [hv]
    rfl
  have hp (x : System.sections K hK) (n : ℕ) (v : M) (hv : x.val (u n) = (K (u n)).mkQ v) :
      (p x).val n = (T n).mkQ v := by
    change Submodule.factor (hKT n) (x.val (u n)) = _
    rw [hv, Submodule.factor_mk]
  exact ⟨i, p, scale_injective a hc i hi, scale_exact a u hu hs ht hc i hi p hp,
    projection_surj a u hu hs ht p hp, hi, fun _ _ ↦ rfl⟩

end Sections

section

private theorem weightedLevel_le (m : ℕ) {ℓ ℓ' N N' : ℕ} (hℓ : ℓ ≤ ℓ') (hN : N ≤ N') :
    U.weightedLevel m ℓ' N' ≤ U.weightedLevel m ℓ N := by
  have hw : U.weighted m N' ≤ U.weighted m N := by
    rw [weighted, weighted]
    refine sup_le_sup_left (iSup_mono fun j ↦ smul_mono_right _ ?_) _
    exact Finsupp.supported_mono fun _ hν ↦ (Nat.sub_le_sub_right hN j.val).trans hν
  have hd : (ℓ.factorial : A) ∣ (ℓ'.factorial : A) :=
    Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hℓ)
  obtain ⟨c, hc⟩ := hd
  rw [weightedLevel, weightedLevel, hc, mul_smul]
  exact sup_le_sup_right (sup_le_sup_left
    (smul_mono_right _ (((U.weighted m N').smul_le_self_of_tower c).trans hw)) _) _

private theorem precision_one_le (m ℓ N : ℕ) :
    U.weightedLevel 1 ℓ (N+1) ≤ U.weightedLevel (m+1) ℓ (N+1) ⊔ hA • (⊤ : Submodule A V) := by
  rw [U.level_succ 0, U.level_succ m]
  exact sup_le (sup_le (le_sup_of_le_right (smul_mono_right _ le_top))
    (le_sup_of_le_left (le_sup_of_le_left le_sup_right))) (le_sup_of_le_left le_sup_right)

end

/-- Paper: Complete Lemma A.3.3.7, p. 472. Exactness with the formula for multiplication
on each individual component of the weighted limit. -/
public theorem exact_weighted_sections (hr : U.RegularEquations) (m : ℕ+)
    (hp : ∀ n, U.weightedLevel (m+1) (n+1) (n+1) ≤ U.weightedLevel 1 (n+1) (n+1)) :
    ∃ (i : U.layer m →ₗ[A] U.layer (m+1)) (p : U.layer (m+1) →ₗ[A] U.layer 1),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
      (∀ x n v, x.val n = (U.weightedLevel m (n+1) (n+1)).mkQ v →
        (i x).val n = (U.weightedLevel (m+1) (n+1) (n+1)).mkQ (hA • v)) ∧
      (∀ x n, (p x).val n = Submodule.factor (hp n) (x.val n)) := by
  refine sections_exact (U.weightedLevel_anti m) (U.weightedLevel_anti (m+1))
    (U.weightedLevel_anti 1) hA id (fun _ ↦ le_rfl) hp ?_ (fun n ↦ U.precision_one_le m _ n)
    ?_ ?_
  · intro n
    rw [weightedLevel, pow_one]
    exact le_sup_of_le_left le_sup_left
  · intro n v hv
    rw [level_succ]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem_pointwise_smul _ _ _ (U.weightedLevel_le m le_rfl (Nat.le_succ n) hv)))
  · intro n
    exact ⟨n+1, fun v hv ↦ U.weightedLevel_le m (Nat.le_succ _) le_rfl
      (U.level_cancel hr m _ _ v hv)⟩

/-- Paper: Complete Lemma A.3.3.7, p. 472. Exact sequence for the diagonal and the fixed
h-precision tower, before transporting along the cofinality equivalence. -/
public theorem exact_diagonal_sections (hr : U.RegularEquations) (m : ℕ+) :
    let T := System.sections (fun n ↦ U.level m (n+1))
      (fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle))
    IsSMulRegular U.completedModule (hA ^ (m : ℕ)) ∧
      ∃ π : U.completedModule →ₗ[A] T, Function.Surjective π ∧
        LinearMap.ker π = hA ^ (m : ℕ) • (⊤ : Submodule A U.completedModule) ∧
        ∀ (x : D) n, (π (U.toCompleted x)).val n = (U.level m (n+1)).mkQ x := by
  intro T
  let K := fun n ↦ U.level (n+1) (n+1)
  let L := fun n ↦ U.level m (n+1)
  have hK : Antitone K := fun _ _ hle ↦
    U.level_anti (Nat.succ_le_succ hle) (Nat.succ_le_succ hle)
  have hL : Antitone L := fun _ _ hle ↦ U.level_anti le_rfl (Nat.succ_le_succ hle)
  let a := hA ^ (m : ℕ)
  let u := fun n ↦ n + (m : ℕ)
  have hKL (n) : K (u n) ≤ L n := U.level_anti (by dsimp [u]; omega) (by dsimp [u]; omega)
  have hL' (n) : L n ≤ K n ⊔ a • (⊤ : Submodule A D) :=
    sup_le le_sup_right (le_sup_of_le_left le_sup_right)
  obtain ⟨i, p, hinj, hex, hsurj, hi, hp⟩ :=
    sections_exact hK hK hL a u (fun n ↦ Nat.le_add_right n _) hKL (fun n ↦ le_sup_left)
      hL' (fun n v hv ↦ (K n).smul_mem _ hv) (U.diagonal_cancel_pow hr m)
  have hi' (x : U.completedModule) : i x = a • x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    obtain ⟨v, hv⟩ := (K n).mkQ_surjective (x.val n)
    exact (hi x n v hv.symm).trans ((map_smul (K n).mkQ a v).trans (congrArg (a • ·) hv))
  refine ⟨fun x y hxy ↦ hinj ((hi' x).trans (hxy.trans (hi' y).symm)), p, hsurj, ?_, ?_⟩
  · change LinearMap.ker p = a • (⊤ : Submodule A (System.sections K hK))
    refine (LinearMap.exact_iff.mp hex).trans ?_
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, (hi' y).symm.trans hy⟩,
      fun ⟨y, _, hy⟩ ↦ ⟨y, (hi' y).trans hy⟩⟩
  · intro x n
    exact hp (U.toCompleted x) n

end Masullo.ADI.Presentation
