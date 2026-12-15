module

public import Masullo.AppendixA.CoordinateChange.ParameterLifts
public import StacksFrontier.RingTheory.DifferentialOperator.Defs
import Masullo.AppendixA.SmallEtale.DifferentialOrder_Imports

/-! Complete, Appendix A.

ADI v1, §§3.6–3.6.1. Finite coefficients and ordinary differential order. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory
open scoped Classical TensorProduct Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-- Paper: Complete Definition A.3.6.1, p. 500. The sections of a finite quotient over an affine
étale lift D at the same ordinary precision are its scalar extension. The tensor product
uses the full ordinary quotient algebra. -/
@[expose] def finiteSections {A : Type*} [CommRing A] (D : CommAlgCat.{0} A) (M : ModuleCat.{0} A) :=
  ModuleCat.of D (D ⊗[A] M)

/-- Paper: Complete Definition A.3.6.5, p. 502. Principal parts at order s. The diagonal ideal is
the kernel of multiplication, and the tensor with M uses the second copy of A. -/
@[expose] def principalParts (A : Type*) [CommRing A] [Algebra S A] (s : ℕ)
    (M : Type*) [AddCommGroup M] [Module A M] :=
  let μ : (A ⊗[S] A) →ₐ[S] A := Algebra.TensorProduct.lmul' S
  let J := RingHom.ker μ.toRingHom
  let B := (A ⊗[S] A) ⧸ J^(s+1)
  let right : A →ₐ[S] A ⊗[S] A := Algebra.TensorProduct.includeRight
  letI : Algebra A B := ((Ideal.Quotient.mk (J^(s+1))).comp right.toRingHom).toAlgebra
  let JMod := B ⊗[A] M
  let left : A →ₐ[S] A ⊗[S] A := Algebra.TensorProduct.includeLeft
  letI : Module A JMod := Module.compHom JMod ((Ideal.Quotient.mk (J^(s+1))).comp left.toRingHom)
  ModuleCat.of A JMod

/-- Paper: Complete Lemma A.3.6.6, p. 502. Étale scalar extension uniquely prolongs every
finite-order operator at its specified bound. The formula on pure tensors fixes its
restriction to the old module. -/
theorem extend_operator {A D : Type} [CommRing A] [Algebra S A] [CommRing D] [Algebra S D]
    [Algebra A D] [IsScalarTower S A D] (_he : Algebra.Etale A D)
    (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    [Module A M] [Module A N] [IsScalarTower S A M] [IsScalarTower S A N] (s : ℕ) (F : M →ₗ[S] N) (_hF : F.IsDifferentialOperatorOfOrderLE A s) :
    ∃! G : (D ⊗[A] M) →ₗ[S] (D ⊗[A] N), G.IsDifferentialOperatorOfOrderLE D s ∧
      ∀ x, G ((1 : D) ⊗ₜ[A] x) = (1 : D) ⊗ₜ[A] F x := by
  obtain ⟨E, hE, hext, huniq⟩ :=
    LinearMap.IsUniversalDifferentialOperatorOfOrderLE.existsUnique_extension_of_formallyEtale
      (N := N) (TensorProduct.isBaseChange A M D) s _hF
  exact ⟨E, ⟨hE, hext⟩, fun G hG => huniq s G hG.1 hG.2⟩

section WeightedNilpotentHelpers

/-- The `q`-integer `[n]_q` is congruent to `n` modulo `h = q - 1`. -/
private theorem wn_qInt_sub (n : ℕ) : ∃ y : S, ADII.qInt n - (n : S) = ADII.h * y := by
  have h1 : (ADII.qInt n).eval 1 = n := by
    simp [ADII.qInt_eq_sum, Polynomial.eval_finsetSum]
  obtain ⟨y, hy⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := ADII.qInt n) (a := 1)
  refine ⟨y, ?_⟩
  rw [h1, map_natCast, Polynomial.C_1] at hy
  rw [hy, ADII.h]

variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]

/-- The image of `h` in `A`. -/
local notation "hA" => algebraMap S A ADII.h

/-- Modulo `h` and the relations, multiplication by an equation raises the index. -/
private theorem wn_step (U : Presentation A R) (W : Submodule A ((Fin U.arity → ℕ) →₀ A))
    (hW : U.relations ≤ W) (i : Fin U.arity) (ν : Fin U.arity → ℕ) :
    U.equation i • Finsupp.single ν (1 : A) -
        ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) ∈
      hA • (⊤ : Submodule A _) ⊔ W := by
  have hrel : U.relation i (Finsupp.single ν 1) ∈ W :=
    hW (Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ _))
  have hsum : (∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
      (hA ^ r * U.lambda.lambda (r+1) (U.equation i))) ∈ hA • (⊤ : Submodule A ((Fin U.arity → ℕ) →₀ A)) := by
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Finset.mem_Icc.mp hr).1; omega⟩
    have : Finsupp.single (Function.update ν i (ν i - (r+1)))
        (hA ^ (r+1) * U.lambda.lambda (r+1+1) (U.equation i)) =
        hA • Finsupp.single (Function.update ν i (ν i - (r+1)))
          (hA ^ r * U.lambda.lambda (r+1+1) (U.equation i)) := by
      rw [Finsupp.smul_single, smul_eq_mul, pow_succ, mul_assoc, mul_left_comm]
    rw [this]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  obtain ⟨y, hy⟩ := wn_qInt_sub (ν i + 1)
  have hq : (algebraMap S A (ADII.qInt (ν i + 1)) - ((ν i + 1 : ℕ) : A)) •
      Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) ∈
      hA • (⊤ : Submodule A ((Fin U.arity → ℕ) →₀ A)) := by
    have : algebraMap S A (ADII.qInt (ν i + 1)) - ((ν i + 1 : ℕ) : A) = hA * algebraMap S A y := by
      rw [← map_natCast (algebraMap S A), ← map_sub, hy, map_mul]
    rw [this, mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have hcalc : U.equation i • Finsupp.single ν (1 : A) -
        ((ν i + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) =
      ((algebraMap S A (ADII.qInt (ν i + 1)) - ((ν i + 1 : ℕ) : A)) •
        Finsupp.single (Function.update ν i (ν i + 1)) (1 : A) -
      (∑ r ∈ Finset.Icc 1 (ν i), Finsupp.single (Function.update ν i (ν i - r))
        (hA ^ r * U.lambda.lambda (r+1) (U.equation i)))) + U.relation i (Finsupp.single ν 1) := by
    simp only [Presentation.relation, Finsupp.linearCombination_single, one_smul,
      Finsupp.smul_single_one, sub_smul]
    abel
  rw [hcalc]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem _ hq hsum))
    (Submodule.mem_sup_right hrel)

/-- Iterating `wn_step`: modulo `h` and the relations, `fᵢᶜ` raises the `i`th index by `c`
with coefficient the ascending factorial. -/
private theorem wn_iter (U : Presentation A R) (W : Submodule A ((Fin U.arity → ℕ) →₀ A))
    (hW : U.relations ≤ W) (i : Fin U.arity) : ∀ (c : ℕ) (ν : Fin U.arity → ℕ),
    U.equation i ^ c • Finsupp.single ν (1 : A) -
        (((ν i + 1).ascFactorial c : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + c)) 1 ∈
      hA • (⊤ : Submodule A _) ⊔ W
  | 0, ν => by
    simp only [pow_zero, one_smul, Nat.ascFactorial_zero, Nat.cast_one, add_zero,
      Function.update_eq_self, sub_self, zero_mem]
  | c + 1, ν => by
    set ν' := Function.update ν i (ν i + c) with hν'
    have hν'i : ν' i = ν i + c := by rw [hν', Function.update_self]
    have hupd : Function.update ν' i (ν' i + 1) = Function.update ν i (ν i + (c + 1)) := by
      rw [hν'i, hν', Function.update_idem, add_assoc]
    have h1 := wn_iter U W hW i c ν
    have h2 := wn_step U W hW i ν'
    rw [hupd, hν'i] at h2
    have key : U.equation i ^ (c + 1) • Finsupp.single ν (1 : A) -
        (((ν i + 1).ascFactorial (c + 1) : ℕ) : A) •
          Finsupp.single (Function.update ν i (ν i + (c + 1))) 1 =
        U.equation i • (U.equation i ^ c • Finsupp.single ν (1 : A) -
          (((ν i + 1).ascFactorial c : ℕ) : A) • Finsupp.single ν' 1) +
        (((ν i + 1).ascFactorial c : ℕ) : A) • (U.equation i • Finsupp.single ν' (1 : A) -
          ((ν i + c + 1 : ℕ) : A) • Finsupp.single (Function.update ν i (ν i + (c + 1))) 1) := by
      rw [Nat.ascFactorial_succ, show ν i + 1 + c = ν i + c + 1 by omega, Nat.cast_mul, pow_succ]
      module
    rw [key]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- Some power of the ordinary ideal kills the weighted coefficient quotient. -/
private theorem wn_main (U : Presentation A R) (m : ℕ+) (ℓ N : ℕ) :
    ∃ b : ℕ+, (hIdeal A ⊔ RingHom.ker U.ε.toRingHom) ^ (b : ℕ) •
      (⊤ : Submodule A ((Fin U.arity → ℕ) →₀ A)) ≤ U.weightedLevel m ℓ N := by
  set W := U.weightedLevel m ℓ N with hWdef
  have hW : U.relations ≤ W := le_sup_right
  have hhm : ∀ v, hA ^ (m : ℕ) • v ∈ W := fun v =>
    Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
  set c := max ℓ N with hc
  have hfc : ∀ i (v : (Fin U.arity → ℕ) →₀ A), U.equation i ^ c • v ∈ hA • ⊤ ⊔ W := by
    intro i v
    induction v using Finsupp.induction_linear with
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y hx hy => rw [smul_add]; exact add_mem hx hy
    | single ν a =>
      rw [← Finsupp.smul_single_one, smul_comm]
      refine Submodule.smul_mem _ _ ?_
      have h1 := wn_iter U W hW i c ν
      have h2 : (((ν i + 1).ascFactorial c : ℕ) : A) •
          Finsupp.single (Function.update ν i (ν i + c)) (1 : A) ∈ W := by
        obtain ⟨k, hk⟩ := (Nat.factorial_dvd_factorial (le_max_left ℓ N)).trans
          (Nat.factorial_dvd_ascFactorial (ν i + 1) c)
        rw [hk, Nat.cast_mul, mul_smul]
        refine Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ ?_)))
        have htail : Finsupp.single (Function.update ν i (ν i + c)) (1 : A) ∈ U.symbolTail N := by
          refine Finsupp.single_mem_supported A 1 ?_
          have := Finset.single_le_sum (f := Function.update ν i (ν i + c))
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [Function.update_self] at this
          show N ≤ _
          omega
        refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨0, m.pos⟩ ?_)
        show _ ∈ hA ^ 0 • U.symbolTail (N - 0)
        rw [pow_zero, one_smul, Nat.sub_zero]
        exact htail
      have := add_mem h1 (Submodule.mem_sup_right h2)
      rwa [sub_add_cancel] at this
  have hQ : ∀ i (q : _ ⧸ W), ∃ q', U.equation i ^ c • q = hA • q' := by
    intro i q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hfc i v)
    obtain ⟨v', _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    refine ⟨Submodule.Quotient.mk v', ?_⟩
    rw [← Submodule.Quotient.mk_smul, ← hyz, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero W).mpr hz, add_zero, Submodule.Quotient.mk_smul]
  have hpow : ∀ i (k : ℕ) (q : _ ⧸ W), ∃ q', U.equation i ^ (c * k) • q = hA ^ k • q' := by
    intro i k
    induction k with
    | zero => intro q; exact ⟨q, by rw [mul_zero, pow_zero, pow_zero]⟩
    | succ k ih =>
      intro q
      obtain ⟨q', hq'⟩ := ih q
      obtain ⟨q'', hq''⟩ := hQ i q'
      refine ⟨q'', ?_⟩
      rw [mul_add, mul_one, pow_add, mul_comm, mul_smul, hq', smul_comm, hq'', pow_succ, mul_smul]
  have hann : ∀ v, (Submodule.Quotient.mk (hA ^ (m : ℕ) • v) : _ ⧸ W) = 0 := fun v =>
    (Submodule.Quotient.mk_eq_zero W).mpr (hhm v)
  have hhA : hA ^ (m : ℕ) ∈ Module.annihilator A (_ ⧸ W) := by
    refine Module.mem_annihilator.mpr fun q => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
    rw [← Submodule.Quotient.mk_smul]; exact hann v
  have hf : ∀ i, U.equation i ^ (c * m) ∈ Module.annihilator A (_ ⧸ W) := by
    intro i
    refine Module.mem_annihilator.mpr fun q => ?_
    obtain ⟨q', hq'⟩ := hpow i m q
    rw [hq']
    exact Module.mem_annihilator.mp hhA q'
  have hI : hIdeal A ⊔ RingHom.ker U.ε.toRingHom ≤ (Module.annihilator A (_ ⧸ W)).radical := by
    refine sup_le ?_ ?_
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ⟨_, hhA⟩)
    · rw [← U.generates]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hf i⟩
  have hFG : (hIdeal A ⊔ RingHom.ker U.ε.toRingHom).FG := by
    rw [← U.generates]
    exact (Submodule.fg_span_singleton _).sup (Submodule.fg_span (Set.finite_range _))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI hFG
  refine ⟨⟨n + 1, n.succ_pos⟩, ?_⟩
  refine Submodule.smul_le.mpr fun r hr v _ => ?_
  have hr' : r ∈ Module.annihilator A (_ ⧸ W) := hn (Ideal.pow_le_pow_right n.le_succ hr)
  refine (Submodule.Quotient.mk_eq_zero W).mp ?_
  rw [Submodule.Quotient.mk_smul]
  exact Module.mem_annihilator.mp hr' _

end WeightedNilpotentHelpers

section JacksonOrderHelpers

/-- An operator whose commutator with each scalar `a` is `δ a • π + (t * δ a) • F`, with `π`
linear and `t ^ N` killing the target, has order at most `N`. -/
private theorem jf_order_aux {R P X Y : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [AddCommGroup X] [Module R X] [Module P X] [IsScalarTower R P X]
    [AddCommGroup Y] [Module R Y] [Module P Y] [IsScalarTower R P Y]
    (π : X →ₗ[P] Y) (F : X →ₗ[R] Y) (δ : P → P) (t : P) (N : ℕ)
    (hF : ∀ (a : P) (y : X), F (a • y) = a • F y + δ a • π y + (t * δ a) • F y)
    (hkill : ∀ y : Y, t ^ N • y = 0) :
    ∀ s : ℕ, s ≤ N → ∀ (G : X →ₗ[R] Y) (α γ : P),
      (∀ y, G y = α • π y + (t ^ (N - s) * γ) • F y) →
      G.IsDifferentialOperatorOfOrderLE P s := by
  intro s
  induction s with
  | zero =>
    intro _ G α γ hG
    refine LinearMap.isDifferentialOperatorOfOrderLE_zero_iff.mpr fun g y => ?_
    have h0 : ∀ y, G y = α • π y := fun y => by
      rw [hG, Nat.sub_zero, mul_comm, mul_smul, hkill, smul_zero, add_zero]
    rw [h0, h0, map_smul, smul_comm]
  | succ s ih =>
    intro hs G α γ hG
    refine LinearMap.isDifferentialOperatorOfOrderLE_succ_iff.mpr fun g => ?_
    refine ih (by omega) _ (t ^ (N - (s + 1)) * γ * δ g) (γ * δ g) fun y => ?_
    rw [LinearMap.commSMul_apply, hG, hG, hF, map_smul]
    have ht : t ^ (N - s) = t ^ (N - (s + 1)) * t := by
      rw [← pow_succ]; congr 1; omega
    rw [ht]
    module

end JacksonOrderHelpers

variable {R : Type} [CommRing R] [Algebra S R] (T : PolynomialPresentation R)
local notation "P" => P[T.vars]

/-- Paper: Complete Definition A.3.6.3, p. 502. At every positive finite output precision a power
of the ordinary ideal kills the entire weighted coefficient quotient. -/
theorem weighted_nilpotent (_hr : T.data.RegularEquations) (m ℓ N : ℕ+) (_hN : m ≤ N) :
    ∃ b : ℕ+, T.ordinaryIdeal^(b : ℕ) • (⊤ : Submodule P ((Fin T.data.arity → ℕ) →₀ P)) ≤
      T.data.weightedLevel m ℓ N :=
  wn_main T.data m ℓ N

section JacksonSpecHelpers

/-- The twisted Leibniz rule for the localized Jackson operator, in the form
`∂ (a w) = a ∂ w + (∂ a) w + (h Xᵢ ∂ a) ∂ w`. -/
private theorem jf_localPartial_smul (i : Fin T.vars) (a : MvPolynomial (Fin T.vars) S)
    (w : Localization (scalarDenoms (MvPolynomial (Fin T.vars) S))) :
    localPartial i (a • w) = a • localPartial i w + ADII.jacksonPolynomial i a • w +
      (MvPolynomial.C ADII.h * MvPolynomial.X i * ADII.jacksonPolynomial i a) •
        localPartial i w := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (scalarDenoms (MvPolynomial (Fin T.vars) S)) w
  have hσ := ADII.jacksonPolynomial_difference i a
  have hmul : ADII.jacksonPolynomial i (a * p) = a * ADII.jacksonPolynomial i p +
      ADII.jacksonPolynomial i a * p +
      MvPolynomial.C ADII.h * MvPolynomial.X i * ADII.jacksonPolynomial i a *
        ADII.jacksonPolynomial i p := by
    rw [ADII.jacksonPolynomial_mul, hσ]; ring
  rw [IsLocalization.smul_mk', localPartial_fraction, localPartial_fraction, hmul]
  obtain ⟨u, hu⟩ : ∃ u, ∀ x, IsLocalization.mk'
      (Localization (scalarDenoms (MvPolynomial (Fin T.vars) S))) x s =
      algebraMap _ (Localization (scalarDenoms (MvPolynomial (Fin T.vars) S))) x * u :=
    ⟨_, fun x => IsLocalization.mk'_eq_mul_mk'_one x s⟩
  simp only [hu, Algebra.smul_def, map_add, map_mul]
  ring

/-- Reduction of `jackson_finite_order` to the defining properties of the Jackson operator
on the completed module (those of `PolynomialPresentation.exists_partial`). -/
private theorem jf_of_spec (i : Fin T.vars) (n : ℕ)
    (D : T.data.completedModule →ₗ[S] T.data.completedModule)
    (hD : (∀ x : T.data.mixedSpan, D (T.data.toCompleted x) =
        T.data.toCompleted ⟨localPartial i x.val, T.partial_mem i x⟩) ∧
      ∀ n, ∃ k, ∀ x : T.data.completedModule, x.val k = 0 → (D x).val n = 0) :
    ∃ k s : ℕ, ∃ F : (T.data.mixedSpan ⧸ T.data.level (k+1) (k+1)) →ₗ[S]
        (T.data.mixedSpan ⧸ T.data.level (n+1) (n+1)),
      F.IsDifferentialOperatorOfOrderLE (MvPolynomial (Fin T.vars) S) s ∧
      ∀ x : T.data.completedModule, F (x.val k) = (D x).val n := by
  obtain ⟨k0, hk0⟩ := hD.2 n
  set k := max k0 n with hk
  set Lk := T.data.level (k+1) (k+1)
  set Ln := T.data.level (n+1) (n+1)
  -- the Jackson operator on the algebraic span
  let δ : T.data.mixedSpan →ₗ[S] T.data.mixedSpan :=
    { toFun := fun x => ⟨localPartial i x.val, T.partial_mem i x⟩
      map_add' := fun x y => Subtype.ext (map_add (localPartial i) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (localPartial i) c x.val) }
  have hδ : ∀ x, (δ x).val = localPartial i x.val := fun _ => rfl
  have hval : ∀ (j : ℕ) (x : T.data.mixedSpan),
      (T.data.toCompleted x).val j = (T.data.level (j+1) (j+1)).mkQ x := fun _ _ => rfl
  have hlev : Lk.restrictScalars S ≤ (Ln.restrictScalars S).comap δ := by
    intro z hz
    have h0 : (T.data.toCompleted z).val k0 = 0 := by
      rw [hval]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Presentation.level_anti T.data (Nat.succ_le_succ (le_max_left k0 n))
          (Nat.succ_le_succ (le_max_left k0 n)) hz)
    have h1 := hk0 _ h0
    rw [hD.1, hval] at h1
    show δ z ∈ Ln
    exact (Submodule.Quotient.mk_eq_zero Ln).mp h1
  let F : (T.data.mixedSpan ⧸ Lk) →ₗ[S] (T.data.mixedSpan ⧸ Ln) :=
    (Submodule.Quotient.restrictScalarsEquiv S Ln).toLinearMap ∘ₗ
      (Submodule.mapQ (Lk.restrictScalars S) (Ln.restrictScalars S) δ hlev) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv S Lk).symm.toLinearMap
  have hF : ∀ z, F (Lk.mkQ z) = Ln.mkQ (δ z) := fun _ => rfl
  have hLkn : Lk ≤ Ln := Presentation.level_anti T.data
    (Nat.succ_le_succ (le_max_right k0 n)) (Nat.succ_le_succ (le_max_right k0 n))
  let π := Submodule.factor hLkn
  have hπ : ∀ z, π (Lk.mkQ z) = Ln.mkQ z := fun z => Submodule.factor_mk hLkn z
  refine ⟨k, n + 1, F, ?_, ?_⟩
  · refine jf_order_aux π F (ADII.jacksonPolynomial i)
      (MvPolynomial.C ADII.h * MvPolynomial.X i) (n + 1) ?_ ?_ (n + 1) le_rfl F 0 1
      fun y => by rw [Nat.sub_self, pow_zero, mul_one, one_smul, zero_smul, zero_add]
    · intro a y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← LinearMap.map_smul Lk.mkQ, hF, hF, hπ, ← LinearMap.map_smul Ln.mkQ,
        ← LinearMap.map_smul Ln.mkQ, ← LinearMap.map_smul Ln.mkQ, ← map_add, ← map_add]
      congr 1
      exact Subtype.ext (by
        simp only [hδ, Submodule.coe_smul, Submodule.coe_add]
        exact jf_localPartial_smul T i a z.val)
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← LinearMap.map_smul Ln.mkQ]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have : (MvPolynomial.C ADII.h * MvPolynomial.X i) ^ (n + 1) • z =
          (MvPolynomial.X i : MvPolynomial (Fin T.vars) S) ^ (n + 1) •
            ((algebraMap S (MvPolynomial (Fin T.vars) S) ADII.h) ^ (n + 1) • z) := by
        rw [smul_smul, MvPolynomial.algebraMap_eq, mul_pow, mul_comm ((MvPolynomial.X i : MvPolynomial (Fin T.vars) S) ^ (n + 1))]
      rw [this]
      exact Ln.smul_mem _ (Submodule.mem_sup_left
        (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
  · intro x
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (x.val k)
    have hcompat : ∀ (y : T.data.completedModule) (j : ℕ), y.val (k0 + j) = 0 → y.val k0 = 0 := by
      intro y j
      induction j with
      | zero => exact id
      | succ j ih =>
        intro hy
        refine ih ?_
        have := y.2 (k0 + j)
        have hy' : y.val (k0 + j + 1) = 0 := hy
        rw [← this, hy', map_zero]
    have hx0 : (x - T.data.toCompleted z).val k0 = 0 := by
      refine hcompat _ (k - k0) ?_
      rw [Nat.add_sub_cancel' (le_max_left k0 n)]
      show x.val k - (T.data.toCompleted z).val k = 0
      rw [hval, ← hz, sub_self]
    have h1 := hk0 _ hx0
    rw [map_sub] at h1
    have h2 : (D x).val n = (D (T.data.toCompleted z)).val n := sub_eq_zero.mp h1
    rw [h2, hD.1, hval, ← hz]
    rfl

end JacksonSpecHelpers

/-- Paper: Complete Lemma A.3.6.4, p. 502. Projection of each Jackson derivative has finite
ordinary differential order, with a sufficiently fine input coefficient precision. -/
theorem jackson_finite_order (_hr : T.data.RegularEquations) (i : Fin T.vars) (n : ℕ) :
    ∃ k s : ℕ, ∃ F : (T.data.mixedSpan ⧸ T.data.level (k+1) (k+1)) →ₗ[S]
        (T.data.mixedSpan ⧸ T.data.level (n+1) (n+1)),
      F.IsDifferentialOperatorOfOrderLE P s ∧
      ∀ x : T.data.completedModule, F (x.val k) = (T.partialOp i x).val n := by sorry

/-- Paper: Complete Lemma A.3.6.4, p. 502. For a transposition of two same-augmentation
parameters there is one homotopy whose every exterior matrix coefficient at every
finite precision descends to an ordinary differential operator of finite order. -/
theorem homotopy_finite_order {d : ℕ} {g : Chart S R d} (U : FramedPresentation g)
    (l : ParameterLift U.toPolynomialPresentation U.toPolynomialPresentation (AlgHom.id S R))
    (i j : Fin U.vars) (_hne : i ≠ j) (_hs : ∀ k, l.vars k = Equiv.swap i j k) :
    let A := P[U.vars]
    ∃ H : Homotopy (l.map ≫ U.k) U.k, ∀ a b n (I : Fin a ↪o Fin U.vars) (J : Fin b ↪o Fin U.vars),
      ∃ k s : ℕ, ∃ F : (A ⧸ U.ordinaryIdeal^k) →ₗ[S] (U.data.mixedSpan ⧸ U.data.level (n+1) (n+1)),
        F.IsDifferentialOperatorOfOrderLE A s ∧ ∀ z : A,
          F (Ideal.Quotient.mk _ z) = (H.hom a b (fun K ↦
            if K = I then algebraMap A _ z else 0) J).val n := by sorry

section FiniteWitnessHelpers

/-- A tensor product `B ⊗[R] R` is nontrivial when `B` is, for any `R`-module structure on `B`
(the structure is an implicit argument so that it is found by unification). -/
private theorem nontrivial_tensor_rid {R B : Type*} [CommRing R] [AddCommGroup B]
    {_ : Module R B} [Nontrivial B] : Nontrivial (B ⊗[R] R) :=
  (TensorProduct.rid R B).toEquiv.nontrivial

end FiniteWitnessHelpers

/-- Paper: Complete Definitions A.3.6.1 and A.3.6.5, pp. 500, 502. At order zero for the identity
étale algebra, both tensor constructions are nontrivial and the identity has order zero. -/
theorem finite_witness :
    let D := CommAlgCat.of S S
    let M := ModuleCat.of S S
    Nontrivial (principalParts S 0 S) ∧ Nontrivial (finiteSections D M) ∧
      (LinearMap.id : S →ₗ[S] S).IsDifferentialOperatorOfOrderLE S 0 ∧
      Algebra.Etale S S := by
  refine ⟨?_, ?_, fun _ _ => rfl, inferInstance⟩
  · unfold principalParts
    dsimp only
    have : Nontrivial (S ⊗[S] S ⧸
        RingHom.ker (Algebra.TensorProduct.lmul' S : S ⊗[S] S →ₐ[S] S).toRingHom ^ (0 + 1)) := by
      rw [zero_add, pow_one]
      exact Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    exact nontrivial_tensor_rid
  · unfold finiteSections
    exact (TensorProduct.lid S S).toEquiv.nontrivial

end Masullo.ADI.EtaleSite
