module

public import Masullo.AppendixA.Preparations.GaussianAnalogs
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Masullo.AppendixA.CorrectedPowers.Presentations_Imports

/-! Complete, Appendix A.

ADI v1, §§2.3–2.3.1. The two coefficient rings and the exterior-power definition. -/

public section
noncomputable section
namespace Masullo.ADI
open TauCeti Masullo.ADII
local notation "S" => Polynomial ℤ

section

open MvPolynomial PreLambdaStructure

section
variable {B : Type*} [CommRing B]

private def newtonValue (a : ℕ → B) (n : ℕ) : B :=
  aeval a (lambdaAdamsPoly (n + 1))

private theorem newtonValue_sub {a b : ℕ → B} {n : ℕ}
    (h : ∀ i < n, a i = b i) :
    newtonValue a n - newtonValue b n = (-1 : B) ^ (n + 1 + 1) * (n + 1 : ℕ) * (a n - b n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp only [newtonValue, lambdaAdamsPoly_eq_sum (n + 1), map_add, map_sum, map_mul, map_pow,
      map_neg, map_one, map_natCast, aeval_X, Nat.add_sub_cancel]
    have hs : ∑ i ∈ Finset.Ico 1 (n + 1),
        (-1 : B) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (n + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (n + 1),
        (-1 : B) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (n + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      have hval := ih (n + 1 - i - 1) (by omega) (fun j hj => h j (by omega))
      rw [h _ (by omega), show n + 1 - i = (n + 1 - i - 1) + 1 by omega]
      rw [h _ (by omega), sub_self, mul_zero] at hval
      exact congrArg (_ * ·) (sub_eq_zero.mp hval)
    rw [hs]
    push_cast
    ring

private theorem newtonValue_congr {a b : ℕ → B} {n : ℕ}
    (h : ∀ i ≤ n, a i = b i) : newtonValue a n = newtonValue b n := by
  apply sub_eq_zero.mp
  rw [newtonValue_sub (fun i hi => h i hi.le), h n le_rfl, sub_self, mul_zero]

private theorem exterior_eq_before [IsAddTorsionFree B] {a b : ℕ → B} (n : ℕ)
    (h : ∀ i ≤ n, newtonValue a i = newtonValue b i) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hd := newtonValue_sub fun i hi => ih i hi fun j hj => h j (hj.trans hi.le)
    rw [h n le_rfl, sub_self, mul_sub, mul_assoc, mul_assoc] at hd
    have hu : IsUnit ((-1 : B) ^ (n + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero n) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hu.mul_left_cancel (sub_eq_zero.mp hd.symm))

end

private theorem adamsPolynomial_coordinates {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {a b : ℕ → B}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) : a = b :=
  funext fun n => exterior_eq_before n fun i _ => h (i + 1) (Nat.succ_ne_zero i)

private theorem iterationPolynomial_zero_order (j : ℕ) :
    lambdaIterationPoly (j + 1) 0 = if j = 0 then 1 else 0 := by
  symm
  apply eq_lambdaIterationPoly
  intro B _ s
  rw [Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero]
  cases j with
  | zero => simp only [ite_true, map_one, Nat.zero_add, Multiset.esymm_one, Multiset.sum_singleton]
  | succ j =>
    have hp : ({(1 : B)} : Multiset B).powersetCard (j + 1 + 1) = 0 :=
      Multiset.powersetCard_eq_empty _ (by simp only [Multiset.card_singleton]; omega)
    simp only [Nat.succ_ne_zero, ite_false, map_zero, Multiset.esymm, hp,
      Multiset.map_zero, Multiset.sum_zero]

-- Compare the universal λ-identities through their Adams polynomials.
private theorem special_of_adams {A : Type*} [CommRing A] [IsAddTorsionFree A]
    (L : PreLambdaStructure A) (hline : L.IsLine 1) (ψ : ℕ → A →+* A)
    (hψ : ∀ n, n ≠ 0 → ∀ x, L.adams n x = ψ n x)
    (hcomp : ∀ n m, n ≠ 0 → m ≠ 0 → ∀ x, ψ n (ψ m x) = ψ (n * m) x) : L.IsSpecial where
  isLine_one := hline
  lambda_mul n x y := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaProductPoly_zero, map_one]
    | succ n =>
      apply congrFun (adamsPolynomial_coordinates ?_) n
      intro k hk
      rw [← L.adams_eq_aeval_lambdaAdamsPoly, ← comp_aeval_apply,
        aeval_lambdaProductPoly_lambdaAdamsPoly]
      simp only [map_mul, aeval_rename,
        Sum.elim_comp_inl, Sum.elim_comp_inr, ← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk, map_mul]
  lambda_lambda n m x := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaIterationPoly_zero_left, map_one]
    | succ n =>
      cases m with
      | zero =>
        rw [L.lambda_zero, iterationPolynomial_zero_order]
        cases n with
        | zero => simp only [ite_true, map_one, L.lambda_one]
        | succ n => simpa only [Nat.succ_ne_zero, ite_false, map_zero] using
            hline.lambda_eq_zero (n := n + 1 + 1) (by omega)
      | succ m =>
        let a : ℕ → A := fun r => L.lambda (r + 1) x
        have ha (k) (hk : k ≠ 0) :
            (fun r => aeval (fun i => aeval a (lambdaIterationPoly (i + 1) (r + 1)))
              (lambdaAdamsPoly k)) = fun r => ψ k (a r) := by
          apply adamsPolynomial_coordinates
          intro l hl
          calc
            _ = aeval a (aeval (fun r => aeval
                  (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly k))
                    (lambdaAdamsPoly l)) := by simp only [comp_aeval_apply]
            _ = ψ (k * l) x := by
              rw [aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly,
                ← L.adams_eq_aeval_lambdaAdamsPoly, hψ _ (mul_ne_zero hk hl)]
            _ = _ := by
              rw [← hcomp k l hk hl, ← hψ l hl, L.adams_eq_aeval_lambdaAdamsPoly]
              exact comp_aeval_apply a (ψ k).toIntAlgHom _
        apply congrFun (adamsPolynomial_coordinates ?_) n
        intro k hk
        rw [← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk]
        exact (congrFun (ha k hk) m).symm

private theorem lineMonomial_special (M : Type*) [CommMonoid M] :
    (lineMonomial M).IsSpecial := by
  let ψ (n : ℕ) := MonoidAlgebra.mapDomainRingHom ℤ (powMonoidHom (α := M) n)
  have hψ (n : ℕ) (hn : n ≠ 0) (x : MonoidAlgebra ℤ M) :
      (lineMonomial M).adams n x = ψ n x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m c =>
      rw [← MonoidAlgebra.smul_of, map_zsmul, map_zsmul, lineMonomial_adams_of hn]
      simp [ψ, MonoidAlgebra.of_apply]
  refine special_of_adams _ (by simpa only [map_one] using isLine_lineMonomial_of (1 : M))
    ψ hψ fun n m _ _ x => ?_
  have hpow : (powMonoidHom (α := M) n).comp (powMonoidHom m) = powMonoidHom (n * m) := by
    ext y
    simp only [MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul, Nat.mul_comm m n]
  exact (RingHom.congr_fun ((MonoidAlgebra.mapDomainRingHom_comp (R := ℤ) _ _).symm) x).trans
    (congrArg (fun f : M →* M => MonoidAlgebra.mapDomainRingHom ℤ f x) hpow)

private def pullbackLambda {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (L : PreLambdaStructure B) : PreLambdaStructure A where
  lambda n x := e.symm (L.lambda n (e x))
  lambda_zero x := by rw [L.lambda_zero, map_one]
  lambda_one x := by rw [L.lambda_one, RingEquiv.symm_apply_apply]
  lambda_add n x y := by simp only [map_add, L.lambda_add, map_sum, map_mul]

private def pullbackLambdaHom {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (L : PreLambdaStructure B) : PreLambdaHom (pullbackLambda e L) L where
  toRingHom := e
  map_lambda' n x := e.apply_symm_apply (L.lambda n (e x))

private def mvPolynomialOverBaseEquiv (ι : Type*) :
    MvPolynomial (ι ⊕ PUnit.{1}) ℤ ≃+* MvPolynomial ι S :=
  (MvPolynomial.sumAlgEquiv ℤ ι PUnit.{1}).toRingEquiv.trans
    (MvPolynomial.mapEquiv ι (MvPolynomial.uniqueAlgEquiv ℤ PUnit.{1}).toRingEquiv)

private theorem isLine_pullbackLambda {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (Λ : PreLambdaStructure B) {x : A} (hx : Λ.IsLine (e x)) :
    (pullbackLambda e Λ).IsLine x := by
  apply (PreLambdaStructure.isLine_iff _).mpr
  intro n hn
  show e.symm (Λ.lambda n (e x)) = 0
  rw [hx.lambda_eq_zero hn, map_zero]

private theorem isLine_of_adams_eq_pow {B : Type*} [CommRing B] [IsAddTorsionFree B]
    (Λ : PreLambdaStructure B) {x : B} (hx : ∀ n, n ≠ 0 → Λ.adams n x = x ^ n) :
    Λ.IsLine x := by
  have he := adamsPolynomial_coordinates (a := fun i => Λ.lambda (i + 1) x)
    (b := fun i => ({x} : Multiset B).esymm (i + 1)) fun n hn => by
      rw [← Λ.adams_eq_aeval_lambdaAdamsPoly, hx n hn, aeval_lambdaAdamsPoly hn,
        Multiset.map_singleton, Multiset.sum_singleton]
  apply (PreLambdaStructure.isLine_iff _).mpr
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hempty : ({x} : Multiset B).powersetCard (i + 1) = 0 :=
    Multiset.powersetCard_eq_empty _ (by simp only [Multiset.card_singleton]; omega)
  rw [congrFun he i, Multiset.esymm, hempty, Multiset.map_zero, Multiset.sum_zero]

end

section
private theorem addTorsionFree_of_flat (B : Type*) [CommRing B] [Algebra S B]
    [Module.Flat S B] : IsAddTorsionFree B := by
  refine ⟨fun {n} hn {x y} _ hxy => ?_⟩
  have hr : IsRegular (n : S) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hn)
  apply Module.Flat.isSMulRegular_of_isRegular (M := B) hr
  change (n : S) • x = (n : S) • y
  simpa only [Nat.cast_smul_eq_nsmul] using hxy
end

open MvPolynomial PreLambdaStructure in
/-- Paper: Complete Definition A.2.3.1, p. 461. The toric polynomial λ-structure has
q and every variable as line elements, also for the arbitrary alphabet of 2.3.10. -/
theorem toric_polynomial (ι : Type*) :
    ∃ Λ : PreLambdaStructure (MvPolynomial ι S), Λ.IsSpecial ∧
      Λ.IsLine (MvPolynomial.C Polynomial.X) ∧ ∀ i, Λ.IsLine (MvPolynomial.X i) := by
  let e := mvPolynomialOverBaseEquiv ι
  let f := AddMonoidAlgebra.toMultiplicative ℤ ((ι ⊕ PUnit.{1}) →₀ ℕ)
  let g := e.symm.trans f
  let Λ := lineMonomial (Multiplicative ((ι ⊕ PUnit.{1}) →₀ ℕ))
  have hX (i : ι ⊕ PUnit.{1}) :
      f (X i) = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (Finsupp.single i 1)) :=
    AddMonoidAlgebra.toMultiplicative_single _ _
  have hq : e (X (.inr PUnit.unit)) = C Polynomial.X := by
    simp only [e, mvPolynomialOverBaseEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      sumAlgEquiv_X_inr, mapEquiv_apply, map_C]
    exact congrArg MvPolynomial.C (MvPolynomial.eval₂_X _ _ _)
  have ht (i : ι) : e (X (.inl i)) = X i := by
    simp only [e, mvPolynomialOverBaseEquiv, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      sumAlgEquiv_X_inl, mapEquiv_apply, map_X]
  refine ⟨pullbackLambda g Λ,
    (lineMonomial_special _).of_injective (pullbackLambdaHom g Λ) g.injective,
    isLine_pullbackLambda g Λ ?_, fun i => isLine_pullbackLambda g Λ ?_⟩
  · rw [← hq, show g = e.symm.trans f from rfl, RingEquiv.trans_apply,
      e.symm_apply_apply, hX]
    exact isLine_lineMonomial_of _
  · rw [← ht i, show g = e.symm.trans f from rfl, RingEquiv.trans_apply,
      e.symm_apply_apply, hX]
    exact isLine_lineMonomial_of _

/-- Paper: Complete Definitions A.2.3.1–A.2.3.2, p. 461. A flat finite-type special λ-algebra
over the toric base, with an ordinary augmentation onto a smooth target and a
finite ordered list generating its kernel. The list can be empty. -/
structure Presentation (A R : Type*) [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
    extends ADII.Ambient A where
  finiteType : Algebra.FiniteType S A
  smooth : Algebra.Smooth S R
  ε : A →ₐ[S] R
  onto : Function.Surjective ε
  arity : ℕ
  equation : Fin arity → A
  generates : Ideal.span (Set.range equation) = RingHom.ker ε.toRingHom

namespace Presentation
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
  (U : Presentation A R)

/-- Paper: Complete Definition A.2.3.1, p. 461. The base parameter is a line element
for the exterior operations of the ambient special λ-ring. -/
theorem isLine_q : U.lambda.IsLine (algebraMap S A Polynomial.X) := by
  let : Module.Flat S A := U.flat
  let : IsAddTorsionFree A := addTorsionFree_of_flat A
  exact isLine_of_adams_eq_pow U.lambda U.adams_q

/-- Paper: Complete Definition A.2.3.2, p. 461. The additional regular-sequence condition
for envelope and comparison constructions includes properness. -/
@[expose] def RegularEquations : Prop :=
  RingTheory.Sequence.IsRegular A (List.ofFn U.equation)

/-- Paper: Complete Definition A.2.3.2, p. 461. The identity presentation admits the regular empty list. -/
theorem empty_witness : ∃ U : Presentation S S,
    U.ε = AlgHom.id S S ∧ U.arity = 0 ∧ U.RegularEquations := by
  obtain ⟨V, _, _⟩ := ADII.empty_setup
  let U : Presentation S S :=
    { toAmbient := V.toAmbient
      finiteType := inferInstance
      smooth := V.smooth
      ε := AlgHom.id S S
      onto := Function.surjective_id
      arity := 0
      equation := Fin.elim0
      generates := by
        rw [Set.range_eq_empty, Ideal.span_empty]
        exact ((RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id).symm }
  refine ⟨U, rfl, rfl, ?_⟩
  show RingTheory.Sequence.IsRegular S (List.ofFn (Fin.elim0 : Fin 0 → S))
  rw [List.ofFn_zero]
  exact RingTheory.Sequence.IsRegular.nil S S

/-- Paper: Complete Definition A.2.3.2, p. 461. In the toric polynomial presentation
t ↦ −1 the regular equation t+1 generates a kernel that fails λ-stability. -/
theorem nonLambdaKernel_witness : ∃ U : Presentation (Polynomial S) S,
    U.ε Polynomial.X = -1 ∧ U.lambda.IsLine Polynomial.X ∧
    List.ofFn U.equation = [Polynomial.X + 1] ∧ U.RegularEquations ∧
    ¬ U.lambda.IsLambdaIdeal (RingHom.ker U.ε.toRingHom) := by
  obtain ⟨V, _, hεX, _, hψX⟩ := ADII.toric_minus_setup
  have hline := isLine_of_adams_eq_pow V.lambda hψX
  have hε : V.ε = Polynomial.aeval (-1 : S) :=
    Polynomial.algHom_ext (hεX.trans (Polynomial.aeval_X _).symm)
  have hker : RingHom.ker V.ε.toRingHom =
      Ideal.span {(Polynomial.X + 1 : Polynomial S)} := by
    rw [hε, show (Polynomial.aeval (-1 : S)).toRingHom = Polynomial.evalRingHom (-1 : S)
      from Polynomial.coe_aeval_eq_evalRingHom _, Polynomial.ker_evalRingHom,
      map_neg, map_one, sub_neg_eq_add]
  let U : Presentation (Polynomial S) S :=
    { toAmbient := V.toAmbient
      finiteType := inferInstance
      smooth := V.smooth
      ε := V.ε
      onto := V.onto
      arity := 1
      equation := fun _ => Polynomial.X + 1
      generates := by rw [Set.range_const, ← hker] }
  have heq : List.ofFn U.equation = [Polynomial.X + 1] := by
    simp only [U, List.ofFn_succ, List.ofFn_zero]
  have hproper : RingHom.ker U.ε.toRingHom ≠ ⊤ := by
    intro ht
    have hm : (1 : Polynomial S) ∈ RingHom.ker U.ε.toRingHom := ht ▸ Submodule.mem_top
    exact one_ne_zero (by simpa only [RingHom.mem_ker, map_one] using hm)
  refine ⟨U, hεX, hline, heq, ?_, ?_⟩
  · rw [RegularEquations, heq, RingTheory.Sequence.isRegular_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
      Ideal.smul_eq_mul, Ideal.mul_top]
    refine ⟨?_, ?_⟩
    · simpa only [map_one] using (Polynomial.monic_X_add_C (1 : S)).isRegular.isSMulRegular
    · exact (hker ▸ hproper).symm
  · intro hstable
    have hm : Polynomial.X + 1 ∈ RingHom.ker U.ε.toRingHom := by
      apply RingHom.mem_ker.mpr
      show U.ε (Polynomial.X + 1) = 0
      rw [map_add, map_one, show U.ε Polynomial.X = -1 from hεX, neg_add_cancel]
    have hext : U.lambda.lambda 2 (Polynomial.X + 1) = Polynomial.X := by
      rw [U.lambda.lambda_add]
      have hX₂ : U.lambda.lambda 2 Polynomial.X = 0 := hline.lambda_eq_zero le_rfl
      have h1₂ := U.special.isLine_one.lambda_eq_zero (n := 2) le_rfl
      simp only [Finset.Nat.antidiagonal_succ_succ', Finset.Nat.antidiagonal_zero,
        Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton,
        Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map,
        U.lambda.lambda_zero, U.lambda.lambda_one,
        hX₂, h1₂, mul_zero, mul_one, zero_add]
    have hmem := hstable.lambda_mem (by decide : 2 ≠ 0) hm
    rw [hext] at hmem
    have hzero : U.ε Polynomial.X = 0 := RingHom.mem_ker.mp hmem
    exact neg_ne_zero.mpr one_ne_zero (hεX.symm.trans hzero)

end Presentation

/-- Paper: Complete Definition A.2.3.4, p. 462. The multiplicative system generated by positive q-integers. -/
@[expose] def scalarDenoms (A : Type*) [CommRing A] [Algebra S A] : Submonoid A :=
  Submonoid.closure (Set.range fun n : ℕ ↦ algebraMap S A (qInt (n + 1)))

/-- Paper: Complete Definition A.2.3.4, p. 462. The multiplicative system generated by qⁿ−1 for n ≥ 1. -/
@[expose] def powerDenoms (A : Type*) [CommRing A] [Algebra S A] : Submonoid A :=
  Submonoid.closure (Set.range fun n : ℕ ↦ algebraMap S A (Polynomial.X ^ (n + 1) - 1))

section
private theorem qInt_mul_h (n : ℕ) : qInt n * h = Polynomial.X ^ n - 1 := by
  simpa only [qInt_eq_sum, QCrys.qInteger_eq_sum, h] using
    QCrys.qInteger_mul_sub_one Polynomial.X n
end

section Localizations
variable (A : Type*) [CommRing A] [Algebra S A]
local notation "L" => Localization (scalarDenoms A)
local notation "L'" => Localization (powerDenoms A)

/-- Paper: Complete Definition A.2.3.4, p. 462. Inverting qⁿ−1 also inverts every positive q-integer. -/
theorem scalarDenoms_units (s : scalarDenoms A) : IsUnit (algebraMap A L' s) := by
  obtain ⟨s, hs⟩ := s
  refine Submonoid.closure_induction (s := Set.range fun n : ℕ ↦ algebraMap S A (qInt (n + 1)))
    (motive := fun x _ ↦ IsUnit (algebraMap A L' x)) ?_ ?_ ?_ hs
  · rintro _ ⟨n, rfl⟩
    have hu := IsLocalization.map_units (M := powerDenoms A) L'
      ⟨algebraMap S A (Polynomial.X ^ (n + 1) - 1),
        Submonoid.subset_closure (Set.mem_range_self n)⟩
    change IsUnit (algebraMap A L' (algebraMap S A (Polynomial.X ^ (n + 1) - 1))) at hu
    rw [← qInt_mul_h (n + 1), map_mul, map_mul] at hu
    exact (IsUnit.mul_iff.mp hu).1
  · rw [map_one]
    exact isUnit_one
  · intro x y _ _ hx hy
    rw [map_mul]
    exact hx.mul hy

/-- Paper: Complete Definition A.2.3.4, p. 462. The comparison L → L′ is induced by the identity on A. -/
def toPowerLocalization : L →+* L' := IsLocalization.lift (scalarDenoms_units A)

/-- Paper: Complete Definition A.2.3.4, p. 462. The comparison agrees with localization on numerators. -/
theorem toPowerLocalization_numerator (x : A) :
    toPowerLocalization A (algebraMap A L x) = algebraMap A L' x := by
  exact IsLocalization.lift_eq (scalarDenoms_units A) x

/-- Paper: Complete Lemma A.2.3.9, p. 463. Every q-factorial is a unit in L. -/
theorem factorial_unit (n : ℕ) : IsUnit (algebraMap A L (algebraMap S A (d n))) := by
  rw [d_eq_prod, map_prod, map_prod]
  refine IsUnit.prod_iff.mpr fun i _ => ?_
  exact IsLocalization.map_units (M := scalarDenoms A) L
    ⟨algebraMap S A (qInt (i + 1)), Submonoid.subset_closure (Set.mem_range_self i)⟩

/-- Paper: Complete Definition A.2.3.4, p. 462. The first generator of the system for L′ is h. -/
theorem h_mem_powerDenoms : algebraMap S A h ∈ powerDenoms A := by
  apply Submonoid.subset_closure
  exact ⟨0, by simp only [Nat.zero_add, pow_one, h]⟩

/-- Paper: Complete Definition A.2.3.4, p. 462. Over the polynomial base h is a unit in L′
and remains a nonunit in L. Neither positive denominator system contains zero. -/
theorem localization_witness :
    (0 : S) ∉ scalarDenoms S ∧ (0 : S) ∉ powerDenoms S ∧
    ¬ IsUnit (algebraMap S (Localization (scalarDenoms S)) h) ∧
    IsUnit (toPowerLocalization S (algebraMap S (Localization (scalarDenoms S)) h)) := by
  let ev : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  have evq (n : ℕ) : ev (algebraMap S S (qInt (n + 1))) = (n + 1 : ℕ) := by
    rw [Algebra.algebraMap_self, RingHom.id_apply, qInt_eq_sum, map_sum]
    have evX : ev Polynomial.X = 1 := Polynomial.eval₂_X _ _
    simp only [map_pow, evX, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hunit (s : scalarDenoms S) : IsUnit (ev s) := by
    obtain ⟨s, hs⟩ := s
    refine Submonoid.closure_induction (motive := fun x _ => IsUnit (ev x)) ?_ ?_ ?_ hs
    · rintro _ ⟨n, rfl⟩
      rw [evq]
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℚ) ≠ 0).isUnit
    · rw [map_one]
      exact isUnit_one
    · intro x y _ _ hx hy
      rw [map_mul]
      exact hx.mul hy
  have evh : ev h = 0 := by
    rw [h, map_sub, map_one, show ev Polynomial.X = 1 from Polynomial.eval₂_X _ _, sub_self]
  refine ⟨fun hz => ?_, ?_, ?_, ?_⟩
  · have hu := hunit ⟨0, hz⟩
    change IsUnit (ev 0) at hu
    rw [map_zero] at hu
    exact not_isUnit_zero hu
  · intro hz
    refine Submonoid.closure_induction (motive := fun x _ => x ≠ 0) ?_ one_ne_zero
      (fun _ _ _ _ => mul_ne_zero) hz rfl
    rintro _ ⟨n, rfl⟩
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, map_one] using
      Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos n) (1 : ℤ)
  · intro hu
    have hu' := hu.map (IsLocalization.lift hunit : Localization (scalarDenoms S) →+* ℚ)
    rw [IsLocalization.lift_eq hunit, evh] at hu'
    exact not_isUnit_zero hu'
  · rw [toPowerLocalization_numerator]
    exact IsLocalization.map_units (M := powerDenoms S) (Localization (powerDenoms S))
      ⟨h, by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using h_mem_powerDenoms S⟩

end Localizations

namespace Presentation
variable {A R : Type*} [CommRing A] [Algebra S A] [CommRing R] [Algebra S R]
  (U : Presentation A R)
local notation "L" => Localization (scalarDenoms A)
local notation "L'" => Localization (powerDenoms A)
local notation "ι" => algebraMap A L
local notation "hA" => algebraMap S A h

section
private theorem regular_algebraMap_of_flat (B : Type*) [CommRing B] [Algebra S B]
    [Module.Flat S B] {x : S} (hx : IsRegular x) : IsRegular (algebraMap S B x) := by
  apply isLeftRegular_iff_isRegular.mp
  simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def] using
    Module.Flat.isSMulRegular_of_isRegular (M := B) hx

private theorem regular_powerDenoms (B : Type*) [CommRing B] [Algebra S B]
    [Module.Flat S B] {s : B} (hs : s ∈ powerDenoms B) : IsRegular s := by
  refine Submonoid.closure_induction (motive := fun x _ => IsRegular x) ?_ isRegular_one
    (fun _ _ _ _ hx hy => hx.mul hy) hs
  rintro _ ⟨n, rfl⟩
  apply regular_algebraMap_of_flat B (IsRegular.of_ne_zero ?_)
  simpa only [map_one] using Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos n) (1 : ℤ)
end

/-- Paper: Complete Lemma A.2.3.6, p. 462. For a flat presentation the canonical comparison embeds L in L′. -/
theorem localization_injective (_U : Presentation A R) :
    Function.Injective (toPowerLocalization A) := by
  let : Module.Flat S A := _U.flat
  have hinj : Function.Injective (algebraMap A L') :=
    IsLocalization.injectiveₛ (M := powerDenoms A) L' (fun _ hs => regular_powerDenoms A hs)
  rw [toPowerLocalization, IsLocalization.lift_injective_iff]
  intro x y
  exact ⟨fun hxy => by
    simpa only [toPowerLocalization_numerator] using congrArg (toPowerLocalization A) hxy,
    fun hxy => congrArg ι (hinj hxy)⟩

section
open MvPolynomial PreLambdaStructure

section
variable {B : Type*} [CommRing B]

private def exteriorProduct (a b : ℕ → B) (n : ℕ) : B :=
  aeval (Sum.elim a b) (lambdaProductPoly (n + 1))

private theorem newtonValue_exteriorProduct (a b : ℕ → B) (n : ℕ) :
    newtonValue (exteriorProduct a b) n = newtonValue a n * newtonValue b n := by
  rw [newtonValue, show exteriorProduct a b = fun r => aeval (Sum.elim a b) (lambdaProductPoly (r + 1))
    from rfl, ← comp_aeval_apply, aeval_lambdaProductPoly_lambdaAdamsPoly]
  simp only [map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, newtonValue]

-- Newton recurrence identifies the coefficient of the highest exterior coordinate.
private theorem exteriorProduct_sub [IsAddTorsionFree B] {a c : ℕ → B} (b : ℕ → B) (n : ℕ)
    (h : ∀ i < n, a i = c i) :
    exteriorProduct a b n - exteriorProduct c b n = (a n - c n) * newtonValue b n := by
  have hl (i : ℕ) (hi : i < n) : exteriorProduct a b i = exteriorProduct c b i := by
    apply exterior_eq_before
    intro j hj
    rw [newtonValue_exteriorProduct, newtonValue_exteriorProduct,
      newtonValue_congr fun k hk => h k ((hk.trans hj).trans_lt hi)]
  have hsub := newtonValue_sub hl
  rw [newtonValue_exteriorProduct, newtonValue_exteriorProduct, ← sub_mul, newtonValue_sub h,
    mul_assoc ((-1 : B) ^ (n + 1 + 1) * (n + 1 : ℕ))] at hsub
  have hu : IsUnit ((-1 : B) ^ (n + 1 + 1)) := isUnit_one.neg.pow _
  rw [mul_assoc, mul_assoc] at hsub
  have hn := hu.mul_left_cancel hsub
  exact (eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero n) (AddCommute.all _ _)
    (by simpa only [nsmul_eq_mul] using hn :
      (n + 1) • ((a n - c n) * newtonValue b n) =
        (n + 1) • (exteriorProduct a b n - exteriorProduct c b n))).symm

-- Solve each product identity by dividing by the corresponding Adams value.
private def exteriorQuotient (b c : ℕ → B) (u : ℕ → Bˣ) (n : ℕ) : B :=
  ↑(u n)⁻¹ * (c n - exteriorProduct (fun i => if i < n then exteriorQuotient b c u i else 0) b n)
termination_by n

private theorem exteriorProduct_quotient [IsAddTorsionFree B] (b c : ℕ → B)
    (u : ℕ → Bˣ) (hu : ∀ n, (u n : B) = newtonValue b n) :
    exteriorProduct (exteriorQuotient b c u) b = c := by
  funext n
  have hprod := exteriorProduct_sub (a := exteriorQuotient b c u)
    (c := fun i => if i < n then exteriorQuotient b c u i else 0) b n
    (fun i hi => by simp only [hi, ite_true])
  simp only [lt_irrefl, ite_false, sub_zero, ← hu] at hprod
  rw [exteriorQuotient, mul_comm _ ((u n : B)), ← mul_assoc, Units.mul_inv, one_mul] at hprod
  exact sub_left_inj.mp hprod

end

section
private def withConstantOne {B : Type*} [One B] (a : ℕ → B) : ℕ → B
  | 0 => 1
  | n + 1 => a n

private def exteriorSumPoly (n : ℕ) : MvPolynomial (ℕ ⊕ ℕ) ℤ :=
  ∑ p ∈ Finset.antidiagonal (n + 1),
    withConstantOne (fun i => X (.inl i)) p.1 * withConstantOne (fun j => X (.inr j)) p.2

private theorem eval_exteriorSumPoly {B : Type*} [CommRing B] (a b : ℕ → B) (n : ℕ) :
    aeval (Sum.elim a b) (exteriorSumPoly n) =
      ∑ p ∈ Finset.antidiagonal (n + 1), withConstantOne a p.1 * withConstantOne b p.2 := by
  rw [exteriorSumPoly, map_sum]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  cases i <;> cases j <;> simp only [withConstantOne, map_mul, map_one, aeval_X,
    Sum.elim_inl, Sum.elim_inr]

private theorem eval_exteriorSumPoly_esymm {B : Type*} [CommRing B]
    (s t : Multiset B) (n : ℕ) :
    aeval (Sum.elim (fun i => s.esymm (i + 1)) (fun j => t.esymm (j + 1))) (exteriorSumPoly n) =
      (s + t).esymm (n + 1) := by
  rw [eval_exteriorSumPoly, Multiset.esymm_add]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  cases i <;> cases j <;> simp only [withConstantOne, Multiset.esymm_zero]

private theorem newtonValue_sum {B : Type*} [CommRing B] (a b : ℕ → B) (n : ℕ) :
    newtonValue (fun i => ∑ p ∈ Finset.antidiagonal (i + 1),
      withConstantOne a p.1 * withConstantOne b p.2) n = newtonValue a n + newtonValue b n := by
  have hpoly : aeval exteriorSumPoly (lambdaAdamsPoly (n + 1)) =
      rename Sum.inl (lambdaAdamsPoly (n + 1)) + rename Sum.inr (lambdaAdamsPoly (n + 1)) := by
    apply eq_of_forall_aeval_multiset_esymm_sumElim
    intro D _ s t
    rw [comp_aeval_apply, map_add, aeval_rename, aeval_rename]
    simp only [eval_exteriorSumPoly_esymm, Sum.elim_comp_inl, Sum.elim_comp_inr,
      aeval_lambdaAdamsPoly (Nat.succ_ne_zero n), Multiset.map_add, Multiset.sum_add]
  simpa only [newtonValue, comp_aeval_apply, eval_exteriorSumPoly, map_add, aeval_rename,
    Sum.elim_comp_inl, Sum.elim_comp_inr] using congrArg (aeval (Sum.elim a b)) hpoly

private theorem preLambdaOfNewton {B : Type*} [CommRing B] [IsAddTorsionFree B]
    (ψ : ℕ → B →+* B) (hone : ψ 1 = RingHom.id B)
    (hseq : ∀ z : B, ∃ v : ℕ → B, ∀ n, newtonValue v n = ψ (n + 1) z) :
    ∃ Λ : PreLambdaStructure B, ∀ n, n ≠ 0 → ∀ z, Λ.adams n z = ψ n z := by
  let v (z : B) := (hseq z).choose
  have hv (z : B) (n : ℕ) : newtonValue (v z) n = ψ (n + 1) z := (hseq z).choose_spec n
  let Λ : PreLambdaStructure B :=
    { lambda := fun n z => withConstantOne (v z) n
      lambda_zero := fun _ => rfl
      lambda_one := fun z => by
        show v z 0 = z
        simpa only [newtonValue, Nat.zero_add, lambdaAdamsPoly_one, aeval_X,
          hone, RingHom.id_apply] using hv z 0
      lambda_add := fun n x y => by
        cases n with
        | zero => simp only [withConstantOne, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            mul_one]
        | succ n =>
          refine exterior_eq_before (a := v (x + y)) (b := fun j =>
            ∑ p ∈ Finset.antidiagonal (j + 1), withConstantOne (v x) p.1 *
              withConstantOne (v y) p.2) n ?_
          intro i _
          rw [newtonValue_sum, hv, hv, hv, map_add] }
  refine ⟨Λ, fun n hn z => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Λ.adams_eq_aeval_lambdaAdamsPoly]
  exact hv z n
end

section
variable {B D : Type*} [CommRing B] [CommRing D]

private theorem newtonValue_map (f : B →+* D) (v : ℕ → B) (n : ℕ) :
    newtonValue (fun i => f (v i)) n = f (newtonValue v n) := by
  exact (comp_aeval_apply v f.toIntAlgHom (lambdaAdamsPoly (n + 1))).symm

private theorem lambda_map_of_adams [IsAddTorsionFree D] (Λ : PreLambdaStructure B)
    (Λ' : PreLambdaStructure D) (f : B →+* D)
    (hf : ∀ n, n ≠ 0 → ∀ x, Λ'.adams n (f x) = f (Λ.adams n x)) (j : ℕ) (x : B) :
    Λ'.lambda j (f x) = f (Λ.lambda j x) := by
  cases j with
  | zero => rw [Λ'.lambda_zero, Λ.lambda_zero, map_one]
  | succ j =>
    apply exterior_eq_before (a := fun i => Λ'.lambda (i + 1) (f x))
      (b := fun i => f (Λ.lambda (i + 1) x))
    intro n _
    rw [newtonValue_map, newtonValue, newtonValue, ← Λ'.adams_eq_aeval_lambdaAdamsPoly,
      ← Λ.adams_eq_aeval_lambdaAdamsPoly, hf _ (Nat.succ_ne_zero n)]
end

section
variable {B D : Type*} [CommRing B] [CommRing D] [Algebra B D] [IsAddTorsionFree D]
  (M : Submonoid B) [IsLocalization M D]
  (Λ : PreLambdaStructure B)

private def localizationAdams (hΛ : Λ.IsSpecial)
    (hunit : ∀ n (hn : n ≠ 0) (s : M),
      IsUnit (algebraMap B D (hΛ.adamsRingHom hn s))) (n : ℕ) : D →+* D :=
  if hn : n ≠ 0 then
    IsLocalization.lift (g := (algebraMap B D).comp (hΛ.adamsRingHom hn)) (hunit n hn)
  else RingHom.id D

private theorem localizationAdams_numerator (hΛ : Λ.IsSpecial)
    (hunit : ∀ n (hn : n ≠ 0) (s : M),
      IsUnit (algebraMap B D (hΛ.adamsRingHom hn s))) {n : ℕ} (hn : n ≠ 0) (x : B) :
    localizationAdams M Λ hΛ hunit n (algebraMap B D x) =
      algebraMap B D (Λ.adams n x) := by
  rw [localizationAdams, dite_eq_left hn, IsLocalization.lift_eq]
  exact congrArg (algebraMap B D) (congrFun (hΛ.coe_adamsRingHom hn) x)

private theorem localization_newtonValue (hΛ : Λ.IsSpecial)
    (hunit : ∀ n (hn : n ≠ 0) (s : M),
      IsUnit (algebraMap B D (hΛ.adamsRingHom hn s))) (z : D) :
    ∃ v : ℕ → D, ∀ n, newtonValue v n = localizationAdams M Λ hΛ hunit (n + 1) z := by
  let ψ := localizationAdams M Λ hΛ hunit
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M z
  let v (x : B) (i : ℕ) := algebraMap B D (Λ.lambda (i + 1) x)
  have hv (x : B) (n : ℕ) : newtonValue (v x) n = ψ (n + 1) (algebraMap B D x) := by
    rw [show v x = fun i => algebraMap B D (Λ.lambda (i + 1) x) from rfl, newtonValue_map,
      newtonValue, ← Λ.adams_eq_aeval_lambdaAdamsPoly, localizationAdams_numerator M Λ hΛ hunit
        (Nat.succ_ne_zero n)]
  let u (n : ℕ) := (hunit (n + 1) (Nat.succ_ne_zero n) s).unit
  have hu (n : ℕ) : (u n : D) = newtonValue (v s) n := by
    rw [hv, localizationAdams_numerator M Λ hΛ hunit (Nat.succ_ne_zero n)]
    exact ((hunit (n + 1) (Nat.succ_ne_zero n) s).unit_spec).trans
      (congrArg (algebraMap B D) (congrFun (hΛ.coe_adamsRingHom (Nat.succ_ne_zero n)) s))
  refine ⟨exteriorQuotient (v s) (v a) u, fun n => ?_⟩
  apply (u n).isUnit.mul_right_cancel
  rw [hu, ← newtonValue_exteriorProduct, exteriorProduct_quotient (v s) (v a) u hu,
    hv, hv, ← map_mul, hs]

private theorem existsUnique_localizationLambda (hΛ : Λ.IsSpecial)
    (hunit : ∀ n (hn : n ≠ 0) (s : M),
      IsUnit (algebraMap B D (hΛ.adamsRingHom hn s))) :
    ∃! Ξ : PreLambdaStructure D, Ξ.IsSpecial ∧
      ∀ j x, Ξ.lambda j (algebraMap B D x) = algebraMap B D (Λ.lambda j x) := by
  let ψ := localizationAdams M Λ hΛ hunit
  have hnum {n : ℕ} (hn : n ≠ 0) (x : B) :
      ψ n (algebraMap B D x) = algebraMap B D (Λ.adams n x) :=
    localizationAdams_numerator M Λ hΛ hunit hn x
  have hone : ψ 1 = RingHom.id D := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hnum one_ne_zero, Λ.adams_one, AddMonoidHom.id_apply,
      RingHom.id_apply]
  obtain ⟨Ξ, hΞ⟩ := preLambdaOfNewton ψ hone (localization_newtonValue M Λ hΛ hunit)
  have hcomp (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) : (ψ n).comp (ψ m) = ψ (n * m) := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hnum hn, hnum hm, hnum (mul_ne_zero hn hm), hΛ.adams_adams]
  have hline : Ξ.IsLine 1 := isLine_of_adams_eq_pow Ξ fun n hn => by
    rw [hΞ n hn, map_one, one_pow]
  refine ⟨Ξ, ⟨special_of_adams Ξ hline ψ hΞ fun n m hn hm z =>
    RingHom.congr_fun (hcomp n m hn hm) z,
    lambda_map_of_adams Λ Ξ (algebraMap B D) (fun n hn x => (hΞ n hn _).trans (hnum hn x))⟩, ?_⟩
  intro Ξ' hΞ'
  let f : PreLambdaHom Λ Ξ' :=
    { toRingHom := algebraMap B D
      map_lambda' := fun j x => (hΞ'.2 j x).symm }
  have hψ (n : ℕ) (hn : n ≠ 0) : hΞ'.1.adamsRingHom hn = ψ n := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hΞ'.1.coe_adamsRingHom hn, hnum hn]
    exact (f.map_adams n x).symm
  ext j z
  exact lambda_map_of_adams Ξ Ξ' (RingHom.id D) (fun n hn y => by
    rw [RingHom.id_apply, RingHom.id_apply, hΞ n hn, ← hψ n hn, hΞ'.1.coe_adamsRingHom]) j z

end
end

section
private theorem powerDenoms_adams_mem {n : ℕ} (hn : n ≠ 0) {s : A}
    (hs : s ∈ powerDenoms A) : U.special.adamsRingHom hn s ∈ powerDenoms A := by
  let ψ := U.special.adamsRingHom hn
  refine Submonoid.closure_induction (motive := fun x _ => ψ x ∈ powerDenoms A)
    ?_ ?_ ?_ hs
  · rintro _ ⟨j, rfl⟩
    have hg : ψ (algebraMap S A (Polynomial.X ^ (j + 1) - 1)) =
        algebraMap S A (Polynomial.X ^ ((j + 1) * n) - 1) := by
      simp only [map_sub, map_one, map_pow]
      have hq : ψ (algebraMap S A Polynomial.X) = (algebraMap S A Polynomial.X) ^ n :=
        (congrFun (U.special.coe_adamsRingHom hn) _).trans (U.adams_q n hn)
      rw [hq, ← pow_mul, Nat.mul_comm n]
    rw [hg]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero j) hn)
    exact Submonoid.subset_closure ⟨k, by rw [hk]⟩
  · rw [map_one]
    exact (powerDenoms A).one_mem
  · intro x y _ _ hx hy
    rw [map_mul]
    exact (powerDenoms A).mul_mem hx hy
end

/-- Paper: Complete Lemma A.2.3.5, p. 462. There is a unique special λ-structure on L′
commuting with the localization map in every exterior degree. -/
theorem existsUnique_powerLambda : ∃! Λ : PreLambdaStructure L', Λ.IsSpecial ∧
    ∀ j x, Λ.lambda j (algebraMap A L' x) = algebraMap A L' (U.lambda.lambda j x) := by
  let : Module.Flat S A := U.flat
  let : IsAddTorsionFree L' := addTorsionFree_of_flat L'
  exact existsUnique_localizationLambda (powerDenoms A) U.lambda U.special fun _ hn s =>
    IsLocalization.map_units (M := powerDenoms A) L'
      ⟨U.special.adamsRingHom hn s, U.powerDenoms_adams_mem hn s.property⟩

/-- Paper: Complete Lemma A.2.3.5, p. 462. The unique extension of the exterior operations. -/
def powerLambda : PreLambdaStructure L' := U.existsUnique_powerLambda.exists.choose

/-- Paper: Complete Lemma A.2.3.5, p. 462. The chosen operations on L′ extend the original ones. -/
theorem powerLambda_spec : U.powerLambda.IsSpecial ∧
    ∀ j x, U.powerLambda.lambda j (algebraMap A L' x) = algebraMap A L' (U.lambda.lambda j x) := by
  exact U.existsUnique_powerLambda.exists.choose_spec

/-- Paper: Complete Lemma A.2.3.5, p. 462. At each prime the pth Adams operation on L′
is a Frobenius lift extending the canonical ambient δ-ring Frobenius. -/
theorem localized_frobenius (p : Nat.Primes) :
    letI instPrimeFactADI : Fact p.val.Prime := ⟨p.property⟩
    letI instAmbientDeltaADI := U.toAmbient.deltaRing p
    ∃ D : DeltaRing p.val L',
      letI instLocalizedDeltaADI := D
      (∀ z : L', DeltaRing.frobenius p.val L' z = U.powerLambda.adams p.val z) ∧
      DeltaRing.IsDeltaMap p.val (algebraMap A L') := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : DeltaRing p.val A := U.toAmbient.deltaRing p
  let : Module.Flat S A := U.flat
  have hp : IsRegular (p.val : L') := by
    simpa only [map_natCast] using regular_algebraMap_of_flat L'
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero) : IsRegular (p.val : S))
  let ψ := U.powerLambda_spec.1.adamsRingHom p.property.ne_zero
  have hψ_apply (z : L') : ψ z = U.powerLambda.adams p.val z :=
    congrFun (U.powerLambda_spec.1.coe_adamsRingHom p.property.ne_zero) z
  have hψ : DeltaRing.IsFrobeniusLift p.val ψ :=
    ⟨fun z => hψ_apply z ▸ U.powerLambda.natCast_dvd_adams_sub_pow p.property z⟩
  let D := DeltaRing.ofFrobeniusLift hp ψ hψ
  let : DeltaRing p.val L' := D
  have heq : DeltaRing.frobenius p.val L' = ψ :=
    DeltaRing.frobenius_ofFrobeniusLift hp ψ hψ
  let f : PreLambdaHom U.lambda U.powerLambda :=
    { toRingHom := algebraMap A L'
      map_lambda' := fun n x => (U.powerLambda_spec.2 n x).symm }
  refine ⟨D, fun z => (RingHom.congr_fun heq z).trans (hψ_apply z), ?_⟩
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius hp (algebraMap A L')).mpr
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, heq, hψ_apply, U.toAmbient.frobenius_deltaRing p]
  exact f.map_adams _ x

/-- Paper: Complete Lemma A.2.3.5, p. 462. The exponential of the Adams series (A.2.3.4)
has integral coefficients in L′ and its value at −z inverts the total exterior series. -/
theorem integral_adams_series (a : L') :
    ∃ G : PowerSeries L', PowerSeries.rescale (-1 : L') G * U.powerLambda.totalSeries a = 1 ∧
      ∀ (T : Type*) [CommRing T] [Algebra ℚ T] (f : L' →+* T),
        let logG : PowerSeries T := PowerSeries.mk fun
          | 0 => 0
          | j + 1 => ((j + 1 : ℚ)⁻¹) • f (U.powerLambda.adams (j + 1) a)
        PowerSeries.map f G = PowerSeries.subst logG (PowerSeries.exp ℚ) := by
  let Λ := U.powerLambda
  let G := PowerSeries.rescale (-1 : L') (Λ.totalSeries (-a))
  refine ⟨G, ?_, ?_⟩
  · rw [show PowerSeries.rescale (-1 : L') G =
      PowerSeries.rescale (-1 : L') (PowerSeries.rescale (-1 : L') (Λ.totalSeries (-a))) from rfl,
      PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one,
      RingHom.id_apply, Λ.totalSeries_neg_mul]
  have hneg : Λ.adamsSeries (-a) = -Λ.adamsSeries a := by
    ext n
    simp only [Λ.coeff_adamsSeries, map_neg]
  have hdiff : PowerSeries.X * PowerSeries.derivative G = G * Λ.adamsSeries a := by
    have hf := Λ.rescale_totalSeries_mul_adamsSeries (-a)
    rw [hneg, mul_neg, neg_inj] at hf
    exact hf.symm
  intro T _ _ f logG
  have hconst : PowerSeries.constantCoeff logG = 0 := by
    simp only [logG, PowerSeries.constantCoeff_mk]
  have hlog : PowerSeries.X * PowerSeries.derivative logG = PowerSeries.map f (Λ.adamsSeries a) := by
    ext n
    rw [PowerSeries.coeff_X_mul_derivative, PowerSeries.coeff_map, Λ.coeff_adamsSeries]
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, Λ.adams_zero, AddMonoidHom.zero_apply, map_zero]
    | succ n =>
      simp only [logG, PowerSeries.coeff_mk, Algebra.smul_def]
      rw [← mul_assoc, ← map_natCast (algebraMap ℚ T), ← map_mul, ← Nat.cast_succ,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℚ) ≠ 0),
        map_one, one_mul]
  apply PowerSeries.eq_subst_exp_of_derivative_eq_mul (A := ℚ) hconst
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [G, PowerSeries.constantCoeff_rescale, Λ.constantCoeff_totalSeries, map_one]
  · apply PowerSeries.X_mul_injective
    change PowerSeries.X * PowerSeries.derivative (PowerSeries.map f G) =
      PowerSeries.X * (PowerSeries.derivative logG * PowerSeries.map f G)
    rw [← mul_assoc, hlog, mul_comm (PowerSeries.map f (Λ.adamsSeries a))]
    simpa only [map_mul, PowerSeries.map_X, ← PowerSeries.derivative_map] using
      congrArg (PowerSeries.map f) hdiff

/-- Paper: Complete Definition A.2.3.3, p. 461. Compute hᵏλᵏ(z/h) in L′, where h has an actual inverse. -/
@[expose] def powerInL' (k : ℕ) (z : L) : L' :=
  algebraMap A L' hA ^ k * U.powerLambda.lambda k
    (toPowerLocalization A z * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩)

section
open MvPolynomial PreLambdaStructure

private theorem newtonValue_scale {B : Type*} [CommRing B] (q : B) (v : ℕ → B) (n : ℕ) :
    newtonValue (fun i => q ^ (i + 1) * v i) n = q ^ (n + 1) * newtonValue v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp only [newtonValue, lambdaAdamsPoly_eq_sum (n + 1), map_add, map_sum, map_mul, map_pow,
      map_neg, map_one, map_natCast, aeval_X, Nat.add_sub_cancel]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      have hi₃ : n + 1 - i - 1 + 1 = n + 1 - i := by omega
      have h := ih (n + 1 - i - 1) (by omega)
      simp only [newtonValue, hi₃] at h
      rw [h, Nat.sub_add_cancel hi₁]
      have hpow : q ^ (n + 1) = q ^ i * q ^ (n + 1 - i) := by
        rw [← pow_add, show i + (n + 1 - i) = n + 1 by omega]
      rw [hpow]
      ring
    · ring

private theorem lambda_mul_line {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {Λ : PreLambdaStructure B} (hΛ : Λ.IsSpecial) {q : B} (hq : Λ.IsLine q) (x : B)
    (n : ℕ) : Λ.lambda n (q * x) = q ^ n * Λ.lambda n x := by
  cases n with
  | zero => simp only [Λ.lambda_zero, pow_zero, one_mul]
  | succ n =>
    refine exterior_eq_before (a := fun i => Λ.lambda (i + 1) (q * x))
      (b := fun i => q ^ (i + 1) * Λ.lambda (i + 1) x) n fun i _ => ?_
    rw [newtonValue_scale, newtonValue, newtonValue, ← Λ.adams_eq_aeval_lambdaAdamsPoly,
      ← Λ.adams_eq_aeval_lambdaAdamsPoly, hΛ.adams_mul, hq.adams_eq_pow (Nat.succ_ne_zero i)]

private theorem exterior_coeff_rec {B : Type*} [CommRing B] [IsAddTorsionFree B]
    {Λ : PreLambdaStructure B} (hΛ : Λ.IsSpecial) {q x b : B} (hq : Λ.IsLine q)
    (hqb : q * b = x + b) (k : ℕ) :
    (q ^ k - 1) * Λ.lambda k b =
      ∑ j ∈ Finset.Icc 1 k, Λ.lambda j x * Λ.lambda (k - j) b := by
  let term (j : ℕ) := Λ.lambda j x * Λ.lambda (k - j) b
  have hsplit := Finset.sum_Ico_consecutive term (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le k))
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range, Finset.sum_range_one] at hsplit
  simp only [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc] at hsplit
  have hx := Λ.lambda_add k x b
  rw [← hqb, lambda_mul_line hΛ hq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hx
  change q ^ k * Λ.lambda k b = ∑ j ∈ Finset.range (k + 1), term j at hx
  rw [← hsplit] at hx
  simp only [term, Λ.lambda_zero, Nat.sub_zero, one_mul] at hx
  rw [sub_mul, one_mul, hx, add_sub_cancel_left]
end

section
private theorem scalarDenoms_adams_unit {n : ℕ} (hn : n ≠ 0) (s : scalarDenoms A) :
    IsUnit (ι (U.special.adamsRingHom hn s)) := by
  let ψ := U.special.adamsRingHom hn
  have hq : ψ (algebraMap S A Polynomial.X) = (algebraMap S A Polynomial.X) ^ n :=
    (congrFun (U.special.coe_adamsRingHom hn) _).trans (U.adams_q n hn)
  have hg (m : ℕ) :
      ψ (algebraMap S A (qInt m)) * algebraMap S A (qInt n) = algebraMap S A (qInt (n * m)) := by
    simp only [qInt_eq_sum, map_sum, map_pow, hq]
    rw [geom_sum_range_mul, mul_comm]
  obtain ⟨s, hs⟩ := s
  refine Submonoid.closure_induction (motive := fun x _ => IsUnit (ι (ψ x))) ?_ ?_ ?_ hs
  · rintro _ ⟨m, rfl⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero hn (Nat.succ_ne_zero m))
    have hu := IsLocalization.map_units (M := scalarDenoms A) L
      ⟨algebraMap S A (qInt (j + 1)), Submonoid.subset_closure (Set.mem_range_self j)⟩
    change IsUnit (ι (algebraMap S A (qInt (j + 1)))) at hu
    change n * (m + 1) = j + 1 at hj
    rw [← hj, ← hg, map_mul] at hu
    exact (IsUnit.mul_iff.mp hu).1
  · rw [map_one, map_one]
    exact isUnit_one
  · intro x y _ _ hx hy
    rw [map_mul, map_mul]
    exact hx.mul hy

private theorem powerInL'_rec (z : L) {k : ℕ} (hk : 0 < k) :
    algebraMap A L' (algebraMap S A (qInt k)) * U.powerInL' k z =
      ∑ j ∈ Finset.Icc 1 k, (algebraMap A L' hA ^ (j - 1) *
        U.powerLambda.lambda j (toPowerLocalization A z)) * U.powerInL' (k - j) z := by
  let H := algebraMap A L' hA
  let q := algebraMap A L' (algebraMap S A Polynomial.X)
  let x := toPowerLocalization A z
  let b := x * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩
  let Λ := U.powerLambda
  let : Module.Flat S A := U.flat
  let : IsAddTorsionFree L' := addTorsionFree_of_flat L'
  have hqLine : Λ.IsLine q := (PreLambdaStructure.isLine_iff _).mpr fun j hj => by
    rw [show Λ.lambda j q = U.powerLambda.lambda j (algebraMap A L' (algebraMap S A Polynomial.X))
      from rfl, U.powerLambda_spec.2, U.isLine_q.lambda_eq_zero hj, map_zero]
  have hHb : H * b = x := by
    have hinv := IsLocalization.mk'_spec' L' (1 : A)
      (⟨hA, h_mem_powerDenoms A⟩ : powerDenoms A)
    change H * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩ =
      algebraMap A L' 1 at hinv
    rw [show b = x * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩ from rfl,
      mul_left_comm, hinv, map_one, mul_one]
  have hqH : q = H + 1 := by
    simp only [H, q, h, map_sub, map_one, sub_add_cancel]
  have hqb : q * b = x + b := by rw [hqH, add_mul, hHb, one_mul]
  have hgeom : algebraMap A L' (algebraMap S A (qInt k)) * H = q ^ k - 1 := by
    simpa only [map_mul, map_sub, map_pow, map_one, RingHom.comp_apply, H, q] using
      congrArg ((algebraMap A L').comp (algebraMap S A)) (qInt_mul_h k)
  have hcoef := exterior_coeff_rec U.powerLambda_spec.1 hqLine hqb k
  change algebraMap A L' (algebraMap S A (qInt k)) * (H ^ k * Λ.lambda k b) = _
  calc
    _ = H ^ (k - 1) * ((q ^ k - 1) * Λ.lambda k b) := by
      have hpow : H ^ k = H ^ (k - 1) * H := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
      rw [← hgeom, hpow]
      ring
    _ = _ := by
      rw [hcoef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      change H ^ (k - 1) * (Λ.lambda j x * Λ.lambda (k - j) b) =
        (H ^ (j - 1) * Λ.lambda j x) * (H ^ (k - j) * Λ.lambda (k - j) b)
      rw [show k - 1 = j - 1 + (k - j) by omega, pow_add]
      ring
end

section
private theorem powerLambda_preserves_scalar_range (j : ℕ) (z : L) :
    U.powerLambda.lambda j (toPowerLocalization A z) ∈ (toPowerLocalization A).range := by
  let : Module.Flat S A := U.flat
  let : IsAddTorsionFree L := addTorsionFree_of_flat L
  let : IsAddTorsionFree L' := addTorsionFree_of_flat L'
  obtain ⟨Ξ, ⟨hΞ, hmap⟩, _⟩ := existsUnique_localizationLambda (scalarDenoms A) U.lambda
    U.special (fun _ hn s => U.scalarDenoms_adams_unit hn s)
  let f : PreLambdaHom U.lambda Ξ :=
    { toRingHom := ι, map_lambda' := fun n x => (hmap n x).symm }
  let g : PreLambdaHom U.lambda U.powerLambda :=
    { toRingHom := algebraMap A L', map_lambda' := fun n x => (U.powerLambda_spec.2 n x).symm }
  have hcomm (n : ℕ) (hn : n ≠ 0) :
      (U.powerLambda_spec.1.adamsRingHom hn).comp (toPowerLocalization A) =
        (toPowerLocalization A).comp (hΞ.adamsRingHom hn) := by
    apply IsLocalization.ringHom_ext (scalarDenoms A)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, U.powerLambda_spec.1.coe_adamsRingHom, hΞ.coe_adamsRingHom,
      toPowerLocalization_numerator]
    exact (g.map_adams n x).symm.trans
      ((toPowerLocalization_numerator A (U.lambda.adams n x)).symm.trans
        (congrArg (toPowerLocalization A) (f.map_adams n x)))
  refine ⟨Ξ.lambda j z, (lambda_map_of_adams Ξ U.powerLambda (toPowerLocalization A) ?_ j z).symm⟩
  intro n hn y
  simpa only [RingHom.comp_apply, U.powerLambda_spec.1.coe_adamsRingHom, hΞ.coe_adamsRingHom] using
    RingHom.congr_fun (hcomm n hn) y
end

/-- Paper: Complete Lemma A.2.3.6, p. 462. The corrected power has a unique representative
in L. Proposition 2.3.11 applies the same recursion to an input already in L. -/
theorem existsUnique_power (k : ℕ) (z : L) :
    ∃! w : L, toPowerLocalization A w = U.powerInL' k z := by
  let F := toPowerLocalization A
  have himage (k : ℕ) : U.powerInL' k z ∈ F.range := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k = 0
      · subst k
        simp only [powerInL', pow_zero, U.powerLambda.lambda_zero, one_mul]
        exact F.range.one_mem
      have hu : IsUnit (ι (algebraMap S A (qInt k))) := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        exact IsLocalization.map_units (M := scalarDenoms A) L
          ⟨algebraMap S A (qInt (i + 1)), Submonoid.subset_closure (Set.mem_range_self i)⟩
      have hH : algebraMap A L' hA ∈ F.range :=
        ⟨ι hA, toPowerLocalization_numerator A hA⟩
      have hmul : F (ι (algebraMap S A (qInt k))) * U.powerInL' k z ∈ F.range := by
        rw [show F (ι (algebraMap S A (qInt k))) = algebraMap A L' (algebraMap S A (qInt k))
          from toPowerLocalization_numerator A _, U.powerInL'_rec z (Nat.pos_of_ne_zero hk)]
        refine F.range.sum_mem fun j hj => F.range.mul_mem
          (F.range.mul_mem (F.range.pow_mem hH _) (U.powerLambda_preserves_scalar_range j z))
          (ih (k - j) (by have := (Finset.mem_Icc.mp hj).1; omega))
      have hcancel : F (↑hu.unit⁻¹) * F (ι (algebraMap S A (qInt k))) = 1 := by
        rw [← map_mul]
        calc
          _ = F ((↑hu.unit⁻¹ : L) * ↑hu.unit) :=
            congrArg (fun t : L => F ((↑hu.unit⁻¹ : L) * t)) hu.unit_spec.symm
          _ = 1 := by rw [Units.inv_mul, map_one]
      have hm := F.range.mul_mem (show F (↑hu.unit⁻¹) ∈ F.range from ⟨_, rfl⟩) hmul
      rwa [← mul_assoc, hcancel, one_mul] at hm
  obtain ⟨w, hw⟩ := himage k
  exact ⟨w, hw, fun v hv => U.localization_injective (hv.trans hw.symm)⟩

/-- Paper: Complete Definition A.2.3.3, p. 461. The actual corrected power in L. Its
input may itself be a corrected power as in (2.3.11). -/
def power (k : ℕ) (z : L) : L := (U.existsUnique_power k z).exists.choose

/-- Paper: Complete Lemma A.2.3.6, p. 462. The image of the chosen representative is the exterior formula. -/
theorem power_spec (k : ℕ) (z : L) : toPowerLocalization A (U.power k z) = U.powerInL' k z := by
  exact (U.existsUnique_power k z).exists.choose_spec

/-- Paper: Complete Definition A.2.3.3, p. 461. The zeroth corrected power is one. -/
theorem power_zero (z : L) : U.power 0 z = 1 := by
  apply U.localization_injective
  simp only [U.power_spec, powerInL', pow_zero, U.powerLambda.lambda_zero, one_mul, map_one]

/-- Paper: Complete Definition A.2.3.3, p. 461. The first corrected power is its argument. -/
theorem power_one (z : L) : U.power 1 z = z := by
  apply U.localization_injective
  rw [U.power_spec, powerInL', pow_one, U.powerLambda.lambda_one, mul_left_comm]
  have hi := IsLocalization.mk'_spec' L' (1 : A) (⟨hA, h_mem_powerDenoms A⟩ : powerDenoms A)
  rw [show algebraMap A L' hA * IsLocalization.mk' L' 1 ⟨hA, h_mem_powerDenoms A⟩ =
    algebraMap A L' 1 from hi, map_one, mul_one]

/-- Paper: Complete Lemma A.2.3.6, p. 462. The integral recursion for positive k. -/
theorem power_rec (x : A) (_hx : x ∈ RingHom.ker U.ε.toRingHom) {k : ℕ} (_hk : 0 < k) :
    ι (algebraMap S A (qInt k)) * U.power k (ι x) =
      ∑ j ∈ Finset.Icc 1 k, ι (hA ^ (j - 1) * U.lambda.lambda j x) * U.power (k - j) (ι x) := by
  apply U.localization_injective
  simp only [map_mul, map_pow, map_sum, U.power_spec, toPowerLocalization_numerator]
  simpa only [toPowerLocalization_numerator, U.powerLambda_spec.2] using
    U.powerInL'_rec (ι x) _hk

/-- Paper: Complete Definition A.2.3.3, p. 461. One factor for each entry of the chosen list. -/
@[expose] def mixed (n : Fin U.arity → ℕ) : L := ∏ i, U.power (n i) (ι (U.equation i))

/-- Paper: Complete Definition A.2.3.3, p. 461. The A-linear span inside L. -/
@[expose] def mixedSpan : Submodule A L := Submodule.span A (Set.range U.mixed)

/-- Paper: Complete Definition A.2.3.3, p. 461. The all-zero multi-index contributes one,
including when the ordered list is empty. -/
theorem mixed_zero : U.mixed (fun _ ↦ 0) = 1 := by
  simp only [mixed, U.power_zero, Finset.prod_const_one]

section
include U in
private theorem regular_h_localization : IsRegular (ι hA) := by
  let : Module.Flat S A := U.flat
  rw [← IsScalarTower.algebraMap_apply S A L]
  apply regular_algebraMap_of_flat L (IsRegular.of_ne_zero ?_)
  simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
end

/-- Paper: Complete Lemma A.2.3.7, p. 463. Multiplication by h on the mixed span is injective. -/
theorem regular_span : IsSMulRegular U.mixedSpan hA := by
  intro x y hxy
  apply Subtype.ext
  apply U.regular_h_localization.left
  simpa only [Submodule.coe_smul, Algebra.smul_def] using
    congrArg ((↑) : U.mixedSpan → L) hxy

/-- Paper: Complete Lemma A.2.3.7, p. 463. Regularity persists for the intrinsic h-adic completion. -/
theorem regular_completedSpan : IsSMulRegular (AdicCompletion (hIdeal A) U.mixedSpan) hA := by
  rw [hIdeal]
  exact U.regular_span.adicCompletion

/-- Paper: Complete Lemma A.2.3.7, p. 463. Regularity on the closure of the span in the
ambient h-adic completion, equipped with the topology defined by powers of h. -/
theorem regular_closedSpan :
    let J := Ideal.span {ι hA}
    let H := AdicCompletion J L
    let τ := (Ideal.span {algebraMap L H (ι hA)}).adicTopology
    let Z := @closure H τ (algebraMap L H '' (U.mixedSpan : Set L))
    Set.InjOn (fun x : H ↦ algebraMap L H (ι hA) * x) Z := by
  exact U.regular_h_localization.adicCompletion.left.injOn

-- TODO(later): needs §3.1 for identification of intrinsic completion and closure
-- in the graph presentation, and §3.3 for the two-completion special fibre.

end Presentation
end Masullo.ADI
