module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.LambdaRing.Special
public import TauCeti.RingTheory.DeltaRing.Free
public import TauCeti.RingTheory.DeltaRing.Quotient
public import TauCeti.Algebra.Ring.QInteger
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import Masullo.PartI.Chapter1.Envelopes.PrimeAdjunction_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §2.1. Presentations and the single-prime adjunction. -/

public section
noncomputable section
namespace Masullo.ADII

open TauCeti CategoryTheory
open scoped TensorProduct
local notation "S" => Polynomial ℤ

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The parameter of the completion is q − 1. -/
@[expose] def h : S := Polynomial.X - 1

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The asymmetric q-integer at the polynomial variable. -/
def qInt (m : ℕ) : S := QCrys.qInteger Polynomial.X m

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The product of the first m asymmetric q-integers. -/
def d (m : ℕ) : S := qFactorial Polynomial.X m

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The empty product is one. -/
theorem d_zero : d 0 = 1 := qFactorial_zero _

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The finite geometric sum specifying the q-integer. -/
theorem qInt_eq_sum (m : ℕ) : qInt m = ∑ i ∈ Finset.range m, Polynomial.X ^ i :=
  QCrys.qInteger_eq_sum _ _

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The factors of the denominator start at one. -/
theorem d_eq_prod (m : ℕ) : d m = ∏ i ∈ Finset.range m, qInt (i+1) :=
  QCrys.qFactorial_eq_prod_range_qInteger _ _

universe u v
variable (P : Type u) [CommRing P] [Algebra S P]

/-- Paper: Complete Definition I.1.2.1.1, p. 30. Flat Λ-algebra over the toric base. The Adams
operations send the image of q to its powers. This is also the ambient data of §2.2. -/
structure Ambient where
  lambda : PreLambdaStructure P
  special : lambda.IsSpecial
  adams_q : ∀ n : ℕ, n ≠ 0 →
    lambda.adams n (algebraMap S P Polynomial.X) = (algebraMap S P Polynomial.X) ^ n
  flat : Module.Flat S P

/-- Paper: Complete Definition I.1.2.1.1, p. 30. Regularity of the successive equations on the
ambient ring and on each base fibre. Successive multiplication is also injective
on a zero fibre. -/
@[expose] def RelativelyRegular (xs : List P) : Prop :=
  RingTheory.Sequence.IsWeaklyRegular P xs ∧ ∀ t : PrimeSpectrum S,
    RingTheory.Sequence.IsWeaklyRegular (t.asIdeal.Fiber P)
      (xs.map (Algebra.TensorProduct.includeRight (R := S) (A := t.asIdeal.ResidueField)))

variable (R : Type v) [CommRing R] [Algebra S R]

/-- Paper: Complete Definition I.1.2.1.1, p. 30. An ordinary presentation of a smooth algebra
with ind-smooth ambient Λ-algebra. The target carries only its S-algebra structure. -/
structure Presentation extends Ambient P where
  indSmooth : ObjectProperty.ind.{u}
    (fun A : CommAlgCat.{u} S => Algebra.Smooth S A) (CommAlgCat.of S P)
  smooth : Algebra.Smooth S R
  ε : P →ₐ[S] R
  onto : Function.Surjective ε

/-- Paper: Complete Definition I.1.2.1.1, p. 30. An initial subset of ℕ indexes the chosen
equations, allowing the empty set, every finite length, and the whole of ℕ. -/
structure Setup extends Presentation P R where
  indices : Set ℕ
  lower : IsLowerSet indices
  x : indices → P
  generates : Ideal.span (Set.range x) = RingHom.ker ε.toRingHom
  regular : ∀ n (hn : ∀ i : Fin n, i.val ∈ indices),
    RelativelyRegular P (List.ofFn fun i : Fin n => x ⟨i.val, hn i⟩)

variable {P R}

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The presenting ideal is the kernel of ε. -/
@[expose] def Presentation.J (U : Presentation P R) : Ideal P := RingHom.ker U.ε.toRingHom

/-- Paper: Complete Definition I.1.2.1.1, p. 30. Intersecting the kernel with hP gives hJ. -/
theorem ker_inf_h (U : Presentation P R) :
    U.J ⊓ Ideal.span {algebraMap S P h} = Ideal.span {algebraMap S P h} * U.J := by
  let : Algebra.Smooth S R := U.smooth
  have hh : IsRegular h := IsRegular.of_ne_zero (by
    simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ))
  have reg := Module.Flat.isSMulRegular_of_isRegular (M := R) hh
  refine le_antisymm ?_ (le_inf Ideal.mul_le_right Ideal.mul_le_left)
  intro z ⟨hz, hdiv⟩
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hdiv
  apply Ideal.mem_span_singleton_mul.mpr
  refine ⟨y, ?_, rfl⟩
  change U.ε y = 0
  apply reg
  change U.ε (algebraMap S P h * y) = 0 at hz
  simpa only [Algebra.smul_def, map_mul, AlgHom.commutes, mul_zero] using hz

section

open MvPolynomial PreLambdaStructure

-- Newton's recurrence determines each λ-coordinate on an additively torsion-free ring.
private theorem adamsPolynomial_coordinates {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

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
    (hcomp : ∀ n m x, ψ n (ψ m x) = ψ (n * m) x) : L.IsSpecial where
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
              rw [← hcomp, ← hψ l hl, L.adams_eq_aeval_lambdaAdamsPoly]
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
    ψ hψ fun n m x => ?_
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

private theorem pullback_adams_eq_pow {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (L : PreLambdaStructure B) (a : A) (n : ℕ)
    (hpow : L.adams n (e a) = (e a) ^ n) :
    (pullbackLambda e L).adams n a = a ^ n := by
  apply e.injective
  exact ((pullbackLambdaHom e L).map_adams n a).trans (hpow.trans (map_pow e a n).symm)

private theorem toricData {A M : Type*} [CommRing A] [CommMonoid M]
    (e : A ≃+* MonoidAlgebra ℤ M) :
    ∃ L : PreLambdaStructure A, L.IsSpecial ∧
      ∀ (a : A) (m : M), e a = MonoidAlgebra.of ℤ M m →
        ∀ n : ℕ, n ≠ 0 → L.adams n a = a ^ n := by
  let f := pullbackLambdaHom e (lineMonomial M)
  refine ⟨pullbackLambda e _, (lineMonomial_special M).of_injective f e.injective,
    fun a m ha n hn => pullback_adams_eq_pow e _ a n ?_⟩
  exact ha ▸ (isLine_lineMonomial_of m).adams_eq_pow hn

private def mvPolynomialOverBaseEquiv (ι : Type*) :
    MvPolynomial (ι ⊕ PUnit.{1}) ℤ ≃+* MvPolynomial ι S :=
  (MvPolynomial.sumAlgEquiv ℤ ι PUnit.{1}).toRingEquiv.trans
    (MvPolynomial.mapEquiv ι (MvPolynomial.uniqueAlgEquiv ℤ PUnit.{1}).toRingEquiv)

private theorem toricMvPolynomial (ι : Type*) :
    ∃ L : PreLambdaStructure (MvPolynomial ι S), L.IsSpecial ∧
      (∀ n : ℕ, n ≠ 0 → L.adams n (MvPolynomial.C Polynomial.X) =
        (MvPolynomial.C Polynomial.X) ^ n) ∧
      (∀ (i : ι) (n : ℕ), n ≠ 0 → L.adams n (MvPolynomial.X i) = MvPolynomial.X i ^ n) := by
  let e := mvPolynomialOverBaseEquiv ι
  let f := AddMonoidAlgebra.toMultiplicative ℤ ((ι ⊕ PUnit.{1}) →₀ ℕ)
  obtain ⟨L, hL, hpow⟩ := toricData (e.symm.trans f)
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
  refine ⟨L, hL, hpow _ (Multiplicative.ofAdd (Finsupp.single (.inr PUnit.unit) 1)) ?_,
    fun i => hpow _ (Multiplicative.ofAdd (Finsupp.single (.inl i) 1)) ?_⟩
  · rw [← hq, RingEquiv.trans_apply, e.symm_apply_apply, hX]
  · rw [← ht i, RingEquiv.trans_apply, e.symm_apply_apply, hX]

private def polynomialMonoidEquiv : S ≃+* MonoidAlgebra ℤ (Multiplicative ℕ) :=
  AddMonoidAlgebra.toMultiplicative ℤ ℕ

private theorem polynomialMonoidEquiv_X :
    polynomialMonoidEquiv Polynomial.X = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1) := by
  rw [← Polynomial.monomial_one_one_eq_X, ← Polynomial.single_eq_monomial]
  exact AddMonoidAlgebra.toMultiplicative_single (1 : ℕ) (1 : ℤ)

private theorem emptyRegular (A : Type*) [CommRing A] [Algebra S A] :
    RelativelyRegular A [] :=
  ⟨RingTheory.Sequence.IsWeaklyRegular.nil _ _, fun _ => RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩

end

/-- Paper: Complete Definition I.1.2.1.1, p. 30. Joint witness with empty equations and identity augmentation. -/
theorem empty_setup : ∃ U : Setup S S, U.indices = ∅ ∧ U.ε = AlgHom.id S S := by
  obtain ⟨L, hL, hpow⟩ := toricData polynomialMonoidEquiv
  let U : Setup S S :=
    { lambda := L
      special := hL
      adams_q := by
        simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
          hpow _ _ polynomialMonoidEquiv_X
      flat := inferInstance
      smooth := inferInstance
      indSmooth := ObjectProperty.le_ind
        (fun A : CommAlgCat S => Algebra.Smooth S A) _ (inferInstance : Algebra.Smooth S S)
      ε := AlgHom.id S S
      onto := Function.surjective_id
      indices := ∅
      lower := by simp only [isLowerSet_empty]
      x := fun i => i.property.elim
      generates := by
        have he : Set.range (fun i : (∅ : Set ℕ) => (i.property.elim : S)) = ∅ :=
          Set.range_eq_empty _
        rw [he, Ideal.span_empty]
        exact (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id |>.symm
      regular := fun n hn => by
        cases n with
        | zero => simpa only [List.ofFn_zero] using emptyRegular S
        | succ n => exact (hn 0).elim }
  exact ⟨U, rfl, rfl⟩

section

open CategoryTheory.Limits MvPolynomial

private def finitePolynomialInclusion (A : Type*) [CommRing A]
    {t s : Finset ℕ} (h : t ≤ s) : MvPolynomial t A →ₐ[A] MvPolynomial s A :=
  rename fun i => ⟨i.val, h i.property⟩

private def finitePolynomialDiagram (A : Type*) [CommRing A] :
    Finset ℕ ⥤ CommAlgCat A where
  obj t := CommAlgCat.of A (MvPolynomial t A)
  map f := CommAlgCat.ofHom (finitePolynomialInclusion A (leOfHom f))
  map_id t := by
    apply CommAlgCat.hom_ext
    simp only [CommAlgCat.hom_id, CommAlgCat.hom_ofHom]
    apply MvPolynomial.algHom_ext
    intro i
    simp only [finitePolynomialInclusion, rename_X, AlgHom.id_apply]
  map_comp f g := by
    apply CommAlgCat.hom_ext
    simp only [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom, finitePolynomialInclusion,
      rename_comp_rename]
    rfl

private theorem countablePolynomial_indSmooth (A : Type*) [CommRing A] :
    ObjectProperty.ind.{0} (fun B : CommAlgCat A => Algebra.Smooth A B)
      (CommAlgCat.of A (MvPolynomial ℕ A)) := by
  let F := finitePolynomialDiagram A
  let ι : F ⟶ (Functor.const _).obj (CommAlgCat.of A (MvPolynomial ℕ A)) :=
    { app := fun _ => CommAlgCat.ofHom (rename Subtype.val)
      naturality := fun _ _ _ => CommAlgCat.hom_ext (rename_comp_rename _ _) }
  -- Each variable has a canonical image from its singleton stage.
  let extend (c : Cocone F) : MvPolynomial ℕ A →ₐ[A] c.pt :=
    aeval fun i => (c.ι.app {i}).hom (X ⟨i, Finset.mem_singleton_self i⟩)
  have hx (c : Cocone F) (t : Finset ℕ) (i : t) :
      extend c (X i.val) = (c.ι.app t).hom (X i) := by
    let j : ({i.val} : Finset ℕ) ⟶ t := homOfLE (Finset.singleton_subset_iff.mpr i.property)
    have eqn := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (c.w j))
      (X ⟨i.val, Finset.mem_singleton_self i.val⟩)
    calc
      extend c (X i.val) = (c.ι.app {i.val}).hom (X ⟨i.val, Finset.mem_singleton_self _⟩) :=
        aeval_X _ _
      _ = (c.ι.app t).hom ((F.map j).hom (X ⟨i.val, Finset.mem_singleton_self _⟩)) := eqn.symm
      _ = _ := congrArg (fun z => (c.ι.app t).hom z) (rename_X _ _)
  refine ⟨Finset ℕ, inferInstance, inferInstance, ⟨F, ι, ?_⟩, fun t => ?_⟩
  · refine ⟨fun c => CommAlgCat.ofHom (extend c), ?_, ?_⟩
    · intro c t
      apply CommAlgCat.hom_ext
      apply MvPolynomial.algHom_ext
      intro i
      have hi : rename (R := A) (Subtype.val : t → ℕ) (X i) = X i.val := rename_X _ _
      exact (congrArg (extend c) hi).trans (hx c t i)
    · intro c m hm
      apply CommAlgCat.hom_ext
      apply MvPolynomial.algHom_ext
      intro i
      have eqn := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (hm {i}))
        (X ⟨i, Finset.mem_singleton_self i⟩)
      let j : ({i} : Finset ℕ) := ⟨i, Finset.mem_singleton_self i⟩
      have hj : rename (R := A) Subtype.val (X j) = X i := rename_X _ _
      exact (congrArg (fun z => m.hom z) hj).symm.trans (eqn.trans (hx c {i} j).symm)
  · exact ⟨inferInstanceAs (Algebra.FormallySmooth A (MvPolynomial t A)),
      inferInstanceAs (Algebra.FinitePresentation A (MvPolynomial t A))⟩

private theorem span_coordinates_cancel {A : Type*} [CommRing A]
    {s : Set ℕ} {i : ℕ} (hi : i ∉ s) (f : MvPolynomial ℕ A)
    (hf : X i * f ∈ Ideal.span (X '' s : Set (MvPolynomial ℕ A))) :
    f ∈ Ideal.span (X '' s : Set (MvPolynomial ℕ A)) := by
  classical
  -- Multiplying by X i does not change the exponents of the preceding coordinates.
  rw [mem_ideal_span_X_image, support_X_mul] at hf
  apply mem_ideal_span_X_image.mpr
  intro m hm
  obtain ⟨j, hj, hne⟩ := hf (Finsupp.single i 1 + m)
    (Finset.mem_map.mpr ⟨m, hm, rfl⟩)
  refine ⟨j, hj, ?_⟩
  simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hj hi),
    zero_add] using hne

private theorem coordinates_weaklyRegular (A : Type*) [CommRing A] (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial ℕ A)
      (List.ofFn fun i : Fin n => X (R := A) i.val) := by
  refine ⟨fun i hi => ?_⟩
  have hin : i < n := by simpa only [List.length_ofFn] using hi
  have htake : List.ofFn (fun j : Fin i => X (R := A) j.val) =
      (List.ofFn fun j : Fin n => X (R := A) j.val).take i :=
    Fin.ofFn_take_eq_take_ofFn hin.le (fun j : Fin n => X (R := A) j.val)
  rw [List.getElem_ofFn, ← htake]
  have hspan : Ideal.ofList (List.ofFn fun j : Fin i => X (R := A) j.val) =
      Ideal.span (X '' Set.Iio i : Set (MvPolynomial ℕ A)) := by
    apply congrArg Ideal.span
    ext f
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.isLt, hj⟩, fun ⟨j, hj, he⟩ => ⟨⟨j, hj⟩, he⟩⟩
  rw [hspan, Ideal.smul_eq_mul, Ideal.mul_top, isSMulRegular_quotient_iff_mem_of_smul_mem]
  exact fun f hf => span_coordinates_cancel (lt_irrefl i) f hf

private theorem coordinates_relativelyRegular (n : ℕ) :
    RelativelyRegular (MvPolynomial ℕ S)
      (List.ofFn fun i : Fin n => X (R := S) i.val) := by
  refine ⟨coordinates_weaklyRegular S n, fun t => ?_⟩
  let A := t.asIdeal.ResidueField
  let e : MvPolynomial ℕ A ≃ₐ[A] t.asIdeal.Fiber (MvPolynomial ℕ S) :=
    (MvPolynomial.algebraTensorAlgEquiv S A).symm
  have he (i : ℕ) : e (X i) =
      Algebra.TensorProduct.includeRight (R := S) (A := A) (X i) :=
    MvPolynomial.algebraTensorAlgEquiv_symm_X S A i
  let := RingHomInvPair.of_ringEquiv e.toRingEquiv
  let := RingHomInvPair.of_ringEquiv e.toRingEquiv.symm
  have reg := (e.toRingEquiv.toSemilinearEquiv.isWeaklyRegular_congr'
    (List.ofFn fun i : Fin n => X (R := A) i.val)).mp (coordinates_weaklyRegular A n)
  simpa only [List.map_ofFn, Function.comp_def, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv, he] using reg

end

/-- Paper: Complete Definition I.1.2.1.1, p. 30. The augmentation of the countable polynomial
algebra by setting its coordinates to zero supplies an infinite-list witness. -/
theorem countable_setup : ∃ U : Setup (MvPolynomial ℕ S) S,
    U.indices = Set.univ ∧ (∀ i, U.x i = MvPolynomial.X i.val) ∧
    ∀ n, U.ε (MvPolynomial.X n) = 0 := by
  classical
  obtain ⟨L, hL, hq, _⟩ := toricMvPolynomial ℕ
  let ε : MvPolynomial ℕ S →ₐ[S] S := MvPolynomial.aeval fun _ => 0
  let U : Setup (MvPolynomial ℕ S) S :=
    { lambda := L
      special := hL
      adams_q := hq
      flat := inferInstance
      smooth := inferInstance
      indSmooth := countablePolynomial_indSmooth S
      ε := ε
      onto := fun a => ⟨MvPolynomial.C a, MvPolynomial.algHom_C ε a⟩
      indices := Set.univ
      lower := isLowerSet_univ
      x := fun i => MvPolynomial.X i.val
      generates := by
        have hs : Set.range (fun i : (Set.univ : Set ℕ) => MvPolynomial.X (R := S) i.val) =
            MvPolynomial.X '' (Set.univ : Set ℕ) := by
          ext x
          exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
        rw [hs, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
        ext f
        simp only [Set.compl_univ, Set.mem_empty_iff_false, ite_false]
        change (MvPolynomial.aeval (fun _ : ℕ => 0) f = (0 : MvPolynomial ℕ S)) ↔ ε f = 0
        rw [MvPolynomial.aeval_zero', MvPolynomial.aeval_zero', MvPolynomial.algebraMap_eq,
          Algebra.algebraMap_self, RingHom.id_apply]
        exact map_eq_zero_iff _ (MvPolynomial.C_injective ℕ S)
      regular := fun n _ => coordinates_relativelyRegular n }
  exact ⟨U, rfl, fun _ => rfl, fun n => MvPolynomial.aeval_X _ n⟩

section
private theorem polynomial_add_one_isRegular (A : Type*) [CommRing A] :
    IsRegular (Polynomial.X + 1 : Polynomial A) := by
  simpa only [map_one] using (Polynomial.monic_X_add_C (1 : A)).isRegular

private theorem polynomial_add_one_relativelyRegular :
    RelativelyRegular (Polynomial S) [Polynomial.X + 1] := by
  refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
    (polynomial_add_one_isRegular S).isSMulRegular, fun t => ?_⟩
  let A := t.asIdeal.ResidueField
  let e : Polynomial A ≃ₐ[A] t.asIdeal.Fiber (Polynomial S) := polyEquivTensor' S A
  have hX : e.symm (Algebra.TensorProduct.includeRight (R := S) (A := A) Polynomial.X) =
      Polynomial.X := by
    calc
      _ = (polyEquivTensor S A).symm (1 ⊗ₜ[S] (Polynomial.X : Polynomial S)) := rfl
      _ = _ := by rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul, Polynomial.map_X]
  have he : e.symm (Algebra.TensorProduct.includeRight (R := S) (A := A)
      (Polynomial.X + 1)) = Polynomial.X + 1 := by
    rw [map_add, map_add, map_one, map_one, hX]
  rw [List.map_cons, List.map_nil, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  intro x y hxy
  apply e.symm.injective
  apply (polynomial_add_one_isRegular A).left
  simpa only [smul_eq_mul, map_mul, he] using congrArg e.symm hxy
end

/-- Paper: Complete Example I.1.2.4.2, p. 34. The toric polynomial example is a joint witness
with a nonconstant equation, including the prescribed value of the augmentation. -/
theorem toric_minus_setup : ∃ U : Setup (Polynomial S) S,
    U.indices = Set.Iio 1 ∧ U.ε Polynomial.X = -1 ∧
    (∀ s, U.x s = Polynomial.X + 1) ∧
    ∀ n : ℕ, n ≠ 0 → U.lambda.adams n Polynomial.X = Polynomial.X ^ n := by
  obtain ⟨L, hL, hq, hT⟩ := toricMvPolynomial PUnit.{1}
  let e := MvPolynomial.uniqueAlgEquiv S PUnit.{1}
  let Λ := pullbackLambda e.symm.toRingEquiv L
  have hΛ : Λ.IsSpecial :=
    hL.of_injective (pullbackLambdaHom e.symm.toRingEquiv L) e.symm.injective
  have hX : e.symm Polynomial.X = MvPolynomial.X PUnit.unit := Polynomial.eval₂_X _ _
  have hq' : e.symm (algebraMap S (Polynomial S) Polynomial.X) =
      MvPolynomial.C Polynomial.X := e.symm.commutes _
  let : Algebra.Smooth S (MvPolynomial PUnit.{1} S) := ⟨inferInstance, inferInstance⟩
  let hSmooth : Algebra.Smooth S (Polynomial S) := Algebra.Smooth.of_equiv e
  let ε : Polynomial S →ₐ[S] S := Polynomial.aeval (-1 : S)
  have hker : RingHom.ker ε.toRingHom =
      Ideal.span {(Polynomial.X + 1 : Polynomial S)} := by
    rw [show ε.toRingHom = Polynomial.evalRingHom (-1 : S) from
      Polynomial.coe_aeval_eq_evalRingHom _, Polynomial.ker_evalRingHom, map_neg, map_one,
      sub_neg_eq_add]
  let U : Setup (Polynomial S) S :=
    { lambda := Λ
      special := hΛ
      adams_q := fun n hn => pullback_adams_eq_pow _ L _ n (by
        simpa only [AlgEquiv.coe_toRingEquiv, hq'] using hq n hn)
      flat := inferInstance
      smooth := inferInstance
      indSmooth := ObjectProperty.le_ind
        (fun A : CommAlgCat S => Algebra.Smooth S A) _ hSmooth
      ε := ε
      onto := fun a => ⟨Polynomial.C a, Polynomial.aeval_C _ _⟩
      indices := Set.Iio 1
      lower := IsLowerSet.Iio 1
      x := fun _ => Polynomial.X + 1
      generates := by
        have hspan : Set.range (fun _ : Set.Iio (1 : ℕ) =>
            (Polynomial.X + 1 : Polynomial S)) = {Polynomial.X + 1} := by
          ext f
          exact ⟨fun ⟨_, hf⟩ => hf.symm, fun hf => ⟨⟨0, Nat.zero_lt_one⟩, hf.symm⟩⟩
        exact (congrArg Ideal.span hspan).trans hker.symm
      regular := fun n hn => by
        cases n with
        | zero => simpa only [List.ofFn_zero] using emptyRegular (Polynomial S)
        | succ n =>
          cases n with
          | zero =>
            simpa only [List.ofFn_succ, List.ofFn_zero] using polynomial_add_one_relativelyRegular
          | succ n => exact (Nat.lt_irrefl 1 (hn ⟨1, by omega⟩)).elim }
  refine ⟨U, rfl, Polynomial.aeval_X _, fun _ => rfl, fun n hn => ?_⟩
  exact pullback_adams_eq_pow _ L _ n (by
    simpa only [AlgEquiv.coe_toRingEquiv, hX] using hT PUnit.unit n hn)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The integer prime is regular in the flat ambient algebra. -/
theorem Ambient.prime_regular (L : Ambient P) (p : Nat.Primes) : IsRegular (p.val : P) := by
  let : Module.Flat S P := L.flat
  have hp : IsRegular (p.val : S) := IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hr := Module.Flat.isSMulRegular_of_isRegular (M := P) hp
  apply isLeftRegular_iff_isRegular.mp
  simpa only [IsLeftRegular, IsSMulRegular, Algebra.smul_def, map_natCast] using hr

local instance instPrimeFactSec2a (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The p-derivation determined by the pth Adams operation. -/
@[expose, instance_reducible] def Ambient.deltaRing (L : Ambient P) (p : Nat.Primes) : DeltaRing p.val P :=
  DeltaRing.ofFrobeniusLift (L.prime_regular p) (L.special.adamsRingHom p.property.ne_zero)
    ⟨by simpa only [L.special.coe_adamsRingHom] using L.lambda.natCast_dvd_adams_sub_pow p.property⟩

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The Frobenius lift of the ambient p-derivation
acts on each coefficient by the pth Adams operation. -/
theorem Ambient.frobenius_deltaRing (L : Ambient P) (p : Nat.Primes) (x : P) :
    letI := L.deltaRing p
    DeltaRing.frobenius p.val P x = L.lambda.adams p.val x := by
  let := L.deltaRing p
  calc
    DeltaRing.frobenius p.val P x = L.special.adamsRingHom p.property.ne_zero x :=
      RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p) _ _) x
    _ = L.lambda.adams p.val x :=
      congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x

/-- Paper: Complete Definition I.1.2.1.2, p. 31. On the polynomial ring in the symbols δₚʲuₛ,
Frobenius extends the coefficient Frobenius and sends Xₛ,ⱼ to Xₛ,ⱼᵖ + p Xₛ,ⱼ₊₁. -/
@[expose] def Setup.freeFrobenius (U : Setup P R) (p : Nat.Primes) :
    MvPolynomial (U.indices × ℕ) P →+* MvPolynomial (U.indices × ℕ) P :=
  letI := U.toAmbient.deltaRing p
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (DeltaRing.frobenius p.val P)) fun i =>
    MvPolynomial.X i ^ p.val +
      (p.val : MvPolynomial (U.indices × ℕ) P) * MvPolynomial.X (i.1, i.2 + 1)

section
private theorem polynomial_ring_closure {ι A : Type*} [CommRing A] :
    Subring.closure (Set.range (MvPolynomial.C (σ := ι) (R := A)) ∪
      Set.range (MvPolynomial.X (σ := ι) (R := A))) = ⊤ := by
  refine top_unique fun f hf => ?_
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => exact Subring.subset_closure (Or.inl (Set.mem_range_self a))
  | add f g hf hg => exact Subring.add_mem _ hf hg
  | mul_X f i hf =>
    exact Subring.mul_mem _ hf (Subring.subset_closure (Or.inr (Set.mem_range_self i)))
end

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The polynomial endomorphism reduces modulo p to
the pth-power map on the entire polynomial ring. -/
theorem Setup.isFrobeniusLift_freeFrobenius (U : Setup P R) (p : Nat.Primes) :
    DeltaRing.IsFrobeniusLift p.val (U.freeFrobenius p) := by
  let := U.toAmbient.deltaRing p
  refine DeltaRing.isFrobeniusLift_of_closure_eq_top polynomial_ring_closure _ ?_
  rintro z (⟨a, rfl⟩ | ⟨⟨s, j⟩, rfl⟩)
  · simpa only [Setup.freeFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      map_natCast, map_sub, map_pow] using
      map_dvd (MvPolynomial.C (σ := U.indices × ℕ))
        (DeltaRing.natCast_dvd_frobenius_sub_pow (p := p.val) a)
  · refine ⟨MvPolynomial.X (s, j + 1), ?_⟩
    simp only [Setup.freeFrobenius, MvPolynomial.eval₂Hom_X', add_sub_cancel_left]

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The free δₚ-P-algebra on the chosen indices,
with its p-derivation determined by the polynomial Frobenius lift. -/
@[expose, instance_reducible] def Setup.freeDelta (U : Setup P R) (p : Nat.Primes) :
    DeltaRing p.val (MvPolynomial (U.indices × ℕ) P) :=
  DeltaRing.ofFrobeniusLift (by
    rw [← map_natCast (MvPolynomial.C (σ := U.indices × ℕ) (R := P)), MvPolynomial.C_apply]
    exact (U.toAmbient.prime_regular p).monomial)
    (U.freeFrobenius p) (U.isFrobeniusLift_freeFrobenius p)

section
private theorem freePolynomial_prime_regular (U : Setup P R) (p : Nat.Primes) :
    IsRegular (p.val : MvPolynomial (U.indices × ℕ) P) := by
  rw [← map_natCast (MvPolynomial.C (σ := U.indices × ℕ) (R := P)), MvPolynomial.C_apply]
  exact (U.toAmbient.prime_regular p).monomial

private theorem frobenius_freeDelta (U : Setup P R) (p : Nat.Primes) :
    letI := U.freeDelta p
    DeltaRing.frobenius p.val (MvPolynomial (U.indices × ℕ) P) = U.freeFrobenius p :=
  DeltaRing.frobenius_ofFrobeniusLift (freePolynomial_prime_regular U p)
    (U.freeFrobenius p) (U.isFrobeniusLift_freeFrobenius p)
end

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The coefficient inclusion preserves the ambient δₚ. -/
theorem Setup.freeCoeff_isDeltaMap (U : Setup P R) (p : Nat.Primes) :
    letI := U.toAmbient.deltaRing p
    letI := U.freeDelta p
    DeltaRing.IsDeltaMap p.val (MvPolynomial.C (σ := U.indices × ℕ) (R := P)) := by
  let := U.toAmbient.deltaRing p
  let := U.freeDelta p
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius (freePolynomial_prime_regular U p) _).mpr
  ext a
  simp only [RingHom.comp_apply, frobenius_freeDelta, Setup.freeFrobenius,
    MvPolynomial.eval₂Hom_C]

/-- Paper: Complete Definition I.1.2.1.2, p. 31. Applying δₚ to a symbol increases its order by one. -/
theorem Setup.freeDelta_X (U : Setup P R) (p : Nat.Primes) (s : U.indices) (j : ℕ) :
    (U.freeDelta p).delta (MvPolynomial.X (s, j)) = MvPolynomial.X (s, j + 1) := by
  let := U.freeDelta p
  apply (freePolynomial_prime_regular U p).left
  calc
    _ = DeltaRing.frobenius p.val _ (MvPolynomial.X (s, j)) -
        MvPolynomial.X (s, j) ^ p.val :=
      (DeltaRing.frobenius_sub_pow (p := p.val) _).symm
    _ = _ := by
      simp only [frobenius_freeDelta, Setup.freeFrobenius, MvPolynomial.eval₂Hom_X',
        add_sub_cancel_left]

/-- Paper: Complete Definition I.1.2.1.2, p. 31. Before imposing any equations, every assignment
of the order-zero symbols extends uniquely to a δₚ-P-algebra map. -/
theorem Setup.existsUnique_freeDeltaLift (U : Setup P R) (p : Nat.Primes)
    (T : Type*) [CommRing T] [Algebra P T] [DeltaRing p.val T]
    (hf : letI := U.toAmbient.deltaRing p
          DeltaRing.IsDeltaMap p.val (algebraMap P T)) (u : U.indices → T) :
    letI := U.freeDelta p
    ∃! f : MvPolynomial (U.indices × ℕ) P →ₐ[P] T, DeltaRing.IsDeltaMap p.val f.toRingHom ∧
      ∀ s, f (MvPolynomial.X (s, 0)) = u s := by
  let := U.toAmbient.deltaRing p
  let := U.freeDelta p
  let f : MvPolynomial (U.indices × ℕ) P →ₐ[P] T :=
    MvPolynomial.aeval fun i => (DeltaRing.delta p.val)^[i.2] (u i.1)
  have hfX (s : U.indices) (j : ℕ) :
      f (MvPolynomial.X (s, j)) = (DeltaRing.delta p.val)^[j] (u s) :=
    MvPolynomial.aeval_X _ _
  have hδ : DeltaRing.IsDeltaMap p.val f.toRingHom := by
    refine DeltaRing.isDeltaMap_of_closure_eq_top polynomial_ring_closure _ ?_
    rintro z (⟨a, rfl⟩ | ⟨⟨s, j⟩, rfl⟩)
    · have hC := (U.freeCoeff_isDeltaMap p).map_delta a
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hC, MvPolynomial.algHom_C,
        hf.map_delta]
    · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, U.freeDelta_X p s j, hfX,
        Function.iterate_succ_apply']
  have hf0 (s : U.indices) : f (MvPolynomial.X (s, 0)) = u s := hfX s 0
  refine ⟨f, ⟨hδ, hf0⟩, fun g ⟨hg, hg0⟩ => MvPolynomial.algHom_ext ?_⟩
  rintro ⟨s, j⟩
  induction j with
  | zero => exact (hg0 s).trans (hf0 s).symm
  | succ j ih =>
    calc
      _ = DeltaRing.delta p.val (g (MvPolynomial.X (s, j))) := by
        simpa only [U.freeDelta_X p s j, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
          hg.map_delta (MvPolynomial.X (s, j))
      _ = DeltaRing.delta p.val (f (MvPolynomial.X (s, j))) := congrArg _ ih
      _ = _ := by
        simpa only [U.freeDelta_X p s j, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
          (hδ.map_delta (MvPolynomial.X (s, j))).symm

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The ordinary relations before taking their
δ-stabilization in the free δ-algebra. -/
@[expose] def Setup.relations (U : Setup P R) (p : Nat.Primes) :
    Ideal (MvPolynomial (U.indices × ℕ) P) :=
  let inc := MvPolynomial.C (σ := U.indices × ℕ) (R := P)
  Ideal.span (Set.range fun s => inc (algebraMap S P (qInt p.val)) * MvPolynomial.X (s, 0) -
    inc (U.lambda.adams p.val (U.x s)))

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The least δ-ideal containing the initial equations. -/
@[expose] def Setup.deltaRelations (U : Setup P R) (p : Nat.Primes) :
    Ideal (MvPolynomial (U.indices × ℕ) P) :=
  letI := U.freeDelta p
  DeltaRing.deltaStabilization p.val (U.relations p)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. Quotient by the δ-ideal of the equations for
this one prime. The other primes have no operations on this quotient. -/
@[expose] def Setup.E (U : Setup P R) (p : Nat.Primes) : Type u :=
  MvPolynomial (U.indices × ℕ) P ⧸ U.deltaRelations p

instance instCommRingESec2 (U : Setup P R) (p : Nat.Primes) : CommRing (U.E p) :=
  inferInstanceAs (CommRing (_ ⧸ U.deltaRelations p))

instance instAlgebraESec2 (U : Setup P R) (p : Nat.Primes) : Algebra P (U.E p) :=
  inferInstanceAs (Algebra P (_ ⧸ U.deltaRelations p))

instance instDeltaRingESec2 (U : Setup P R) (p : Nat.Primes) : DeltaRing p.val (U.E p) :=
  letI := U.freeDelta p
  DeltaRing.instDeltaRingQuotientDeltaStabilization (I := U.relations p)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The class of the freely adjoined order-zero generator. -/
@[expose] def Setup.generator (U : Setup P R) (p : Nat.Primes) (s : U.indices) : U.E p :=
  Ideal.Quotient.mk (U.deltaRelations p) (MvPolynomial.X (s, 0))

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The generator satisfies the defining relation. -/
theorem Setup.mul_generator (U : Setup P R) (p : Nat.Primes) (s : U.indices) :
    algebraMap P (U.E p) (algebraMap S P (qInt p.val)) * U.generator p s =
      algebraMap P (U.E p) (U.lambda.adams p.val (U.x s)) := by
  let := U.freeDelta p
  let inc := MvPolynomial.C (σ := U.indices × ℕ) (R := P)
  have hr : inc (algebraMap S P (qInt p.val)) * MvPolynomial.X (s, 0) -
      inc (U.lambda.adams p.val (U.x s)) ∈ U.relations p :=
    Ideal.subset_span ⟨s, rfl⟩
  have eqn := DeltaRing.mk_deltaStabilization_eq_zero (p := p.val) hr
  rw [map_sub, map_mul, sub_eq_zero] at eqn
  exact eqn

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The p-derivation of the quotient extends
the p-derivation determined by the Adams operation on P. -/
theorem Setup.coeff_isDeltaMap (U : Setup P R) (p : Nat.Primes) :
    letI := U.toAmbient.deltaRing p
    DeltaRing.IsDeltaMap p.val (algebraMap P (U.E p)) := by
  let := U.toAmbient.deltaRing p
  let := U.freeDelta p
  exact (DeltaRing.isDeltaMap_mk_deltaStabilization (p := p.val) (U.relations p)).comp
    (U.freeCoeff_isDeltaMap p)

/-- Paper: Complete Definition I.1.2.1.2, p. 31. The adjunction is free among δₚ-algebras
equipped with a solution to each initial equation. -/
theorem Setup.existsUnique_deltaLift (U : Setup P R) (p : Nat.Primes)
    (T : Type*) [CommRing T] [Algebra P T] [DeltaRing p.val T]
    (hf : letI := U.toAmbient.deltaRing p
          DeltaRing.IsDeltaMap p.val (algebraMap P T))
    (u : U.indices → T)
    (hu : ∀ s, algebraMap P T (algebraMap S P (qInt p.val)) * u s =
      algebraMap P T (U.lambda.adams p.val (U.x s))) :
    ∃! f : U.E p →ₐ[P] T, DeltaRing.IsDeltaMap p.val f.toRingHom ∧
      ∀ s, f (U.generator p s) = u s := by
  let := U.freeDelta p
  obtain ⟨f, ⟨hδ, hf⟩, huniq⟩ := U.existsUnique_freeDeltaLift p T hf u
  have hr : U.relations p ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s, rfl⟩
    apply RingHom.mem_ker.mpr
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_sub, map_mul, MvPolynomial.algHom_C, hf, hu, sub_self]
  have hz : ∀ a ∈ U.deltaRelations p, f a = 0 :=
    ClosureOperator.closure_min (c := DeltaRing.deltaStabilization p.val) hr
      (DeltaRing.isClosed_deltaStabilization_iff.mpr hδ.delta_mem_ker)
  let g : U.E p →ₐ[P] T := Ideal.Quotient.liftₐ (U.deltaRelations p) f hz
  have hg : ∀ a, g (Ideal.Quotient.mk (U.deltaRelations p) a) = f a :=
    fun a => Ideal.Quotient.lift_mk (U.deltaRelations p) f.toRingHom hz
  refine ⟨g, ⟨?_, fun s => (hg _).trans (hf s)⟩, ?_⟩
  · exact DeltaRing.isDeltaMap_quotient_lift
      (fun _ => DeltaRing.delta_mem_deltaStabilization) hδ hz
  · rintro k ⟨hk, hkX⟩
    let q : MvPolynomial (U.indices × ℕ) P →ₐ[P] U.E p :=
      Ideal.Quotient.mkₐ P (U.deltaRelations p)
    have hq : DeltaRing.IsDeltaMap p.val q.toRingHom :=
      DeltaRing.isDeltaMap_mk_deltaStabilization (U.relations p)
    have hcomp : k.comp q = f := huniq (k.comp q) ⟨hk.comp hq, hkX⟩
    apply Ideal.Quotient.algHom_ext P
    exact hcomp.trans (Ideal.Quotient.liftₐ_comp (U.deltaRelations p) f hz).symm

end Masullo.ADII
