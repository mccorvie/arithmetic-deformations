module

public import Masullo.PartI.Chapter1.Jackson.PolynomialComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks_Imports

/-! Complete, Part I, Chapter 1.

ADII v1, §6.1. Polynomial blocks and their completed coefficient maps. -/

public section
noncomputable section
namespace Masullo.ADII

open CategoryTheory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
attribute [local instance] jacksonBase

variable {e k : ℕ} {R : Type*} [CommRing R] [Algebra S R]

/-- Paper: Complete §I.1.7.1. A finite toric polynomial presentation of a smooth
S-algebra. The evaluation need only be an ordinary surjective algebra map. -/
structure ToricPresentation (e : ℕ) (R : Type*) [CommRing R] [Algebra S R]
    extends Presentation P[e] R where
  toric : toAmbient.IsToric

namespace ToricPresentation

section

open TauCeti MvPolynomial PreLambdaStructure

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

end

/-- Paper: Complete §I.1.7.1. Any such polynomial evaluation admits the required
toric presentation, including an evaluation with no polynomial variables. -/
theorem exists_of_eval (smooth : Algebra.Smooth S R) (f : P[e] →ₐ[S] R)
    (onto : Function.Surjective f) : ∃ U : ToricPresentation e R, U.ε = f := by
  obtain ⟨L, hL, hq, hX⟩ := toricMvPolynomial (Fin e)
  let U : ToricPresentation e R :=
    { lambda := L
      special := hL
      adams_q := hq
      flat := inferInstance
      indSmooth := ObjectProperty.le_ind (fun A : CommAlgCat S => Algebra.Smooth S A) _
        ⟨inferInstanceAs (Algebra.FormallySmooth S P[e]),
          inferInstanceAs (Algebra.FinitePresentation S P[e])⟩
      smooth := smooth
      ε := f
      onto := onto
      toric := fun p i => hX i p.val p.property.ne_zero }
  exact ⟨U, rfl⟩

variable (U : ToricPresentation e R)

/-- Paper: Complete §I.1.7.1. The completed coefficient algebra of §4 with its
S-algebra structure induced by the polynomial presentation. -/
@[expose] def coeff : CommAlgCat.{0} S :=
  CommAlgCat.of S (U.localCcD ⟨e, ⟨AlgEquiv.refl⟩⟩)

/-- Paper: Complete §I.1.7.1. The coefficient of a polynomial in the completed algebra. -/
@[expose] def polynomial : P[e] →+* U.coeff :=
  algebraMap P[e] (U.localCcD ⟨e, ⟨AlgEquiv.refl⟩⟩)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The Jackson operator of §5 in one
coordinate of the completed polynomial presentation. -/
@[expose] def partialOp (i : Fin e) : U.coeff →ₗ[S] U.coeff :=
  (CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩).jacksonCcD U.toric i

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The right endpoint K(P) differentiates in all coordinates. -/
@[expose] def K : CochainComplex (ModuleCat.{0} S) ℕ :=
  (CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩).jacksonComplexCcD
    U.toric (OrderEmbedding.id (Fin e))

/-- Paper: Complete §I.1.7.1. The evaluation of the tensor product of a+1
polynomial factors sends each copy of a coordinate to the same element of R. -/
@[expose] def blockEval (a : ℕ) : P[(a + 1) * e] →ₐ[S] R :=
  MvPolynomial.aeval fun t => U.ε (MvPolynomial.X (finProdFinEquiv.symm t).2)

/-- Paper: Complete §I.1.7.1. Even a single block already surjects onto R. -/
theorem blockEval_surjective (a : ℕ) : Function.Surjective (U.blockEval a) := by
  let first : Fin e → Fin ((a + 1) * e) := fun i => finProdFinEquiv (0, i)
  have heval : (U.blockEval a).comp (MvPolynomial.rename first) = U.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, blockEval, MvPolynomial.aeval_X,
      first, Equiv.symm_apply_apply]
  intro y
  obtain ⟨p, hp⟩ := U.onto y
  exact ⟨MvPolynomial.rename first p, (DFunLike.congr_fun heval p).trans hp⟩

/-- Paper: Complete §I.1.7.1. The toric presentation on a+1 blocks with the product evaluation. -/
def blocks (a : ℕ) : ToricPresentation ((a + 1) * e) R :=
  (exists_of_eval U.smooth (U.blockEval a) (U.blockEval_surjective a)).choose

/-- Paper: Complete §I.1.7.1. The kernel J(a) is taken for the specified product evaluation. -/
theorem blocks_eval (a : ℕ) : (U.blocks a).ε = U.blockEval a :=
  (exists_of_eval U.smooth (U.blockEval a) (U.blockEval_surjective a)).choose_spec

variable {U} (V : ToricPresentation k R)

section

open TauCeti

private theorem map_lambda_of_adams {A B : Type*} [CommRing A] [CommRing B]
    [IsAddTorsionFree B] (L : PreLambdaStructure A) (M : PreLambdaStructure B) (F : A →+* B)
    (hF : ∀ n x, F (L.adams n x) = M.adams n (F x)) (n : ℕ) (x : A) :
    F (L.lambda n x) = M.lambda n (F x) := by
  cases n with
  | zero => rw [L.lambda_zero, M.lambda_zero, map_one]
  | succ n =>
    apply congrFun (adamsPolynomial_coordinates (a := fun j => F (L.lambda (j + 1) x))
      (b := fun j => M.lambda (j + 1) (F x)) ?_) n
    intro m _
    calc
      _ = F (MvPolynomial.aeval (fun j => L.lambda (j + 1) x) (lambdaAdamsPoly m)) :=
        (MvPolynomial.comp_aeval_apply (fun j => L.lambda (j + 1) x)
          F.toIntAlgHom (lambdaAdamsPoly m)).symm
      _ = F (L.adams m x) := congrArg F (L.adams_eq_aeval_lambdaAdamsPoly m x).symm
      _ = _ := (hF m x).trans (M.adams_eq_aeval_lambdaAdamsPoly m (F x))

private theorem rename_adams (f : Fin e → Fin k) (n : ℕ) (x : P[e]) :
    MvPolynomial.rename f (U.toAmbient.lambda.adams n x) =
      V.toAmbient.lambda.adams n (MvPolynomial.rename f x) := by
  let L := U.toAmbient
  let M := V.toAmbient
  let F := MvPolynomial.rename f (R := S)
  change F (L.lambda.adams n x) = M.lambda.adams n (F x)
  induction n using Nat.recOnMul generalizing x with
  | zero => simp only [L.lambda.adams_zero, M.lambda.adams_zero, AddMonoidHom.zero_apply, map_zero]
  | one => simp only [L.lambda.adams_one, M.lambda.adams_one, AddMonoidHom.id_apply]
  | prime p hp =>
    let φ := L.special.adamsRingHom hp.ne_zero
    let ψ := M.special.adamsRingHom hp.ne_zero
    have hφ : (φ : P[e] → P[e]) = L.lambda.adams p := L.special.coe_adamsRingHom hp.ne_zero
    have hψ : (ψ : P[k] → P[k]) = M.lambda.adams p := M.special.coe_adamsRingHom hp.ne_zero
    have he : F.toRingHom.comp φ = ψ.comp F.toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext
        · exact RingHom.congr_fun (RingHom.ext_int
            (((F.toRingHom.comp φ).comp MvPolynomial.C).comp Polynomial.C)
            (((ψ.comp F.toRingHom).comp MvPolynomial.C).comp Polynomial.C))
        · have hqφ : φ (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X ^ p := by
            simpa only [hφ, MvPolynomial.algebraMap_eq] using L.adams_q p hp.ne_zero
          have hqψ : ψ (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X ^ p := by
            simpa only [hψ, MvPolynomial.algebraMap_eq] using M.adams_q p hp.ne_zero
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hqφ,
            F, map_pow, MvPolynomial.rename_C, hqψ]
      · intro i
        have hXφ : φ (MvPolynomial.X i) = MvPolynomial.X i ^ p :=
          (congrFun hφ _).trans (U.toric ⟨p, hp⟩ i)
        have hXψ : ψ (MvPolynomial.X (f i)) = MvPolynomial.X (f i) ^ p :=
          (congrFun hψ _).trans (V.toric ⟨p, hp⟩ (f i))
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hXφ,
          map_pow, F, MvPolynomial.rename_X, hXψ]
    exact (congrArg F (congrFun hφ x)).symm.trans
      ((RingHom.congr_fun he x).trans (congrFun hψ (F x)))
  | mul n m hn hm =>
    rw [← L.special.adams_adams, hn, hm, M.special.adams_adams]

end

/-- Paper: Complete §I.1.7.1. Relabelling variables compatibly with evaluation
induces the Λ-map of presentations used by §§2–4, even for a noninjective relabelling. -/
theorem exists_rename (f : Fin e → Fin k)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i)) :
    ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J,
      g.toRingHom = (MvPolynomial.rename f (R := S)).toRingHom := by
  let F := MvPolynomial.rename f (R := S)
  have he : V.ε.comp F = U.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, F, MvPolynomial.rename_X] using hf i
  refine ⟨{ toPreLambdaHom :=
              { toRingHom := F.toRingHom
                map_lambda' := map_lambda_of_adams _ _ _ (rename_adams V f) }
            over := F.commutes
            carries := ?_ }, rfl⟩
  show U.J ⊔ Ideal.span {algebraMap S P[e] h} ≤
    (V.J ⊔ Ideal.span {algebraMap S P[k] h}).comap F.toRingHom
  apply sup_le
  · intro x hx
    apply Ideal.mem_sup_left
    exact RingHom.mem_ker.mpr ((DFunLike.congr_fun he x).trans (RingHom.mem_ker.mp hx))
  · apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.mem_sup_right ((F.commutes h).symm ▸ Ideal.mem_span_singleton_self _)

section

private theorem completedMap_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) :
    g.completedMap (algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x) =
      algebraMap P[k] (completed (V.toAmbient.Bf V.J)) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hx : algebraMap P[e] (completed (U.toAmbient.Bf U.J)) x =
      toCompletion _ (U.toAmbient.includeFraction U.J p (algebraMap P[e] (U.toAmbient.Ef U.J p) x)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hg : (⟨g.localized p (algebraMap P[e] (U.toAmbient.Ef U.J p) x),
      g.maps_fraction p (algebraMap P[e] (U.toAmbient.Ef U.J p) x)⟩ : V.toAmbient.Ef V.J p) =
      algebraMap P[k] (V.toAmbient.Ef V.J p) (g.toRingHom x) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
      (g.maps_denoms p) x
  rw [hx, g.completedMap_apply p, hg, AlgHom.commutes, AlgHom.commutes]

private theorem localCompletedMap_polynomial (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : P[e]) :
    U.localCompletedMap V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g
      (U.polynomial x) = V.polynomial (g.toRingHom x) := by
  let X := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD V.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩
  exact (X.HSystem.map_of Y.HSystem g.completedMap id monotone_id
    (U.local_map_H V.toPresentation _ _ g) _).trans
      (congrArg Y.HSystem.of (completedMap_polynomial V g x))

end

/-- Paper: Complete §I.1.7.1. The §4 map of H-limits for a variable relabelling preserves S. -/
theorem completedMap_over (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (s : S) :
    U.localCompletedMap V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g
      (algebraMap S U.coeff s) = algebraMap S V.coeff s := by
  calc
    _ = V.polynomial (g.toRingHom (algebraMap S P[e] s)) :=
      localCompletedMap_polynomial V g (algebraMap S P[e] s)
    _ = _ := congrArg V.polynomial (g.over s)

variable (U) in
/-- Paper: Complete §I.1.7.1. The map on the completed algebras is the map on
compatible factorial residues induced by the specified polynomial substitution. -/
@[expose] def rename (f : Fin e → Fin k)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i)) : U.coeff →ₐ[S] V.coeff :=
  let g := (exists_rename V f hf).choose
  { U.localCompletedMap V.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩ ⟨k, ⟨AlgEquiv.refl⟩⟩ g with
    commutes' := completedMap_over V g }

variable (U)

/-- Paper: Complete §I.1.7.1. Relabel the blocks by f and keep the coordinate inside each block. -/
@[expose] def blockIndex {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (t : Fin ((a + 1) * e)) : Fin ((b + 1) * e) :=
  finProdFinEquiv (f (finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)

/-- Paper: Complete §I.1.7.1. Substitution preserves the product evaluations on generators. -/
theorem blockIndex_eval {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (t : Fin ((a + 1) * e)) :
    (U.blocks b).ε (MvPolynomial.X (blockIndex f t)) = (U.blocks a).ε (MvPolynomial.X t) := by
  simp only [blocks_eval, blockEval, MvPolynomial.aeval_X, blockIndex, Equiv.symm_apply_apply]

/-- Paper: Complete §I.1.7.1. Every map of block labels acts by algebra maps on completed
coefficients. This includes folding two blocks together. -/
@[expose] def blockMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    (U.blocks a).coeff →ₐ[S] (U.blocks b).coeff :=
  (U.blocks a).rename (U.blocks b) (blockIndex f) (U.blockIndex_eval f)

section

private theorem rename_polynomial (f : Fin e → Fin k)
    (hf : ∀ i, V.ε (MvPolynomial.X (f i)) = U.ε (MvPolynomial.X i)) (x : P[e]) :
    U.rename V f hf (U.polynomial x) = V.polynomial (MvPolynomial.rename f x) := by
  let g := (exists_rename V f hf).choose
  exact (localCompletedMap_polynomial V g x).trans
    (congrArg V.polynomial (RingHom.congr_fun (exists_rename V f hf).choose_spec x))

end

/-- Paper: Complete §I.1.7.1. On polynomial generators the completed map is the block substitution. -/
theorem blockMap_X {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) (j : Fin (a+1)) (i : Fin e) :
    U.blockMap f ((U.blocks a).polynomial (MvPolynomial.X (finProdFinEquiv (j, i)))) =
      (U.blocks b).polynomial (MvPolynomial.X (finProdFinEquiv (f j, i))) := by
  rw [blockMap, rename_polynomial, MvPolynomial.rename_X, blockIndex, Equiv.symm_apply_apply]

section

open TauCeti

private theorem presentationMap_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] {L : Ambient A} {M : Ambient B} {I : Ideal A} {J : Ideal B}
    {f g : PresentationMap L I M J} (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have he : f = g := PreLambdaHom.ext (RingHom.congr_fun h)
      subst g
      rfl

private def blockPresentationMap {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    PresentationMap (U.blocks a).toAmbient (U.blocks a).J (U.blocks b).toAmbient (U.blocks b).J :=
  (exists_rename (U.blocks b) (blockIndex f) (U.blockIndex_eval f)).choose

private theorem blockPresentationMap_toRingHom {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    (blockPresentationMap U f).toRingHom = (MvPolynomial.rename (blockIndex f) (R := S)).toRingHom :=
  (exists_rename (U.blocks b) (blockIndex f) (U.blockIndex_eval f)).choose_spec

private theorem blockMap_residue {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1))
    (x : (U.blocks a).coeff) (r : ℕ)
    (y : completed ((U.blocks a).toAmbient.Bf (U.blocks a).J))
    (hy : x.val r = Ideal.Quotient.mk _ y) :
    (U.blockMap f x).val r = Ideal.Quotient.mk _ ((blockPresentationMap U f).completedMap y) := by
  let F := blockPresentationMap U f
  have hmap : (U.blockMap f x).val r =
      Ideal.quotientMap _ F.completedMap ((U.blocks a).local_map_H (U.blocks b).toPresentation
        ⟨_, ⟨AlgEquiv.refl⟩⟩ ⟨_, ⟨AlgEquiv.refl⟩⟩ F r) (x.val r) := rfl
  rw [hmap, hy]
  rfl

end

/-- Paper: Complete §I.1.7.1. Identity block substitution acts identically on the whole completion. -/
theorem blockMap_id (a : ℕ) : U.blockMap (id : Fin (a+1) → _) = AlgHom.id S _ := by
  have hi : blockIndex (e := e) (id : Fin (a + 1) → _) = id := by
    funext t
    simp only [blockIndex, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  have hmap : blockPresentationMap U (id : Fin (a + 1) → _) = PresentationMap.id _ _ := by
    apply presentationMap_eq
    rw [blockPresentationMap_toRingHom, hi, MvPolynomial.rename_id]
    apply RingHom.ext
    intro x
    change x = TauCeti.PreLambdaHom.id (U.blocks a).toAmbient.lambda x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  have hcompleted := (congrArg PresentationMap.completedMap hmap).trans (completedMap_id _ _)
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val r)
  simpa only [RingHom.congr_fun hcompleted, RingHom.id_apply, AlgHom.id_apply, hy] using
    (blockMap_residue U id x r y hy.symm)

/-- Paper: Complete §I.1.7.1. Successive block substitutions compose on the whole completion. -/
theorem blockMap_comp {a b c : ℕ} (f : Fin (a+1) → Fin (b+1)) (g : Fin (b+1) → Fin (c+1)) :
    U.blockMap (g ∘ f) = (U.blockMap g).comp (U.blockMap f) := by
  have hi : blockIndex (e := e) (g ∘ f) = blockIndex g ∘ blockIndex f := by
    funext t
    simp only [blockIndex, Function.comp_apply, Equiv.symm_apply_apply]
  have hmap : blockPresentationMap U (g ∘ f) =
      (blockPresentationMap U g).comp (blockPresentationMap U f) := by
    apply presentationMap_eq
    rw [blockPresentationMap_toRingHom, hi, ← MvPolynomial.rename_comp_rename]
    apply RingHom.ext
    intro x
    have hp : ((blockPresentationMap U g).comp (blockPresentationMap U f)).toRingHom x =
        (blockPresentationMap U g).toRingHom ((blockPresentationMap U f).toRingHom x) := by
      change ((blockPresentationMap U g).toPreLambdaHom.comp
        (blockPresentationMap U f).toPreLambdaHom).toRingHom x = _
      simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]
    rw [hp, blockPresentationMap_toRingHom, blockPresentationMap_toRingHom]
    rfl
  have hcompleted := (congrArg PresentationMap.completedMap hmap).trans (completedMap_comp _ _)
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  funext r
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val r)
  have hf := blockMap_residue U f x r y hy.symm
  rw [AlgHom.comp_apply, blockMap_residue U (g ∘ f) x r y hy.symm,
    blockMap_residue U g (U.blockMap f x) r _ hf, RingHom.congr_fun hcompleted,
    RingHom.comp_apply]

/-- Paper: Complete §I.1.7.1. The cosimplicial S-algebra of completed old factors. -/
@[expose] def cech : SimplexCategory ⥤ CommAlgCat.{0} S where
  obj a := (U.blocks a.len).coeff
  map f := CommAlgCat.ofHom (U.blockMap f.toOrderHom)
  map_id a := congrArg CommAlgCat.ofHom (U.blockMap_id a.len)
  map_comp f g := congrArg CommAlgCat.ofHom (U.blockMap_comp f.toOrderHom g.toOrderHom)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Extend a simplex operator on the old labels by
fixing the additional final label of the distinguished polynomial factor. -/
@[expose] def keepStar {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) : Fin (a+2) → Fin (b+2) :=
  Fin.lastCases (Fin.last _) (fun j => (f j).castSucc)

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Extending the identity fixes every label. -/
theorem keepStar_id (a : ℕ) : keepStar (id : Fin (a+1) → _) = id := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [keepStar, Fin.lastCases_last, id_eq]
  · rw [keepStar, Fin.lastCases_castSucc, id_eq, id_eq]

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. Extending a composite composes the extended label maps. -/
theorem keepStar_comp {a b c : ℕ} (f : Fin (a+1) → Fin (b+1)) (g : Fin (b+1) → Fin (c+1)) :
    keepStar (g ∘ f) = keepStar g ∘ keepStar f := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;>
    simp only [keepStar, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. The coefficient algebra in each vertical column
has a+1 old blocks followed by one distinguished block. -/
@[expose] def starred : SimplexCategory ⥤ CommAlgCat.{0} S where
  obj a := (U.blocks (a.len+1)).coeff
  map f := CommAlgCat.ofHom (U.blockMap (keepStar f.toOrderHom))
  map_id a := by
    rw [SimplexCategory.id_toOrderHom]
    change CommAlgCat.ofHom (U.blockMap (keepStar id)) = _
    rw [keepStar_id]
    exact congrArg CommAlgCat.ofHom (U.blockMap_id (a.len+1))
  map_comp f g := by
    change CommAlgCat.ofHom (U.blockMap (keepStar (g.toOrderHom ∘ f.toOrderHom))) = _
    rw [keepStar_comp]
    exact congrArg CommAlgCat.ofHom (U.blockMap_comp _ _)

section

open scoped Pointwise TensorProduct

private theorem coeff_eq_toT_two {x y : P[e]} (he : U.polynomial x = U.polynomial y) :
    U.toT 2 x = U.toT 2 y := by
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let D := completed (U.toAmbient.Bf U.J)
  have hq : Ideal.Quotient.mk (Y.HSystem.level 6) (algebraMap P[e] D x) =
      Ideal.Quotient.mk (Y.HSystem.level 6) (algebraMap P[e] D y) :=
    congrArg (fun z : U.coeff => z.val 6) he
  have hG : algebraMap P[e] D x - algebraMap P[e] D y ∈ Y.G 2 :=
    Y.H_three_le_G 2 (Ideal.Quotient.eq.mp hq)
  have hF : algebraMap P[e] D x - algebraMap P[e] D y ∈ Y.F 2 :=
    Submodule.smul_le_self_of_tower _ (Y.F 2) hG
  have ht : Y.tau 2 (algebraMap P[e] D x - algebraMap P[e] D y) = 0 :=
    RingHom.mem_ker.mp hF
  rwa [map_sub, sub_eq_zero, Y.tau_coeff, Y.tau_coeff] at ht

private theorem origin_toT_X_ne (W : ToricPresentation e S)
    (origin : ∀ l, W.ε (MvPolynomial.X l) = 0) {i j : Fin e} (hij : i ≠ j) :
    W.toT 2 (MvPolynomial.X i) ≠ W.toT 2 (MvPolynomial.X j) := by
  classical
  let B := TrivSqZeroExt ℚ ℚ
  let ev : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let : Algebra S B := ((algebraMap ℚ B).comp ev).toAlgebra
  let F : P[e] →ₐ[S] B := MvPolynomial.aeval fun l => if l = i then TrivSqZeroExt.inr 1 else 0
  have hX (l : Fin e) : F (MvPolynomial.X l) = if l = i then TrivSqZeroExt.inr 1 else 0 :=
    MvPolynomial.aeval_X _ _
  let fst := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
  have he : fst.comp F.toRingHom = ev.comp W.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro s
      show fst (F (MvPolynomial.C s)) = ev (W.ε (MvPolynomial.C s))
      rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact (TrivSqZeroExt.fstHom ℚ ℚ ℚ).commutes (ev s)
    · intro l
      show fst (F (MvPolynomial.X l)) = ev (W.ε (MvPolynomial.X l))
      rw [hX, origin, map_zero]
      split_ifs
      · exact TrivSqZeroExt.fst_inr ℚ (1 : ℚ)
      · exact map_zero fst
  have heval (x : P[e]) : fst (F x) = ev (W.ε x) := RingHom.congr_fun he x
  have ha : W.a ≤ (TrivSqZeroExt.kerIdeal ℚ ℚ).comap F.toRingHom := by
    rw [Presentation.a]
    refine sup_le (fun x hx => ?_) (Ideal.span_le.mpr ?_)
    · show fst (F x) = 0
      rw [heval, show W.ε x = 0 from RingHom.mem_ker.mp hx, map_zero]
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      show fst (F (algebraMap S P[e] h)) = 0
      rw [heval, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      simp only [ev, h, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self]
  have hsq : W.a ^ 2 ≤ RingHom.ker F.toRingHom := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr ha) 2).trans
      (TrivSqZeroExt.kerIdeal_sq ℚ ℚ).le
  let q := Ideal.Quotient.lift (W.a ^ 2) F.toRingHom (fun _ hx => RingHom.mem_ker.mp (hsq hx))
  let qZ : (P[e] ⧸ W.a ^ 2) →ₐ[ℤ] B :=
    { q with commutes' :=
        RingHom.congr_fun (RingHom.ext_int (q.comp (algebraMap ℤ _)) (algebraMap ℤ B)) }
  let G : W.toPresentation.T 2 →ₐ[ℚ] B := AlgHom.liftEquiv ℤ ℚ _ B qZ
  have hG (x : P[e]) : G (W.toT 2 x) = F x := by
    calc
      _ = (1 : ℚ) • qZ (Ideal.Quotient.mk _ x) := AlgHom.liftEquiv_tmul qZ 1 _
      _ = _ := one_smul _ _
  intro hz
  have hxy := (hG _).symm.trans ((congrArg G hz).trans (hG _))
  have hi : F (MvPolynomial.X i) = TrivSqZeroExt.inr 1 := by
    rw [hX, ite_eq_left rfl]
  have hj : F (MvPolynomial.X j) = 0 := by
    rw [hX, ite_eq_right hij.symm]
  rw [hi, hj] at hxy
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hxy)

end

/-- Paper: Complete Theorem I.1.7.1.1, p. 47. In the toric plane over the origin, the two
cofaces of a coordinate differ, and folding the two old blocks kills their difference. -/
theorem block_witness :
    let U : ToricPresentation 2 S := ⟨jackson_plane_setup.choose.toPresentation, jackson_plane_setup.choose_spec.1⟩
    let x := (U.blocks 0).polynomial (MvPolynomial.X (finProdFinEquiv (0, (0 : Fin 2))))
    let z := U.blockMap (Fin.succ : Fin 1 → Fin 2) x - U.blockMap Fin.castSucc x
    z ≠ 0 ∧ U.blockMap (fun _ : Fin 2 => (0 : Fin 1)) z = 0 := by
  intro U x z
  have hz : z =
      (U.blocks 1).polynomial (MvPolynomial.X (finProdFinEquiv (Fin.succ (0 : Fin 1), (0 : Fin 2)))) -
      (U.blocks 1).polynomial (MvPolynomial.X (finProdFinEquiv (Fin.castSucc (0 : Fin 1), (0 : Fin 2)))) := by
    dsimp only [z, x]
    rw [U.blockMap_X, U.blockMap_X]
  refine ⟨?_, ?_⟩
  · intro hz0
    have horigin (i : Fin ((1 + 1) * 2)) : (U.blocks 1).ε (MvPolynomial.X i) = 0 := by
      rw [U.blocks_eval, blockEval, MvPolynomial.aeval_X]
      exact jackson_plane_setup.choose_spec.2.2.1 _
    have hne : Fin.succ (0 : Fin 1) ≠ Fin.castSucc (0 : Fin 1) := by decide
    exact origin_toT_X_ne (U.blocks 1) horigin
      (fun he => hne (congrArg Prod.fst (finProdFinEquiv.injective he)))
      (coeff_eq_toT_two (U.blocks 1) (sub_eq_zero.mp (hz.symm.trans hz0)))
  · rw [hz, map_sub, U.blockMap_X, U.blockMap_X, sub_self]

end ToricPresentation
end Masullo.ADII
