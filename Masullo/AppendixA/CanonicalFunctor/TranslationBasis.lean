module

public import Masullo.AppendixA.CanonicalFunctor.ExternalProducts
import Masullo.AppendixA.CanonicalFunctor.TranslationBasis_Imports

/-! Complete, Appendix A.

ADI v1, §7.1, pp. 87–88 (TeX lines 6179–6242): Example 7.1.1 (`eg:translation-comparison`), an
integral change of basis for a translation. Conventions are in the header of `Sec7a`.

Displays: (7.1.7) `eq:i7-translated-polynomials`, (7.1.8) `eq:i7-translated-derivative`.

The polynomial identities, the cochain isomorphism `F : L_T → L_U` on the completed one-variable
Aomoto–Jackson complex (`transGraph`), its graph homotopy `d_q H + H d_q = i_U F − i_T` and the
resulting equality `F = i_U⁻¹ i_T` in `D(Ŝ)` are stated; `translation_ambiguity` records the
automorphism which the homotopy distinguishes from the graph comparison. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Example 7.1.1: an integral change of basis for a translation -/

section Translation

open Polynomial in
/-- Paper: Complete Example A.7.1.7, p. 572, display (A.7.1.9). The polynomials
`N_n(U) = ∏_{j=0}^{n−1} (U − q^j)` in `S[U]` (`N₀ = 1`). -/
@[expose] def transPoly (n : ℕ) : Polynomial S :=
  ∏ j ∈ Finset.range n, (X - C ((X : S) ^ j))

open Polynomial in
/-- Paper: Complete Example A.7.1.7, p. 572, display (A.7.1.10), first identity. For `n ≥ 1`,
`N_n(qU) − N_n(U) = (qⁿ − 1) U N_{n−1}(U)`; dividing by `(q − 1)U` gives
`∇_{q,U} N_n(U) = [n]_q N_{n−1}(U)`. -/
theorem transPoly_scale (n : ℕ) :
    (transPoly (n + 1)).comp (C (X : S) * X) - transPoly (n + 1) =
      C ((X : S) ^ (n + 1) - 1) * X * transPoly n := by
  have hcomp : (transPoly (n + 1)).comp (C (X : S) * X) =
      C (X : S) ^ n * transPoly n * (C (X : S) * X - 1) := by
    rw [transPoly, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    have hprod : ∏ j ∈ Finset.range n, (X - C ((X : S) ^ (j + 1))).comp (C (X : S) * X) =
        C (X : S) ^ n * transPoly n := by
      have hfac : ∀ j ∈ Finset.range n,
          (X - C ((X : S) ^ (j + 1))).comp (C (X : S) * X) =
            C (X : S) * (X - C ((X : S) ^ j)) := by
        intro j _
        rw [sub_comp, X_comp, C_comp, pow_succ', map_mul, mul_sub]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, transPoly]
    rw [hprod, sub_comp, X_comp, C_comp, pow_zero, map_one]
  have hsucc : transPoly (n + 1) = transPoly n * (X - C (X : S) ^ n) := by
    rw [transPoly, Finset.prod_range_succ, map_pow, transPoly]
  rw [hcomp, hsucc, map_sub, map_pow, map_one]
  ring

open Polynomial in
/-- Paper: Complete Example A.7.1.7, p. 572, display (A.7.1.10), second identity, in the form without division:
`(q − 1) U · [n]_q N_{n−1}(U) = N_n(qU) − N_n(U)`. -/
theorem transPoly_jackson (n : ℕ) :
    C h * X * (C (qInt (n + 1)) * transPoly n) =
      (transPoly (n + 1)).comp (C (X : S) * X) - transPoly (n + 1) := by
  rw [transPoly_scale]
  have hqh : qInt (n + 1) * h = (X : S) ^ (n + 1) - 1 := by
    rw [h, Masullo.ADII.qInt_eq_sum, geom_sum_mul]
  rw [← hqh, map_mul]
  ring

/-- Paper: Complete Example A.7.1.7, p. 572 ("Each `N_n` is monic of degree `n`"). -/
theorem transPoly_monic (n : ℕ) : (transPoly n).Monic ∧ (transPoly n).natDegree = n := by
  have hfac : ∀ j ∈ Finset.range n,
      (Polynomial.X - Polynomial.C ((Polynomial.X : S) ^ j)).Monic :=
    fun j _ ↦ Polynomial.monic_X_sub_C _
  refine ⟨Polynomial.monic_prod_of_monic _ _ hfac, ?_⟩
  rw [transPoly, Polynomial.natDegree_prod_of_monic _ _ hfac]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

open Polynomial in
/-- Paper: Complete Example A.7.1.7, p. 572 ("At `q = 1` we have `N_n(U) = (U − 1)ⁿ = Tⁿ`"). -/
theorem transPoly_at_one (n : ℕ) :
    (transPoly n).map (Polynomial.evalRingHom (1 : ℤ)) = (X - 1) ^ n := by
  rw [transPoly, Polynomial.map_prod]
  have hfac : ∀ j ∈ Finset.range n,
      (X - C ((X : S) ^ j)).map (Polynomial.evalRingHom (1 : ℤ)) = X - 1 := by
    intro j _
    rw [Polynomial.map_sub, map_X, Polynomial.map_C, map_pow, coe_evalRingHom, eval_X, one_pow,
      map_one]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

open Polynomial in
/-- Paper: Complete Example A.7.1.7, p. 572 ("In degree zero the image of `T²` is `N₂`, whereas the square of
the image of `T` is `N₁² = N₂ + (q − 1)(U − 1)`"). The additive comparison is not multiplicative. -/
theorem transPoly_not_multiplicative :
    transPoly 1 ^ 2 = transPoly 2 + C h * (X - 1) ∧ transPoly 1 ^ 2 ≠ transPoly 2 := by
  have h1 : transPoly 1 = X - 1 := by
    simp only [transPoly, Finset.range_one, Finset.prod_singleton, pow_zero, map_one]
  have h2 : transPoly 2 = (X - 1) * (X - C (X : S)) := by
    rw [transPoly, Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton,
      pow_zero, pow_one, map_one]
  have heq : transPoly 1 ^ 2 = transPoly 2 + C h * (X - 1) := by
    rw [h1, h2, h, map_sub, map_one]
    ring
  refine ⟨heq, fun hne ↦ ?_⟩
  rw [hne] at heq
  have h0 : C h * (X - 1) = 0 := left_eq_add.mp heq
  have heval := congrArg (Polynomial.eval (0 : S)) h0
  simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, eval_zero, zero_sub, mul_neg, mul_one,
    neg_eq_zero] at heval
  have heval0 := congrArg (Polynomial.eval (0 : ℤ)) heval
  simp only [h, eval_sub, eval_X, eval_one, eval_zero, zero_sub, neg_eq_zero, one_ne_zero] at heval0

/-- Paper: Complete Example A.7.1.7, p. 572 ("Modulo `h²` it acts by `−1` on the first cohomology of this
summand, since `ℤ[h]/(h², 2 + h) = ℤ/4`"). The ring `S/(h², 2 + h)` is `ℤ/4`, and `q = 1 + h`
becomes `−1` there, so multiplication by `q` reduces to the identity modulo `h` but not modulo `h²`
on the summand `T² ↦ [2]_q T dT`. -/
theorem translation_ambiguity :
    Nonempty (S ⧸ Ideal.span {h ^ 2, 2 + h} ≃+* ZMod 4) ∧
      Ideal.Quotient.mk (Ideal.span {h ^ 2, 2 + h}) (Polynomial.X : S) = -1 := by
  set I : Ideal S := Ideal.span {h ^ 2, 2 + h}
  have hh2 : h ^ 2 ∈ I := Ideal.subset_span (by simp)
  have h2h : 2 + h ∈ I := Ideal.subset_span (by simp)
  have hX : Ideal.Quotient.mk I (Polynomial.X : S) = -1 := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← map_one (Ideal.Quotient.mk I), ← map_add,
      Ideal.Quotient.eq_zero_iff_mem]
    have hadd : (Polynomial.X : S) + 1 = 2 + h := by rw [h]; ring
    rw [hadd]
    exact h2h
  let φ : S →+* ZMod 4 := (Int.castRingHom (ZMod 4)).comp (Polynomial.evalRingHom (-1 : ℤ))
  have hsurj : Function.Surjective φ := fun z ↦
    ⟨Polynomial.C (z.val : ℤ), by
      dsimp only [φ]
      rw [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C, eq_intCast,
        Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hker : I = RingHom.ker φ := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · change φ (h ^ 2) = 0
        simp only [φ, h, RingHom.comp_apply, Polynomial.coe_evalRingHom, map_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
        decide
      · change φ (2 + h) = 0
        simp only [φ, h, RingHom.comp_apply, Polynomial.coe_evalRingHom, map_add, map_ofNat,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
        decide
    · intro p hp
      have h4 : (4 : S) ∈ I := by
        have h4eq : (4 : S) = h ^ 2 - (h - 2) * (2 + h) := by ring
        rw [h4eq]
        exact I.sub_mem hh2 (I.mul_mem_left _ h2h)
      have hsub : p - Polynomial.C (p.eval (-1)) ∈ I := by
        have hdvd : (Polynomial.X - Polynomial.C (-1 : ℤ)) ∣ (p - Polynomial.C (p.eval (-1))) := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
            sub_self]
        obtain ⟨q, hq⟩ := hdvd
        have hx1 : (Polynomial.X - Polynomial.C (-1 : ℤ) : S) = 2 + h := by
          rw [map_neg, map_one, h]; ring
        rw [hq, hx1]
        exact I.mul_mem_right q h2h
      have hdvd4 : (4 : ℤ) ∣ p.eval (-1) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (p.eval (-1)) 4).mp hp
      obtain ⟨k, hk⟩ := hdvd4
      have hc : Polynomial.C (p.eval (-1)) ∈ I := by
        rw [hk, map_mul, map_ofNat]
        exact I.mul_mem_right _ h4
      have hsum : p = (p - Polynomial.C (p.eval (-1))) + Polynomial.C (p.eval (-1)) := by ring
      rw [hsum]
      exact I.add_mem hsub hc
  exact ⟨⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩, hX⟩

section Sec7b2Adic

open scoped Pointwise
variable {R T M : Type*} [CommRing R] [CommRing T] [Algebra T R] [AddCommGroup M] [Module R M]
  [Module T M] [IsScalarTower T R M]

private theorem sec7b2_adic_mem_pow (r : R) (n : ℕ) {N : Type*} [AddCommGroup N] [Module R N]
    (x : N) :
    x ∈ (Ideal.span {r} : Ideal R) ^ n • (⊤ : Submodule R N) ↔ ∃ y : N, x = r ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

private theorem sec7b2_adic_ext (t : T) (I : Ideal R) (hIt : I = Ideal.span {algebraMap T R t})
    {R' N : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup N] [Module R' N] [Module T N]
    [IsScalarTower T R' N] (I' : Ideal R') (hIt' : I' = Ideal.span {algebraMap T R' t})
    (D₁ D₂ : AdicCompletion I M →ₗ[T] AdicCompletion I' N)
    (hD : ∀ z, D₁ (AdicCompletion.of I M z) = D₂ (AdicCompletion.of I M z)) : D₁ = D₂ := by
  subst hIt hIt'
  have hI : (Ideal.span {algebraMap T R t}).FG := ⟨{algebraMap T R t}, by rw [Finset.coe_singleton]⟩
  refine LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval _ M n x)
  have hmem : x - AdicCompletion.of _ M z ∈
      (Ideal.span {algebraMap T R t}) ^ n • (⊤ : Submodule R (AdicCompletion _ M)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, hz, sub_self]
  obtain ⟨y, hy⟩ := (sec7b2_adic_mem_pow _ n _).mp hmem
  have hx : x = AdicCompletion.of _ M z + t ^ n • y := by
    rw [← algebraMap_smul R (t ^ n) y, map_pow, ← hy, add_sub_cancel]
  have hw : (D₁ - D₂) x = algebraMap T R' t ^ n • (D₁ - D₂) y := by
    rw [hx, map_add, map_smul, LinearMap.sub_apply, hD, sub_self, zero_add,
      ← map_pow, algebraMap_smul]
  have h0 : AdicCompletion.eval _ N n ((D₁ - D₂) x) = 0 := by
    rw [← LinearMap.mem_ker]
    exact AdicCompletion.pow_smul_top_le_ker_eval _ n ((sec7b2_adic_mem_pow _ n _).mpr ⟨_, hw⟩)
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero, AdicCompletion.eval_apply,
    AdicCompletion.eval_apply] at h0
  exact h0

private def sec7b2_adicLevel {R' M' : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup M']
    [Module R' M'] [Module T M'] [IsScalarTower T R' M'] (t : T) (I : Ideal R)
    (hIt : I = Ideal.span {algebraMap T R t}) (I' : Ideal R')
    (hIt' : I' = Ideal.span {algebraMap T R' t}) (D₀ : M →ₗ[T] M') (n : ℕ) :
    M ⧸ (I ^ n • ⊤ : Submodule R M) →ₗ[T] M' ⧸ (I' ^ n • ⊤ : Submodule R' M') :=
  (Submodule.Quotient.restrictScalarsEquiv T (I' ^ n • ⊤ : Submodule R' M')).toLinearMap ∘ₗ
    ((I ^ n • ⊤ : Submodule R M).restrictScalars T).mapQ
      ((I' ^ n • ⊤ : Submodule R' M').restrictScalars T) D₀ (fun x hx ↦ by
        subst hIt hIt'
        obtain ⟨y, rfl⟩ := (sec7b2_adic_mem_pow _ n x).mp hx
        have hy : (algebraMap T R t) ^ n • y = t ^ n • y := by rw [← map_pow, algebraMap_smul]
        rw [Submodule.mem_comap, hy, map_smul, ← algebraMap_smul R' (t ^ n), map_pow]
        exact (Submodule.restrictScalars_mem T _ _).mpr ((sec7b2_adic_mem_pow _ n _).mpr ⟨_, rfl⟩)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv T (I ^ n • ⊤ : Submodule R M)).symm.toLinearMap

private theorem sec7b2_adicLevel_mk {R' M' : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup M']
    [Module R' M'] [Module T M'] [IsScalarTower T R' M'] (t : T) (I : Ideal R)
    (hIt : I = Ideal.span {algebraMap T R t}) (I' : Ideal R')
    (hIt' : I' = Ideal.span {algebraMap T R' t}) (D₀ : M →ₗ[T] M') (n : ℕ) (y : M) :
    sec7b2_adicLevel t I hIt I' hIt' D₀ n (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (D₀ y) := rfl

private theorem sec7b2_adic_extend {R' M' : Type*} [CommRing R'] [Algebra T R'] [AddCommGroup M']
    [Module R' M'] [Module T M'] [IsScalarTower T R' M'] (t : T) (I : Ideal R)
    (hIt : I = Ideal.span {algebraMap T R t}) (I' : Ideal R')
    (hIt' : I' = Ideal.span {algebraMap T R' t}) (D₀ : M →ₗ[T] M') :
    ∃ D : AdicCompletion I M →ₗ[T] AdicCompletion I' M',
      ∀ z, D (AdicCompletion.of I M z) = AdicCompletion.of I' M' (D₀ z) := by
  have hcompat (x : AdicCompletion I M) {m n : ℕ} (hmn : m ≤ n) :
      AdicCompletion.transitionMap I' M' hmn (sec7b2_adicLevel t I hIt I' hIt' D₀ n (x.val n)) =
        sec7b2_adicLevel t I hIt I' hIt' D₀ m (x.val m) := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have ht (k l : ℕ) (hkl : k ≤ l) (w : M') : AdicCompletion.transitionMap I' M' hkl
        (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl
    have ht' (k l : ℕ) (hkl : k ≤ l) (w : M) : AdicCompletion.transitionMap I M hkl
        (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := rfl
    rw [← x.property hmn, ← hy, sec7b2_adicLevel_mk, ht, ht', sec7b2_adicLevel_mk]
  refine ⟨{
    toFun := fun x ↦ ⟨fun n ↦ sec7b2_adicLevel t I hIt I' hIt' D₀ n (x.val n),
      fun hmn ↦ hcompat x hmn⟩
    map_add' := fun x y ↦ AdicCompletion.ext fun n ↦
      map_add (sec7b2_adicLevel t I hIt I' hIt' D₀ n) (x.val n) (y.val n)
    map_smul' := fun c x ↦ AdicCompletion.ext fun n ↦
      map_smul (sec7b2_adicLevel t I hIt I' hIt' D₀ n) c (x.val n) }, fun z ↦ ?_⟩
  refine AdicCompletion.ext fun n ↦ ?_
  simp only [LinearMap.coe_mk, AdicCompletion.of_apply, Submodule.mkQ_apply]
  exact sec7b2_adicLevel_mk t I hIt I' hIt' D₀ n z

private theorem sec7b2_completion_of_eq (p : P[1]) :
    AdicCompletion.of (hIdeal P[1]) P[1] p =
      algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) p := by
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

end Sec7b2Adic

section Sec7b2Iso

private def sec7b2_polyEquivMv : Polynomial S ≃ₐ[S] P[1] :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : P[1]))
    (MvPolynomial.aeval fun _ : Fin 1 ↦ (Polynomial.X : Polynomial S))
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [Fin.eq_zero i]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Polynomial.aeval_X])
    (Polynomial.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.aeval_X, MvPolynomial.aeval_X]))

private theorem sec7b2_polyEquivMv_apply (p : Polynomial S) :
    sec7b2_polyEquivMv p = p.eval₂ MvPolynomial.C (MvPolynomial.X 0) := by
  change Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : P[1]) p = _
  rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]

private theorem sec7b2_polyEquivMv_X_pow (n : ℕ) :
    sec7b2_polyEquivMv (Polynomial.X ^ n) = MvPolynomial.X 0 ^ n := by
  rw [map_pow, sec7b2_polyEquivMv_apply, Polynomial.eval₂_X]

private def sec7b2_polyLift {M : Type*} [AddCommGroup M] [Module S M] (f : ℕ → M) :
    Polynomial S →ₗ[S] M :=
  (Finsupp.lsum S fun n : ℕ ↦ LinearMap.toSpanSingleton S M (f n)).comp
    (AddMonoidAlgebra.coeffLinearEquiv S).toLinearMap

private theorem sec7b2_polyLift_X_pow {M : Type*} [AddCommGroup M] [Module S M]
    (f : ℕ → M) (n : ℕ) : sec7b2_polyLift f (Polynomial.X ^ n) = f n := by
  rw [sec7b2_polyLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← Polynomial.monomial_one_right_eq_X_pow]
  have hs : (AddMonoidAlgebra.coeffLinearEquiv S) (Polynomial.monomial n (1 : S)) =
      Finsupp.single n (1 : S) := Polynomial.coeff_monomial n (1 : S)
  rw [hs, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]

private theorem sec7b2_poly_ext {M : Type*} [AddCommGroup M] [Module S M]
    (L₁ L₂ : Polynomial S →ₗ[S] M) (hL : ∀ n : ℕ, L₁ (Polynomial.X ^ n) = L₂ (Polynomial.X ^ n)) :
    L₁ = L₂ := by
  refine LinearMap.ext fun p ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul, hL]

private theorem sec7b2_mv_ext {M : Type*} [AddCommGroup M] [Module S M]
    (L₁ L₂ : P[1] →ₗ[S] M)
    (hL : ∀ n : ℕ, L₁ (MvPolynomial.X 0 ^ n) = L₂ (MvPolynomial.X 0 ^ n)) : L₁ = L₂ := by
  have heq : L₁.comp sec7b2_polyEquivMv.toLinearMap = L₂.comp sec7b2_polyEquivMv.toLinearMap :=
    sec7b2_poly_ext _ _ fun n ↦ by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, sec7b2_polyEquivMv_X_pow, hL]
  refine LinearMap.ext fun p ↦ ?_
  have h1 := LinearMap.congr_fun heq (sec7b2_polyEquivMv.symm p)
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] using h1

private theorem sec7b2_transPoly_decomp (n : ℕ) :
    transPoly n = Polynomial.X ^ n +
      ∑ k : Fin n, (transPoly n).coeff k.val • Polynomial.X ^ k.val := by
  obtain ⟨hmon, hdeg⟩ := transPoly_monic n
  have hcoeff : (transPoly n).coeff n = 1 := by
    have hlc : (transPoly n).coeff (transPoly n).natDegree = 1 := hmon.leadingCoeff
    rwa [hdeg] at hlc
  have hsum := Polynomial.as_sum_range_C_mul_X_pow (transPoly n)
  rw [hdeg, Finset.sum_range_succ, hcoeff, map_one, one_mul, add_comm,
    ← Fin.sum_univ_eq_sum_range] at hsum
  simpa only [Polynomial.smul_eq_C_mul] using hsum

private def sec7b2_invPoly : ℕ → Polynomial S
  | n => Polynomial.X ^ n -
      ∑ k : Fin n, (transPoly n).coeff k.val • sec7b2_invPoly k.val

private def sec7b2_fwdPoly : Polynomial S →ₗ[S] Polynomial S :=
  sec7b2_polyLift transPoly

private def sec7b2_bwdPoly : Polynomial S →ₗ[S] Polynomial S :=
  sec7b2_polyLift sec7b2_invPoly

private theorem sec7b2_bwd_comp_fwd :
    sec7b2_bwdPoly.comp sec7b2_fwdPoly = LinearMap.id := by
  refine sec7b2_poly_ext _ _ fun n ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, sec7b2_fwdPoly, sec7b2_polyLift_X_pow,
    sec7b2_transPoly_decomp n, map_add, map_sum, sec7b2_bwdPoly, sec7b2_polyLift_X_pow]
  have hsum : ∑ k : Fin n, sec7b2_polyLift sec7b2_invPoly
      ((transPoly n).coeff k.val • Polynomial.X ^ k.val) =
      ∑ k : Fin n, (transPoly n).coeff k.val • sec7b2_invPoly k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, sec7b2_polyLift_X_pow]
  rw [hsum, sec7b2_invPoly, sub_add_cancel]

private theorem sec7b2_fwd_invPoly (n : ℕ) :
    sec7b2_fwdPoly (sec7b2_invPoly n) = Polynomial.X ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [sec7b2_invPoly, map_sub, map_sum, sec7b2_fwdPoly, sec7b2_polyLift_X_pow]
    have hsum : ∑ k : Fin n, sec7b2_polyLift transPoly
        ((transPoly n).coeff k.val • sec7b2_invPoly k.val) =
        ∑ k : Fin n, (transPoly n).coeff k.val • Polynomial.X ^ k.val := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      exact congrArg ((transPoly n).coeff k.val • ·) (ih k.val k.isLt)
    rw [hsum]
    exact sub_eq_of_eq_add (sec7b2_transPoly_decomp n)

private theorem sec7b2_fwd_comp_bwd :
    sec7b2_fwdPoly.comp sec7b2_bwdPoly = LinearMap.id :=
  sec7b2_poly_ext _ _ fun n ↦ by
    rw [LinearMap.comp_apply, LinearMap.id_apply, sec7b2_bwdPoly, sec7b2_polyLift_X_pow,
      sec7b2_fwd_invPoly]

private def sec7b2_F0 : P[1] →ₗ[S] P[1] :=
  sec7b2_polyEquivMv.toLinearMap.comp (sec7b2_fwdPoly.comp sec7b2_polyEquivMv.symm.toLinearMap)

private def sec7b2_G0 : P[1] →ₗ[S] P[1] :=
  sec7b2_polyEquivMv.toLinearMap.comp (sec7b2_bwdPoly.comp sec7b2_polyEquivMv.symm.toLinearMap)

private theorem sec7b2_F0_X_pow (n : ℕ) :
    sec7b2_F0 (MvPolynomial.X 0 ^ n) = (transPoly n).eval₂ MvPolynomial.C (MvPolynomial.X 0) := by
  rw [sec7b2_F0, LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, ← sec7b2_polyEquivMv_X_pow, AlgEquiv.symm_apply_apply,
    sec7b2_fwdPoly, sec7b2_polyLift_X_pow, sec7b2_polyEquivMv_apply]

private theorem sec7b2_G0_comp_F0 : sec7b2_G0.comp sec7b2_F0 = LinearMap.id := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [sec7b2_G0, sec7b2_F0, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply, LinearMap.id_apply]
  have h1 := LinearMap.congr_fun sec7b2_bwd_comp_fwd (sec7b2_polyEquivMv.symm p)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [h1, AlgEquiv.apply_symm_apply]

private theorem sec7b2_F0_comp_G0 : sec7b2_F0.comp sec7b2_G0 = LinearMap.id := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [sec7b2_G0, sec7b2_F0, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply, LinearMap.id_apply]
  have h1 := LinearMap.congr_fun sec7b2_fwd_comp_bwd (sec7b2_polyEquivMv.symm p)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [h1, AlgEquiv.apply_symm_apply]

private def sec7b2_Fhat :
    AdicCompletion (hIdeal P[1]) P[1] →ₗ[S] AdicCompletion (hIdeal P[1]) P[1] :=
  (sec7b2_adic_extend h (hIdeal P[1]) rfl (hIdeal P[1]) rfl sec7b2_F0).choose

private def sec7b2_Ghat :
    AdicCompletion (hIdeal P[1]) P[1] →ₗ[S] AdicCompletion (hIdeal P[1]) P[1] :=
  (sec7b2_adic_extend h (hIdeal P[1]) rfl (hIdeal P[1]) rfl sec7b2_G0).choose

private theorem sec7b2_Fhat_alg (p : P[1]) :
    sec7b2_Fhat (algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) p) =
      algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (sec7b2_F0 p) := by
  rw [← sec7b2_completion_of_eq, ← sec7b2_completion_of_eq]
  exact (sec7b2_adic_extend h (hIdeal P[1]) rfl (hIdeal P[1]) rfl sec7b2_F0).choose_spec p

private theorem sec7b2_Ghat_alg (p : P[1]) :
    sec7b2_Ghat (algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) p) =
      algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (sec7b2_G0 p) := by
  rw [← sec7b2_completion_of_eq, ← sec7b2_completion_of_eq]
  exact (sec7b2_adic_extend h (hIdeal P[1]) rfl (hIdeal P[1]) rfl sec7b2_G0).choose_spec p

private theorem sec7b2_Ghat_comp_Fhat : sec7b2_Ghat.comp sec7b2_Fhat = LinearMap.id := by
  refine sec7b2_adic_ext h (hIdeal P[1]) rfl (hIdeal P[1]) rfl _ _ fun p ↦ ?_
  rw [sec7b2_completion_of_eq, LinearMap.comp_apply, LinearMap.id_apply, sec7b2_Fhat_alg,
    sec7b2_Ghat_alg]
  exact congrArg (algebraMap P[1] _) (LinearMap.congr_fun sec7b2_G0_comp_F0 p)

private theorem sec7b2_Fhat_comp_Ghat : sec7b2_Fhat.comp sec7b2_Ghat = LinearMap.id := by
  refine sec7b2_adic_ext h (hIdeal P[1]) rfl (hIdeal P[1]) rfl _ _ fun p ↦ ?_
  rw [sec7b2_completion_of_eq, LinearMap.comp_apply, LinearMap.id_apply, sec7b2_Ghat_alg,
    sec7b2_Fhat_alg]
  exact congrArg (algebraMap P[1] _) (LinearMap.congr_fun sec7b2_F0_comp_G0 p)

private theorem sec7b2_identityChart_scaling (p : P[1]) :
    (Graph.identityChart 1).scaling 0 (algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) p) =
      algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (Masullo.ADII.jacksonShift 0 p) := by
  let g := Graph.identityChart 1
  have hmap : g.map = AlgHom.id S P[1] := Graph.identityChart_map 1
  have key : (g.scaling 0).toAlgHom.comp (IsScalarTower.toAlgHom S P[1] _) =
      (IsScalarTower.toAlgHom S P[1] _).comp (Masullo.ADII.jacksonShift 0) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [Fin.eq_zero j]
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom]
    have hc := (g.scaling_spec 0).2.2.2 0
    simp only [Chart.coord, hmap, AlgHom.id_apply, ↓reduceIte] at hc
    rw [hc, Masullo.ADII.jacksonShift, MvPolynomial.aeval_X]
    simp only [↓reduceIte, map_mul]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  exact AlgHom.congr_fun key p

private theorem sec7b2_identityChart_jackson (p : P[1]) :
    (Graph.identityChart 1).jackson 0 (algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) p) =
      algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (Masullo.ADII.jacksonPolynomial 0 p) := by
  let g := Graph.identityChart 1
  have hmap : g.map = AlgHom.id S P[1] := Graph.identityChart_map 1
  refine (g.existsUnique_difference 0 _).unique (g.jackson_spec 0 _) ?_
  rw [sec7b2_identityChart_scaling, ← map_sub, ← Masullo.ADII.jacksonPolynomial_difference 0 p,
    map_mul, map_mul, Chart.coord, hmap, AlgHom.id_apply, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

private theorem sec7b2_jacksonShift_polyEquivMv (p : Polynomial S) :
    Masullo.ADII.jacksonShift 0 (sec7b2_polyEquivMv p) =
      sec7b2_polyEquivMv (p.comp (Polynomial.C (Polynomial.X : S) * Polynomial.X)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.add_comp, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
    simp only [map_mul, map_pow, sec7b2_polyEquivMv_apply, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [Masullo.ADII.jacksonShift, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simp only [↓reduceIte, MvPolynomial.algebraMap_eq]

private theorem sec7b2_jackson_transPoly_succ (n : ℕ) :
    Masullo.ADII.jacksonPolynomial 0 (sec7b2_polyEquivMv (transPoly (n + 1))) =
      MvPolynomial.C (qInt (n + 1)) * sec7b2_polyEquivMv (transPoly n) := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hne : MvPolynomial.C h * (MvPolynomial.X (0 : Fin 1) : P[1]) ≠ 0 :=
    mul_ne_zero (fun he ↦ hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
      (MvPolynomial.X_ne_zero 0)
  apply mul_left_cancel₀ hne
  rw [Masullo.ADII.jacksonPolynomial_difference, sec7b2_jacksonShift_polyEquivMv, ← map_sub,
    ← transPoly_jackson n]
  simp only [map_mul, sec7b2_polyEquivMv_apply, Polynomial.eval₂_C, Polynomial.eval₂_X]

private theorem sec7b2_jackson_F0 (p : P[1]) :
    Masullo.ADII.jacksonPolynomial 0 (sec7b2_F0 p) =
      sec7b2_F0 (Masullo.ADII.jacksonPolynomial 0 p) := by
  have hlin : (Masullo.ADII.jacksonPolynomial (0 : Fin 1)).comp sec7b2_F0 =
      sec7b2_F0.comp (Masullo.ADII.jacksonPolynomial (0 : Fin 1)) := by
    refine sec7b2_mv_ext _ _ fun n ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sec7b2_F0_X_pow,
      Masullo.ADII.jacksonPolynomial_X_pow]
    cases n with
    | zero =>
      have h0 : transPoly 0 = 1 := rfl
      have hq0 : qInt 0 = 0 := by
        simp only [Masullo.ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty]
      rw [h0, Polynomial.eval₂_one, hq0, map_zero, zero_mul, map_zero]
      have hx0 := Masullo.ADII.jacksonPolynomial_X_pow (0 : Fin 1) 0
      simpa only [pow_zero, hq0, map_zero, zero_mul] using hx0
    | succ m =>
      rw [← sec7b2_polyEquivMv_apply, sec7b2_jackson_transPoly_succ, Nat.add_sub_cancel,
        ← MvPolynomial.smul_eq_C_mul (MvPolynomial.X 0 ^ m) (qInt (m + 1)), map_smul,
        sec7b2_F0_X_pow, ← sec7b2_polyEquivMv_apply, MvPolynomial.smul_eq_C_mul]
  exact LinearMap.congr_fun hlin p

private theorem sec7b2_jackson_Fhat :
    ((Graph.identityChart 1).jackson 0).comp sec7b2_Fhat =
      sec7b2_Fhat.comp ((Graph.identityChart 1).jackson 0) := by
  refine sec7b2_adic_ext h (hIdeal P[1]) rfl (hIdeal P[1]) rfl _ _ fun p ↦ ?_
  rw [sec7b2_completion_of_eq, LinearMap.comp_apply, LinearMap.comp_apply, sec7b2_Fhat_alg,
    sec7b2_identityChart_jackson, sec7b2_identityChart_jackson, sec7b2_Fhat_alg, sec7b2_jackson_F0]

private theorem sec7b2_jackson_Ghat :
    ((Graph.identityChart 1).jackson 0).comp sec7b2_Ghat =
      sec7b2_Ghat.comp ((Graph.identityChart 1).jackson 0) := by
  calc ((Graph.identityChart 1).jackson 0).comp sec7b2_Ghat
      = (sec7b2_Ghat.comp sec7b2_Fhat).comp
          (((Graph.identityChart 1).jackson 0).comp sec7b2_Ghat) := by
        rw [sec7b2_Ghat_comp_Fhat, LinearMap.id_comp]
    _ = sec7b2_Ghat.comp
          ((sec7b2_Fhat.comp ((Graph.identityChart 1).jackson 0)).comp sec7b2_Ghat) := by
        rfl
    _ = sec7b2_Ghat.comp
          ((((Graph.identityChart 1).jackson 0).comp sec7b2_Fhat).comp sec7b2_Ghat) := by
        rw [sec7b2_jackson_Fhat]
    _ = sec7b2_Ghat.comp
          (((Graph.identityChart 1).jackson 0).comp (sec7b2_Fhat.comp sec7b2_Ghat)) := by
        rfl
    _ = sec7b2_Ghat.comp ((Graph.identityChart 1).jackson 0) := by
        rw [sec7b2_Fhat_comp_Ghat, LinearMap.comp_id]

private def sec7b2_liftComplexHom
    (φ : AdicCompletion (hIdeal P[1]) P[1] →ₗ[S] AdicCompletion (hIdeal P[1]) P[1])
    (hφ : ((Graph.identityChart 1).jackson 0).comp φ =
      φ.comp ((Graph.identityChart 1).jackson 0)) :
    (Graph.identityChart 1).complex ⟶ (Graph.identityChart 1).complex where
  f r := ModuleCat.ofHom (LinearMap.pi fun J : Fin r ↪o Fin 1 ↦ φ.comp (LinearMap.proj J))
  comm' r r' hr := by
    cases hr
    have hd : (Graph.identityChart 1).complex.d r (r + 1) =
        ModuleCat.ofHom ((Graph.identityChart 1).differential r) :=
      CochainComplex.of_d (fun b ↦ ModuleCat.of S
        ((Fin b ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1]))
        (fun b ↦ ModuleCat.ofHom ((Graph.identityChart 1).differential b)) r
    rw [hd]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun ω ↦ funext fun J ↦ ?_
    let ω' : (Fin r ↪o Fin 1) → AdicCompletion (hIdeal P[1]) P[1] := ω
    change ((Graph.identityChart 1).differential r (fun K ↦ φ (ω' K))) J =
      φ (((Graph.identityChart 1).differential r ω') J)
    simp only [Chart.differential_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.eq_zero (J a)]
    exact congrArg (((-1 : S) ^ a.val) • ·)
      (LinearMap.congr_fun hφ (ω' (a.succAboveOrderEmb.trans J)))

private def sec7b2_e : (Graph.identityChart 1).complex ≅ (Graph.identityChart 1).complex where
  hom := sec7b2_liftComplexHom sec7b2_Fhat sec7b2_jackson_Fhat
  inv := sec7b2_liftComplexHom sec7b2_Ghat sec7b2_jackson_Ghat
  hom_inv_id := by
    ext r ω
    funext J
    change sec7b2_Ghat (sec7b2_Fhat (ω J)) = ω J
    exact LinearMap.congr_fun sec7b2_Ghat_comp_Fhat (ω J)
  inv_hom_id := by
    ext r ω
    funext J
    change sec7b2_Fhat (sec7b2_Ghat (ω J)) = ω J
    exact LinearMap.congr_fun sec7b2_Fhat_comp_Ghat (ω J)

end Sec7b2Iso

section Sec7b2Homotopy

open scoped Classical

private def sec7b2_a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + 1

local notation "A2" => P[1 + 1]
local notation "Loc2" => Localization (scalarDenoms P[1 + 1])
local notation "ι2" => algebraMap P[1 + 1] (Localization (scalarDenoms P[1 + 1]))
local notation "T2" => (MvPolynomial.X (Fin.castAdd 1 (0 : Fin 1)) : P[1 + 1])
local notation "U2" => (MvPolynomial.X (Fin.natAdd 1 (0 : Fin 1)) : P[1 + 1])
local notation "H1" => AdicCompletion (hIdeal P[1]) P[1]
local notation "Ha" => AdicCompletion (hIdeal P[1 + 1]) (Graph.span sec7b2_a)

private theorem sec7b2_power_add (x y : A2) (k : ℕ) :
    (Graph.presentation sec7b2_a).power k (ι2 (x + y)) =
      ∑ i ∈ Finset.range (k + 1),
        (Graph.presentation sec7b2_a).power i (ι2 x) *
          (Graph.presentation sec7b2_a).power (k - i) (ι2 y) := by
  apply (Graph.presentation sec7b2_a).localization_injective
  simp only [map_add, map_sum, map_mul, Presentation.power_spec, Presentation.powerInL',
    add_mul, (Graph.presentation sec7b2_a).powerLambda.lambda_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Nat.add_sub_of_le hi', pow_add, Nat.add_sub_cancel_left]
  ac_rfl

private theorem sec7b2_power_U_sub_one (k : ℕ) :
    ι2 (algebraMap S A2 (Masullo.ADII.d k)) *
      (Graph.presentation sec7b2_a).power k (ι2 (U2 - 1)) =
    ι2 ((transPoly k).eval₂ MvPolynomial.C U2) := by
  let U := Graph.presentation sec7b2_a
  have h1 : U.lambda.IsLine (1 : A2) := U.special.isLine_one
  have hU : U.lambda.IsLine U2 := (Graph.presentation_spec sec7b2_a).2.2 (Fin.natAdd 1 0)
  have heval : (transPoly k).eval₂ MvPolynomial.C U2 =
      ∏ i ∈ Finset.range k, (U2 - MvPolynomial.C ((Polynomial.X : S) ^ i)) := by
    change Polynomial.eval₂RingHom MvPolynomial.C U2 (transPoly k) = _
    rw [transPoly, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
  rw [U.power_sub_lines 1 U2 h1 hU k, heval, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_one, MvPolynomial.algebraMap_eq, map_pow]

private theorem sec7b2_power_T (k : ℕ) :
    ι2 (algebraMap S A2 (Masullo.ADII.d k)) *
      (Graph.presentation sec7b2_a).power k (ι2 T2) =
    ι2 (T2 ^ k) := by
  let U := Graph.presentation sec7b2_a
  have h0 : U.lambda.IsLine (0 : A2) := TauCeti.PreLambdaStructure.isLine_zero U.lambda
  have hT : U.lambda.IsLine T2 := (Graph.presentation_spec sec7b2_a).2.2 (Fin.castAdd 1 0)
  have hsub := U.power_sub_lines 0 T2 h0 hT k
  rw [sub_zero] at hsub
  rw [hsub, map_pow]
  simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_range]

private def sec7b2_B (m : ℕ) : Graph.span sec7b2_a :=
  ∑ r ∈ Finset.range (m + 1),
    (MvPolynomial.C (∏ j ∈ Finset.Ico (m - r) m, qInt (j + 1)) * T2 ^ (m - r)) •
      Graph.basisVector sec7b2_a (fun _ ↦ r + 1)

private theorem sec7b2_qInt_smul_B (m : ℕ) :
    qInt (m + 1) • sec7b2_B m =
      Graph.polynomial sec7b2_a ((transPoly (m + 1)).eval₂ MvPolynomial.C U2) -
        Graph.polynomial sec7b2_a (T2 ^ (m + 1)) := by
  apply Subtype.ext
  let U := Graph.presentation sec7b2_a
  have heq : U2 - 1 = Graph.equation sec7b2_a 0 + T2 := by
    rw [Graph.equation, Graph.left, sec7b2_a, map_add, MvPolynomial.rename_X, map_one]
    ring
  have hadd := sec7b2_power_add (Graph.equation sec7b2_a 0) T2 (m + 1)
  rw [← heq, Finset.sum_range_succ'] at hadd
  have hmul := congrArg (ι2 (algebraMap S A2 (Masullo.ADII.d (m + 1))) * ·) hadd
  rw [sec7b2_power_U_sub_one (m + 1), mul_add, U.power_zero, one_mul, Nat.sub_zero,
    sec7b2_power_T (m + 1), Finset.mul_sum] at hmul
  have hsum : ∑ r ∈ Finset.range (m + 1),
      ι2 (algebraMap S A2 (Masullo.ADII.d (m + 1))) *
        (U.power (r + 1) (ι2 (Graph.equation sec7b2_a 0)) * U.power (m + 1 - (r + 1)) (ι2 T2)) =
      ι2 (algebraMap S A2 (qInt (m + 1))) * (sec7b2_B m).val := by
    simp only [sec7b2_B, Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hd : Masullo.ADII.d (m + 1) =
        qInt (m + 1) * (∏ j ∈ Finset.Ico (m - r) m, qInt (j + 1)) * Masullo.ADII.d (m - r) := by
      rw [Masullo.ADII.d_eq_prod, Finset.prod_range_succ, Masullo.ADII.d_eq_prod,
        ← Finset.prod_range_mul_prod_Ico (fun j ↦ qInt (j + 1)) (Nat.sub_le m r)]
      ring
    have hsub : m + 1 - (r + 1) = m - r := Nat.succ_sub_succ m r
    have hbas : (Graph.basisVector sec7b2_a (fun _ ↦ r + 1)).val =
        U.power (r + 1) (ι2 (Graph.equation sec7b2_a 0)) := by
      simp only [Graph.basisVector, Graph.mixed, Graph.symbol, Fin.prod_univ_one]
      rfl
    rw [hsub, hbas, hd, map_mul, map_mul, map_mul, map_mul, map_mul,
      MvPolynomial.algebraMap_eq]
    calc ι2 (MvPolynomial.C (qInt (m + 1))) *
          ι2 (MvPolynomial.C (∏ j ∈ Finset.Ico (m - r) m, qInt (j + 1))) *
          ι2 (MvPolynomial.C (Masullo.ADII.d (m - r))) *
          (U.power (r + 1) (ι2 (Graph.equation sec7b2_a 0)) * U.power (m - r) (ι2 T2))
        = ι2 (MvPolynomial.C (qInt (m + 1))) *
            (ι2 (MvPolynomial.C (∏ j ∈ Finset.Ico (m - r) m, qInt (j + 1))) *
              (ι2 (algebraMap S A2 (Masullo.ADII.d (m - r))) * U.power (m - r) (ι2 T2)) *
              U.power (r + 1) (ι2 (Graph.equation sec7b2_a 0))) := by
          rw [MvPolynomial.algebraMap_eq]; ring
      _ = _ := by rw [sec7b2_power_T (m - r)]
  rw [hsum] at hmul
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Graph.polynomial]
  have hsmul : qInt (m + 1) • (sec7b2_B m).val =
      ι2 (algebraMap S A2 (qInt (m + 1))) * (sec7b2_B m).val := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply S A2 Loc2]
  rw [hsmul]
  exact eq_sub_of_add_eq hmul.symm

private theorem sec7b2_localPartial_alg (j : Fin (1 + 1)) (p : A2) :
    localPartial j (ι2 p) = ι2 (Masullo.ADII.jacksonPolynomial j p) := by
  have h1 := localPartial_fraction j p 1
  simpa only [IsLocalization.mk'_one] using h1

private theorem sec7b2_jackson_of_diff (k : Fin (1 + 1)) (b c : A2)
    (hb : MvPolynomial.C h * MvPolynomial.X k * c = Masullo.ADII.jacksonShift k b - b) :
    Masullo.ADII.jacksonPolynomial k b = c := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hne : MvPolynomial.C h * (MvPolynomial.X k : A2) ≠ 0 :=
    mul_ne_zero (fun he ↦ hh ((MvPolynomial.C_injective _ _) (he.trans (map_zero _).symm)))
      (MvPolynomial.X_ne_zero k)
  exact mul_left_cancel₀ hne ((Masullo.ADII.jacksonPolynomial_difference k b).trans hb.symm)

private theorem sec7b2_jackson_rename (v : Fin 1 → Fin (1 + 1)) (p : P[1]) :
    Masullo.ADII.jacksonPolynomial (v 0) (MvPolynomial.rename v p) =
      MvPolynomial.rename v (Masullo.ADII.jacksonPolynomial 0 p) := by
  apply sec7b2_jackson_of_diff
  have hshift : (Masullo.ADII.jacksonShift (v 0)).comp (MvPolynomial.rename v) =
      (MvPolynomial.rename v).comp (Masullo.ADII.jacksonShift 0) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [Fin.eq_zero k]
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Masullo.ADII.jacksonShift,
      MvPolynomial.aeval_X, ↓reduceIte, map_mul, MvPolynomial.rename_C]
  have hl := AlgHom.congr_fun hshift p
  simp only [AlgHom.comp_apply] at hl
  rw [hl, ← map_sub, ← Masullo.ADII.jacksonPolynomial_difference, map_mul, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_X]

private theorem sec7b2_jackson_rename_off (v : Fin 1 → Fin (1 + 1)) (w : Fin (1 + 1))
    (hw : w ∉ Set.range v) (p : P[1]) :
    Masullo.ADII.jacksonPolynomial w (MvPolynomial.rename v p) = 0 := by
  apply sec7b2_jackson_of_diff
  have hshift : (Masullo.ADII.jacksonShift w).comp (MvPolynomial.rename v) =
      MvPolynomial.rename v := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    have hne : v k ≠ w := fun he ↦ hw ⟨k, he⟩
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, Masullo.ADII.jacksonShift,
      MvPolynomial.aeval_X, ite_eq_right hne]
  have hl := AlgHom.congr_fun hshift p
  simp only [AlgHom.comp_apply] at hl
  rw [hl, sub_self, mul_zero]

private theorem sec7b2_rename_natAdd_eval (p : Polynomial S) :
    MvPolynomial.rename (Fin.natAdd 1) (sec7b2_polyEquivMv p) = p.eval₂ MvPolynomial.C U2 := by
  rw [sec7b2_polyEquivMv_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.eval₂_add]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, map_pow,
      MvPolynomial.rename_C, MvPolynomial.rename_X]

private theorem sec7b2_qInt_cancel (m : ℕ) {x y : Loc2}
    (hxy : qInt (m + 1) • x = qInt (m + 1) • y) : x = y := by
  have hmem : algebraMap S A2 (qInt (m + 1)) ∈ scalarDenoms A2 :=
    Submonoid.subset_closure (Set.mem_range_self m)
  have hu : IsUnit (ι2 (algebraMap S A2 (qInt (m + 1)))) :=
    IsLocalization.map_units (M := scalarDenoms A2) Loc2 ⟨_, hmem⟩
  have hmul : ι2 (algebraMap S A2 (qInt (m + 1))) * x =
      ι2 (algebraMap S A2 (qInt (m + 1))) * y := by
    simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply S A2 Loc2] using hxy
  exact hu.mul_left_cancel hmul

private theorem sec7b2_localPartial_zero_B (m : ℕ) :
    localPartial (Fin.castAdd 1 (0 : Fin 1)) (sec7b2_B m).val = -ι2 (T2 ^ m) := by
  apply sec7b2_qInt_cancel m
  have hB := congrArg (fun z : Graph.span sec7b2_a ↦
      localPartial (Fin.castAdd 1 (0 : Fin 1)) z.val) (sec7b2_qInt_smul_B m)
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Graph.polynomial, map_smul, map_sub,
    sec7b2_localPartial_alg] at hB
  have hU0 : Masullo.ADII.jacksonPolynomial (Fin.castAdd 1 (0 : Fin 1))
      ((transPoly (m + 1)).eval₂ MvPolynomial.C U2) = 0 := by
    rw [← sec7b2_rename_natAdd_eval]
    exact sec7b2_jackson_rename_off (Fin.natAdd 1) (Fin.castAdd 1 0)
      (by rintro ⟨k, hk⟩; rw [Fin.eq_zero k] at hk; exact absurd hk (by decide)) _
  have hT0 : Masullo.ADII.jacksonPolynomial (Fin.castAdd 1 (0 : Fin 1)) (T2 ^ (m + 1)) =
      MvPolynomial.C (qInt (m + 1)) * T2 ^ m := by
    simpa only [Nat.add_sub_cancel] using
      Masullo.ADII.jacksonPolynomial_X_pow (Fin.castAdd 1 (0 : Fin 1)) (m + 1)
  rw [hU0, hT0, map_zero, zero_sub, ← MvPolynomial.smul_eq_C_mul,
    show ι2 (qInt (m + 1) • T2 ^ m) = qInt (m + 1) • ι2 (T2 ^ m) from
      ((Algebra.linearMap A2 Loc2).restrictScalars S).map_smul _ _, ← smul_neg] at hB
  exact hB

private theorem sec7b2_localPartial_one_B (m : ℕ) :
    localPartial (Fin.natAdd 1 (0 : Fin 1)) (sec7b2_B m).val =
      ι2 ((transPoly m).eval₂ MvPolynomial.C U2) := by
  apply sec7b2_qInt_cancel m
  have hB := congrArg (fun z : Graph.span sec7b2_a ↦
      localPartial (Fin.natAdd 1 (0 : Fin 1)) z.val) (sec7b2_qInt_smul_B m)
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Graph.polynomial, map_smul, map_sub,
    sec7b2_localPartial_alg] at hB
  have hT1 : Masullo.ADII.jacksonPolynomial (Fin.natAdd 1 (0 : Fin 1)) (T2 ^ (m + 1)) = 0 := by
    have hren : T2 ^ (m + 1) = MvPolynomial.rename (Fin.castAdd 1) (MvPolynomial.X 0 ^ (m + 1)) := by
      rw [map_pow, MvPolynomial.rename_X]
    rw [hren]
    exact sec7b2_jackson_rename_off (Fin.castAdd 1) (Fin.natAdd 1 0)
      (by rintro ⟨k, hk⟩; rw [Fin.eq_zero k] at hk; exact absurd hk (by decide)) _
  have hU1 : Masullo.ADII.jacksonPolynomial (Fin.natAdd 1 (0 : Fin 1))
      ((transPoly (m + 1)).eval₂ MvPolynomial.C U2) =
      qInt (m + 1) • ((transPoly m).eval₂ MvPolynomial.C U2) := by
    rw [← sec7b2_rename_natAdd_eval]
    rw [sec7b2_jackson_rename (Fin.natAdd 1) (sec7b2_polyEquivMv (transPoly (m + 1))),
      sec7b2_jackson_transPoly_succ, map_mul, MvPolynomial.rename_C,
      sec7b2_rename_natAdd_eval, MvPolynomial.smul_eq_C_mul]
  rw [hT1, hU1, map_zero, sub_zero,
    show ι2 (qInt (m + 1) • (transPoly m).eval₂ MvPolynomial.C U2) =
      qInt (m + 1) • ι2 ((transPoly m).eval₂ MvPolynomial.C U2) from
      ((Algebra.linearMap A2 Loc2).restrictScalars S).map_smul _ _] at hB
  exact hB

private def sec7b2_H0 : P[1] →ₗ[S] Graph.span sec7b2_a :=
  (sec7b2_polyLift sec7b2_B).comp sec7b2_polyEquivMv.symm.toLinearMap

private theorem sec7b2_H0_X_pow (m : ℕ) : sec7b2_H0 (MvPolynomial.X 0 ^ m) = sec7b2_B m := by
  rw [sec7b2_H0, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, ← sec7b2_polyEquivMv_X_pow,
    AlgEquiv.symm_apply_apply, sec7b2_polyLift_X_pow]

private def sec7b2_Hhat : H1 →ₗ[S] Ha :=
  (sec7b2_adic_extend h (hIdeal P[1]) rfl (hIdeal A2) rfl sec7b2_H0).choose

private theorem sec7b2_Hhat_alg (p : P[1]) :
    sec7b2_Hhat (algebraMap P[1] H1 p) = AdicCompletion.of (hIdeal A2) _ (sec7b2_H0 p) := by
  rw [← sec7b2_completion_of_eq]
  exact (sec7b2_adic_extend h (hIdeal P[1]) rfl (hIdeal A2) rfl sec7b2_H0).choose_spec p

private def sec7b2_idEmb1 : Fin 1 ↪o Fin 1 := RelEmbedding.refl (· ≤ ·)

private theorem sec7b2_fin1Emb_eq (J : Fin 1 ↪o Fin 1) : J = sec7b2_idEmb1 :=
  RelEmbedding.ext fun i ↦ by rw [Fin.eq_zero i, Fin.eq_zero (J 0)]; rfl

private theorem sec7b2_fin0Emb_eq {k : ℕ} (J J' : Fin 0 ↪o Fin k) : J = J' :=
  RelEmbedding.ext fun i ↦ Fin.elim0 i

private theorem sec7b2_iX_deg0 (p : P[1]) (I : Fin 0 ↪o Fin (1 + 1)) :
    ((Graph.iX sec7b2_a).f 0).hom (fun _ ↦ algebraMap P[1] H1 p) I =
      AdicCompletion.of (hIdeal A2) _
        (Graph.polynomial sec7b2_a (MvPolynomial.rename (Fin.castAddOrderEmb 1) p)) := by
  have hf := congrFun ((Graph.factors_spec sec7b2_a).1 0 OrderEmbedding.ofIsEmpty p) I
  have h1 : (fun J : Fin 0 ↪o Fin 1 ↦
      if J = OrderEmbedding.ofIsEmpty then algebraMap P[1] H1 p else 0) =
      fun _ ↦ algebraMap P[1] H1 p :=
    funext fun J ↦ by rw [sec7b2_fin0Emb_eq J OrderEmbedding.ofIsEmpty, ite_eq_left rfl]
  rw [h1] at hf
  rw [sec7b2_fin0Emb_eq I (OrderEmbedding.ofIsEmpty.trans (Fin.castAddOrderEmb 1))] at hf ⊢
  rwa [ite_eq_left rfl] at hf

private theorem sec7b2_iY_deg0 (p : P[1]) (I : Fin 0 ↪o Fin (1 + 1)) :
    ((Graph.iY sec7b2_a).f 0).hom (fun _ ↦ algebraMap P[1] H1 p) I =
      AdicCompletion.of (hIdeal A2) _
        (Graph.polynomial sec7b2_a (MvPolynomial.rename (Fin.natAddOrderEmb 1) p)) := by
  have hf := congrFun ((Graph.factors_spec sec7b2_a).2 0 OrderEmbedding.ofIsEmpty p) I
  have h1 : (fun J : Fin 0 ↪o Fin 1 ↦
      if J = OrderEmbedding.ofIsEmpty then algebraMap P[1] H1 p else 0) =
      fun _ ↦ algebraMap P[1] H1 p :=
    funext fun J ↦ by rw [sec7b2_fin0Emb_eq J OrderEmbedding.ofIsEmpty, ite_eq_left rfl]
  rw [h1] at hf
  rw [sec7b2_fin0Emb_eq I (OrderEmbedding.ofIsEmpty.trans (Fin.natAddOrderEmb 1))] at hf ⊢
  rwa [ite_eq_left rfl] at hf

private theorem sec7b2_iX_deg1 (p : P[1]) (I : Fin 1 ↪o Fin (1 + 1)) :
    ((Graph.iX sec7b2_a).f 1).hom (fun _ ↦ algebraMap P[1] H1 p) I =
      if I = sec7b2_idEmb1.trans (Fin.castAddOrderEmb 1) then
        AdicCompletion.of (hIdeal A2) _
          (Graph.polynomial sec7b2_a (MvPolynomial.rename (Fin.castAddOrderEmb 1) p))
      else 0 := by
  have hf := congrFun ((Graph.factors_spec sec7b2_a).1 1 sec7b2_idEmb1 p) I
  have h1 : (fun J : Fin 1 ↪o Fin 1 ↦
      if J = sec7b2_idEmb1 then algebraMap P[1] H1 p else 0) =
      fun _ ↦ algebraMap P[1] H1 p :=
    funext fun J ↦ by rw [sec7b2_fin1Emb_eq J, ite_eq_left rfl]
  rw [h1] at hf
  exact hf

private theorem sec7b2_iY_deg1 (p : P[1]) (I : Fin 1 ↪o Fin (1 + 1)) :
    ((Graph.iY sec7b2_a).f 1).hom (fun _ ↦ algebraMap P[1] H1 p) I =
      if I = sec7b2_idEmb1.trans (Fin.natAddOrderEmb 1) then
        AdicCompletion.of (hIdeal A2) _
          (Graph.polynomial sec7b2_a (MvPolynomial.rename (Fin.natAddOrderEmb 1) p))
      else 0 := by
  have hf := congrFun ((Graph.factors_spec sec7b2_a).2 1 sec7b2_idEmb1 p) I
  have h1 : (fun J : Fin 1 ↪o Fin 1 ↦
      if J = sec7b2_idEmb1 then algebraMap P[1] H1 p else 0) =
      fun _ ↦ algebraMap P[1] H1 p :=
    funext fun J ↦ by rw [sec7b2_fin1Emb_eq J, ite_eq_left rfl]
  rw [h1] at hf
  exact hf

private def sec7b2_H_hom (i j : ℕ) :
    (Graph.identityChart 1).complex.X i ⟶ (Graph.complex sec7b2_a).X j :=
  match i, j with
  | 1, 0 => ModuleCat.ofHom (LinearMap.pi fun _ : Fin 0 ↪o Fin (1 + 1) ↦
      sec7b2_Hhat.comp (LinearMap.proj sec7b2_idEmb1))
  | _, _ => 0

private def sec7b2_H : Homotopy (sec7b2_e.hom ≫ Graph.iY sec7b2_a) (Graph.iX sec7b2_a) where
  hom := sec7b2_H_hom
  zero i j hij := by
    match i, j with
    | 1, 0 => exact absurd rfl hij
    | 0, _ => rfl
    | 1, _ + 1 => rfl
    | _ + 2, _ => rfl
  comm i := by
    match i with
    | 0 =>
      rw [dNext_eq sec7b2_H_hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        prevD_eq_zero sec7b2_H_hom 0 (by simp), add_zero]
      have hd0 : (Graph.identityChart 1).complex.d 0 1 =
          ModuleCat.ofHom ((Graph.identityChart 1).differential 0) :=
        CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin 1) → H1))
          (fun b ↦ ModuleCat.ofHom ((Graph.identityChart 1).differential b)) 0
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ω ↦ funext fun I ↦ ?_
      let embed0 : H1 →ₗ[S] ((Fin 0 ↪o Fin 1) → H1) :=
        LinearMap.pi fun _ : Fin 0 ↪o Fin 1 ↦ LinearMap.id
      let L₁ : H1 →ₗ[S] Ha :=
        (LinearMap.proj I).comp (((sec7b2_e.hom ≫ Graph.iY sec7b2_a).f 0).hom.comp embed0)
      let L₂ : H1 →ₗ[S] Ha :=
        (LinearMap.proj I).comp
          ((((Graph.identityChart 1).complex.d 0 1 ≫ sec7b2_H_hom 1 0) +
            (Graph.iX sec7b2_a).f 0).hom.comp embed0)
      have hL : L₁ = L₂ := by
        refine sec7b2_adic_ext h (hIdeal P[1]) rfl (hIdeal A2) rfl L₁ L₂ fun p ↦ ?_
        have hp : L₁.comp (Algebra.linearMap P[1] H1 |>.restrictScalars S) =
            L₂.comp (Algebra.linearMap P[1] H1 |>.restrictScalars S) := by
          refine sec7b2_mv_ext _ _ fun n ↦ ?_
          have hd0_apply : (((Graph.identityChart 1).complex.d 0 1 ≫ sec7b2_H_hom 1 0).hom
              (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ n))) I =
              sec7b2_Hhat (((Graph.identityChart 1).differential 0
                (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ n))) sec7b2_idEmb1) := by
            rw [hd0]; rfl
          change ((Graph.iY sec7b2_a).f 0).hom (fun _ ↦ sec7b2_Fhat (algebraMap P[1] H1
              (MvPolynomial.X 0 ^ n))) I =
            (((Graph.identityChart 1).complex.d 0 1 ≫ sec7b2_H_hom 1 0).hom
              (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ n))) I +
            ((Graph.iX sec7b2_a).f 0).hom (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ n)) I
          rw [hd0_apply, sec7b2_Fhat_alg, sec7b2_F0_X_pow, ← sec7b2_polyEquivMv_apply,
            sec7b2_iY_deg0, sec7b2_iX_deg0, Chart.differential_apply, Fin.sum_univ_one]
          simp only [Fin.val_zero, pow_zero, one_smul, sec7b2_idEmb1, RelEmbedding.refl_apply]
          rw [sec7b2_identityChart_jackson, Masullo.ADII.jacksonPolynomial_X_pow]
          have hrenU : MvPolynomial.rename (Fin.natAddOrderEmb 1) (sec7b2_polyEquivMv (transPoly n)) =
              (transPoly n).eval₂ MvPolynomial.C U2 := sec7b2_rename_natAdd_eval (transPoly n)
          have hrenT : MvPolynomial.rename (Fin.castAddOrderEmb 1) (MvPolynomial.X 0 ^ n) =
              T2 ^ n := by rw [map_pow, MvPolynomial.rename_X]; rfl
          rw [hrenU, hrenT]
          cases n with
          | zero =>
            have hq0 : qInt 0 = 0 := by
              simp only [Masullo.ADII.qInt_eq_sum, Finset.range_zero, Finset.sum_empty]
            have h0 : transPoly 0 = 1 := rfl
            rw [hq0, map_zero, zero_mul, map_zero, map_zero, zero_add, h0, Polynomial.eval₂_one,
              pow_zero]
          | succ m =>
            have hsmulOf : qInt (m + 1) •
                AdicCompletion.of (hIdeal A2) (Graph.span sec7b2_a) (sec7b2_B m) =
                AdicCompletion.of (hIdeal A2) (Graph.span sec7b2_a)
                  (qInt (m + 1) • sec7b2_B m) :=
              (((AdicCompletion.of (hIdeal A2) (Graph.span sec7b2_a)).restrictScalars S).map_smul
                (qInt (m + 1)) (sec7b2_B m)).symm
            rw [Nat.add_sub_cancel, ← MvPolynomial.smul_eq_C_mul,
              show algebraMap P[1] H1 (qInt (m + 1) • MvPolynomial.X 0 ^ m) =
                qInt (m + 1) • algebraMap P[1] H1 (MvPolynomial.X 0 ^ m) from
                ((Algebra.linearMap P[1] H1).restrictScalars S).map_smul _ _,
              map_smul, sec7b2_Hhat_alg, sec7b2_H0_X_pow, hsmulOf, sec7b2_qInt_smul_B m, map_sub,
              sub_add_cancel]
        rw [sec7b2_completion_of_eq]
        exact LinearMap.congr_fun hp p
      have hω : embed0 (ω OrderEmbedding.ofIsEmpty) = ω :=
        funext fun J ↦ congrArg ω (sec7b2_fin0Emb_eq OrderEmbedding.ofIsEmpty J)
      have h1 : ((sec7b2_e.hom ≫ Graph.iY sec7b2_a).f 0).hom
          (embed0 (ω OrderEmbedding.ofIsEmpty)) I =
          (((Graph.identityChart 1).complex.d 0 1 ≫ sec7b2_H_hom 1 0) +
            (Graph.iX sec7b2_a).f 0).hom (embed0 (ω OrderEmbedding.ofIsEmpty)) I :=
        LinearMap.congr_fun hL (ω OrderEmbedding.ofIsEmpty)
      rwa [hω] at h1
    | 1 =>
      rw [dNext_eq sec7b2_H_hom (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
        prevD_eq sec7b2_H_hom (show (ComplexShape.up ℕ).Rel 0 1 from rfl)]
      have h21 : sec7b2_H_hom 2 1 = 0 := rfl
      rw [h21, Limits.comp_zero, zero_add]
      have hd0 : (Graph.complex sec7b2_a).d 0 1 =
          ModuleCat.ofHom (Masullo.ADII.jacksonDifferential (Graph.partialOp sec7b2_a) 0) :=
        CochainComplex.of_d (fun b ↦ ModuleCat.of S ((Fin b ↪o Fin (1 + 1)) → Ha))
          (fun b ↦ ModuleCat.ofHom (Masullo.ADII.jacksonDifferential
            (Graph.partialOp sec7b2_a) b)) 0
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ω ↦ funext fun I ↦ ?_
      let embed1 : H1 →ₗ[S] ((Fin 1 ↪o Fin 1) → H1) :=
        LinearMap.pi fun _ : Fin 1 ↪o Fin 1 ↦ LinearMap.id
      let L₁ : H1 →ₗ[S] Ha :=
        (LinearMap.proj I).comp (((sec7b2_e.hom ≫ Graph.iY sec7b2_a).f 1).hom.comp embed1)
      let L₂ : H1 →ₗ[S] Ha :=
        (LinearMap.proj I).comp
          (((sec7b2_H_hom 1 0 ≫ (Graph.complex sec7b2_a).d 0 1) +
            (Graph.iX sec7b2_a).f 1).hom.comp embed1)
      have hL : L₁ = L₂ := by
        refine sec7b2_adic_ext h (hIdeal P[1]) rfl (hIdeal A2) rfl L₁ L₂ fun p ↦ ?_
        have hp : L₁.comp (Algebra.linearMap P[1] H1 |>.restrictScalars S) =
            L₂.comp (Algebra.linearMap P[1] H1 |>.restrictScalars S) := by
          refine sec7b2_mv_ext _ _ fun m ↦ ?_
          have hd0_apply : ((sec7b2_H_hom 1 0 ≫ (Graph.complex sec7b2_a).d 0 1).hom
              (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ m))) I =
              (Masullo.ADII.jacksonDifferential (Graph.partialOp sec7b2_a) 0
                (fun _ ↦ sec7b2_Hhat (algebraMap P[1] H1 (MvPolynomial.X 0 ^ m)))) I := by
            rw [hd0]; rfl
          change ((Graph.iY sec7b2_a).f 1).hom (fun _ ↦ sec7b2_Fhat (algebraMap P[1] H1
              (MvPolynomial.X 0 ^ m))) I =
            ((sec7b2_H_hom 1 0 ≫ (Graph.complex sec7b2_a).d 0 1).hom
              (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ m))) I +
            ((Graph.iX sec7b2_a).f 1).hom (fun _ ↦ algebraMap P[1] H1 (MvPolynomial.X 0 ^ m)) I
          rw [hd0_apply, sec7b2_Fhat_alg, sec7b2_F0_X_pow, ← sec7b2_polyEquivMv_apply,
            sec7b2_iY_deg1, sec7b2_iX_deg1, sec7b2_Hhat_alg, sec7b2_H0_X_pow]
          simp only [Masullo.ADII.jacksonDifferential, LinearMap.pi_apply, Fin.sum_univ_succ,
            Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul, LinearMap.comp_apply,
            LinearMap.proj_apply]
          rw [Graph.partialOp_of]
          have hrenU : MvPolynomial.rename (Fin.natAddOrderEmb 1)
              (sec7b2_polyEquivMv (transPoly m)) = (transPoly m).eval₂ MvPolynomial.C U2 :=
            sec7b2_rename_natAdd_eval (transPoly m)
          have hrenT : MvPolynomial.rename (Fin.castAddOrderEmb 1) (MvPolynomial.X 0 ^ m) =
              T2 ^ m := by rw [map_pow, MvPolynomial.rename_X]; rfl
          rw [hrenU, hrenT]
          rcases Fin.eq_zero_or_eq_succ (I 0) with hI | ⟨j, hI⟩
          · have hI0 : I = sec7b2_idEmb1.trans (Fin.castAddOrderEmb 1) :=
              RelEmbedding.ext fun k ↦ by rw [Fin.eq_zero k, hI]; rfl
            have hIne : I ≠ sec7b2_idEmb1.trans (Fin.natAddOrderEmb 1) := by
              intro he
              have := DFunLike.congr_fun he 0
              rw [hI] at this
              exact absurd this (by decide)
            rw [ite_eq_right hIne, ite_eq_left hI0]
            have hval : (⟨localPartial (I 0) (sec7b2_B m).val,
                Graph.partial_mem sec7b2_a (I 0) (sec7b2_B m)⟩ : Graph.span sec7b2_a) =
                -Graph.polynomial sec7b2_a (T2 ^ m) := by
              apply Subtype.ext
              change localPartial (I 0) (sec7b2_B m).val = -ι2 (T2 ^ m)
              rw [hI]
              exact sec7b2_localPartial_zero_B m
            rw [hval, map_neg, neg_add_cancel]
          · have hj : j = 0 := Fin.eq_zero j
            subst hj
            have hI1 : I = sec7b2_idEmb1.trans (Fin.natAddOrderEmb 1) :=
              RelEmbedding.ext fun k ↦ by rw [Fin.eq_zero k, hI]; rfl
            have hIne : I ≠ sec7b2_idEmb1.trans (Fin.castAddOrderEmb 1) := by
              intro he
              have := DFunLike.congr_fun he 0
              rw [hI] at this
              exact absurd this (by decide)
            rw [ite_eq_left hI1, ite_eq_right hIne, add_zero]
            have hval : (⟨localPartial (I 0) (sec7b2_B m).val,
                Graph.partial_mem sec7b2_a (I 0) (sec7b2_B m)⟩ : Graph.span sec7b2_a) =
                Graph.polynomial sec7b2_a ((transPoly m).eval₂ MvPolynomial.C U2) := by
              apply Subtype.ext
              change localPartial (I 0) (sec7b2_B m).val =
                ι2 ((transPoly m).eval₂ MvPolynomial.C U2)
              rw [hI]
              exact sec7b2_localPartial_one_B m
            rw [hval]
        rw [sec7b2_completion_of_eq]
        exact LinearMap.congr_fun hp p
      have hω : embed1 (ω sec7b2_idEmb1) = ω :=
        funext fun J ↦ congrArg ω (sec7b2_fin1Emb_eq J).symm
      have h1 : ((sec7b2_e.hom ≫ Graph.iY sec7b2_a).f 1).hom (embed1 (ω sec7b2_idEmb1)) I =
          ((sec7b2_H_hom 1 0 ≫ (Graph.complex sec7b2_a).d 0 1) +
            (Graph.iX sec7b2_a).f 1).hom (embed1 (ω sec7b2_idEmb1)) I :=
        LinearMap.congr_fun hL (ω sec7b2_idEmb1)
      rwa [hω] at h1
    | k + 2 =>
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun ω ↦ ?_
      have hω0 : ω = 0 := funext fun J ↦ by
        have h01 : J 0 = J 1 := by rw [Fin.eq_zero (J 0), Fin.eq_zero (J 1)]
        have hval := congrArg Fin.val (J.injective h01)
        simp only [Fin.val_zero, Fin.val_one] at hval
        exact False.elim (Nat.zero_ne_one hval)
      rw [hω0, map_zero, map_zero]

end Sec7b2Homotopy

section Sec7b2OverHat

private theorem sec7b2_hCompletion_additive : ADII.ToricPresentation.hCompletion.Additive where
  map_add {X Y f g} := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_add]
    exact (congrArg (AdicCompletion.map (Ideal.span (Set.singleton h)))
      (ModuleCat.hom_add f g)).trans (map_add _ _ _)

private theorem sec7b2_overHat_map_eq_of_homotopy {C D : CochainComplex (ModuleCat.{0} S) ℕ}
    {f g : C ⟶ D} (H : Homotopy f g) : overHat.map f = overHat.map g := by
  have := sec7b2_hCompletion_additive
  exact DerivedCategory.Q_map_eq_of_homotopy _
    ((ADII.ToricPresentation.hCompletion.mapHomotopy H).extend ComplexShape.embeddingUpNat)

end Sec7b2OverHat

/-- Paper: Complete Example A.7.1.7, p. 572 ("We denote the cochain isomorphism just constructed by
`F : L_T → L_U` ... Then `d_qH + Hd_q = i_U F − i_T` ... Proposition 3.5.1 now gives `F = i_U⁻¹ i_T`
in `D(Ŝ)`"). On the completed one-variable Aomoto–Jackson complex `L = L_T = L_U` of `S[x]`, with the
graph of the translation `a(x) = x + 1` (so `U = T + 1`), there is a cochain isomorphism `F` sending
`Tⁿ ↦ N_n(U)` in degree zero and `Tⁿ dT ↦ N_n(U) dU` in degree one, together with a homotopy between
`i_U ∘ F` and `i_T` into the graph complex `K_a`, so that `F = i_U⁻¹ i_T` after completion. -/
theorem transGraph :
    let a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + 1
    let L := (Graph.identityChart 1).complex
    let lift := fun z : P[1] ↦ algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) z
    ∃ e : L ≅ L,
      (∀ (r n : ℕ), r ≤ 1 →
        (e.hom.f r).hom (fun _ ↦ lift (MvPolynomial.X 0 ^ n)) =
          (fun _ ↦ lift ((transPoly n).eval₂ MvPolynomial.C (MvPolynomial.X 0)))) ∧
      Nonempty (Homotopy (e.hom ≫ Graph.iY a) (Graph.iX a)) ∧
      overHat.map e.hom ≫ overHat.map (Graph.iY a) = overHat.map (Graph.iX a) := by
  refine ⟨sec7b2_e, fun r n _ ↦ ?_, ⟨sec7b2_H⟩, ?_⟩
  · funext _
    change sec7b2_Fhat (algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (MvPolynomial.X 0 ^ n)) = _
    rw [sec7b2_Fhat_alg, sec7b2_F0_X_pow]
  · rw [← Functor.map_comp]
    exact sec7b2_overHat_map_eq_of_homotopy sec7b2_H

end Translation

end Masullo.ADI.Scholze
