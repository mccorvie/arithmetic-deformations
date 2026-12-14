module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.Ideal.Maps

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete, Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).

Recover the polynomial coordinates from the naturality of the fractional
inclusion and of Frobenius. On the free line a q-dilation eigenvector of
weight m is determined by its value at 1. This argument uses only the public
laws of the two maps on fractions.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open Masullo.ADII.Affine TauCeti
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" e "]" => MvPolynomial (Fin e) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "PC(" U "," p ")" => primeCompletion p (coefficient U)

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
variable (U : ToricPresentation e R) (V : ToricPresentation k R') (p : Nat.Primes)

section Denominators

open MvPolynomial
variable (L : Ambient P[e])

/-- On scalar polynomials the Adams operation preserves evaluation at q = 1. -/
public theorem toric_adams_C (s : S) :
    ∃ t : S, L.lambda.adams p.val (C s) = C t ∧ t.eval 1 = s.eval 1 := by
  let A := L.special.adamsRingHom p.property.ne_zero
  let F : S →+* S := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ p.val)
  have hq : F Polynomial.X = Polynomial.X ^ p.val := Polynomial.eval₂_X _ _
  have he : A.comp C = C.comp F := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · rw [RingHom.comp_apply, RingHom.comp_apply, hq, map_pow]
      exact (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).trans
        (L.adams_q _ p.property.ne_zero)
  let E := Polynomial.evalRingHom (1 : ℤ)
  have hE : E.comp F = E := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · rw [RingHom.comp_apply, hq, map_pow, show E Polynomial.X = 1 from Polynomial.eval_X, one_pow]
  exact ⟨F s, (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) _).symm.trans
    (RingHom.congr_fun he s), RingHom.congr_fun hE s⟩

/-- All the rational and cyclotomic denominators are scalar polynomials
whose value at q = 1 is nonzero. -/
public theorem toric_denominator (d : L.denoms p) :
    ∃ s : S, d.val = C s ∧ s.eval 1 ≠ 0 := by
  let M := (nonZeroDivisors ℤ).comap (Polynomial.evalRingHom 1).toMonoidHom
  have hm : L.denoms p ≤ M.map (C : S →+* P[e]).toMonoidHom := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(z : S), ?_, map_intCast C z⟩
      change Polynomial.evalRingHom (1 : ℤ) (z : S) ∈ nonZeroDivisors ℤ
      rwa [map_intCast, Int.cast_id]
    · rintro _ ⟨j, rfl⟩
      suffices ∃ s : S, (L.lambda.adams p.val)^[j] (algebraMap S P[e] (qInt p.val)) = C s ∧
          s.eval 1 = (p.val : ℤ) by
        obtain ⟨s, hs, h1⟩ := this
        exact ⟨s, mem_nonZeroDivisors_of_ne_zero
          (h1 ▸ (Int.natCast_ne_zero.mpr p.property.ne_zero) : s.eval 1 ≠ 0), hs.symm⟩
      induction j with
      | zero =>
        refine ⟨qInt p.val, rfl, ?_⟩
        simp only [qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow,
          Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
      | succ j ih =>
        obtain ⟨a, ha, h1⟩ := ih
        obtain ⟨b, hb, h2⟩ := toric_adams_C p L a
        exact ⟨b, by rw [Function.iterate_succ_apply', ha, hb], h2.trans h1⟩
  obtain ⟨s, hs, he⟩ := hm d.property
  exact ⟨s, he.symm, nonZeroDivisors.ne_zero hs⟩

end Denominators

section Substitution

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

private theorem substitution_adams (F : P[e] →ₐ[S] P[k])
    (hF : ∀ (p : Nat.Primes) i, V.lambda.adams p.val (F (X i)) = F (X i) ^ p.val)
    (n : ℕ) (x : P[e]) :
    F (U.lambda.adams n x) = V.lambda.adams n (F x) := by
  let L := U.toAmbient
  let M := V.toAmbient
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
            map_pow, show F (C Polynomial.X) = C Polynomial.X from F.commutes _, hqψ]
      · intro i
        have hXφ : φ (MvPolynomial.X i) = MvPolynomial.X i ^ p :=
          (congrFun hφ _).trans (U.toric ⟨p, hp⟩ i)
        have hXψ : ψ (F (X i)) = F (X i) ^ p :=
          (congrFun hψ _).trans (hF ⟨p, hp⟩ i)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hXφ,
          map_pow, hXψ]
    exact (congrArg F (congrFun hφ x)).symm.trans
      ((RingHom.congr_fun he x).trans (congrFun hψ (F x)))
  | mul n m hn hm =>
    rw [← L.special.adams_adams, hn, hm, M.special.adams_adams]

private theorem line_map (hU : U.J = ⊥) (F : P[e] →ₐ[S] P[k])
    (hF : ∀ (p : Nat.Primes) i, V.lambda.adams p.val (F (X i)) = F (X i) ^ p.val) :
    ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J, g.toRingHom = F.toRingHom := by
  refine ⟨{ toPreLambdaHom :=
              { toRingHom := F.toRingHom
                map_lambda' := map_lambda_of_adams _ _ _ (substitution_adams U V F hF) }
            over := F.commutes
            carries := ?_ }, rfl⟩
  show U.J ⊔ Ideal.span {algebraMap S P[e] h} ≤
    (V.J ⊔ Ideal.span {algebraMap S P[k] h}).comap F.toRingHom
  rw [hU, bot_sup_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, F.commutes]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

end Substitution

section Weight

open MvPolynomial
local notation "Q" => (Polynomial.X : S)
local notation "D" => Fin 1 →₀ ℕ

private theorem index_eq (d : D) : d = Finsupp.single 0 (d 0) := by
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i 0, Finsupp.single_eq_same]

private theorem monomial_one_var (d : D) (a : S) :
    monomial d a = C a * X (0 : Fin 1) ^ d 0 := by
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one, ← index_eq]

private theorem coeff_add (a b : P[1]) (d : D) :
    (a + b).coeff d = a.coeff d + b.coeff d := rfl

private theorem coeff_sub (a b : P[1]) (d : D) :
    (a - b).coeff d = a.coeff d - b.coeff d := rfl

private theorem shift_coeff (d : D) (b : P[1]) :
    (jacksonShift 0 b).coeff d = Q ^ d 0 * b.coeff d := by
  induction b using MvPolynomial.induction_on' with
  | add b c hb hc => rw [map_add, coeff_add, coeff_add, hb, hc, mul_add]
  | monomial m a =>
    have hs : jacksonShift 0 (monomial m a) = C (Q ^ m 0) * monomial m a := by
      have hx : jacksonShift 0 (X 0) = C Q * X (0 : Fin 1) :=
        (aeval_X _ _).trans (ite_eq_left rfl)
      have ha : jacksonShift 0 (C a) = (C a : P[1]) := (jacksonShift 0).commutes _
      rw [monomial_one_var, map_mul, ha, map_pow, hx, mul_pow, map_pow, mul_left_comm]
    rw [hs, coeff_C_mul, coeff_monomial]
    split
    · next h => rw [h]
    · rw [mul_zero, mul_zero]

-- Distinct powers of q stay distinct as multipliers, even though their
-- difference need not be a unit at any finite level.
private theorem weight_cancel (I : Ideal S) (a : ℕ → S) (ha : AdicCompletion.IsAdicCauchy I S a)
    {d m : ℕ} (hne : d ≠ m) (hw : ∀ n, (Q ^ d - Q ^ m) * a n ∈ I ^ n) :
    ∀ n, a n ∈ I ^ n := by
  have hq : Q ^ d - Q ^ m ≠ 0 := sub_ne_zero.mpr fun he =>
    hne (by simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree he)
  let z := AdicCompletion.mk I S ⟨a, ha⟩
  have hreg : IsSMulRegular (AdicCompletion I S) (Q ^ d - Q ^ m) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hq)
  have hz : z = 0 := by
    apply hreg
    dsimp only
    apply AdicCompletion.ext_evalₐ
    intro n
    have hev : AdicCompletion.evalₐ I n z = Ideal.Quotient.mk _ (a n) :=
      AdicCompletion.evalₐ_mk I n ⟨a, ha⟩
    rw [map_smul, smul_zero, map_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      hev, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hw n)
  intro n
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((AdicCompletion.evalₐ_mk I n ⟨a, ha⟩).symm.trans
      ((congrArg (AdicCompletion.evalₐ I n) hz).trans (map_zero _)))

variable {A : Type} [CommRing A]

private theorem off_weight (I : Ideal S) (J : Ideal A) (j : P[1] →+* A)
    (hm : ∀ n b, j b ∈ J ^ n ↔ ∀ d, b.coeff d ∈ I ^ n)
    (W : A →+* A) (hW : J ≤ J.comap W) (hw : ∀ b, W (j b) = j (jacksonShift 0 b))
    (m : ℕ) (y : A) (hy : W y = j (C (Q ^ m)) * y)
    (b : ℕ → P[1]) (hb : ∀ n, y - j (b n) ∈ J ^ n) (d : D) (hd : d 0 ≠ m) :
    ∀ n, (b n).coeff d ∈ I ^ n := by
  apply weight_cancel I _ _ hd
  · intro n
    have h₁ := Ideal.map_mem_pow_of_le_comap W hW (hb n)
    rw [map_sub, hw, hy] at h₁
    have h₂ := Ideal.mul_mem_left (J ^ n) (j (C (Q ^ m))) (hb n)
    rw [mul_sub, ← map_mul] at h₂
    have h₃ := Ideal.sub_mem _ h₂ h₁
    rw [sub_sub_sub_cancel_left, ← map_sub] at h₃
    have h₄ := (hm _ _).mp h₃ d
    rwa [coeff_sub, shift_coeff, coeff_C_mul, ← sub_mul] at h₄
  · intro n k hnk
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have he := Ideal.sub_mem _ (Ideal.pow_le_pow_right hnk (hb k)) (hb n)
    rw [sub_sub_sub_cancel_left, ← map_sub] at he
    exact (hm _ _).mp he d

private theorem weight_zero (I : Ideal S) (J : Ideal A) (j : P[1] →+* A)
    (hm : ∀ n b, j b ∈ J ^ n ↔ ∀ d, b.coeff d ∈ I ^ n)
    (W : A →+* A) (hW : J ≤ J.comap W) (hw : ∀ b, W (j b) = j (jacksonShift 0 b))
    (L : A →+* A) (hL : J ≤ J.comap L) (hl : ∀ s : S, L (j (C s)) = j (C s))
    (hlx : L (j (X 0)) = 1)
    (m : ℕ) (y : A) (hy : W y = j (C (Q ^ m)) * y) (hy' : L y = 0)
    (hdense : ∀ n, ∃ b, y - j b ∈ J ^ n) : ∀ n, y ∈ J ^ n := by
  choose b hb using hdense
  intro n
  let i := Finsupp.single (0 : Fin 1) m
  let a := (b n).coeff i
  have he : j (b n - monomial i a) ∈ J ^ n := by
    apply (hm _ _).mpr
    intro d
    rw [coeff_sub, coeff_monomial]
    split
    · next h => rw [← h, show (b n).coeff i = a from rfl, sub_self]; exact Ideal.zero_mem _
    · next h =>
      rw [sub_zero]
      exact off_weight I J j hm W hW hw m y hy b hb d
        (fun he => h ((index_eq d).trans (by rw [he])).symm) n
  rw [map_sub, monomial_one_var, map_mul, map_pow] at he
  have hdiff := Ideal.add_mem _ (hb n) he
  rw [sub_add_sub_cancel] at hdiff
  have hl₁ := Ideal.map_mem_pow_of_le_comap L hL hdiff
  rw [map_sub, hy', map_mul, hl, map_pow, hlx, one_pow, mul_one, zero_sub] at hl₁
  have ha : j (C a) ∈ J ^ n := by simpa only [neg_neg] using (J ^ n).neg_mem hl₁
  have hmul := Ideal.mul_mem_right (j (X 0) ^ i 0) _ ha
  exact (sub_add_cancel y _ ▸ Ideal.add_mem _ hdiff hmul)

end Weight

section Images

/-- The polynomial map into the jointly completed coefficient ring. -/
@[expose] public def toricPolynomial : P[e] →+* PC(U,p) := (toricUnit U p).comp U.polynomial

/-- The polynomial map factors through the original toric coefficients. -/
public theorem toricPolynomial_apply (b : P[e]) :
    toricPolynomial U p b = toricUnit U p (U.polynomial b) := rfl

/-- The polynomial map extends the given scalar map. -/
public theorem toricPolynomial_C (s : S) :
    toricPolynomial U p (MvPolynomial.C s) =
      algebraMap Sh PC(U,p) (algebraMap S Sh s) := by
  refine (congrArg (toricUnit U p) (toric_scalar U s).symm).trans ?_
  exact (IsScalarTower.algebraMap_apply Sh (coefficient U)
    (AdicCompletion (primeIdeal p (coefficient U)) (coefficient U)) _).symm

private def imageAt : P[e] →+* PC(U,p) :=
  (toricUnit U p).comp ((includeAt U p).comp (algebraMap P[e] (U.Ef U.J p)))

private theorem imageAt_C (s : S) :
    imageAt U p (MvPolynomial.C s) = toricPolynomial U p (MvPolynomial.C s) := by
  exact congrArg (toricUnit U p) ((includeAt_scalar U p s).trans (toric_scalar U s))

private theorem imageAt_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (b : P[e]) :
    primeCompletionMap p (toricMap U V g) (imageAt U p b) = imageAt V p (g.toRingHom b) := by
  have he : (⟨g.localized p (algebraMap P[e] (U.Ef U.J p) b),
      g.maps_fraction p (algebraMap P[e] (U.Ef U.J p) b)⟩ : V.Ef V.J p) =
      algebraMap P[k] (V.Ef V.J p) (g.toRingHom b) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.denoms p) (T := V.denoms p) (g.maps_denoms p) b
  exact (toricMap_includeAt U V p g _).trans
    (congrArg (fun z => toricUnit V p (includeAt V p z)) he)

private theorem map_coeff (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (b : P[e]) :
    toricMap U V g (U.polynomial b) = V.polynomial (g.toRingHom b) := by
  let X := OrderRing.localD U.toPresentation poly
  let Y := OrderRing.localD V.toPresentation poly
  refine (X.HSystem.map_of Y.HSystem g.completedMap id monotone_id
    (U.local_map_H V.toPresentation poly poly g) _).trans (congrArg Y.HSystem.of ?_)
  let l : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hb : algebraMap P[e] (completed (U.Bf U.J)) b =
      toCompletion _ (U.includeFraction U.J l (algebraMap P[e] (U.Ef U.J l) b)) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  have hg : (⟨g.localized l (algebraMap P[e] (U.Ef U.J l) b),
      g.maps_fraction l (algebraMap P[e] (U.Ef U.J l) b)⟩ : V.Ef V.J l) =
      algebraMap P[k] (V.Ef V.J l) (g.toRingHom b) := by
    apply Subtype.ext
    exact IsLocalization.map_eq (M := U.denoms l) (T := V.denoms l) (g.maps_denoms l) b
  change g.completedMap (algebraMap P[e] (completed (U.Bf U.J)) b) =
    algebraMap P[k] (completed (V.Bf V.J)) (g.toRingHom b)
  rw [hb, g.completedMap_apply l, hg, AlgHom.commutes, AlgHom.commutes]

/-- Polynomial substitution after passing to the joint completion. -/
public theorem toricPolynomial_map (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (b : P[e]) :
    primeCompletionMap p (toricMap U V g) (toricPolynomial U p b) =
      toricPolynomial V p (g.toRingHom b) := by
  have he (x : coefficient U) :
      primeCompletionMap p (toricMap U V g) (toricUnit U p x) =
        toricUnit V p (toricMap U V g x) := AdicCompletion.mapₐ_of _ _ x
  exact (he _).trans (congrArg (toricUnit V p) (map_coeff U V g b))

end Images

section Line

open MvPolynomial
local notation "I(" p ")" => Ideal.span {((p : ℕ) : S), h}
local notation "J(" U "," p ")" => primeIdeal p PC(U,p)

private theorem free_fraction (hU : U.J = ⊥) :
    Function.Bijective (algebraMap P[e] (U.Ef U.J p)) := by
  have hd : U.denoms p ≤ nonZeroDivisors P[e] := by
    intro d h
    obtain ⟨s, rfl, hs⟩ := toric_denominator p U.toAmbient ⟨d, h⟩
    apply mem_nonZeroDivisors_of_ne_zero
    intro he
    have hz := C_injective (Fin e) S (he.trans (map_zero _).symm)
    exact hs (by rw [hz, Polynomial.eval_zero])
  constructor
  · exact fun _ _ he => IsLocalization.injective (Localization (U.denoms p)) hd
      (congrArg Subtype.val he)
  · have hbot : U.Ef U.J p ≤ (Algebra.ofId P[e] (Localization (U.denoms p))).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨x, hx, n, rfl⟩
      rw [hU, Ideal.mem_bot] at hx
      subst x
      let := U.localizationDelta p
      let := Fact.mk p.property
      have hz : U.fraction p 0 = 0 := by rw [Ambient.fraction, map_zero, Localization.mk_zero]
      have he : U.fractionIterate p 0 n = 0 := by
        rw [Ambient.fractionIterate, hz]
        exact Function.iterate_fixed (DeltaRing.delta_zero (p := p.val)) n
      rw [he]
      exact zero_mem _
    intro x
    obtain ⟨b, hb⟩ := hbot x.property
    exact ⟨b, Subtype.ext hb⟩

private theorem free_dense (hU : U.J = ⊥) (y : PC(U,p)) (n : ℕ) :
    ∃ b, y - imageAt U p b ∈ J(U,p) ^ n := by
  obtain ⟨x, hx⟩ := toricApprox U p y n
  obtain ⟨b, rfl⟩ := (free_fraction U p hU).2 x
  rw [Ideal.map_pow, toricUnit_primeIdeal] at hx
  exact ⟨b, hx⟩

-- The free p-factor identifies all coefficients of a polynomial residue.
private theorem free_reflect (hU : U.J = ⊥) (n : ℕ) (b : P[e])
    (hb : imageAt U p b ∈ J(U,p) ^ n) : b ∈ ((I(p)) ^ n).map C := by
  let K : Ideal P[e] := (I(p)).map C
  let E := RingEquiv.ofBijective _ (free_fraction U p hU)
  let π := Ideal.Quotient.mk (K ^ n)
  let r := π.comp E.symm.toRingHom
  have hn (x : P[e]) (hx : x ∈ K) : IsNilpotent (π x) :=
    ⟨n, (map_pow π _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n))⟩
  have hp : IsNilpotent (p.val : P[e] ⧸ K ^ n) := by
    have hm := hn (C p.val) (Ideal.mem_map_of_mem C (Ideal.subset_span (Set.mem_insert _ _)))
    rwa [map_natCast, map_natCast] at hm
  have hr (a : P[e]) : r (algebraMap P[e] _ a) = π a :=
    congrArg π (E.symm_apply_apply a)
  have hh : IsNilpotent (r (algebraMap P[e] _ (algebraMap S P[e] h))) := by
    rw [hr]
    exact hn _ (Ideal.mem_map_of_mem C (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨f, hf⟩ := extendAt U p r hp hh
  let B := coefficient U
  have hm : (primeIdeal p B).map f ≤ K.map π := by
    have he : f (parameter B) = π (C h) := by
      dsimp only [B]
      rw [parameter, ← includeAt_scalar U p h, hf, hr, algebraMap_eq]
    rw [primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, he,
      Ideal.span_insert]
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · have hz := Ideal.mem_map_of_mem π (Ideal.mem_map_of_mem (C : S →+* P[e])
        (show (p.val : S) ∈ I(p) from Ideal.subset_span (Set.mem_insert _ _)))
      rwa [map_natCast, map_natCast] at hz
    · exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem C
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hk : primeIdeal p B ^ n ≤ RingHom.ker f := by
    intro a ha
    have hx := Ideal.map_mem_pow_of_le_comap f (Ideal.map_le_iff_le_comap.mp hm) ha
    have hz : (K.map π) ^ n = ⊥ := (Ideal.map_pow π K n).symm.trans (Ideal.map_quotient_self _)
    rw [hz, Ideal.mem_bot] at hx
    exact hx
  obtain ⟨g, hg⟩ := extend_quotient (primeIdeal p B) f hk
  have hker : J(U,p) ^ n ≤ RingHom.ker g := by
    rw [← toricUnit_primeIdeal, ← Ideal.map_pow]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro a ha
    exact RingHom.mem_ker.mpr ((hg a).trans (RingHom.mem_ker.mp (hk ha)))
  have he : g (imageAt U p b) = π b := (hg _).trans ((hf _).trans (hr b))
  rw [Ideal.map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (he.symm.trans (RingHom.mem_ker.mp (hker hb)))

end Line

section Identification

open MvPolynomial
local notation "I(" p ")" => Ideal.span {((p : ℕ) : S), h}
local notation "J(" U "," p ")" => primeIdeal p PC(U,p)
local notation "Q" => (Polynomial.X : S)

private theorem free_mem (hU : U.J = ⊥) (n : ℕ) (b : P[e]) :
    imageAt U p b ∈ J(U,p) ^ n ↔ ∀ d, b.coeff d ∈ I(p) ^ n := by
  rw [← MvPolynomial.mem_map_C_iff]
  refine ⟨free_reflect U p hU n b, fun hb => ?_⟩
  have hm : ((I(p)).map (C : S →+* P[e])).map (imageAt U p) = J(U,p) := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
      Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, imageAt_C,
      toricPolynomial_C]
    rfl
  rw [Ideal.map_pow] at hb
  exact Ideal.map_mem_pow_of_le_comap _ (Ideal.map_le_iff_le_comap.mp hm.le) hb

private theorem preserve_prime (F : PC(U,p) →ₐ[Sh] PC(U,p)) :
    J(U,p) ≤ (J(U,p)).comap F.toRingHom := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [primeIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
    parameter, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

variable (D : ToricPresentation 1 R)
local notation "EndD" => PresentationMap D.toAmbient D.J D.toAmbient D.J
local notation "F(" g ")" => primeCompletionMap p (toricMap D D g)

private theorem free_unique (hD : D.J = ⊥) (w l : EndD)
    (hw : w.toRingHom = (jacksonShift 0).toRingHom)
    (hl : l.toRingHom (X 0) = 1)
    (m : ℕ) (y : PC(D,p))
    (hy : F(w) y = toricPolynomial D p (C Q) ^ m * y) (h1 : F(l) y = 1) :
    y = imageAt D p (X 0) ^ m := by
  let j := imageAt D p
  have hs (b : P[1]) : F(w) (j b) = j (jacksonShift 0 b) := by
    rw [show F(w) (j b) = j (w.toRingHom b) from imageAt_map D D p w b, hw]
    rfl
  have hc (s : S) : F(l) (j (C s)) = j (C s) :=
    (imageAt_map D D p l _).trans (congrArg j (l.over s))
  have hx : F(l) (j (X 0)) = 1 :=
    (imageAt_map D D p l _).trans ((congrArg j hl).trans (map_one _))
  apply sub_eq_zero.mp
  apply toric_separated
  refine weight_zero (I(p)) (J(D,p)) j (free_mem D p hD) (F(w)).toRingHom
    (preserve_prime D p _) hs (F(l)).toRingHom (preserve_prime D p _) hc hx m _ ?_ ?_
    (free_dense D p hD _)
  · have hX : jacksonShift 0 (X 0) = C Q * X (0 : Fin 1) :=
      (aeval_X _ _).trans (ite_eq_left rfl)
    change F(w) (y - j (X 0) ^ m) = j (C (Q ^ m)) * (y - j (X 0) ^ m)
    rw [map_sub, hy, map_pow, hs, hX, map_mul, mul_pow, map_pow, map_pow, mul_sub,
      show j (C Q) = _ from imageAt_C D p Q]
  · change F(l) (y - j (X 0) ^ m) = 0
    rw [map_sub, h1, map_pow, hx, one_pow, sub_self]

private theorem free_variables (hD : D.J = ⊥) :
    toricPolynomial D p (X 0) = imageAt D p (X 0) ∧
    toricOperation D p (toricPolynomial D p (X 0)) = toricPolynomial D p (X 0) ^ p.val := by
  have hX (i : Fin 1) : jacksonShift 0 (X i) = C Q * X i :=
    (aeval_X _ _).trans (ite_eq_left (Subsingleton.elim i 0))
  obtain ⟨w, hw⟩ := line_map D D hD (jacksonShift 0) (by
    intro l i
    let A := D.special.adamsRingHom l.property.ne_zero
    have he (a : P[1]) : A a = D.lambda.adams l.val a :=
      congrFun (D.special.coe_adamsRingHom l.property.ne_zero) a
    rw [hX, ← he, map_mul, he, he, D.toric, mul_pow]
    exact congrArg (· * X i ^ l.val) (D.adams_q _ l.property.ne_zero))
  let L : P[1] →ₐ[S] P[1] := aeval (fun _ => 1)
  have hL (i : Fin 1) : L (X i) = 1 := aeval_X _ _
  obtain ⟨l, hl⟩ := line_map D D hD L (by
    intro r i
    let A := D.special.adamsRingHom r.property.ne_zero
    have he : A 1 = D.lambda.adams r.val 1 :=
      congrFun (D.special.coe_adamsRingHom r.property.ne_zero) 1
    rw [hL, ← he, map_one, one_pow])
  have hl' : l.toRingHom (X 0) = 1 := (RingHom.congr_fun hl _).trans (hL 0)
  let t := toricPolynomial D p (X 0)
  have ht : F(w) t = toricPolynomial D p (C Q) * t := by
    refine (toricPolynomial_map D D p w _).trans ?_
    rw [hw, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hX, map_mul]
  have ht1 : F(l) t = 1 :=
    (toricPolynomial_map D D p l _).trans
      ((congrArg (toricPolynomial D p) hl').trans (map_one _))
  have ht' : t = imageAt D p (X 0) :=
    (free_unique p D hD w l hw hl' 1 t (by rw [pow_one]; exact ht) ht1).trans (pow_one _)
  refine ⟨ht', (free_unique p D hD w l hw hl' p.val (toricOperation D p t) ?_ ?_).trans
    (congrArg (· ^ p.val) ht'.symm)⟩
  · rw [← toricOperation_map, ht, map_mul, toricPolynomial_C, toricOperation_q]
  · rw [← toricOperation_map, ht1, map_one]

private theorem coord_image (i : Fin e) :
    toricPolynomial U p (X i) = imageAt U p (X i) ∧
    toricOperation U p (toricPolynomial U p (X i)) = toricPolynomial U p (X i) ^ p.val := by
  obtain ⟨D, he⟩ := ToricPresentation.exists_of_eval (e := 1) (R := P[1])
    inferInstance (AlgHom.id S P[1]) Function.surjective_id
  have hD : D.J = ⊥ := by
    change RingHom.ker D.ε.toRingHom = ⊥
    rw [he]
    ext b
    rw [RingHom.mem_ker, Ideal.mem_bot]
    rfl
  let H : P[1] →ₐ[S] P[e] := aeval (fun _ => X i)
  have hH (j : Fin 1) : H (X j) = X i := aeval_X _ _
  obtain ⟨g, hg⟩ := line_map D U hD H (by intro l j; rw [hH]; exact U.toric l i)
  have hg' : g.toRingHom (X 0) = X i := (RingHom.congr_fun hg _).trans (hH 0)
  let G := primeCompletionMap p (toricMap D U g)
  have hm : G (toricPolynomial D p (X 0)) = toricPolynomial U p (X i) :=
    (toricPolynomial_map D U p g _).trans (congrArg _ hg')
  obtain ⟨h₁, h₂⟩ := free_variables p D hD
  constructor
  · rw [← hm, h₁, imageAt_map, hg']
  · rw [← hm, toricOperation_map, h₂, map_pow]

/-- The p-factor inclusion agrees with the original polynomial map
after completion, on every polynomial of the presentation. -/
public theorem toricUnit_includeAt_polynomial (b : P[e]) :
    toricUnit U p (includeAt U p (algebraMap P[e] _ b)) = toricPolynomial U p b := by
  have he : imageAt U p = toricPolynomial U p :=
    MvPolynomial.ringHom_ext (imageAt_C U p) (fun i => (coord_image U p i).1.symm)
  exact RingHom.congr_fun he b

/-- Paper: Proposition I.3.5.2.2, p. 101. Every polynomial coordinate is
sent to its p-th power. -/
public theorem toricOperation_X (i : Fin e) :
    toricOperation U p (toricPolynomial U p (X i)) = toricPolynomial U p (X i) ^ p.val :=
  (coord_image U p i).2

/-- Paper: Proposition I.3.5.2.2, p. 101. On the whole polynomial ring this is
the prescribed toric Adams operation. -/
public theorem toricOperation_polynomial (b : P[e]) :
    toricOperation U p (toricPolynomial U p b) =
      toricPolynomial U p (U.lambda.adams p.val b) := by
  let A := U.special.adamsRingHom p.property.ne_zero
  have he (a : P[e]) : A a = U.lambda.adams p.val a :=
    congrFun (U.special.coe_adamsRingHom p.property.ne_zero) a
  have hm : (toricOperation U p).comp (toricPolynomial U p) = (toricPolynomial U p).comp A := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · have hq : A (C Q) = C Q ^ p.val := (he _).trans (U.adams_q _ p.property.ne_zero)
        simp only [RingHom.comp_apply, hq, map_pow, toricPolynomial_C, toricOperation_q]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, toricOperation_X, he, U.toric, map_pow]
  exact (RingHom.congr_fun hm b).trans (congrArg (toricPolynomial U p) (he b))

end Identification

end Masullo.ADII.Scholze.PrimeAction
