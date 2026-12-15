module

public import Masullo.AppendixA.CanonicalFunctor.ArithmeticFibreMaps
import Masullo.AppendixA.CanonicalFunctor.ExternalProducts_Imports

/-! Complete, Appendix A.

ADI v1, §7.1 "The functor and its products", pp. 85–87 (TeX lines 6033–6178): Lemma 7.1.4
(`lem:i7-graph-product`), Lemma 7.1.5 (`lem:i7-product-kan`) and Theorem 7.1.6
(`th:scholze-functor`). Example 7.1.1 is in `Sec7b2`. Conventions are in the header of `Sec7a`.

Displays: (7.1.4) `eq:i7-external`, (7.1.5) `eq:i7-multiplicative-taylor`, (7.1.6)
`eq:i7-product-kan`.

Deviations (whole file).
* Lemma 7.1.4 is recorded at the cochain level, which is where its proof works: the external
  product (7.1.4) on the primewise entries `J_{p,m}`, its Leibniz rule, its unit, its Koszul sign
  under the interchange of factors, its associativity under regrouping, and identity (7.1.5) for the
  inverse Taylor operators. The passage to maps of `∞`-operads in `D_∞(S_m)` and the Day convolution
  argument are not formalized (Mathlib has no `∞`-operads); Lemma 7.1.5 and Theorem 7.1.6 are stated
  in the strict model of `E∞`-algebras of ADII §7.2 (`ChainAlgebra`, `IAlgebra`), whose external
  products are the strict operations.
* Lemma 7.1.5: the underlying diagram of the algebra-valued `Φ` is equivalent, as a diagram, to the
  strict model of §4.2 (`common`), and is the derived left Kan extension along `u : 𝒫 → 𝒞` of the
  arithmetic fiber `F_m` of `Sec7a2` (`PresentationLan`). The identification of the products of `Φ`
  with the maps (7.1.6) through the cocone is not stated: it needs derived tensor products of
  diagrams (Day convolution), which have no interface upstream (see `REPORT`). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.AffineDiagram Masullo.ADI.Primewise Masullo.ADI.Globalization
open Masullo.ADII.Scholze (ZFrame)
open Masullo.ADII.Higher.IAlgebra (diagramEquivalences)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Affine (smoothRings)
open scoped TensorProduct Classical
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "𝒫" => ObjectProperty.FullSubcategory (C := ZPres) ZPres.Generated

/-! ### Lemma 7.1.4: external products on graphs -/

section External

variable {k k' : ℕ}

/-- Paper: Complete Lemma A.7.1.4, p. 570, display (A.7.1.4). Concatenation of increasing lists in two disjoint
blocks of variables is increasing (no sign: `dx_U ∧ dy_V` is already ordered). -/
theorem concat_strictMono {r s : ℕ} (U : Fin r ↪o Fin k) (V : Fin s ↪o Fin k') :
    StrictMono (fun a : Fin (r + s) ↦ Fin.addCases (motive := fun _ ↦ Fin (k + k'))
      (fun i ↦ Fin.castAdd k' (U i)) (fun j ↦ Fin.natAdd k (V j)) a) := by
  intro a b hab
  cases a using Fin.addCases with
  | left i₁ =>
    cases b using Fin.addCases with
    | left i₂ =>
      simp only [Fin.addCases_left, Fin.lt_def, Fin.val_castAdd] at hab ⊢
      exact U.strictMono hab
    | right j₂ =>
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      omega
  | right j₁ =>
    cases b using Fin.addCases with
    | left i₂ =>
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hab
      omega
    | right j₂ =>
      simp only [Fin.addCases_right, Fin.lt_def, Fin.val_natAdd] at hab ⊢
      have hV : (V j₁).val < (V j₂).val := V.strictMono (by simp only [Fin.lt_def]; omega)
      omega

/-- Paper: Complete Lemma A.7.1.4, p. 570, display (A.7.1.4). The exterior symbol `dx_U ∧ dy_V` of the tensor
presentation: the increasing list `U` in the first block followed by `V` in the second block. -/
@[expose] def concatEmb {r s : ℕ} (U : Fin r ↪o Fin k) (V : Fin s ↪o Fin k') :
    Fin (r + s) ↪o Fin (k + k') :=
  OrderEmbedding.ofStrictMono _ (concat_strictMono U V)

section Sec7bConcat

private theorem sec7b_concatEmb_left {k k' r s : ℕ} (U : Fin r ↪o Fin k) (V : Fin s ↪o Fin k')
    (i : Fin r) : concatEmb U V (Fin.castAdd s i) = Fin.castAdd k' (U i) := by
  simp only [concatEmb, OrderEmbedding.coe_ofStrictMono, Fin.addCases_left]

private theorem sec7b_concatEmb_right {k k' r s : ℕ} (U : Fin r ↪o Fin k) (V : Fin s ↪o Fin k')
    (j : Fin s) : concatEmb U V (Fin.natAdd r j) = Fin.natAdd k (V j) := by
  simp only [concatEmb, OrderEmbedding.coe_ofStrictMono, Fin.addCases_right]

private theorem sec7b_concatEmb_injective {k k' r s : ℕ} {U₁ U₂ : Fin r ↪o Fin k}
    {V₁ V₂ : Fin s ↪o Fin k'} (h : concatEmb U₁ V₁ = concatEmb U₂ V₂) :
    U₁ = U₂ ∧ V₁ = V₂ := by
  constructor
  · ext i
    have h1 := congrArg (fun f : Fin (r + s) ↪o Fin (k + k') ↦ (f (Fin.castAdd s i)).val) h
    simp only [sec7b_concatEmb_left, Fin.val_castAdd] at h1
    exact h1
  · ext j
    have h2 := congrArg (fun f : Fin (r + s) ↪o Fin (k + k') ↦ (f (Fin.natAdd r j)).val) h
    simp only [sec7b_concatEmb_right, Fin.val_natAdd] at h2
    omega

end Sec7bConcat

variable {A A' A'' : Type*} [Ring A] [Ring A'] [Ring A'']

/-- Paper: Complete Lemma A.7.1.4, p. 570, display (A.7.1.4). The coefficient of the external product of two
forms `ω = Σ b_U dx_U` and `η = Σ c_V dy_V` at the symbol `dw_W`: `ι(b_U) ι'(c_V)` if
`dw_W = dx_U ∧ dy_V`, and `0` otherwise. Here `ι, ι'` are the maps to the common coefficient ring
("`b` and `c` denote also their images in the common coefficient ring"). -/
@[expose] def extFormFun (ι : A →+* A'') (ι' : A' →+* A'') {r s : ℕ}
    (ω : (Fin r ↪o Fin k) → A) (η : (Fin s ↪o Fin k') → A') :
    (Fin (r + s) ↪o Fin (k + k')) → A'' :=
  fun W ↦ if hW : ∃ UV : (Fin r ↪o Fin k) × (Fin s ↪o Fin k'), concatEmb UV.1 UV.2 = W then
    ι (ω hW.choose.1) * ι' (η hW.choose.2) else 0

/-- Paper: Complete Lemma A.7.1.4, p. 570, display (A.7.1.4). The external product
`b dx_U ⊗ c dy_V ↦ bc dx_U ∧ dy_V` on forms with coefficients in two rings mapping to a common
ring, biadditive. -/
@[expose] def extForm (ι : A →+* A'') (ι' : A' →+* A'') (r s : ℕ) :
    ((Fin r ↪o Fin k) → A) →+ ((Fin s ↪o Fin k') → A') →+ ((Fin (r + s) ↪o Fin (k + k')) → A'') :=
  AddMonoidHom.mk'
    (fun ω ↦ AddMonoidHom.mk' (extFormFun ι ι' ω) fun η η' ↦ by
      funext W
      simp only [extFormFun, Pi.add_apply]
      split_ifs <;> simp only [map_add, mul_add, add_zero])
    fun ω ω' ↦ AddMonoidHom.ext fun η ↦ funext fun W ↦ by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, extFormFun, Pi.add_apply]
      split_ifs <;> simp only [map_add, add_mul, add_zero]

/-- Paper: Complete Lemma A.7.1.4, p. 570. Characterizing lemma: the external product at the symbol
`dx_U ∧ dy_V` is the product of the coefficients. -/
theorem extForm_concat (ι : A →+* A'') (ι' : A' →+* A'') {r s : ℕ}
    (ω : (Fin r ↪o Fin k) → A) (η : (Fin s ↪o Fin k') → A') (U : Fin r ↪o Fin k)
    (V : Fin s ↪o Fin k') : extForm ι ι' r s ω η (concatEmb U V) = ι (ω U) * ι' (η V) := by
  simp only [extForm, AddMonoidHom.mk'_apply, extFormFun]
  have hW : ∃ UV : (Fin r ↪o Fin k) × (Fin s ↪o Fin k'), concatEmb UV.1 UV.2 = concatEmb U V :=
    ⟨(U, V), rfl⟩
  simp only [hW, ↓reduceDIte]
  obtain ⟨hU, hV⟩ := sec7b_concatEmb_injective hW.choose_spec
  rw [hU, hV]

/-- Transport of forms along an equality of degrees, `dw_W ↦ dw_{W ∘ cast}`. -/
@[expose] def castForm {a b n : ℕ} {B : Type*} (hab : a = b) :
    ((Fin a ↪o Fin n) → B) → ((Fin b ↪o Fin n) → B) :=
  fun ω W ↦ ω ((Fin.castOrderIso hab).toOrderEmbedding.trans W)

variable (p : Nat.Primes) (m : ℕ)

section Sec7bTensorHelpers

private theorem sec7b_tensor_ε_left (P P' : ZPres) (i : Fin P.n) :
    (P.tensor P').ε (MvPolynomial.X (Fin.castAdd P'.n i)) =
      P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring) :=
  (MvPolynomial.aeval_X _ (Fin.castAdd P'.n i)).trans (Fin.append_left _ _ i)

private theorem sec7b_tensor_ε_right (P P' : ZPres) (j : Fin P'.n) :
    (P.tensor P').ε (MvPolynomial.X (Fin.natAdd P.n j)) =
      (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j) :=
  (MvPolynomial.aeval_X _ (Fin.natAdd P.n j)).trans (Fin.append_right _ _ j)

private theorem sec7b_tensor_augAt_X (p : Nat.Primes) (P : ZPres) (i : Fin P.n) :
    P.augAt p (MvPolynomial.X i) =
      (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] P.ε (MvPolynomial.X i)) := by
  simp only [ZPres.augAt, ZPres.augS, MvPolynomial.aeval_X]

end Sec7bTensorHelpers

/-- Paper: Complete Lemma A.7.1.4, p. 570 ("For two graph objects write `(P'', I'')` for the presentation of
their tensor product"). The first factor inclusion carries `I_P` into `I_{P ⊗ P'}`. -/
theorem idealAt_le_tensor_left (P P' : ZPres) :
    P.idealAt p ≤ ((P.tensor P').idealAt p).comap (MvPolynomial.rename (Fin.castAddEmb P'.n)) := by
  let φ : Sp p ⊗[S] (S ⊗[ℤ] P.R.ring) →ₐ[Sp p] Sp p ⊗[S] (S ⊗[ℤ] (P.tensor P').R.ring) :=
    Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p))
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (Algebra.TensorProduct.includeLeft : P.R.ring →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring))
  have hcomp : ∀ f : MvPolynomial (Fin P.n) (Sp p),
      (P.tensor P').augAt p (MvPolynomial.rename (Fin.castAddEmb P'.n) f) = φ (P.augAt p f) := by
    have heq : ((P.tensor P').augAt p).comp (MvPolynomial.rename (Fin.castAddEmb P'.n)) =
        φ.comp (P.augAt p) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      change (P.tensor P').augAt p (MvPolynomial.rename (Fin.castAddEmb P'.n) (MvPolynomial.X i)) =
        φ (P.augAt p (MvPolynomial.X i))
      have hren : (MvPolynomial.rename (Fin.castAddEmb P'.n) :
          MvPolynomial (Fin P.n) (Sp p) →ₐ[Sp p] MvPolynomial (Fin (P.n + P'.n)) (Sp p))
          (MvPolynomial.X i) = MvPolynomial.X (Fin.castAdd P'.n i) := MvPolynomial.rename_X _ i
      have h1 : (P.tensor P').augAt p (MvPolynomial.rename (Fin.castAddEmb P'.n) (MvPolynomial.X i)) =
          (P.tensor P').augAt p (MvPolynomial.X (Fin.castAdd P'.n i)) :=
        congrArg ((P.tensor P').augAt p) hren
      have h2 : (P.tensor P').augAt p (MvPolynomial.X (Fin.castAdd P'.n i)) =
          (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] (P.tensor P').ε (MvPolynomial.X (Fin.castAdd P'.n i))) :=
        sec7b_tensor_augAt_X p (P.tensor P') (Fin.castAdd P'.n i)
      have h3 : (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] (P.tensor P').ε (MvPolynomial.X (Fin.castAdd P'.n i))) =
          φ ((1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] P.ε (MvPolynomial.X i))) :=
        congrArg (fun x ↦ (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] x)) (sec7b_tensor_ε_left P P' i)
      exact h1.trans (h2.trans (h3.trans (congrArg φ (sec7b_tensor_augAt_X p P i)).symm))
    intro f
    exact AlgHom.congr_fun heq f
  intro f hf
  change (P.tensor P').augAt p (MvPolynomial.rename (Fin.castAddEmb P'.n) f) = 0
  have hf' : P.augAt p f = 0 := hf
  rw [hcomp f, hf', map_zero]

/-- Paper: Complete Lemma A.7.1.4, p. 570. The second factor inclusion carries `I_{P'}` into `I_{P ⊗ P'}`. -/
theorem idealAt_le_tensor_right (P P' : ZPres) :
    P'.idealAt p ≤ ((P.tensor P').idealAt p).comap (MvPolynomial.rename (Fin.natAddEmb P.n)) := by
  let φ : Sp p ⊗[S] (S ⊗[ℤ] P'.R.ring) →ₐ[Sp p] Sp p ⊗[S] (S ⊗[ℤ] (P.tensor P').R.ring) :=
    Algebra.TensorProduct.map (AlgHom.id (Sp p) (Sp p))
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (Algebra.TensorProduct.includeRight : P'.R.ring →ₐ[ℤ] P.R.ring ⊗[ℤ] P'.R.ring))
  have hcomp : ∀ f : MvPolynomial (Fin P'.n) (Sp p),
      (P.tensor P').augAt p (MvPolynomial.rename (Fin.natAddEmb P.n) f) = φ (P'.augAt p f) := by
    have heq : ((P.tensor P').augAt p).comp (MvPolynomial.rename (Fin.natAddEmb P.n)) =
        φ.comp (P'.augAt p) := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      change (P.tensor P').augAt p (MvPolynomial.rename (Fin.natAddEmb P.n) (MvPolynomial.X j)) =
        φ (P'.augAt p (MvPolynomial.X j))
      have hren : (MvPolynomial.rename (Fin.natAddEmb P.n) :
          MvPolynomial (Fin P'.n) (Sp p) →ₐ[Sp p] MvPolynomial (Fin (P.n + P'.n)) (Sp p))
          (MvPolynomial.X j) = MvPolynomial.X (Fin.natAdd P.n j) := MvPolynomial.rename_X _ j
      have h1 : (P.tensor P').augAt p (MvPolynomial.rename (Fin.natAddEmb P.n) (MvPolynomial.X j)) =
          (P.tensor P').augAt p (MvPolynomial.X (Fin.natAdd P.n j)) :=
        congrArg ((P.tensor P').augAt p) hren
      have h2 : (P.tensor P').augAt p (MvPolynomial.X (Fin.natAdd P.n j)) =
          (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] (P.tensor P').ε (MvPolynomial.X (Fin.natAdd P.n j))) :=
        sec7b_tensor_augAt_X p (P.tensor P') (Fin.natAdd P.n j)
      have h3 : (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] (P.tensor P').ε (MvPolynomial.X (Fin.natAdd P.n j))) =
          φ ((1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j))) :=
        congrArg (fun x ↦ (1 : Sp p) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] x)) (sec7b_tensor_ε_right P P' j)
      exact h1.trans (h2.trans (h3.trans (congrArg φ (sec7b_tensor_augAt_X p P' j)).symm))
    intro f
    exact AlgHom.congr_fun heq f
  intro f hf
  change (P.tensor P').augAt p (MvPolynomial.rename (Fin.natAddEmb P.n) f) = 0
  have hf' : P'.augAt p f = 0 := hf
  rw [hcomp f, hf', map_zero]

/-- Paper: Complete Lemma A.7.1.4, p. 570, display (A.7.1.4). The external cochain map
`J_{p,m}(P, I) ⊗_{S_m} J_{p,m}(P', I') → J_{p,m}(P'', I'')`, `b dx_U ⊗ c dy_V ↦ bc dx_U ∧ dy_V`,
on the terms of degrees `r` and `s` of the primewise entries of two presentations, with
`P'' = P ⊗ P'` and coefficients mapped by the two factor inclusions of envelopes (Lemma 4.1.5). -/
@[expose] def primeExt (P P' : ZPres) (r s : ℕ) :
    ((Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) →+
      ((Fin s ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) →+
        ((Fin (r + s) ↪o Fin (P.tensor P').n) → envelopeHPrec p ((P.tensor P').idealAt p) m) :=
  extForm (envelopeHPrecMap p _ (Fin.castAddEmb P'.n) _ (idealAt_le_tensor_left p P P') m)
    (envelopeHPrecMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P P') m) r s

section Sec7bLeibniz

private theorem sec7b_jackson_mul_right (p : Nat.Primes) {e : ℕ}
    (I : Ideal (MvPolynomial (Fin e) (Sp p))) (j : Fin e)
    {x y : envelopeAlg p I} (hy : jackson p I j y = 0) :
    jackson p I j (x * y) = jackson p I j x * y := by
  have hsy : locScaling p j (y : Localization ((toricAmbient p e).denoms p)) = y := by
    have hs := jackson_spec p I j y
    rw [hy, ZeroMemClass.coe_zero, mul_zero] at hs
    exact sub_eq_zero.mp hs.symm
  let D : envelopeAlg p I →ₗ[Sp p] envelopeAlg p I :=
    { toFun := fun a ↦ jackson p I j a + (jackson p I j (a * y) - jackson p I j a * y)
      map_add' := fun a b ↦ by simp only [add_mul, map_add]; ring
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_mul_assoc, map_smul, smul_sub, smul_add] }
  have hD : ∀ a : envelopeAlg p I,
      algebraMap (MvPolynomial (Fin e) (Sp p)) (Localization ((toricAmbient p e).denoms p))
        (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X j) *
        (D a : Localization ((toricAmbient p e).denoms p)) = locScaling p j a - a := by
    intro a
    change algebraMap (MvPolynomial (Fin e) (Sp p)) (Localization ((toricAmbient p e).denoms p))
      (algebraMap S (MvPolynomial (Fin e) (Sp p)) h * MvPolynomial.X j) *
      ((jackson p I j a : Localization ((toricAmbient p e).denoms p)) +
      ((jackson p I j (a * y) : Localization ((toricAmbient p e).denoms p)) -
        (jackson p I j a : Localization ((toricAmbient p e).denoms p)) *
        (y : Localization ((toricAmbient p e).denoms p)))) = _
    rw [mul_add, mul_sub, jackson_spec p I j a, jackson_spec p I j (a * y),
      ← mul_assoc, jackson_spec p I j a, Subalgebra.coe_mul, map_mul (locScaling p j), hsy]
    ring
  have hEq : D = jackson p I j := (exists_jackson p I j).unique hD (jackson_spec p I j)
  have hx := LinearMap.congr_fun hEq x
  change jackson p I j x + (jackson p I j (x * y) - jackson p I j x * y) = jackson p I j x at hx
  exact sub_eq_zero.mp (add_left_cancel (hx.trans (add_zero _).symm))

private theorem sec7b_jacksonHPrec_mul_disjoint (p : Nat.Primes) (m : ℕ) {k k' e : ℕ}
    {I : Ideal (MvPolynomial (Fin k) (Sp p))} {I' : Ideal (MvPolynomial (Fin k') (Sp p))}
    {I'' : Ideal (MvPolynomial (Fin e) (Sp p))}
    (ι₁ : Fin k ↪ Fin e) (ι₂ : Fin k' ↪ Fin e)
    (hI₁ : I ≤ I''.comap (MvPolynomial.rename ι₁))
    (hI₂ : I' ≤ I''.comap (MvPolynomial.rename ι₂))
    (hdisj : ∀ i j, ι₁ i ≠ ι₂ j) (i : Fin k)
    (x : envelopeHPrec p I m) (y : envelopeHPrec p I' m) :
    jacksonHPrec p I'' m (ι₁ i)
        (envelopeHPrecMap p I ι₁ I'' hI₁ m x * envelopeHPrecMap p I' ι₂ I'' hI₂ m y) =
      envelopeHPrecMap p I ι₁ I'' hI₁ m (jacksonHPrec p I m i x) *
        envelopeHPrecMap p I' ι₂ I'' hI₂ m y := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (x.val a)
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective (y.val a)
  have hprod : (envelopeHPrecMap p I ι₁ I'' hI₁ m x * envelopeHPrecMap p I' ι₂ I'' hI₂ m y).val a =
      Ideal.Quotient.mk _ (envelopeAlgMap p I ι₁ I'' hI₁ x₀ * envelopeAlgMap p I' ι₂ I'' hI₂ y₀) := by
    change envelopeRectMap p I ι₁ I'' hI₁ a m (x.val a) *
        envelopeRectMap p I' ι₂ I'' hI₂ a m (y.val a) = _
    rw [← hx₀, ← hy₀]
    exact (congrArg₂ (· * ·) (envelopeRectMap_reduce p I ι₁ I'' hI₁ a m x₀)
      (envelopeRectMap_reduce p I' ι₂ I'' hI₂ a m y₀)).trans (map_mul _ _ _).symm
  rw [jacksonHPrec_spec p I'' m (ι₁ i) _ a _ hprod]
  have hy0 : jackson p I'' (ι₁ i) (envelopeAlgMap p I' ι₂ I'' hI₂ y₀) = 0 :=
    envelopeAlgMap_jackson_new p I' ι₂ I'' hI₂ (ι₁ i) (by rintro ⟨j, hj⟩; exact hdisj i j hj.symm) y₀
  rw [sec7b_jackson_mul_right p I'' (ι₁ i) hy0, ← envelopeAlgMap_jackson p I ι₁ I'' hI₁ i x₀]
  change Ideal.Quotient.mk _ _ = envelopeRectMap p I ι₁ I'' hI₁ a m ((jacksonHPrec p I m i x).val a) *
    envelopeRectMap p I' ι₂ I'' hI₂ a m (y.val a)
  rw [jacksonHPrec_spec p I m i x a x₀ hx₀.symm, ← hy₀]
  exact (map_mul (Ideal.Quotient.mk _) _ _).trans
    (congrArg₂ (· * ·) (envelopeRectMap_reduce p I ι₁ I'' hI₁ a m _).symm
      (envelopeRectMap_reduce p I' ι₂ I'' hI₂ a m _).symm)

private theorem sec7b_extForm_eq_zero {k k' r s : ℕ} {A A' A'' : Type*} [Ring A] [Ring A'] [Ring A'']
    (ι : A →+* A'') (ι' : A' →+* A'') (ω : (Fin r ↪o Fin k) → A) (η : (Fin s ↪o Fin k') → A')
    {W : Fin (r + s) ↪o Fin (k + k')}
    (hW : ¬ ∃ UV : (Fin r ↪o Fin k) × (Fin s ↪o Fin k'), concatEmb UV.1 UV.2 = W) :
    extForm ι ι' r s ω η W = 0 := by
  simp only [extForm, AddMonoidHom.mk'_apply, extFormFun, hW, ↓reduceDIte]

private theorem sec7b_exists_concatEmb_of_bounds {k k' a b : ℕ} (W : Fin (a + b) ↪o Fin (k + k'))
    (hL : ∀ i : Fin a, (W (Fin.castAdd b i)).val < k)
    (hR : ∀ j : Fin b, k ≤ (W (Fin.natAdd a j)).val) :
    ∃ UV : (Fin a ↪o Fin k) × (Fin b ↪o Fin k'), concatEmb UV.1 UV.2 = W := by
  let U : Fin a ↪o Fin k := OrderEmbedding.ofStrictMono (fun i ↦ ⟨(W (Fin.castAdd b i)).val, hL i⟩)
    fun i₁ i₂ hi ↦ by
      simp only [Fin.lt_def] at hi ⊢
      exact W.strictMono (by simp only [Fin.lt_def, Fin.val_castAdd]; exact hi)
  let V : Fin b ↪o Fin k' := OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨(W (Fin.natAdd a j)).val - k, by
      have := (W (Fin.natAdd a j)).isLt; have := hR j; omega⟩)
    fun j₁ j₂ hj ↦ by
      simp only [Fin.lt_def] at hj ⊢
      have hW : (W (Fin.natAdd a j₁)).val < (W (Fin.natAdd a j₂)).val :=
        W.strictMono (by simp only [Fin.lt_def, Fin.val_natAdd]; omega)
      have := hR j₁
      omega
  refine ⟨(U, V), ?_⟩
  ext x
  cases x using Fin.addCases with
  | left i =>
    simp only [sec7b_concatEmb_left, Fin.val_castAdd]
    rfl
  | right j =>
    have := hR j
    simp only [sec7b_concatEmb_right, Fin.val_natAdd]
    change k + ((W (Fin.natAdd a j)).val - k) = (W (Fin.natAdd a j)).val
    omega

private theorem sec7b_extForm_leibniz {k k' : ℕ} {A A' A'' : Type*}
    [Ring A] [Ring A'] [Ring A''] [Algebra S A] [Algebra S A'] [Algebra S A'']
    (ι : A →+* A'') (ι' : A' →+* A'')
    (D : Fin k → A →ₗ[S] A) (D' : Fin k' → A' →ₗ[S] A') (D'' : Fin (k + k') → A'' →ₗ[S] A'')
    (hL : ∀ i a b, D'' (Fin.castAdd k' i) (ι a * ι' b) = ι (D i a) * ι' b)
    (hR : ∀ j a b, D'' (Fin.natAdd k j) (ι a * ι' b) = ι a * ι' (D' j b))
    (r s : ℕ) (ω : (Fin r ↪o Fin k) → A) (η : (Fin s ↪o Fin k') → A') :
    ADII.jacksonDifferential D'' (r + s) (extForm ι ι' r s ω η) =
      castForm (Nat.add_right_comm r 1 s)
          (extForm ι ι' (r + 1) s (ADII.jacksonDifferential D r ω) η) +
        ((-1 : ℤ) ^ r) • castForm (Nat.add_assoc r s 1).symm
          (extForm ι ι' r (s + 1) ω (ADII.jacksonDifferential D' s η)) := by
  funext W
  simp only [ADII.jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply,
    castForm]
  set W₁ : Fin (r + 1 + s) ↪o Fin (k + k') :=
    (Fin.castOrderIso (Nat.add_right_comm r 1 s)).toOrderEmbedding.trans W
  set W₂ : Fin (r + (s + 1)) ↪o Fin (k + k') :=
    (Fin.castOrderIso (Nat.add_assoc r s 1).symm).toOrderEmbedding.trans W
  by_cases h₁ : ∃ UV : (Fin (r + 1) ↪o Fin k) × (Fin s ↪o Fin k'), concatEmb UV.1 UV.2 = W₁
  · obtain ⟨⟨U', V⟩, hW₁⟩ := h₁
    have hW_lt : ∀ i : Fin (r + 1),
        W (Fin.cast (Nat.add_right_comm r 1 s) (Fin.castAdd s i)) = Fin.castAdd k' (U' i) := by
      intro i
      have h1 := congrArg (fun f : Fin (r + 1 + s) ↪o Fin (k + k') ↦ f (Fin.castAdd s i)) hW₁
      rw [sec7b_concatEmb_left] at h1
      exact h1.symm
    have hW_ge : ∀ b : Fin s,
        W (Fin.cast (Nat.add_right_comm r 1 s) (Fin.natAdd (r + 1) b)) = Fin.natAdd k (V b) := by
      intro b
      have h1 := congrArg (fun f : Fin (r + 1 + s) ↪o Fin (k + k') ↦ f (Fin.natAdd (r + 1) b)) hW₁
      rw [sec7b_concatEmb_right] at h1
      exact h1.symm
    have hnot₂ : ¬ ∃ UV : (Fin r ↪o Fin k) × (Fin (s + 1) ↪o Fin k'), concatEmb UV.1 UV.2 = W₂ := by
      rintro ⟨⟨U₀, V₀⟩, hW₂⟩
      have ha := congrArg (fun f : Fin (r + 1 + s) ↪o Fin (k + k') ↦
        (f (Fin.castAdd s ⟨r, Nat.lt_succ_self r⟩)).val) hW₁
      have hb := congrArg (fun f : Fin (r + (s + 1)) ↪o Fin (k + k') ↦
        (f (Fin.natAdd r ⟨0, Nat.zero_lt_succ s⟩)).val) hW₂
      simp only [sec7b_concatEmb_left, sec7b_concatEmb_right, Fin.val_castAdd, Fin.val_natAdd,
        W₁, W₂, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
        at ha hb
      have heq : Fin.cast (Nat.add_right_comm r 1 s) (Fin.castAdd s ⟨r, Nat.lt_succ_self r⟩) =
          Fin.cast (Nat.add_assoc r s 1).symm (Fin.natAdd r ⟨0, Nat.zero_lt_succ s⟩) := by
        ext; simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, add_zero]
      rw [heq] at ha
      omega
    rw [sec7b_extForm_eq_zero ι ι' ω _ hnot₂, smul_zero, add_zero, ← hW₁, extForm_concat]
    simp only [LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, Finset.sum_mul,
      map_zsmul, smul_mul_assoc]
    let e₁ : Fin (r + 1) ⊕ Fin s ≃ Fin (r + s + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_right_comm r 1 s))
    rw [← Fintype.sum_equiv e₁ (fun x ↦ ((-1 : ℤ) ^ (e₁ x).val) •
        D'' (W (e₁ x)) (extForm ι ι' r s ω η ((e₁ x).succAboveOrderEmb.trans W))) _ (fun _ ↦ rfl),
      Fintype.sum_sum_type]
    have hright : ∑ b : Fin s, ((-1 : ℤ) ^ (e₁ (Sum.inr b)).val) •
        D'' (W (e₁ (Sum.inr b))) (extForm ι ι' r s ω η ((e₁ (Sum.inr b)).succAboveOrderEmb.trans W)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : ¬ ∃ UV : (Fin r ↪o Fin k) × (Fin s ↪o Fin k'),
          concatEmb UV.1 UV.2 = (e₁ (Sum.inr b)).succAboveOrderEmb.trans W := by
        rintro ⟨⟨U₀, V₀⟩, hUV⟩
        have h0 := congrArg (fun f : Fin (r + s) ↪o Fin (k + k') ↦
          (f (Fin.natAdd r ⟨0, Nat.pos_of_ne_zero (Fin.pos b).ne'⟩)).val) hUV
        simp only [sec7b_concatEmb_right, Fin.val_natAdd, RelEmbedding.trans_apply,
          Fin.succAboveOrderEmb_apply] at h0
        have hjval : (e₁ (Sum.inr b)).val = r + 1 + b.val := by
          simp only [e₁, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd]
        have hsucc : (e₁ (Sum.inr b)).succAbove (Fin.natAdd r ⟨0, Nat.pos_of_ne_zero (Fin.pos b).ne'⟩) =
            Fin.cast (Nat.add_right_comm r 1 s) (Fin.castAdd s ⟨r, Nat.lt_succ_self r⟩) := by
          ext
          rw [Fin.succAbove_of_castSucc_lt]
          · simp only [Fin.val_castSucc, Fin.val_natAdd, add_zero, Fin.val_cast, Fin.val_castAdd]
          · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd, hjval]; omega
        rw [hsucc, hW_lt, Fin.val_castAdd] at h0
        omega
      rw [sec7b_extForm_eq_zero ι ι' ω η hne, map_zero, smul_zero]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he1 : e₁ (Sum.inl i) = Fin.cast (Nat.add_right_comm r 1 s) (Fin.castAdd s i) := by
      ext; simp only [e₁, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd]
    have hval : (e₁ (Sum.inl i)).val = i.val := by rw [he1]; simp only [Fin.val_cast, Fin.val_castAdd]
    have hsub : (e₁ (Sum.inl i)).succAboveOrderEmb.trans W =
        concatEmb (i.succAboveOrderEmb.trans U') V := by
      ext x
      cases x using Fin.addCases with
      | left a =>
        simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, sec7b_concatEmb_left]
        have hidx : (e₁ (Sum.inl i)).succAbove (Fin.castAdd s a) =
            Fin.cast (Nat.add_right_comm r 1 s) (Fin.castAdd s (i.succAbove a)) := by
          ext
          by_cases hia : a.castSucc < i
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, hval] at hia ⊢; exact hia),
              Fin.succAbove_of_castSucc_lt _ _ hia]
            simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_cast]
          · rw [Fin.succAbove_of_le_castSucc _ _ (by
              simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, hval] at hia ⊢
              omega),
              Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hia)]
            simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_cast]
        rw [hidx, hW_lt]
      | right b =>
        simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, sec7b_concatEmb_right]
        have hidx : (e₁ (Sum.inl i)).succAbove (Fin.natAdd r b) =
            Fin.cast (Nat.add_right_comm r 1 s) (Fin.natAdd (r + 1) b) := by
          ext
          rw [Fin.succAbove_of_le_castSucc _ _ (by
            simp only [Fin.le_def, Fin.val_castSucc, Fin.val_natAdd, hval]; omega)]
          simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_cast]; omega
        rw [hidx, hW_ge]
    rw [hval, he1, hW_lt, ← he1, hsub, extForm_concat, hL]
  · by_cases h₂ : ∃ UV : (Fin r ↪o Fin k) × (Fin (s + 1) ↪o Fin k'), concatEmb UV.1 UV.2 = W₂
    · obtain ⟨⟨U, V'⟩, hW₂⟩ := h₂
      have hW_lt : ∀ a : Fin r,
          W (Fin.cast (Nat.add_assoc r s 1).symm (Fin.castAdd (s + 1) a)) = Fin.castAdd k' (U a) := by
        intro a
        have h1 := congrArg (fun f : Fin (r + (s + 1)) ↪o Fin (k + k') ↦
          f (Fin.castAdd (s + 1) a)) hW₂
        rw [sec7b_concatEmb_left] at h1
        exact h1.symm
      have hW_ge : ∀ j : Fin (s + 1),
          W (Fin.cast (Nat.add_assoc r s 1).symm (Fin.natAdd r j)) = Fin.natAdd k (V' j) := by
        intro j
        have h1 := congrArg (fun f : Fin (r + (s + 1)) ↪o Fin (k + k') ↦ f (Fin.natAdd r j)) hW₂
        rw [sec7b_concatEmb_right] at h1
        exact h1.symm
      rw [sec7b_extForm_eq_zero ι ι' _ η h₁, zero_add, ← hW₂, extForm_concat]
      simp only [LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, Finset.mul_sum,
        map_zsmul, mul_smul_comm, Finset.smul_sum]
      let e₂ : Fin r ⊕ Fin (s + 1) ≃ Fin (r + s + 1) :=
        finSumFinEquiv.trans (finCongr (Nat.add_assoc r s 1).symm)
      rw [← Fintype.sum_equiv e₂ (fun x ↦ ((-1 : ℤ) ^ (e₂ x).val) •
          D'' (W (e₂ x)) (extForm ι ι' r s ω η ((e₂ x).succAboveOrderEmb.trans W))) _ (fun _ ↦ rfl),
        Fintype.sum_sum_type]
      have hleft : ∑ a : Fin r, ((-1 : ℤ) ^ (e₂ (Sum.inl a)).val) •
          D'' (W (e₂ (Sum.inl a))) (extForm ι ι' r s ω η ((e₂ (Sum.inl a)).succAboveOrderEmb.trans W)) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : ¬ ∃ UV : (Fin r ↪o Fin k) × (Fin s ↪o Fin k'),
            concatEmb UV.1 UV.2 = (e₂ (Sum.inl a)).succAboveOrderEmb.trans W := by
          rintro ⟨⟨U₀, V₀⟩, hUV⟩
          have hrpos : 0 < r := Nat.pos_of_ne_zero (Fin.pos a).ne'
          have h0 := congrArg (fun f : Fin (r + s) ↪o Fin (k + k') ↦
            (f (Fin.castAdd s ⟨r - 1, Nat.sub_lt hrpos Nat.one_pos⟩)).val) hUV
          simp only [sec7b_concatEmb_left, Fin.val_castAdd, RelEmbedding.trans_apply,
            Fin.succAboveOrderEmb_apply] at h0
          have haval : (e₂ (Sum.inl a)).val = a.val := by
            simp only [e₂, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
              Fin.val_cast, Fin.val_castAdd]
          have hsucc : (e₂ (Sum.inl a)).succAbove
              (Fin.castAdd s ⟨r - 1, Nat.sub_lt hrpos Nat.one_pos⟩) =
              Fin.cast (Nat.add_assoc r s 1).symm (Fin.natAdd r ⟨0, Nat.zero_lt_succ s⟩) := by
            ext
            rw [Fin.succAbove_of_le_castSucc]
            · simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd]; omega
            · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_castAdd, haval]; omega
          rw [hsucc, hW_ge, Fin.val_natAdd] at h0
          omega
        rw [sec7b_extForm_eq_zero ι ι' ω η hne, map_zero, smul_zero]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he2 : e₂ (Sum.inr j) = Fin.cast (Nat.add_assoc r s 1).symm (Fin.natAdd r j) := by
        ext; simp only [e₂, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
      have hval : (e₂ (Sum.inr j)).val = r + j.val := by
        rw [he2]; simp only [Fin.val_cast, Fin.val_natAdd]
      have hsub : (e₂ (Sum.inr j)).succAboveOrderEmb.trans W =
          concatEmb U (j.succAboveOrderEmb.trans V') := by
        ext x
        cases x using Fin.addCases with
        | left a =>
          simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, sec7b_concatEmb_left]
          have hidx : (e₂ (Sum.inr j)).succAbove (Fin.castAdd s a) =
              Fin.cast (Nat.add_assoc r s 1).symm (Fin.castAdd (s + 1) a) := by
            ext
            rw [Fin.succAbove_of_castSucc_lt _ _ (by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, hval]; omega)]
            simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_cast]
          rw [hidx, hW_lt]
        | right b =>
          simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply, sec7b_concatEmb_right]
          have hidx : (e₂ (Sum.inr j)).succAbove (Fin.natAdd r b) =
              Fin.cast (Nat.add_assoc r s 1).symm (Fin.natAdd r (j.succAbove b)) := by
            ext
            by_cases hjb : b.castSucc < j
            · rw [Fin.succAbove_of_castSucc_lt _ _ (by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd, hval] at hjb ⊢; omega),
                Fin.succAbove_of_castSucc_lt _ _ hjb]
              simp only [Fin.val_castSucc, Fin.val_natAdd, Fin.val_cast]
            · rw [Fin.succAbove_of_le_castSucc _ _ (by
                simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd, hval] at hjb ⊢
                omega),
                Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hjb)]
              simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_cast]; omega
          rw [hidx, hW_ge]
      rw [hval, he2, hW_ge, ← he2, hsub, extForm_concat, hR, pow_add, mul_smul]
    · rw [sec7b_extForm_eq_zero ι ι' _ η h₁, sec7b_extForm_eq_zero ι ι' ω _ h₂,
        smul_zero, add_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : ¬ ∃ UV : (Fin r ↪o Fin k) × (Fin s ↪o Fin k'),
          concatEmb UV.1 UV.2 = j.succAboveOrderEmb.trans W := by
        rintro ⟨⟨U, V⟩, hUV⟩
        have hlt_all : ∀ x : Fin r, (W (j.succAbove (Fin.castAdd s x))).val < k := fun x ↦ by
          have h0 := congrArg (fun f : Fin (r + s) ↪o Fin (k + k') ↦ (f (Fin.castAdd s x)).val) hUV
          simp only [sec7b_concatEmb_left, Fin.val_castAdd, RelEmbedding.trans_apply,
            Fin.succAboveOrderEmb_apply] at h0
          omega
        have hge_all : ∀ y : Fin s, k ≤ (W (j.succAbove (Fin.natAdd r y))).val := fun y ↦ by
          have h0 := congrArg (fun f : Fin (r + s) ↪o Fin (k + k') ↦ (f (Fin.natAdd r y)).val) hUV
          simp only [sec7b_concatEmb_right, Fin.val_natAdd, RelEmbedding.trans_apply,
            Fin.succAboveOrderEmb_apply] at h0
          omega
        by_cases hWj : (W j).val < k
        · have hjle : j.val ≤ r := by
            by_contra hgt
            push Not at hgt
            have hspos : 0 < s := by have := j.isLt; omega
            have h1 := hge_all ⟨0, hspos⟩
            have h2 : j.succAbove (Fin.natAdd r ⟨0, hspos⟩) < j := by
              rw [Fin.succAbove_of_castSucc_lt _ _ (by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd]; omega)]
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd]; omega
            have h3 : (W (j.succAbove (Fin.natAdd r ⟨0, hspos⟩))).val < (W j).val := W.strictMono h2
            omega
          refine h₁ (sec7b_exists_concatEmb_of_bounds W₁ (fun i ↦ ?_) (fun b ↦ ?_))
          · simp only [W₁, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
              Fin.castOrderIso_apply]
            set z : Fin (r + s + 1) := Fin.cast (Nat.add_right_comm r 1 s) (Fin.castAdd s i)
            have hzval : z.val = i.val := by simp only [z, Fin.val_cast, Fin.val_castAdd]
            by_cases hiz : i.val < j.val
            · have hlt : z < j := by simp only [Fin.lt_def, hzval]; exact hiz
              have h3 : (W z).val < (W j).val := W.strictMono hlt
              omega
            · by_cases heq : i.val = j.val
              · have : z = j := Fin.ext (hzval.trans heq)
                rw [this]; exact hWj
              · have h1 := hlt_all ⟨i.val - 1, by omega⟩
                have h2 : j.succAbove (Fin.castAdd s ⟨i.val - 1, by omega⟩) = z := by
                  ext
                  rw [Fin.succAbove_of_le_castSucc _ _ (by
                    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_castAdd]; omega)]
                  simp only [Fin.val_succ, Fin.val_castAdd, hzval]; omega
                rw [← h2]; exact h1
          · simp only [W₁, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
              Fin.castOrderIso_apply]
            have h1 := hge_all b
            have h2 : j.succAbove (Fin.natAdd r b) =
                Fin.cast (Nat.add_right_comm r 1 s) (Fin.natAdd (r + 1) b) := by
              ext
              rw [Fin.succAbove_of_le_castSucc _ _ (by
                simp only [Fin.le_def, Fin.val_castSucc, Fin.val_natAdd]; omega)]
              simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_cast]; omega
            rw [← h2]; exact h1
        · have hjge : r ≤ j.val := by
            by_contra hlt
            push Not at hlt
            have hrpos : 0 < r := by omega
            have h1 := hlt_all ⟨r - 1, Nat.sub_lt hrpos Nat.one_pos⟩
            have h2 : j < j.succAbove (Fin.castAdd s ⟨r - 1, Nat.sub_lt hrpos Nat.one_pos⟩) := by
              rw [Fin.succAbove_of_le_castSucc _ _ (by
                simp only [Fin.le_def, Fin.val_castSucc, Fin.val_castAdd]; omega)]
              simp only [Fin.lt_def, Fin.val_succ, Fin.val_castAdd]; omega
            have h3 : (W j).val < (W (j.succAbove (Fin.castAdd s ⟨r - 1, _⟩))).val := W.strictMono h2
            omega
          refine h₂ (sec7b_exists_concatEmb_of_bounds W₂ (fun a ↦ ?_) (fun b ↦ ?_))
          · simp only [W₂, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
              Fin.castOrderIso_apply]
            have h1 := hlt_all a
            have h2 : j.succAbove (Fin.castAdd s a) =
                Fin.cast (Nat.add_assoc r s 1).symm (Fin.castAdd (s + 1) a) := by
              ext
              rw [Fin.succAbove_of_castSucc_lt _ _ (by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd]; omega)]
              simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_cast]
            rw [← h2]; exact h1
          · simp only [W₂, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
              Fin.castOrderIso_apply]
            set z : Fin (r + s + 1) := Fin.cast (Nat.add_assoc r s 1).symm (Fin.natAdd r b)
            have hzval : z.val = r + b.val := by simp only [z, Fin.val_cast, Fin.val_natAdd]
            by_cases hbz : r + b.val < j.val
            · have h1 := hge_all ⟨b.val, by have := j.isLt; omega⟩
              have h2 : j.succAbove (Fin.natAdd r ⟨b.val, by have := j.isLt; omega⟩) = z := by
                ext
                rw [Fin.succAbove_of_castSucc_lt _ _ (by
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd]; omega)]
                simp only [Fin.val_castSucc, Fin.val_natAdd, hzval]
              rw [← h2]; exact h1
            · by_cases heq : r + b.val = j.val
              · have : z = j := Fin.ext (hzval.trans heq)
                rw [this]; omega
              · have hgt : j < z := by simp only [Fin.lt_def, hzval]; omega
                have h3 : (W j).val < (W z).val := W.strictMono hgt
                omega
      rw [sec7b_extForm_eq_zero ι ι' ω η hne, map_zero, smul_zero]

end Sec7bLeibniz

/-- Paper: Complete Lemma A.7.1.4, p. 570 ("Consequently `d_q` of the image in (A.7.1.4) is the image of
`d_q(b dx_U) ⊗ c dy_V + (−1)^{|U|} b dx_U ⊗ d_q(c dy_V)`"). The external product (7.1.4) is a
cochain map: the Leibniz rule with the Koszul sign, for the Jackson differentials of the primewise
entries. -/
theorem primeExt_leibniz (P P' : ZPres) (r s : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
    (η : (Fin s ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) :
    ADII.jacksonDifferential (jacksonHPrec p ((P.tensor P').idealAt p) m) (r + s)
        (primeExt p m P P' r s ω η) =
      castForm (Nat.add_right_comm r 1 s)
          (primeExt p m P P' (r + 1) s
            (ADII.jacksonDifferential (jacksonHPrec p (P.idealAt p) m) r ω) η) +
        ((-1 : ℤ) ^ r) • castForm (Nat.add_assoc r s 1).symm
          (primeExt p m P P' r (s + 1) ω
            (ADII.jacksonDifferential (jacksonHPrec p (P'.idealAt p) m) s η)) := by
  let ι₁ : envelopeHPrec p (P.idealAt p) m →+* envelopeHPrec p ((P.tensor P').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb P'.n) _ (idealAt_le_tensor_left p P P') m
  let ι₂ : envelopeHPrec p (P'.idealAt p) m →+* envelopeHPrec p ((P.tensor P').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P P') m
  have hdisj : ∀ (u : Fin P.n) (v : Fin P'.n),
      Fin.castAddEmb P'.n u ≠ Fin.natAddEmb P.n v := fun u v h ↦ by
    have hv := congrArg Fin.val h
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  exact sec7b_extForm_leibniz (k := P.n) (k' := P'.n)
    (A := envelopeHPrec p (P.idealAt p) m)
    (A' := envelopeHPrec p (P'.idealAt p) m)
    (A'' := envelopeHPrec p ((P.tensor P').idealAt p) m)
    ι₁ ι₂
    (jacksonHPrec p (P.idealAt p) m)
    (jacksonHPrec p (P'.idealAt p) m)
    (jacksonHPrec p ((P.tensor P').idealAt p) m)
    (fun i a b ↦ sec7b_jacksonHPrec_mul_disjoint p m (Fin.castAddEmb P'.n) (Fin.natAddEmb P.n)
      (idealAt_le_tensor_left p P P') (idealAt_le_tensor_right p P P') hdisj i a b)
    (fun j a b ↦ by
      rw [mul_comm, mul_comm (ι₁ a)]
      exact sec7b_jacksonHPrec_mul_disjoint p m (Fin.natAddEmb P.n) (Fin.castAddEmb P'.n)
        (idealAt_le_tensor_right p P P') (idealAt_le_tensor_left p P P')
        (fun v u h ↦ hdisj u v h.symm) j b a)
    r s ω η

/-- Paper: Complete Lemma A.7.1.4, p. 570 ("In arity zero the coefficient is `1`"). With the empty presentation
as second factor and the unit form `1` in degree zero, the external product is the factor inclusion
of the first presentation. -/
theorem primeExt_unit (P : ZPres) (r : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m) (U : Fin r ↪o Fin P.n)
    (V : Fin 0 ↪o Fin ZPres.unit.n) :
    primeExt p m P ZPres.unit r 0 ω (fun _ ↦ 1) (concatEmb U V) =
      envelopeHPrecMap p _ (Fin.castAddEmb ZPres.unit.n) _ (idealAt_le_tensor_left p P ZPres.unit) m
        (ω U) := by
  have h1 := extForm_concat
    (envelopeHPrecMap p _ (Fin.castAddEmb ZPres.unit.n) _ (idealAt_le_tensor_left p P ZPres.unit) m)
    (envelopeHPrecMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P ZPres.unit) m)
    ω (fun _ ↦ (1 : envelopeHPrec p (ZPres.unit.idealAt p) m)) U V
  rw [map_one, mul_one] at h1
  exact h1

/-- Paper: Complete proof of Lemma A.7.1.4, p. 570 ("By permuting the factors"). The interchange of the two
blocks of variables, `Fin (n + n') → Fin (n' + n)`. -/
@[expose] def swapVars (n n' : ℕ) : Fin (n + n') ↪ Fin (n' + n) :=
  (finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)).toEmbedding

/-- Paper: Complete proof of Lemma A.7.1.4, p. 570. The interchange of blocks commutes with the augmentations
over the symmetry `R ⊗ R' ≅ R' ⊗ R`. -/
theorem swap_comm (P P' : ZPres) :
    (P'.tensor P).ε.comp (MvPolynomial.rename (swapVars P.n P'.n)) =
      (show (P.tensor P').R.ring ⟶ (P'.tensor P).R.ring from
        CommRingCat.ofHom (Algebra.TensorProduct.comm ℤ P.R.ring P'.R.ring).toRingHom).hom.toIntAlgHom.comp
        (P.tensor P').ε := by
  refine MvPolynomial.algHom_ext fun a ↦ ?_
  cases a using Fin.addCases with
  | left i =>
    have hsw : swapVars P.n P'.n (Fin.castAdd P'.n i) = Fin.natAdd P'.n i := by
      simp only [swapVars, Equiv.coe_toEmbedding, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
        finSumFinEquiv_apply_right]
    change (P'.tensor P).ε (MvPolynomial.rename (swapVars P.n P'.n)
      (MvPolynomial.X (Fin.castAdd P'.n i))) =
      (Algebra.TensorProduct.comm ℤ P.R.ring P'.R.ring)
        ((P.tensor P').ε (MvPolynomial.X (Fin.castAdd P'.n i)))
    have hren : (MvPolynomial.rename (swapVars P.n P'.n) :
        MvPolynomial (Fin (P.n + P'.n)) ℤ →ₐ[ℤ] MvPolynomial (Fin (P'.n + P.n)) ℤ)
        (MvPolynomial.X (Fin.castAdd P'.n i)) = MvPolynomial.X (Fin.natAdd P'.n i) := by
      rw [MvPolynomial.rename_X, hsw]
    have hL : (P'.tensor P).ε (MvPolynomial.X (Fin.natAdd P'.n i)) =
        (1 : P'.R.ring) ⊗ₜ[ℤ] P.ε (MvPolynomial.X i) := sec7b_tensor_ε_right P' P i
    have hR : (P.tensor P').ε (MvPolynomial.X (Fin.castAdd P'.n i)) =
        P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring) := sec7b_tensor_ε_left P P' i
    exact (congrArg (P'.tensor P).ε hren).trans
      (hL.trans (congrArg (Algebra.TensorProduct.comm ℤ P.R.ring P'.R.ring) hR).symm)
  | right j =>
    have hsw : swapVars P.n P'.n (Fin.natAdd P.n j) = Fin.castAdd P.n j := by
      simp only [swapVars, Equiv.coe_toEmbedding, Equiv.trans_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
        finSumFinEquiv_apply_left]
    change (P'.tensor P).ε (MvPolynomial.rename (swapVars P.n P'.n)
      (MvPolynomial.X (Fin.natAdd P.n j))) =
      (Algebra.TensorProduct.comm ℤ P.R.ring P'.R.ring)
        ((P.tensor P').ε (MvPolynomial.X (Fin.natAdd P.n j)))
    have hren : (MvPolynomial.rename (swapVars P.n P'.n) :
        MvPolynomial (Fin (P.n + P'.n)) ℤ →ₐ[ℤ] MvPolynomial (Fin (P'.n + P.n)) ℤ)
        (MvPolynomial.X (Fin.natAdd P.n j)) = MvPolynomial.X (Fin.castAdd P.n j) := by
      rw [MvPolynomial.rename_X, hsw]
    have hL : (P'.tensor P).ε (MvPolynomial.X (Fin.castAdd P.n j)) =
        P'.ε (MvPolynomial.X j) ⊗ₜ[ℤ] (1 : P.R.ring) := sec7b_tensor_ε_left P' P j
    have hR : (P.tensor P').ε (MvPolynomial.X (Fin.natAdd P.n j)) =
        (1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j) := sec7b_tensor_ε_right P P' j
    exact (congrArg (P'.tensor P).ε hren).trans
      (hL.trans (congrArg (Algebra.TensorProduct.comm ℤ P.R.ring P'.R.ring) hR).symm)

/-- Paper: Complete proof of Lemma A.7.1.4, p. 570. The symmetry `P ⊗ P' → P' ⊗ P` as an arrow of
presentations (a non-increasing injection of variables). -/
@[expose] def ZPres.swapHom (P P' : ZPres) : P.tensor P' ⟶ P'.tensor P :=
  ⟨CommRingCat.ofHom (Algebra.TensorProduct.comm ℤ P.R.ring P'.R.ring).toRingHom,
    swapVars P.n P'.n, swap_comm P P'⟩

section Sec7bSwapAssoc

private theorem sec7b_extForm_eq_sum {k k' r s : ℕ} {A A' A'' : Type*} [Ring A] [Ring A'] [Ring A'']
    (ι : A →+* A'') (ι' : A' →+* A'') (ω : (Fin r ↪o Fin k) → A) (η : (Fin s ↪o Fin k') → A') :
    extForm ι ι' r s ω η =
      ∑ U : Fin r ↪o Fin k, ∑ V : Fin s ↪o Fin k',
        (fun I : Fin (r + s) ↪o Fin (k + k') ↦
          if I = concatEmb U V then ι (ω U) * ι' (η V) else 0) := by
  funext W
  simp only [Finset.sum_apply, extForm, AddMonoidHom.mk'_apply, extFormFun]
  split_ifs with hW
  · obtain ⟨⟨U₀, V₀⟩, hUV⟩ := hW
    subst hUV
    have hch := sec7b_concatEmb_injective
      (Exists.choose_spec (⟨(U₀, V₀), rfl⟩ : ∃ UV, concatEmb UV.1 UV.2 = concatEmb U₀ V₀))
    rw [hch.1, hch.2, Finset.sum_eq_single U₀, Finset.sum_eq_single V₀]
    · simp only [↓reduceIte]
    · intro V _ hV
      exact ite_eq_right fun h ↦ hV (sec7b_concatEmb_injective h).2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro U _ hU
      exact Finset.sum_eq_zero fun V _ ↦
        ite_eq_right fun h ↦ hU (sec7b_concatEmb_injective h).1.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · symm
    refine Finset.sum_eq_zero fun U _ ↦ Finset.sum_eq_zero fun V _ ↦ ?_
    exact ite_eq_right fun h ↦ hW ⟨(U, V), h.symm⟩

private theorem sec7b_envelopeHPrecMap_comp (p : Nat.Primes) {e e' e'' : ℕ}
    {I : Ideal (MvPolynomial (Fin e) (Sp p))} {I' : Ideal (MvPolynomial (Fin e') (Sp p))}
    {I'' : Ideal (MvPolynomial (Fin e'') (Sp p))}
    (ι : Fin e ↪ Fin e') (κ : Fin e' ↪ Fin e'')
    (hI : I ≤ I'.comap (MvPolynomial.rename ι))
    (hI' : I' ≤ I''.comap (MvPolynomial.rename κ))
    (hII : I ≤ I''.comap (MvPolynomial.rename (ι.trans κ))) (m : ℕ)
    (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I' κ I'' hI' m (envelopeHPrecMap p I ι I' hI m x) =
      envelopeHPrecMap p I (ι.trans κ) I'' hII m x := by
  refine Subtype.ext (funext fun a ↦ ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val a)
  change envelopeRectMap p I' κ I'' hI' a m (envelopeRectMap p I ι I' hI a m (x.val a)) =
    envelopeRectMap p I (ι.trans κ) I'' hII a m (x.val a)
  rw [← hy]
  have h1 := envelopeRectMap_reduce p I ι I' hI a m y
  have h2 := envelopeRectMap_reduce p I' κ I'' hI' a m (envelopeAlgMap p I ι I' hI y)
  have h3 := envelopeRectMap_reduce p I (ι.trans κ) I'' hII a m y
  change envelopeRectMap p I' κ I'' hI' a m (envelopeRectMap p I ι I' hI a m (toEnvelopeRect p I a m y)) =
    envelopeRectMap p I (ι.trans κ) I'' hII a m (toEnvelopeRect p I a m y)
  rw [h1, h2, h3, envelopeAlgMap_comp p I ι I' hI κ I'' hI' hII, RingHom.comp_apply]

private theorem sec7b_envelopeHPrecMap_congr (p : Nat.Primes) {e e' : ℕ}
    {I : Ideal (MvPolynomial (Fin e) (Sp p))} {I' : Ideal (MvPolynomial (Fin e') (Sp p))}
    {ι₁ ι₂ : Fin e ↪ Fin e'} (hι : ι₁ = ι₂)
    (hI₁ : I ≤ I'.comap (MvPolynomial.rename ι₁))
    (hI₂ : I ≤ I'.comap (MvPolynomial.rename ι₂)) (m : ℕ) (x : envelopeHPrec p I m) :
    envelopeHPrecMap p I ι₁ I' hI₁ m x = envelopeHPrecMap p I ι₂ I' hI₂ m x := by
  subst hι; rfl

private theorem sec7b_ideal_comap_trans (p : Nat.Primes) {e e' e'' : ℕ}
    {I : Ideal (MvPolynomial (Fin e) (Sp p))} {I' : Ideal (MvPolynomial (Fin e') (Sp p))}
    {I'' : Ideal (MvPolynomial (Fin e'') (Sp p))}
    (ι : Fin e ↪ Fin e') (κ : Fin e' ↪ Fin e'')
    (hI : I ≤ I'.comap (MvPolynomial.rename ι))
    (hI' : I' ≤ I''.comap (MvPolynomial.rename κ)) :
    I ≤ I''.comap (MvPolynomial.rename (ι.trans κ)) := by
  intro x hx
  rw [Ideal.mem_comap]
  have h1 : (MvPolynomial.rename (ι.trans κ) :
      MvPolynomial (Fin e) (Sp p) →ₐ[Sp p] MvPolynomial (Fin e'') (Sp p)) x =
      MvPolynomial.rename κ (MvPolynomial.rename ι x) :=
    (MvPolynomial.rename_rename ι κ x).symm
  rw [h1]
  exact hI' (hI hx)

private theorem sec7b_orderEmb_eq_of_range_eq {n m : ℕ} {K L : Fin n ↪o Fin m}
    (h : Set.range K = Set.range L) : K = L := by
  ext i
  obtain ⟨i, hi⟩ := i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hKL : K ⟨i, hi⟩ ≤ L ⟨i, hi⟩ := by
      by_contra hlt
      push Not at hlt
      have hmem : L ⟨i, hi⟩ ∈ Set.range K := h ▸ ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨⟨j, hj⟩, hKj⟩ := hmem
      have hjlt : j < i := K.lt_iff_lt.mp (hKj.symm ▸ hlt)
      have hLj : L ⟨j, hj⟩ = L ⟨i, hi⟩ := (Fin.ext (ih j hjlt hj)).symm.trans hKj
      exact absurd (congrArg Fin.val (L.injective hLj)) (Nat.ne_of_lt hjlt)
    have hLK : L ⟨i, hi⟩ ≤ K ⟨i, hi⟩ := by
      by_contra hlt
      push Not at hlt
      have hmem : K ⟨i, hi⟩ ∈ Set.range L := h.symm ▸ ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨⟨j, hj⟩, hLj⟩ := hmem
      have hjlt : j < i := L.lt_iff_lt.mp (hLj.symm ▸ hlt)
      have hKj : K ⟨j, hj⟩ = K ⟨i, hi⟩ := (Fin.ext (ih j hjlt hj)).trans hLj
      exact absurd (congrArg Fin.val (K.injective hKj)) (Nat.ne_of_lt hjlt)
    exact congrArg Fin.val (le_antisymm hKL hLK)

private theorem sec7b_det_indicator_zero {n m : ℕ} (K : Fin n ↪o Fin m) (g : Fin n ↪ Fin m)
    (h : Set.range K ≠ Set.range g) :
    (Matrix.of fun i j : Fin n ↦ if K i = g j then (1 : S) else 0).det = 0 := by
  have hex : ∃ i : Fin n, K i ∉ Set.range g := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ.image K ⊆ Finset.univ.image g := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj⟩ := hall i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    have hcard : (Finset.univ.image K).card = (Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ K.injective,
        Finset.card_image_of_injective _ g.injective]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    apply h
    ext x
    simpa only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp heq x
  obtain ⟨i, hi⟩ := hex
  exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ite_eq_right fun hj ↦ hi ⟨j, hj.symm⟩

private theorem sec7b_det_indicator_perm {n m : ℕ} (K : Fin n ↪o Fin m) (g : Fin n ↪ Fin m)
    (σ : Equiv.Perm (Fin n)) (h : ∀ j, g j = K (σ j)) :
    (Matrix.of fun i j : Fin n ↦ if K i = g j then (1 : S) else 0).det =
      ((Equiv.Perm.sign σ : ℤ) : S) := by
  have hM : (Matrix.of fun i j : Fin n ↦ if K i = g j then (1 : S) else 0) =
      (1 : Matrix (Fin n) (Fin n) S).submatrix id σ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, h j,
      K.injective.eq_iff]
  rw [hM, Matrix.det_permute', Matrix.det_one, mul_one]

private theorem sec7b_finRotate_pow_val {n : ℕ} (k : ℕ) (x : Fin n) :
    (((finRotate n) ^ k) x).val = (x.val + k) % n := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have : NeZero n := x.neZero
    rw [finRotate_apply, Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod,
      Nat.add_assoc]

private theorem sec7b_sign_blockSwap (r s : ℕ) :
    ((Equiv.Perm.sign ((finRotate (r + s)) ^ s) : ℤ) : S) = (((-1 : ℤ) ^ (r * s) : ℤ) : S) := by
  rw [map_pow, sign_finRotate]
  cases hrs : r + s with
  | zero =>
    have hr : r = 0 := by omega
    rw [hr, zero_mul, pow_zero, one_pow, Units.val_one, Int.cast_one, pow_zero, Int.cast_one]
  | succ n =>
    rw [Nat.add_sub_cancel, ← pow_mul]
    congr 1
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : n * (t + t) = 2 * (n * t) := by ring
      have h2 : r * (t + t) = 2 * (r * t) := by ring
      rw [h1, h2]
      simp only [pow_mul, neg_one_sq, one_pow]
    · have hn : n = r + 2 * t := by omega
      have h1 : n * (2 * t + 1) = r * (2 * t + 1) + 2 * (t * (2 * t + 1)) := by rw [hn]; ring
      rw [h1, pow_add, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow, mul_one]

private theorem sec7b_swapVars_left (k k' : ℕ) (i : Fin k) :
    swapVars k k' (Fin.castAdd k' i) = Fin.natAdd k' i := by
  simp only [swapVars, Equiv.coe_toEmbedding, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
    finSumFinEquiv_apply_right]

private theorem sec7b_swapVars_right (k k' : ℕ) (j : Fin k') :
    swapVars k k' (Fin.natAdd k j) = Fin.castAdd k j := by
  simp only [swapVars, Equiv.coe_toEmbedding, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
    finSumFinEquiv_apply_left]

private theorem sec7b_extForm_swap {k k' r s : ℕ} {A A' B B' : Type*}
    [Ring A] [Ring A'] [Ring B] [Ring B'] [Algebra S B] [Algebra S B']
    (ι₁ : A →+* B) (ι₂ : A' →+* B) (ι'₁ : A' →+* B') (ι'₂ : A →+* B')
    (φ : B →+* B') (hφ : ∀ a b, φ (ι₁ a * ι₂ b) = ι'₁ b * ι'₂ a)
    (F : ((Fin (r + s) ↪o Fin (k + k')) → B) →ₗ[S] ((Fin (r + s) ↪o Fin (k' + k)) → B'))
    (hF : ∀ (J : Fin (r + s) ↪o Fin (k + k')) (K : Fin (r + s) ↪o Fin (k' + k)) (b : B),
      F (fun I ↦ if I = J then b else 0) K =
        (Matrix.of fun i j : Fin (r + s) ↦ if K i = swapVars k k' (J j) then (1 : S) else 0).det • φ b)
    (ω : (Fin r ↪o Fin k) → A) (η : (Fin s ↪o Fin k') → A') :
    F (extForm ι₁ ι₂ r s ω η) =
      ((-1 : ℤ) ^ (r * s)) • castForm (Nat.add_comm s r) (extForm ι'₁ ι'₂ s r η ω) := by
  funext K
  rw [sec7b_extForm_eq_sum ι₁ ι₂ ω η, map_sum]
  simp only [map_sum, Finset.sum_apply, Pi.smul_apply, castForm]
  let σ : Equiv.Perm (Fin (r + s)) := (finRotate (r + s)) ^ s
  let L : (Fin r ↪o Fin k) → (Fin s ↪o Fin k') → (Fin (r + s) ↪o Fin (k' + k)) :=
    fun U V ↦ (Fin.castOrderIso (Nat.add_comm s r).symm).toOrderEmbedding.trans (concatEmb V U)
  have hL_perm : ∀ U V (j : Fin (r + s)), swapVars k k' (concatEmb U V j) = L U V (σ j) := by
    intro U V j
    cases j using Fin.addCases with
    | left a =>
      have hσ : σ (Fin.castAdd s a) = Fin.cast (Nat.add_comm s r) (Fin.natAdd s a) := by
        ext
        rw [sec7b_finRotate_pow_val, Fin.val_castAdd, Fin.val_cast, Fin.val_natAdd,
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [sec7b_concatEmb_left, sec7b_swapVars_left, hσ]
      simp only [L, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
        Fin.cast_cast, Fin.cast_eq_self, sec7b_concatEmb_right]
    | right b =>
      have hσ : σ (Fin.natAdd r b) = Fin.cast (Nat.add_comm s r) (Fin.castAdd r b) := by
        ext
        rw [sec7b_finRotate_pow_val, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd]
        rw [show r + b.val + s = b.val + (r + s) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [sec7b_concatEmb_right, sec7b_swapVars_right, hσ]
      simp only [L, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
        Fin.cast_cast, Fin.cast_eq_self, sec7b_concatEmb_left]
  have hterm : ∀ U V,
      F (fun I ↦ if I = concatEmb U V then ι₁ (ω U) * ι₂ (η V) else 0) K =
        if K = L U V then ((-1 : ℤ) ^ (r * s)) • (ι'₁ (η V) * ι'₂ (ω U)) else 0 := by
    intro U V
    rw [hF (concatEmb U V) K (ι₁ (ω U) * ι₂ (η V)), hφ]
    let g : Fin (r + s) ↪ Fin (k' + k) := (concatEmb U V).toEmbedding.trans (swapVars k k')
    have hg : ∀ j, g j = L U V (σ j) := hL_perm U V
    by_cases hK : K = L U V
    · rw [ite_eq_left hK]
      have hdet : (Matrix.of fun i j : Fin (r + s) ↦
            if K i = swapVars k k' (concatEmb U V j) then (1 : S) else 0).det =
          (((-1 : ℤ) ^ (r * s) : ℤ) : S) := by
        rw [hK]
        exact (sec7b_det_indicator_perm (L U V) g σ hg).trans (sec7b_sign_blockSwap r s)
      rw [hdet, Int.cast_smul_eq_zsmul]
    · rw [ite_eq_right hK]
      have hrange : Set.range K ≠ Set.range g := by
        intro hr
        apply hK
        refine sec7b_orderEmb_eq_of_range_eq (hr.trans ?_)
        ext x
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨σ j, (hg j).symm⟩
        · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by rw [hg, Equiv.apply_symm_apply]⟩
      have hdet : (Matrix.of fun i j : Fin (r + s) ↦
            if K i = swapVars k k' (concatEmb U V j) then (1 : S) else 0).det = 0 :=
        sec7b_det_indicator_zero K g hrange
      rw [hdet, zero_smul]
  simp_rw [hterm]
  set K' : Fin (s + r) ↪o Fin (k' + k) :=
    (Fin.castOrderIso (Nat.add_comm s r)).toOrderEmbedding.trans K
  have hKL_iff : ∀ U V, K = L U V ↔ concatEmb V U = K' := by
    intro U V
    constructor
    · intro hK
      ext x
      simp only [K', RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
        hK, L, Fin.cast_cast, Fin.cast_eq_self]
    · intro hK'
      ext x
      have hx := congrArg (fun e : Fin (s + r) ↪o Fin (k' + k) ↦
        (e (Fin.cast (Nat.add_comm s r).symm x)).val) hK'
      simp only [K', RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
        Fin.cast_cast, Fin.cast_eq_self] at hx
      exact hx.symm
  by_cases hK' : ∃ VU : (Fin s ↪o Fin k') × (Fin r ↪o Fin k), concatEmb VU.1 VU.2 = K'
  · obtain ⟨⟨V₀, U₀⟩, hVU⟩ := hK'
    rw [← hVU, extForm_concat]
    rw [Finset.sum_eq_single U₀, Finset.sum_eq_single V₀]
    · rw [ite_eq_left ((hKL_iff U₀ V₀).mpr hVU)]
    · intro V _ hV
      exact ite_eq_right fun h ↦ hV (sec7b_concatEmb_injective (((hKL_iff U₀ V).mp h).trans hVU.symm)).1
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro U _ hU
      exact Finset.sum_eq_zero fun V _ ↦
        ite_eq_right fun h ↦ hU (sec7b_concatEmb_injective (((hKL_iff U V).mp h).trans hVU.symm)).2
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [sec7b_extForm_eq_zero ι'₁ ι'₂ η ω hK', smul_zero]
    refine Finset.sum_eq_zero fun U _ ↦ Finset.sum_eq_zero fun V _ ↦ ?_
    exact ite_eq_right fun h ↦ hK' ⟨(V, U), (hKL_iff U V).mp h⟩

private theorem sec7b_extForm_assoc {k₁ k₂ k₃ r s t : ℕ} {A₁ A₂ A₃ A₁₂ A₂₃ B_L B_R : Type*}
    [Ring A₁] [Ring A₂] [Ring A₃] [Ring A₁₂] [Ring A₂₃] [Ring B_L] [Ring B_R]
    [Algebra S B_L] [Algebra S B_R]
    (ι₁ : A₁ →+* A₁₂) (ι₂ : A₂ →+* A₁₂) (ιL : A₁₂ →+* B_L) (ιR : A₃ →+* B_L)
    (κ₁ : A₂ →+* A₂₃) (κ₂ : A₃ →+* A₂₃) (κL : A₁ →+* B_R) (κR : A₂₃ →+* B_R)
    (φ : B_L →+* B_R) (hφ : ∀ a b c, φ (ιL (ι₁ a * ι₂ b) * ιR c) = κL a * κR (κ₁ b * κ₂ c))
    (F : ((Fin (r + s + t) ↪o Fin (k₁ + k₂ + k₃)) → B_L) →ₗ[S]
        ((Fin (r + s + t) ↪o Fin (k₁ + (k₂ + k₃))) → B_R))
    (hF : ∀ (J : Fin (r + s + t) ↪o Fin (k₁ + k₂ + k₃))
        (K : Fin (r + s + t) ↪o Fin (k₁ + (k₂ + k₃))) (b : B_L),
      F (fun I ↦ if I = J then b else 0) K =
        (Matrix.of fun i j : Fin (r + s + t) ↦
          if K i = (finCongr (Nat.add_assoc k₁ k₂ k₃)).toEmbedding (J j) then (1 : S) else 0).det • φ b)
    (ω : (Fin r ↪o Fin k₁) → A₁) (η : (Fin s ↪o Fin k₂) → A₂) (θ : (Fin t ↪o Fin k₃) → A₃) :
    F (extForm ιL ιR (r + s) t (extForm ι₁ ι₂ r s ω η) θ) =
      castForm (Nat.add_assoc r s t).symm
        (extForm κL κR r (s + t) ω (extForm κ₁ κ₂ s t η θ)) := by
  have hsum : extForm ιL ιR (r + s) t (extForm ι₁ ι₂ r s ω η) θ =
      ∑ U : Fin r ↪o Fin k₁, ∑ V : Fin s ↪o Fin k₂, ∑ W : Fin t ↪o Fin k₃,
        (fun I : Fin (r + s + t) ↪o Fin (k₁ + k₂ + k₃) ↦
          if I = concatEmb (concatEmb U V) W then ιL (ι₁ (ω U) * ι₂ (η V)) * ιR (θ W) else 0) := by
    rw [sec7b_extForm_eq_sum ιL ιR]
    funext I
    simp only [Finset.sum_apply]
    by_cases hI : ∃ UVW : ((Fin r ↪o Fin k₁) × (Fin s ↪o Fin k₂)) × (Fin t ↪o Fin k₃),
        concatEmb (concatEmb UVW.1.1 UVW.1.2) UVW.2 = I
    · obtain ⟨⟨⟨U₀, V₀⟩, W₀⟩, hUVW⟩ := hI
      rw [Finset.sum_eq_single (concatEmb U₀ V₀), Finset.sum_eq_single W₀,
        Finset.sum_eq_single U₀, Finset.sum_eq_single V₀, Finset.sum_eq_single W₀]
      · rw [ite_eq_left hUVW.symm, ite_eq_left hUVW.symm, extForm_concat]
      · intro W _ hW
        exact ite_eq_right fun h ↦ hW (sec7b_concatEmb_injective (h.symm.trans hUVW.symm)).2
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro V _ hV
        exact Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun h ↦
          hV (sec7b_concatEmb_injective (sec7b_concatEmb_injective (h.symm.trans hUVW.symm)).1).2
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro U _ hU
        exact Finset.sum_eq_zero fun V _ ↦ Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun h ↦
          hU (sec7b_concatEmb_injective (sec7b_concatEmb_injective (h.symm.trans hUVW.symm)).1).1
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro W _ hW
        exact ite_eq_right fun h ↦ hW (sec7b_concatEmb_injective (h.symm.trans hUVW.symm)).2
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro UV _ hUV
        exact Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun h ↦
          hUV (sec7b_concatEmb_injective (h.symm.trans hUVW.symm)).1
      · intro h; exact absurd (Finset.mem_univ _) h
    · symm
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro UV _
        refine Finset.sum_eq_zero fun W _ ↦ ?_
        split_ifs with hIW
        · have hnot : ¬ ∃ UV' : (Fin r ↪o Fin k₁) × (Fin s ↪o Fin k₂), concatEmb UV'.1 UV'.2 = UV := by
            rintro ⟨⟨U, V⟩, rfl⟩
            exact hI ⟨⟨(U, V), W⟩, hIW.symm⟩
          rw [sec7b_extForm_eq_zero ι₁ ι₂ ω η hnot, map_zero, zero_mul]
        · rfl
      · intro U _
        exact Finset.sum_eq_zero fun V _ ↦ Finset.sum_eq_zero fun W _ ↦
          ite_eq_right fun h ↦ hI ⟨⟨(U, V), W⟩, h.symm⟩
  funext K
  rw [hsum, map_sum]
  simp only [map_sum, Finset.sum_apply, castForm]
  let efc := (finCongr (Nat.add_assoc k₁ k₂ k₃)).toEmbedding
  let L : (Fin r ↪o Fin k₁) → (Fin s ↪o Fin k₂) → (Fin t ↪o Fin k₃) →
      (Fin (r + s + t) ↪o Fin (k₁ + (k₂ + k₃))) :=
    fun U V W ↦ (Fin.castOrderIso (Nat.add_assoc r s t)).toOrderEmbedding.trans
      (concatEmb U (concatEmb V W))
  have hL_eq : ∀ U V W (j : Fin (r + s + t)),
      efc (concatEmb (concatEmb U V) W j) = L U V W j := by
    intro U V W j
    cases j using Fin.addCases with
    | left ab =>
      cases ab using Fin.addCases with
      | left a =>
        have h1 : Fin.cast (Nat.add_assoc r s t) (Fin.castAdd t (Fin.castAdd s a)) =
            Fin.castAdd (s + t) a := by ext; simp only [Fin.val_cast, Fin.val_castAdd]
        have h2 : efc (Fin.castAdd k₃ (Fin.castAdd k₂ (U a))) = Fin.castAdd (k₂ + k₃) (U a) := by
          ext; simp only [efc, Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        simp only [sec7b_concatEmb_left, h2, L, RelEmbedding.trans_apply,
          OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, h1]
      | right b =>
        have h1 : Fin.cast (Nat.add_assoc r s t) (Fin.castAdd t (Fin.natAdd r b)) =
            Fin.natAdd r (Fin.castAdd t b) := by
          ext; simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
        have h2 : efc (Fin.castAdd k₃ (Fin.natAdd k₁ (V b))) = Fin.natAdd k₁ (Fin.castAdd k₃ (V b)) := by
          ext; simp only [efc, Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
            Fin.val_natAdd]
        simp only [sec7b_concatEmb_left, sec7b_concatEmb_right, h2, L, RelEmbedding.trans_apply,
          OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, h1]
    | right c =>
      have h1 : Fin.cast (Nat.add_assoc r s t) (Fin.natAdd (r + s) c) =
          Fin.natAdd r (Fin.natAdd s c) := by
        ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega
      have h2 : efc (Fin.natAdd (k₁ + k₂) (W c)) = Fin.natAdd k₁ (Fin.natAdd k₂ (W c)) := by
        ext; simp only [efc, Equiv.coe_toEmbedding, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
      simp only [sec7b_concatEmb_right, h2, L, RelEmbedding.trans_apply,
        OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, h1]
  have hterm : ∀ U V W,
      F (fun I ↦ if I = concatEmb (concatEmb U V) W then ιL (ι₁ (ω U) * ι₂ (η V)) * ιR (θ W) else 0) K =
        if K = L U V W then κL (ω U) * κR (κ₁ (η V) * κ₂ (θ W)) else 0 := by
    intro U V W
    rw [hF (concatEmb (concatEmb U V) W) K _, hφ]
    let g : Fin (r + s + t) ↪ Fin (k₁ + (k₂ + k₃)) := (concatEmb (concatEmb U V) W).toEmbedding.trans efc
    have hg : ∀ j, g j = L U V W ((1 : Equiv.Perm (Fin (r + s + t))) j) := hL_eq U V W
    by_cases hK : K = L U V W
    · rw [ite_eq_left hK]
      have hdet : (Matrix.of fun i j : Fin (r + s + t) ↦
            if K i = efc (concatEmb (concatEmb U V) W j) then (1 : S) else 0).det = 1 := by
        rw [hK]
        exact (sec7b_det_indicator_perm (L U V W) g 1 hg).trans
          (by simp only [map_one, Units.val_one, Int.cast_one])
      rw [hdet, one_smul]
    · rw [ite_eq_right hK]
      have hrange : Set.range K ≠ Set.range g := by
        intro hr
        apply hK
        refine sec7b_orderEmb_eq_of_range_eq (hr.trans ?_)
        ext x
        simp only [Set.mem_range, hg, Equiv.Perm.coe_one, id_eq]
      have hdet : (Matrix.of fun i j : Fin (r + s + t) ↦
            if K i = efc (concatEmb (concatEmb U V) W j) then (1 : S) else 0).det = 0 :=
        sec7b_det_indicator_zero K g hrange
      rw [hdet, zero_smul]
  simp_rw [hterm]
  set K' : Fin (r + (s + t)) ↪o Fin (k₁ + (k₂ + k₃)) :=
    (Fin.castOrderIso (Nat.add_assoc r s t).symm).toOrderEmbedding.trans K
  have hKL_iff : ∀ U V W, K = L U V W ↔ concatEmb U (concatEmb V W) = K' := by
    intro U V W
    constructor
    · intro hK
      ext x
      simp only [K', RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
        hK, L, Fin.cast_cast, Fin.cast_eq_self]
    · intro hK'
      ext x
      have hx := congrArg (fun e : Fin (r + (s + t)) ↪o Fin (k₁ + (k₂ + k₃)) ↦
        (e (Fin.cast (Nat.add_assoc r s t) x)).val) hK'
      simp only [K', RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply,
        Fin.cast_cast, Fin.cast_eq_self] at hx
      exact hx.symm
  by_cases hK' : ∃ UVW : (Fin r ↪o Fin k₁) × ((Fin s ↪o Fin k₂) × (Fin t ↪o Fin k₃)),
      concatEmb UVW.1 (concatEmb UVW.2.1 UVW.2.2) = K'
  · obtain ⟨⟨U₀, ⟨V₀, W₀⟩⟩, hUVW⟩ := hK'
    rw [← hUVW, extForm_concat, extForm_concat]
    rw [Finset.sum_eq_single U₀, Finset.sum_eq_single V₀, Finset.sum_eq_single W₀]
    · rw [ite_eq_left ((hKL_iff U₀ V₀ W₀).mpr hUVW)]
    · intro W _ hW
      exact ite_eq_right fun h ↦ hW (sec7b_concatEmb_injective
        (sec7b_concatEmb_injective (((hKL_iff U₀ V₀ W).mp h).trans hUVW.symm)).2).2
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro V _ hV
      exact Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun h ↦ hV (sec7b_concatEmb_injective
        (sec7b_concatEmb_injective (((hKL_iff U₀ V W).mp h).trans hUVW.symm)).2).1
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro U _ hU
      exact Finset.sum_eq_zero fun V _ ↦ Finset.sum_eq_zero fun W _ ↦ ite_eq_right fun h ↦
        hU (sec7b_concatEmb_injective (((hKL_iff U V W).mp h).trans hUVW.symm)).1
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · symm
      by_cases houter : ∃ UY : (Fin r ↪o Fin k₁) × (Fin (s + t) ↪o Fin (k₂ + k₃)),
          concatEmb UY.1 UY.2 = K'
      · obtain ⟨⟨U₀, Y₀⟩, hUY⟩ := houter
        rw [← hUY, extForm_concat]
        have hnotY : ¬ ∃ VW : (Fin s ↪o Fin k₂) × (Fin t ↪o Fin k₃), concatEmb VW.1 VW.2 = Y₀ := by
          rintro ⟨⟨V, W⟩, rfl⟩
          exact hK' ⟨(U₀, (V, W)), hUY⟩
        rw [sec7b_extForm_eq_zero κ₁ κ₂ η θ hnotY, map_zero, mul_zero]
      · exact sec7b_extForm_eq_zero κL κR ω _ houter
    · intro U _
      exact Finset.sum_eq_zero fun V _ ↦ Finset.sum_eq_zero fun W _ ↦
        ite_eq_right fun h ↦ hK' ⟨(U, (V, W)), (hKL_iff U V W).mp h⟩

end Sec7bSwapAssoc

/-- Paper: Complete Lemma A.7.1.4, p. 570 ("By permuting the factors, we obtain the Koszul sign on their
exterior symbols"). Under the symmetry `P ⊗ P' → P' ⊗ P` the external product of `ω` (degree `r`)
and `η` (degree `s`) goes to `(−1)^{rs}` times the external product of `η` and `ω`. -/
theorem primeExt_swap (P P' : ZPres) (r s : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
    (η : (Fin s ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m) :
    ((primeMap p m (ZPres.swapHom P P')).f (r + s)).hom (primeExt p m P P' r s ω η) =
      ((-1 : ℤ) ^ (r * s)) • castForm (Nat.add_comm s r) (primeExt p m P' P s r η ω) := by
  let f := ZPres.swapHom P P'
  let ι₁ : envelopeHPrec p (P.idealAt p) m →+* envelopeHPrec p ((P.tensor P').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb P'.n) _ (idealAt_le_tensor_left p P P') m
  let ι₂ : envelopeHPrec p (P'.idealAt p) m →+* envelopeHPrec p ((P.tensor P').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P P') m
  let ι'₁ : envelopeHPrec p (P'.idealAt p) m →+* envelopeHPrec p ((P'.tensor P).idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb P.n) _ (idealAt_le_tensor_left p P' P) m
  let ι'₂ : envelopeHPrec p (P.idealAt p) m →+* envelopeHPrec p ((P'.tensor P).idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb P'.n) _ (idealAt_le_tensor_right p P' P) m
  let φ : envelopeHPrec p ((P.tensor P').idealAt p) m →+*
      envelopeHPrec p ((P'.tensor P).idealAt p) m :=
    envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m
  have hcast_swap : (Fin.castAddEmb P'.n).trans f.vars = Fin.natAddEmb P'.n := by
    ext i
    exact congrArg Fin.val (sec7b_swapVars_left P.n P'.n i)
  have hnat_swap : (Fin.natAddEmb P.n).trans f.vars = Fin.castAddEmb P.n := by
    ext j
    exact congrArg Fin.val (sec7b_swapVars_right P.n P'.n j)
  have hcoeff : ∀ (a : envelopeHPrec p (P.idealAt p) m) (b : envelopeHPrec p (P'.idealAt p) m),
      φ (ι₁ a * ι₂ b) = ι'₁ b * ι'₂ a := by
    intro a b
    have h1 : φ (ι₁ a) = ι'₂ a :=
      (sec7b_envelopeHPrecMap_comp p (Fin.castAddEmb P'.n) f.vars
        (idealAt_le_tensor_left p P P') (idealAt_le_comap p f)
        (hcast_swap.symm ▸ idealAt_le_tensor_right p P' P) m a).trans
        (sec7b_envelopeHPrecMap_congr p hcast_swap _ _ m a)
    have h2 : φ (ι₂ b) = ι'₁ b :=
      (sec7b_envelopeHPrecMap_comp p (Fin.natAddEmb P.n) f.vars
        (idealAt_le_tensor_right p P P') (idealAt_le_comap p f)
        (hnat_swap.symm ▸ idealAt_le_tensor_left p P' P) m b).trans
        (sec7b_envelopeHPrecMap_congr p hnat_swap _ _ m b)
    exact (map_mul φ (ι₁ a) (ι₂ b)).trans ((congrArg₂ (· * ·) h1 h2).trans (mul_comm _ _))
  exact sec7b_extForm_swap (k := P.n) (k' := P'.n)
    (A := envelopeHPrec p (P.idealAt p) m) (A' := envelopeHPrec p (P'.idealAt p) m)
    (B := envelopeHPrec p ((P.tensor P').idealAt p) m)
    (B' := envelopeHPrec p ((P'.tensor P).idealAt p) m)
    ι₁ ι₂ ι'₁ ι'₂ φ hcoeff ((primeMap p m f).f (r + s)).hom
    (fun J K b ↦ primeMap_spec p m f (r + s) J K b) ω η

/-- Paper: Complete proof of Lemma A.7.1.4, p. 570 ("By multiplying coefficients in any finite number of factors,
we obtain the same map for every parenthesization"). The regrouping
`(P ⊗ P') ⊗ P'' → P ⊗ (P' ⊗ P'')` commutes with the augmentations over the associativity of `⊗_ℤ`. -/
theorem assoc_comm (P P' P'' : ZPres) :
    ∃ e : ((P.tensor P').tensor P'').R.ring ⟶ (P.tensor (P'.tensor P'')).R.ring,
      (P.tensor (P'.tensor P'')).ε.comp
          (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding) =
        e.hom.toIntAlgHom.comp ((P.tensor P').tensor P'').ε ∧
      ∀ (a : P.R.ring) (b : P'.R.ring) (c : P''.R.ring),
        e.hom ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) = a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c) := by
  refine ⟨CommRingCat.ofHom
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring).toRingHom,
    ?_, fun a b c ↦ rfl⟩
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  cases x using Fin.addCases with
  | left ab =>
    cases ab using Fin.addCases with
    | left i =>
      have hfc : finCongr (Nat.add_assoc P.n P'.n P''.n) (Fin.castAdd P''.n (Fin.castAdd P'.n i)) =
          Fin.castAdd (P'.n + P''.n) i := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      change (P.tensor (P'.tensor P'')).ε
          (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding
            (MvPolynomial.X (Fin.castAdd P''.n (Fin.castAdd P'.n i)))) =
        (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring)
          (((P.tensor P').tensor P'').ε (MvPolynomial.X (Fin.castAdd P''.n (Fin.castAdd P'.n i))))
      have hren : (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding :
          MvPolynomial (Fin (P.n + P'.n + P''.n)) ℤ →ₐ[ℤ]
            MvPolynomial (Fin (P.n + (P'.n + P''.n))) ℤ)
          (MvPolynomial.X (Fin.castAdd P''.n (Fin.castAdd P'.n i))) =
          MvPolynomial.X (Fin.castAdd (P'.n + P''.n) i) := by
        rw [MvPolynomial.rename_X, Equiv.coe_toEmbedding, hfc]
      have hL : (P.tensor (P'.tensor P'')).ε (MvPolynomial.X (Fin.castAdd (P'.n + P''.n) i)) =
          P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] ((1 : P'.R.ring) ⊗ₜ[ℤ] (1 : P''.R.ring)) :=
        sec7b_tensor_ε_left P (P'.tensor P'') i
      have hR : ((P.tensor P').tensor P'').ε (MvPolynomial.X (Fin.castAdd P''.n (Fin.castAdd P'.n i))) =
          (P.ε (MvPolynomial.X i) ⊗ₜ[ℤ] (1 : P'.R.ring)) ⊗ₜ[ℤ] (1 : P''.R.ring) :=
        (sec7b_tensor_ε_left (P.tensor P') P'' (Fin.castAdd P'.n i)).trans
          (congrArg (· ⊗ₜ[ℤ] (1 : P''.R.ring)) (sec7b_tensor_ε_left P P' i))
      exact (congrArg (P.tensor (P'.tensor P'')).ε hren).trans
        (hL.trans (congrArg (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring) hR).symm)
    | right j =>
      have hfc : finCongr (Nat.add_assoc P.n P'.n P''.n) (Fin.castAdd P''.n (Fin.natAdd P.n j)) =
          Fin.natAdd P.n (Fin.castAdd P''.n j) := by
        ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      change (P.tensor (P'.tensor P'')).ε
          (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding
            (MvPolynomial.X (Fin.castAdd P''.n (Fin.natAdd P.n j)))) =
        (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring)
          (((P.tensor P').tensor P'').ε (MvPolynomial.X (Fin.castAdd P''.n (Fin.natAdd P.n j))))
      have hren : (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding :
          MvPolynomial (Fin (P.n + P'.n + P''.n)) ℤ →ₐ[ℤ]
            MvPolynomial (Fin (P.n + (P'.n + P''.n))) ℤ)
          (MvPolynomial.X (Fin.castAdd P''.n (Fin.natAdd P.n j))) =
          MvPolynomial.X (Fin.natAdd P.n (Fin.castAdd P''.n j)) := by
        rw [MvPolynomial.rename_X, Equiv.coe_toEmbedding, hfc]
      have hL : (P.tensor (P'.tensor P'')).ε (MvPolynomial.X (Fin.natAdd P.n (Fin.castAdd P''.n j))) =
          (1 : P.R.ring) ⊗ₜ[ℤ] (P'.ε (MvPolynomial.X j) ⊗ₜ[ℤ] (1 : P''.R.ring)) :=
        (sec7b_tensor_ε_right P (P'.tensor P'') (Fin.castAdd P''.n j)).trans
          (congrArg ((1 : P.R.ring) ⊗ₜ[ℤ] ·) (sec7b_tensor_ε_left P' P'' j))
      have hR : ((P.tensor P').tensor P'').ε (MvPolynomial.X (Fin.castAdd P''.n (Fin.natAdd P.n j))) =
          ((1 : P.R.ring) ⊗ₜ[ℤ] P'.ε (MvPolynomial.X j)) ⊗ₜ[ℤ] (1 : P''.R.ring) :=
        (sec7b_tensor_ε_left (P.tensor P') P'' (Fin.natAdd P.n j)).trans
          (congrArg (· ⊗ₜ[ℤ] (1 : P''.R.ring)) (sec7b_tensor_ε_right P P' j))
      exact (congrArg (P.tensor (P'.tensor P'')).ε hren).trans
        (hL.trans (congrArg (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring) hR).symm)
  | right l =>
    have hfc : finCongr (Nat.add_assoc P.n P'.n P''.n) (Fin.natAdd (P.n + P'.n) l) =
        Fin.natAdd P.n (Fin.natAdd P'.n l) := by
      ext; simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
    change (P.tensor (P'.tensor P'')).ε
        (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding
          (MvPolynomial.X (Fin.natAdd (P.n + P'.n) l))) =
      (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring)
        (((P.tensor P').tensor P'').ε (MvPolynomial.X (Fin.natAdd (P.n + P'.n) l)))
    have hren : (MvPolynomial.rename (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding :
        MvPolynomial (Fin (P.n + P'.n + P''.n)) ℤ →ₐ[ℤ]
          MvPolynomial (Fin (P.n + (P'.n + P''.n))) ℤ)
        (MvPolynomial.X (Fin.natAdd (P.n + P'.n) l)) =
        MvPolynomial.X (Fin.natAdd P.n (Fin.natAdd P'.n l)) := by
      rw [MvPolynomial.rename_X, Equiv.coe_toEmbedding, hfc]
    have hL : (P.tensor (P'.tensor P'')).ε (MvPolynomial.X (Fin.natAdd P.n (Fin.natAdd P'.n l))) =
        (1 : P.R.ring) ⊗ₜ[ℤ] ((1 : P'.R.ring) ⊗ₜ[ℤ] P''.ε (MvPolynomial.X l)) :=
      (sec7b_tensor_ε_right P (P'.tensor P'') (Fin.natAdd P'.n l)).trans
        (congrArg ((1 : P.R.ring) ⊗ₜ[ℤ] ·) (sec7b_tensor_ε_right P' P'' l))
    have hR : ((P.tensor P').tensor P'').ε (MvPolynomial.X (Fin.natAdd (P.n + P'.n) l)) =
        ((1 : P.R.ring) ⊗ₜ[ℤ] (1 : P'.R.ring)) ⊗ₜ[ℤ] P''.ε (MvPolynomial.X l) :=
      sec7b_tensor_ε_right (P.tensor P') P'' l
    exact (congrArg (P.tensor (P'.tensor P'')).ε hren).trans
      (hL.trans (congrArg (Algebra.TensorProduct.assoc ℤ ℤ ℤ P.R.ring P'.R.ring P''.R.ring) hR).symm)

/-- Paper: Complete proof of Lemma A.7.1.4, p. 570. The regrouping `(P ⊗ P') ⊗ P'' → P ⊗ (P' ⊗ P'')` as an arrow
of presentations (identity on the ordered list of variables). -/
def ZPres.assocHom (P P' P'' : ZPres) : (P.tensor P').tensor P'' ⟶ P.tensor (P'.tensor P'') :=
  ⟨(assoc_comm P P' P'').choose, (finCongr (Nat.add_assoc P.n P'.n P''.n)).toEmbedding,
    (assoc_comm P P' P'').choose_spec.1⟩

/-- Paper: Complete Lemma A.7.1.4, p. 570 ("compatible with ... composition of lists"), with its proof. The
external products of three factors agree for both parenthesizations, under the regrouping arrow. -/
theorem primeExt_assoc (P P' P'' : ZPres) (r s t : ℕ)
    (ω : (Fin r ↪o Fin P.n) → envelopeHPrec p (P.idealAt p) m)
    (η : (Fin s ↪o Fin P'.n) → envelopeHPrec p (P'.idealAt p) m)
    (θ : (Fin t ↪o Fin P''.n) → envelopeHPrec p (P''.idealAt p) m) :
    ((primeMap p m (ZPres.assocHom P P' P'')).f (r + s + t)).hom
        (primeExt p m (P.tensor P') P'' (r + s) t (primeExt p m P P' r s ω η) θ) =
      castForm (Nat.add_assoc r s t).symm
        (primeExt p m P (P'.tensor P'') r (s + t) ω (primeExt p m P' P'' s t η θ)) := by
  let f := ZPres.assocHom P P' P''
  let ι₁ : envelopeHPrec p (P.idealAt p) m →+* envelopeHPrec p ((P.tensor P').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb P'.n) _ (idealAt_le_tensor_left p P P') m
  let ι₂ : envelopeHPrec p (P'.idealAt p) m →+* envelopeHPrec p ((P.tensor P').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P P') m
  let ιL : envelopeHPrec p ((P.tensor P').idealAt p) m →+*
      envelopeHPrec p (((P.tensor P').tensor P'').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb P''.n) _ (idealAt_le_tensor_left p (P.tensor P') P'') m
  let ιR : envelopeHPrec p (P''.idealAt p) m →+*
      envelopeHPrec p (((P.tensor P').tensor P'').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb (P.tensor P').n) _ (idealAt_le_tensor_right p (P.tensor P') P'') m
  let κ₁ : envelopeHPrec p (P'.idealAt p) m →+* envelopeHPrec p ((P'.tensor P'').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb P''.n) _ (idealAt_le_tensor_left p P' P'') m
  let κ₂ : envelopeHPrec p (P''.idealAt p) m →+* envelopeHPrec p ((P'.tensor P'').idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb P'.n) _ (idealAt_le_tensor_right p P' P'') m
  let κL : envelopeHPrec p (P.idealAt p) m →+*
      envelopeHPrec p ((P.tensor (P'.tensor P'')).idealAt p) m :=
    envelopeHPrecMap p _ (Fin.castAddEmb (P'.tensor P'').n) _ (idealAt_le_tensor_left p P (P'.tensor P'')) m
  let κR : envelopeHPrec p ((P'.tensor P'').idealAt p) m →+*
      envelopeHPrec p ((P.tensor (P'.tensor P'')).idealAt p) m :=
    envelopeHPrecMap p _ (Fin.natAddEmb P.n) _ (idealAt_le_tensor_right p P (P'.tensor P'')) m
  let φ : envelopeHPrec p (((P.tensor P').tensor P'').idealAt p) m →+*
      envelopeHPrec p ((P.tensor (P'.tensor P'')).idealAt p) m :=
    envelopeHPrecMap p _ f.vars _ (idealAt_le_comap p f) m
  have he1 : ((Fin.castAddEmb P'.n).trans (Fin.castAddEmb P''.n)).trans f.vars =
      Fin.castAddEmb (P'.n + P''.n) := by
    ext i
    change ((finCongr (Nat.add_assoc P.n P'.n P''.n))
      (Fin.castAdd P''.n (Fin.castAdd P'.n i))).val = (Fin.castAdd (P'.n + P''.n) i).val
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd]
  have he2 : ((Fin.natAddEmb P.n).trans (Fin.castAddEmb P''.n)).trans f.vars =
      (Fin.castAddEmb P''.n).trans (Fin.natAddEmb P.n) := by
    ext j
    change ((finCongr (Nat.add_assoc P.n P'.n P''.n))
      (Fin.castAdd P''.n (Fin.natAdd P.n j))).val = (Fin.natAdd P.n (Fin.castAdd P''.n j)).val
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  have he3 : (Fin.natAddEmb (P.n + P'.n)).trans f.vars =
      (Fin.natAddEmb P'.n).trans (Fin.natAddEmb P.n) := by
    ext l
    change ((finCongr (Nat.add_assoc P.n P'.n P''.n))
      (Fin.natAdd (P.n + P'.n) l)).val = (Fin.natAdd P.n (Fin.natAdd P'.n l)).val
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    omega
  have hcoeff : ∀ (a : envelopeHPrec p (P.idealAt p) m) (b : envelopeHPrec p (P'.idealAt p) m)
      (c : envelopeHPrec p (P''.idealAt p) m),
      φ (ιL (ι₁ a * ι₂ b) * ιR c) = κL a * κR (κ₁ b * κ₂ c) := by
    intro a b c
    have hmulL : φ (ιL (ι₁ a * ι₂ b) * ιR c) = (φ (ιL (ι₁ a)) * φ (ιL (ι₂ b))) * φ (ιR c) :=
      (map_mul φ (ιL (ι₁ a * ι₂ b)) (ιR c)).trans
        (congrArg (· * φ (ιR c)) ((congrArg φ (map_mul ιL (ι₁ a) (ι₂ b))).trans
          (map_mul φ (ιL (ι₁ a)) (ιL (ι₂ b)))))
    have hmulR : κL a * κR (κ₁ b * κ₂ c) = (κL a * κR (κ₁ b)) * κR (κ₂ c) :=
      (congrArg (κL a * ·) (map_mul κR (κ₁ b) (κ₂ c))).trans (mul_assoc _ _ _).symm
    have h1 : φ (ιL (ι₁ a)) = κL a := by
      have hI12 := sec7b_ideal_comap_trans p (Fin.castAddEmb P'.n) (Fin.castAddEmb P''.n)
        (idealAt_le_tensor_left p P P') (idealAt_le_tensor_left p (P.tensor P') P'')
      have ha1 := sec7b_envelopeHPrecMap_comp p (Fin.castAddEmb P'.n) (Fin.castAddEmb P''.n)
        (idealAt_le_tensor_left p P P') (idealAt_le_tensor_left p (P.tensor P') P'') hI12 m a
      have ha2 := sec7b_envelopeHPrecMap_comp p
        ((Fin.castAddEmb P'.n).trans (Fin.castAddEmb P''.n)) f.vars
        hI12 (idealAt_le_comap p f) (he1.symm ▸ idealAt_le_tensor_left p P (P'.tensor P'')) m a
      exact (congrArg φ ha1).trans (ha2.trans (sec7b_envelopeHPrecMap_congr p he1 _ _ m a))
    have h2 : φ (ιL (ι₂ b)) = κR (κ₁ b) := by
      have hI2L := sec7b_ideal_comap_trans p (Fin.natAddEmb P.n) (Fin.castAddEmb P''.n)
        (idealAt_le_tensor_right p P P') (idealAt_le_tensor_left p (P.tensor P') P'')
      have hI2R := sec7b_ideal_comap_trans p (Fin.castAddEmb P''.n) (Fin.natAddEmb P.n)
        (idealAt_le_tensor_left p P' P'') (idealAt_le_tensor_right p P (P'.tensor P''))
      have hb1 := sec7b_envelopeHPrecMap_comp p (Fin.natAddEmb P.n) (Fin.castAddEmb P''.n)
        (idealAt_le_tensor_right p P P') (idealAt_le_tensor_left p (P.tensor P') P'') hI2L m b
      have hb2 := sec7b_envelopeHPrecMap_comp p
        ((Fin.natAddEmb P.n).trans (Fin.castAddEmb P''.n)) f.vars
        hI2L (idealAt_le_comap p f) (he2.symm ▸ hI2R) m b
      have hb3 := sec7b_envelopeHPrecMap_comp p (Fin.castAddEmb P''.n) (Fin.natAddEmb P.n)
        (idealAt_le_tensor_left p P' P'') (idealAt_le_tensor_right p P (P'.tensor P'')) hI2R m b
      exact (congrArg φ hb1).trans (hb2.trans ((sec7b_envelopeHPrecMap_congr p he2 _ _ m b).trans hb3.symm))
    have h3 : φ (ιR c) = κR (κ₂ c) := by
      have hI3R := sec7b_ideal_comap_trans p (Fin.natAddEmb P'.n) (Fin.natAddEmb P.n)
        (idealAt_le_tensor_right p P' P'') (idealAt_le_tensor_right p P (P'.tensor P''))
      have hc1 := sec7b_envelopeHPrecMap_comp p (Fin.natAddEmb (P.n + P'.n)) f.vars
        (idealAt_le_tensor_right p (P.tensor P') P'') (idealAt_le_comap p f) (he3.symm ▸ hI3R) m c
      have hc2 := sec7b_envelopeHPrecMap_comp p (Fin.natAddEmb P'.n) (Fin.natAddEmb P.n)
        (idealAt_le_tensor_right p P' P'') (idealAt_le_tensor_right p P (P'.tensor P'')) hI3R m c
      exact hc1.trans ((sec7b_envelopeHPrecMap_congr p he3 _ _ m c).trans hc2.symm)
    exact hmulL.trans ((congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3).trans hmulR.symm)
  exact sec7b_extForm_assoc (k₁ := P.n) (k₂ := P'.n) (k₃ := P''.n)
    (A₁ := envelopeHPrec p (P.idealAt p) m) (A₂ := envelopeHPrec p (P'.idealAt p) m)
    (A₃ := envelopeHPrec p (P''.idealAt p) m)
    (A₁₂ := envelopeHPrec p ((P.tensor P').idealAt p) m)
    (A₂₃ := envelopeHPrec p ((P'.tensor P'').idealAt p) m)
    (B_L := envelopeHPrec p (((P.tensor P').tensor P'').idealAt p) m)
    (B_R := envelopeHPrec p ((P.tensor (P'.tensor P'')).idealAt p) m)
    ι₁ ι₂ ιL ιR κ₁ κ₂ κL κR φ hcoeff ((primeMap p m f).f (r + s + t)).hom
    (fun J K b ↦ primeMap_spec p m f (r + s + t) J K b) ω η θ

section Sec7bTaylor

private theorem sec7b_commute_of_inv {M : Type*} [Monoid M] {T Ti A : M}
    (h1 : T * Ti = 1) (h2 : Ti * T = 1) (hA : Commute T A) : Commute Ti A := by
  show Ti * A = A * Ti
  calc Ti * A = Ti * A * (T * Ti) := by rw [h1, mul_one]
    _ = Ti * (A * T) * Ti := by simp only [mul_assoc]
    _ = Ti * (T * A) * Ti := by rw [hA.eq]
    _ = (Ti * T) * A * Ti := by simp only [mul_assoc]
    _ = A * Ti := by rw [h2, one_mul]

private theorem sec7b_ordPartialLoc_commute {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) (i j : Fin d) :
    Commute (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m)
      (ordPartialLoc g m j : RmLoc R m →ₗ[S] RmLoc R m) := by
  have hc : ∀ (D : Derivation S (RmLoc R m) (RmLoc R m)) (a b : Fin d),
      D (if a = b then (1 : RmLoc R m) else 0) = 0 := by
    intro D a b
    split_ifs
    · exact D.map_one_eq_zero
    · exact map_zero D
  have hE : ordPartialLoc g m i + ⁅ordPartialLoc g m i, ordPartialLoc g m j⁆ =
      ordPartialLoc g m i := by
    refine (exists_ordPartialLoc g m i).unique (fun l ↦ ?_) (ordPartialLoc_coord g m i)
    rw [add_apply, Derivation.commutator_apply, ordPartialLoc_coord,
      ordPartialLoc_coord, hc, hc, sub_zero, add_zero]
  refine LinearMap.ext fun z ↦ ?_
  have h1 := congrArg (fun D : Derivation S (RmLoc R m) (RmLoc R m) ↦ D z) hE
  simp only [add_apply, Derivation.commutator_apply, add_eq_left] at h1
  exact sub_eq_zero.mp h1

private theorem sec7b_deriv_inverse_natCast {A : Type} [CommRing A] [Algebra S A]
    (D : Derivation S A A) (n : ℕ) : D (Ring.inverse (n : A)) = 0 := by
  by_cases hn : IsUnit (n : A)
  · have h1 : Ring.inverse (n : A) * (n : A) = 1 := Ring.inverse_mul_cancel _ hn
    rw [D.leibniz_of_mul_eq_one h1, D.map_natCast, smul_zero]
  · rw [Ring.inverse_non_unit _ hn, map_zero]

private theorem sec7b_deriv_coeff_const {A : Type} [CommRing A] [Algebra S A]
    (D : Derivation S A A) (x : A) (hx : D x = 0) (a : ℕ) :
    D (Ring.inverse (((a + 1).factorial : ℕ) : A) * algebraMap S A h ^ a * x ^ a) = 0 := by
  rw [D.leibniz, D.leibniz, D.leibniz_pow, D.leibniz_pow, hx, D.map_algebraMap,
    sec7b_deriv_inverse_natCast]
  simp only [smul_zero, add_zero]

private theorem sec7b_deriv_commute_mulLeft {A : Type} [CommRing A] [Algebra S A]
    (D : Derivation S A A) (c : A) (hc : D c = 0) :
    Commute (D : A →ₗ[S] A) (LinearMap.mulLeft S c) := by
  refine LinearMap.ext fun z ↦ ?_
  change D (c * z) = c * D z
  rw [D.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

private theorem sec7b_ordPartialLoc_taylorChart_comm {R : Type} [CommRing R] [Algebra S R] {d : ℕ}
    (g : Chart S R d) (m : ℕ) {i j : Fin d} (hij : i ≠ j) :
    Commute (taylorChart g m j) (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) := by
  rw [taylorChart, taylor]
  refine Commute.sum_left _ _ _ fun a _ ↦ ?_
  have hs : ∀ (c : RmLoc R m) (F : RmLoc R m →ₗ[S] RmLoc R m),
      c • F = LinearMap.mulLeft S c * F := fun _ _ ↦ rfl
  rw [hs]
  have hcoord : ordPartialLoc g m i (coordLoc g m j) = 0 := by
    rw [ordPartialLoc_coord, ite_eq_right hij.symm]
  have h1 := (sec7b_deriv_commute_mulLeft (ordPartialLoc g m i) _
    (sec7b_deriv_coeff_const (ordPartialLoc g m i) _ hcoord a)).symm
  have h2 := (sec7b_ordPartialLoc_commute g m j i).pow_left a
  exact h1.mul_left h2

private theorem sec7b_ordPartialLoc_taylorChartInv_comm {R : Type} [CommRing R] [Algebra S R]
    {d : ℕ} (g : Chart S R d) (m : ℕ) {i j : Fin d} (hij : i ≠ j) :
    Commute (taylorChartInv g m j) (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) :=
  sec7b_commute_of_inv (taylorChart_inv g m j).1 (taylorChart_inv g m j).2
    (sec7b_ordPartialLoc_taylorChart_comm g m hij)

private theorem sec7b_taylorChartInv_commute_mulLeft {R : Type} [CommRing R] [Algebra S R]
    {d : ℕ} (g : Chart S R d) (m : ℕ) (i : Fin d) (a : RmLoc R m)
    (ha : ordPartialLoc g m i a = 0) :
    Commute (taylorChartInv g m i) (LinearMap.mulLeft S a) := by
  refine sec7b_commute_of_inv (taylorChart_inv g m i).1 (taylorChart_inv g m i).2 ?_
  rw [taylorChart, taylor]
  refine Commute.sum_left _ _ _ fun n _ ↦ ?_
  have hs : ∀ (c : RmLoc R m) (F : RmLoc R m →ₗ[S] RmLoc R m),
      c • F = LinearMap.mulLeft S c * F := fun _ _ ↦ rfl
  rw [hs]
  have h1 : Commute (LinearMap.mulLeft S (Ring.inverse (((n + 1).factorial : ℕ) : RmLoc R m) *
      algebraMap S (RmLoc R m) h ^ n * coordLoc g m i ^ n)) (LinearMap.mulLeft S a) :=
    LinearMap.ext fun z ↦ mul_left_comm _ a z
  have h2 := (sec7b_deriv_commute_mulLeft (ordPartialLoc g m i) a ha).pow_left n
  exact h1.mul_left h2

private theorem sec7b_ordPartialLoc_rename_disjoint {n n' : ℕ} (m : ℕ) (κ : Fin n → Fin n')
    (i : Fin n') (hi : i ∉ Set.range κ) (b : P[n]) :
    ordPartialLoc (Graph.identityChart n') m i
      (rmLocOf P[n'] m (rmMk P[n'] m (MvPolynomial.rename κ b))) = 0 := by
  induction b using MvPolynomial.induction_on with
  | C s =>
    rw [MvPolynomial.rename_C, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes,
      Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.rename_X, map_mul, map_mul, Derivation.leibniz, hp, smul_zero,
      add_zero]
    have hX : rmLocOf P[n'] m (rmMk P[n'] m (MvPolynomial.X (κ j))) =
        coordLoc (Graph.identityChart n') m (κ j) := by
      rw [coordLoc, Graph.identityChart_map, AlgHom.id_apply]
    rw [hX, ordPartialLoc_coord, ite_eq_right (fun h ↦ hi ⟨j, h⟩), smul_zero]

private theorem sec7b_taylorSetInv_concat {k k' r s : ℕ} (m : ℕ)
    (U : Fin r ↪o Fin k) (V : Fin s ↪o Fin k') :
    taylorSetInv (Graph.identityChart (k + k')) m (concatEmb U V) =
      taylorSetInv (Graph.identityChart (k + k')) m (U.trans (Fin.castAddOrderEmb k')) *
        taylorSetInv (Graph.identityChart (k + k')) m (V.trans (Fin.natAddOrderEmb k)) := by
  simp only [taylorSetInv, ← List.prod_append]
  congr 1
  rw [List.ofFn_add]
  congr 1
  · congr 1; funext i
    have hcast : Fin.castLE (Nat.le_add_right r s) i = Fin.castAdd s i := rfl
    rw [hcast, sec7b_concatEmb_left, RelEmbedding.trans_apply, Fin.castAddOrderEmb_apply]
  · congr 1; funext j
    rw [sec7b_concatEmb_right, RelEmbedding.trans_apply, Fin.natAddOrderEmb_apply]

end Sec7bTaylor

open MvPolynomial in
/-- Paper: Complete proof of Lemma A.7.1.4, p. 570, display (A.7.1.5), `T_{U⊔V}⁻¹(bc) = T_U⁻¹(b) T_V⁻¹(c)` in
disjoint variable sets ("follows directly from (4.2.19) on algebraic coefficients"). On the polynomial
chart in `k + k'` variables, for `b` in the first block and `c` in the second block of variables, the
inverse Taylor operator of the concatenated list is the product of the inverse Taylor operators of the
two lists, at every precision `hᵐ`. -/
theorem taylorSetInv_mul {r s : ℕ} (U : Fin r ↪o Fin k) (V : Fin s ↪o Fin k') (b : P[k]) (c : P[k']) :
    taylorSetInv (Graph.identityChart (k + k')) m (concatEmb U V)
        (rmLocOf _ m (rmMk _ m (rename (Fin.castAdd k') b * rename (Fin.natAdd k) c))) =
      taylorSetInv (Graph.identityChart (k + k')) m (U.trans (Fin.castAddOrderEmb k'))
          (rmLocOf _ m (rmMk _ m (rename (Fin.castAdd k') b))) *
        taylorSetInv (Graph.identityChart (k + k')) m (V.trans (Fin.natAddOrderEmb k))
          (rmLocOf _ m (rmMk _ m (rename (Fin.natAdd k) c))) := by
  let g := Graph.identityChart (k + k')
  let b' : RmLoc P[k + k'] m := rmLocOf _ m (rmMk _ m (rename (Fin.castAdd k') b))
  let c' : RmLoc P[k + k'] m := rmLocOf _ m (rmMk _ m (rename (Fin.natAdd k) c))
  rw [map_mul, map_mul, sec7b_taylorSetInv_concat m U V]
  change taylorSetInv g m (U.trans (Fin.castAddOrderEmb k'))
      (taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)) (b' * c')) =
    taylorSetInv g m (U.trans (Fin.castAddOrderEmb k')) b' *
      taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)) c'
  have hVb : Commute (taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)))
      (LinearMap.mulLeft S b') := by
    rw [taylorSetInv]
    refine Commute.list_prod_left _ _ fun T hT ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT
    refine sec7b_taylorChartInv_commute_mulLeft g m _ b' ?_
    exact sec7b_ordPartialLoc_rename_disjoint m (Fin.castAdd k') _ (by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      simp only [RelEmbedding.trans_apply, Fin.natAddOrderEmb_apply, Fin.val_castAdd,
        Fin.val_natAdd] at hv
      omega) b
  have h1 : taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)) (b' * c') =
      b' * taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)) c' :=
    LinearMap.congr_fun hVb.eq c'
  rw [h1, mul_comm b']
  have hUc : Commute (taylorSetInv g m (U.trans (Fin.castAddOrderEmb k')))
      (LinearMap.mulLeft S (taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)) c')) := by
    rw [taylorSetInv]
    refine Commute.list_prod_left _ _ fun T hT ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hT
    refine sec7b_taylorChartInv_commute_mulLeft g m _ _ ?_
    have hcomm : Commute (taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)))
        (ordPartialLoc g m ((U.trans (Fin.castAddOrderEmb k')) i) :
          RmLoc P[k + k'] m →ₗ[S] RmLoc P[k + k'] m) := by
      rw [taylorSetInv]
      refine Commute.list_prod_left _ _ fun T' hT' ↦ ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hT'
      refine sec7b_ordPartialLoc_taylorChartInv_comm g m fun hij ↦ ?_
      have hv := congrArg Fin.val hij
      simp only [RelEmbedding.trans_apply, Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply,
        Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have hc0 : ordPartialLoc g m ((U.trans (Fin.castAddOrderEmb k')) i) c' = 0 :=
      sec7b_ordPartialLoc_rename_disjoint m (Fin.natAdd k) _ (by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        simp only [RelEmbedding.trans_apply, Fin.castAddOrderEmb_apply, Fin.val_castAdd,
          Fin.val_natAdd] at hv
        omega) c
    have h2 : ordPartialLoc g m ((U.trans (Fin.castAddOrderEmb k')) i)
        (taylorSetInv g m (V.trans (Fin.natAddOrderEmb k)) c') =
        taylorSetInv g m (V.trans (Fin.natAddOrderEmb k))
          (ordPartialLoc g m ((U.trans (Fin.castAddOrderEmb k')) i) c') :=
      (LinearMap.congr_fun hcomm.eq c').symm
    rw [h2, hc0, map_zero]
  exact (LinearMap.congr_fun hUc.eq b').trans (mul_comm _ _)

end External

/-! ### Lemma 7.1.5: products after passage to the affine diagram -/

section Kan

/-- Paper: Complete Definition A.7.1.2, p. 569, display (A.7.1.3) (`Q_m = Lan_u F_m`, "the left Kan extension is
derived"), and Lemma 7.1.5 with its proof (homotopy colimit formula over `(P', u(P') → R)`). A diagram
`Q : 𝒞 → Ch(S_m)` is the derived left Kan extension along `u : 𝒫 → 𝒞` of `F : 𝒫 → Ch(S_m)`: there is
a strict roof `F ← Z → Q ∘ u` of objectwise quasi-isomorphisms such that, for every `R`, the cocone over
`u/R` formed from `Z → Q ∘ u` and the structure maps of `Q` realizes the homotopy colimit. In
particular the unit `F(P) → Q(R)` at any presentation over `1_R` is an equivalence. -/
@[expose] def PresentationLan (m : ℕ) (F : 𝒫 ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
    (Q : ZAff ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ) : Prop :=
  ∃ (Z : 𝒫 ⥤ CochainComplex (ModuleCat.{0} (Sm m)) ℤ)
    (l : Z ⟶ F) (r : Z ⟶ presProj ⋙ Q),
    (∀ P, QuasiIso (l.app P) ∧ QuasiIso (r.app P)) ∧
    ∀ R : ZAff, ∃ c : CostructuredArrow.proj presProj R ⋙ Z ⟶ (Functor.const _).obj (Q.obj R),
      (∀ i, c.app i = r.app i.left ≫ Q.map i.hom) ∧ realizesColimit c

/-- Paper: Complete Lemma A.7.1.5, p. 571, `lem:i7-product-kan`, display (A.7.1.6), with its proof. For a coherent
strict model `K` of the Kan extensions of §4.2 and every precision `m`, there is a functor `Φ` from
`𝒞` to strict commutative algebras over `S_m` (strict model of `CAlg(D_∞(S_m))`) such that
1. its underlying diagram is equivalent, as a strict diagram (roof of objectwise
   quasi-isomorphisms, `common`), to the diagram `R ↦ 𝒬_m(R_S)` of §4.2 on constant families
   ("The underlying diagram of `Q_m` is the diagram of §4.2 on constant families");
2. its underlying diagram is the derived left Kan extension `Lan_u F_m` of the arithmetic fiber
   `F_m` of Lemma 7.1.3 (`presFibreFunctor`), so that the unit from any presentation over `R` is an
   equivalence.
Deviation: see the module docstring for the product clause (7.1.6). -/
theorem products_kan {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) (m : ℕ) :
    ∃ Φ : ZAff ⥤ ChainAlgebra (CommRingCat.of (Sm m)),
      common (Φ ⋙ ChainAlgebra.evaluation _) (constFamily ⋙ K.G m) ∧
      PresentationLan m (presFibreFunctor m) (Φ ⋙ ChainAlgebra.evaluation _) := by
  sorry

end Kan

/-! ### Theorem 7.1.6: the algebra-valued functor -/

section Functor

/-- Paper: Complete Theorem A.7.1.6, p. 572 (Conjectures 1.1 and 3.1 of Scholze). The properties asserted of
the algebra-valued functor `Φ` from smooth `ℤ`-algebras, with all ring maps, to `E∞`-`A`-algebras
(`IAlgebra`), relative to a sheaf pullback `D` of `𝒦` (Definition 5.9.1) reducing to the de Rham
pullbacks (`OrdinarySquares`):
1. the underlying complex of `Φ(R)` is `C_q(X_R)`, naturally in `R` (the maps on `C_q` are the
   pullbacks `a^*` along `X_{R'} → X_R`);
2. for every system of étale coordinates `ℤ[t₁,…,t_d] → R`, the underlying complex is computed by
   the associated (completed) Aomoto–Jackson complex;
3. the derived reduction at `q = 1` (modulo `h`) of the underlying complex is naturally the
   ordinary de Rham complex `Ω^•_{R/ℤ}` (with `Ŝ` acting through `q ↦ 1`).
Deviation: `E∞`-`A`-algebras are modelled by ADII's commutative `ℐ`-chain algebras over `Ŝ`
(`IAlgebra`, Richter–Sagave) and "underlying complex" is evaluation at a singleton. -/
@[expose] def IsScholzeFunctor (Φ : SmoothZ ⥤ IAlgebra) (D : Action) : Prop :=
  OrdinarySquares D ∧
    (∃ e : ∀ R : SmoothZ, DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
        DerivedCategory.Q.obj (Cq (D.M (constMap R.obj) (constMap_smooth R.obj R.property))),
      ∀ {R R' : SmoothZ} (f : R ⟶ R'),
        DerivedCategory.Q.map (IAlgebra.underlying.map (Φ.map f)) ≫ (e R').hom =
          (e R).hom ≫ DerivedCategory.Q.map (pb D (Spec.map (constHom f.hom)) (constHom_over f.hom)
            (constMap_smooth R'.obj R'.property) (constMap_smooth R.obj R.property))) ∧
    (∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      Nonempty (DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅
        overHat.obj (constChart F).complex)) ∧
    ∃ e : ∀ R : SmoothZ,
        DerivedCategory.Q.obj (derivedRed 1 (IAlgebra.underlying.obj (Φ.obj R))) ≅
          DerivedCategory.Q.obj (dr R.obj),
      ∀ {R R' : SmoothZ} (f : R ⟶ R'),
        DerivedCategory.Q.map (derivedRedMap 1 (IAlgebra.underlying.map (Φ.map f))) ≫ (e R').hom =
          (e R).hom ≫ DerivedCategory.Q.map (drMap f.hom)

/-- Paper: Complete Theorem A.7.1.6, p. 572. The objects of `𝒞` as smooth `ℤ`-algebras (the inclusion of the
algebras with étale coordinates into all smooth algebras). -/
@[expose] def zaffIncl : ZAff ⥤ SmoothZ where
  obj R := ⟨R.ring, R.smooth⟩
  map f := ObjectProperty.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Theorem A.7.1.6, p. 572, `th:scholze-functor`, with its proof, pp. 86–87. There are a
functor from smooth `ℤ`-algebras, with all `ℤ`-algebra homomorphisms, to `E∞`-`A`-algebras and a
sheaf pullback of `𝒦` with the properties `IsScholzeFunctor`: underlying complex `C_q(X_R)`,
computed by the Aomoto–Jackson complex in every system of étale coordinates, with derived
reduction at `q = 1` the de Rham complex of `R/ℤ`. This gives Conjectures 1.1 and 3.1 of [S2].
Moreover (proof, p. 86: "By applying it to the fold algebra of `R` ... We restrict scalars to `A` and
take the limit") at every precision `m` the derived reduction `Φ(R) ⊗^L_A S_m` on algebras with étale
coordinates is, naturally in `R`, the underlying complex of the algebra-valued functor `Φ_m` of
Lemma 7.1.5 for the same coherent model `K`. -/
theorem scholze_functor : ∃ (Φ : SmoothZ ⥤ IAlgebra) (D : Action), IsScholzeFunctor Φ D ∧
    ∃ (Ch : Choices) (K : KanModel Ch) (_ : Coherent K), ∀ m : ℕ,
      ∃ Φm : ZAff ⥤ ChainAlgebra (CommRingCat.of (Sm m)),
        common (Φm ⋙ ChainAlgebra.evaluation _) (constFamily ⋙ K.G m) ∧
        PresentationLan m (presFibreFunctor m) (Φm ⋙ ChainAlgebra.evaluation _) ∧
        Nonempty (zaffIncl ⋙ Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙
            (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
              (shToSm m)).functor ≅
          Φm ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q) := by
  sorry

/-- Paper: Complete Theorem A.7.1.6, p. 572 ("For example `R = ℤ[t]`"). Non-vacuity of the coordinate clause:
the polynomial ring `ℤ[t]` is a smooth `ℤ`-algebra with a system of étale coordinates, and its
constant family is an object of the category of §4.2. -/
theorem scholze_functor_witness :
    ∃ R : SmoothZ, Nonempty (ZFrame 1 R.obj) ∧
      ∃ R' : ZAff, R'.ring = R.obj ∧ Nontrivial (constFamily.obj R').ring := by
  let R : SmoothZ := ⟨CommRingCat.of (MvPolynomial (Fin 1) ℤ),
    show Algebra.Smooth ℤ (MvPolynomial (Fin 1) ℤ) from inferInstance⟩
  let F : ZFrame 1 R.obj := ⟨AlgHom.id ℤ _, RingHom.Etale.of_bijective Function.bijective_id⟩
  refine ⟨R, ⟨F⟩, ⟨R.obj, ⟨1, ⟨F⟩⟩⟩, rfl, ?_⟩
  let ev : (S ⊗[ℤ] MvPolynomial (Fin 1) ℤ) →+* ℤ :=
    (Algebra.TensorProduct.lift (Polynomial.aeval (0 : ℤ))
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (0 : ℤ))) (fun _ _ ↦ Commute.all _ _)).toRingHom
  exact ev.domain_nontrivial

end Functor

end Masullo.ADI.Scholze
