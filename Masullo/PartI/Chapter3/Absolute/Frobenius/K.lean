module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import Masullo.PartI.Chapter3.Absolute.Frobenius.ToricAction.Jackson
import Masullo.PartI.Chapter3.Absolute.Frobenius.JacksonFrobenius.Coefficients
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`, lines 7786–7827),
equation I.3.5.2.3 (`1:eq:jackson-frobenius`).

Frobenius on the Jackson complex of a toric presentation, differentiating
in all presentation variables. The h-completion unit identifies each term
with its original family of coefficients. After p-completion, the signed
differential uses the completed toric derivatives on these families.
-/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusK

open CategoryTheory Masullo.ADII.Affine PrimeAction MvPolynomial

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "ip(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (ip(p,A)) A
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" =>
  Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "σ(" p ")" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (qPow (p : ℕ))) (ComplexShape.up ℕ)

variable {R : Type} [CommRing R] [Algebra S R]

section Coordinates

variable {l : ℕ} (p : Nat.Primes) (U : ToricPresentation l R)
local notation "B" => (coefficient U)
local notation "T" => pc(p,B)
local notation "ι" => algebraMap B T
local notation "W(" n ")" => (Fin n ↪o Fin l)
local notation "H" => Functor.obj Hh U.K

/-- The actual complex of the toric presentation after the two termwise
completions, with h-completion taken first. -/
@[expose] public def completedComplex : CochainComplex (ModuleCat.{0} Sh) ℕ :=
  (P(p)).obj H

local notation "Kp" => completedComplex p U

/-- The h-completion unit is an equivalence on the coefficient families of K. -/
@[expose] public def inner (n : ℕ) : (W(n) → B) ≃+ (H).X n :=
  (LinearEquiv.ofBijective (AdicCompletion.of Ih (U.K.X n))
    (U.termwise_h_complete U.K (Or.inr (Or.inr rfl)) n)).toAddEquiv

/-- Read the actual twice completed term as a family over increasing wedges,
with values in the ordinary p-adic completion of the coefficient ring. -/
public def coeff (n : ℕ) : (Kp).X n ≃+ (W(n) → T) := by
  classical
  let : Fintype W(n) := Fintype.ofFinite _
  exact (JacksonFrobenius.congrAdd p Sh B (inner U n).symm).trans
    (AdicCompletion.piEquivOfFintype (ip(p,B)) (fun _ : W(n) => B)).toAddEquiv

/-- Both completion units together send a form to its coefficientwise p-adic image. -/
public theorem coeff_of (n : ℕ) (x : W(n) → B) (J : W(n)) :
    coeff p U n (AdicCompletion.of (ip(p,Sh)) ((H).X n) (inner U n x)) J = ι (x J) := by
  classical
  let : Fintype W(n) := Fintype.ofFinite _
  let e := AdicCompletion.piEquivOfFintype (ip(p,B)) (fun _ : W(n) => B)
  change e (JacksonFrobenius.congrAdd p Sh B (inner U n).symm
    (AdicCompletion.of _ _ (inner U n x))) J = _
  rw [JacksonFrobenius.congrAdd_of, AddEquiv.symm_apply_apply,
    AdicCompletion.piEquivOfFintype_apply]
  simp only [AdicCompletion.pi, LinearMap.pi_apply, AdicCompletion.map_of, LinearMap.proj_apply]
  rfl

private theorem ext_form (n : ℕ) (f g : (Kp).X n → T)
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (he : ∀ x, f (AdicCompletion.of (ip(p,Sh)) ((H).X n) (inner U n x)) =
      g (AdicCompletion.of (ip(p,Sh)) ((H).X n) (inner U n x))) (x : (Kp).X n) :
    f x = g x := by
  apply JacksonFrobenius.extAdd p Sh B (M := (H).X n) (N := B) f g hf hg _ x
  intro a
  obtain ⟨y, rfl⟩ := (inner U n).surjective a
  exact he y

private theorem inner_smul (n : ℕ) (s : Sh) (a : W(n) → B) :
    s • inner U n a = inner U n (fun J => algebraMap Sh B s * a J) := by
  let : Algebra S B := inferInstanceAs (Algebra S U.coeff)
  have : IsScalarTower S Sh B :=
    IsScalarTower.of_algebraMap_eq fun r => (toric_scalar U r).symm
  have he : s • a = fun J => algebraMap Sh B s * a J := by
    funext J
    exact Algebra.smul_def s (a J)
  rw [← he]
  exact (AdicCompletion.of_smul (I := Ih) (Submodule.fg_span_singleton _) s a).symm

/-- Evaluation is linear for the completed scalar action of §I.1.6.4. -/
public theorem coeff_smul (n : ℕ) (s : Sh) (x : (Kp).X n) (J : W(n)) :
    coeff p U n (s • x) J = algebraMap Sh T s * coeff p U n x J := by
  refine ext_form p U n (fun z => coeff p U n (s • z) J)
    (fun z => algebraMap Sh T s * coeff p U n z J) ?_ ?_ ?_ x
  · intro a b
    rw [smul_add, map_add, Pi.add_apply]
  · intro a b
    rw [map_add, Pi.add_apply, mul_add]
  · intro a
    have hs := map_smul (AdicCompletion.of (ip(p,Sh)) ((H).X n)) s (inner U n a)
    erw [← hs, inner_smul, coeff_of, coeff_of, map_mul, IsScalarTower.algebraMap_apply Sh B T]

private theorem d_of (n : ℕ) (x : W(n) → B) :
    (Kp).d n (n+1) (AdicCompletion.of (ip(p,Sh)) ((H).X n) (inner U n x)) =
      AdicCompletion.of (ip(p,Sh)) ((H).X (n+1))
        (inner U (n+1) (jacksonDifferential U.partialOp n x)) := by
  have hd : U.K.d n (n+1) = ModuleCat.ofHom (jacksonDifferential U.partialOp n) :=
    CochainComplex.of_d (fun b => ModuleCat.of S (W(b) → U.coeff))
      (fun b => ModuleCat.ofHom (jacksonDifferential U.partialOp b)) n
  have h₁ : (H).d n (n+1) (inner U n x) =
      inner U (n+1) (jacksonDifferential U.partialOp n x) := by
    change AdicCompletion.map Ih (U.K.d n (n+1)).hom (AdicCompletion.of Ih (U.K.X n) x) = _
    erw [AdicCompletion.map_of, hd]
    rfl
  change AdicCompletion.map (ip(p,Sh)) ((H).d n (n+1)).hom
    (AdicCompletion.of _ _ (inner U n x)) = _
  rw [AdicCompletion.map_of, ← h₁]

/-- Paper: Proposition I.3.5.2.2, p. 101. In the completed complex the differential
is the signed sum of the toric p-adic Jackson derivatives. -/
public theorem coeff_d (n : ℕ) (x : (Kp).X n) (J : W(n+1)) :
    coeff p U (n+1) ((Kp).d n (n+1) x) J =
      ∑ j : Fin (n+1), (-1 : ℤ)^j.val • toricPadicDerivative U p (J j)
        (coeff p U n x (j.succAboveOrderEmb.trans J)) := by
  refine ext_form p U n (fun z => coeff p U (n+1) ((Kp).d n (n+1) z) J)
    (fun z => ∑ j : Fin (n+1), (-1 : ℤ)^j.val • toricPadicDerivative U p (J j)
      (coeff p U n z (j.succAboveOrderEmb.trans J))) ?_ ?_ ?_ x
  · intro a b
    rw [map_add ((Kp).d n (n+1)).hom, map_add, Pi.add_apply]
  · intro a b
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro a
    erw [d_of, coeff_of]
    have hd (i : Fin l) (b : B) : toricPadicDerivative U p i (ι b) = ι (U.partialOp i b) :=
      toricPadicDerivative_of U p i b
    simp only [coeff_of, hd]
    let inc : U.coeff →+* T := ι
    have he (z : W(n) → U.coeff) : inc (jacksonDifferential U.partialOp n z J) =
        ∑ j : Fin (n+1), (-1 : ℤ)^j.val •
          inc (U.partialOp (J j) (z (j.succAboveOrderEmb.trans J))) := by
      simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
    exact he a

section Exterior

local notation "Pol" => MvPolynomial (Fin l) S

-- Independence of the differentiated variable can be checked in the polynomial
-- ring, where the factor hXᵢ is regular.
private theorem partial_fixed (i : Fin l) (b : Pol) (hb : jacksonShift i b = b)
    (x : U.coeff) :
    U.partialOp i (U.polynomial b * x) = U.polynomial b * U.partialOp i x := by
  let Y := OrderRing.localD U.toPresentation ⟨l, ⟨AlgEquiv.refl⟩⟩
  let c := CompletionPair.localPolynomial U.toPresentation ⟨l, ⟨AlgEquiv.refl⟩⟩
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have ht : C h * (X i : Pol) ≠ 0 :=
    mul_ne_zero (fun he => hh ((C_injective _ _) (he.trans (map_zero _).symm))) (X_ne_zero i)
  have hz : jacksonPolynomial i b = 0 :=
    (mul_eq_zero.mp ((jacksonPolynomial_difference i b).trans (sub_eq_zero.mpr hb))).resolve_left ht
  have h₀ : U.partialOp i (U.polynomial b) = 0 :=
    (c.jacksonCcD_of U.toric i (algebraMap Pol (completed (U.Bf U.J)) b)).trans
      ((congrArg Y.HSystem.of (c.jacksonD_coeff U.toric i b)).trans
        (by rw [hz, map_zero, map_zero]; rfl))
  have he : U.partialOp i (U.polynomial b * x) = U.partialOp i (U.polynomial b) * x +
      (U.polynomial b + U.polynomial (C h * X i) * U.partialOp i (U.polynomial b)) *
        U.partialOp i x := c.jacksonCcD_mul U.toric i _ _
  rw [he, h₀, zero_mul, mul_zero, add_zero, zero_add]

private theorem derivative_fixed (i : Fin l) (b : Pol) (hb : jacksonShift i b = b)
    (x : T) : toricPadicDerivative U p i (ι (U.polynomial b) * x) =
      ι (U.polynomial b) * toricPadicDerivative U p i x := by
  let D := toricPadicDerivative U p i
  let w := ι (U.polynomial b)
  refine JacksonFrobenius.extAdd p B B (M := B) (N := B)
    (fun z => D (w * z)) (fun z => w * D z)
    (fun a c => by rw [mul_add, map_add]) (fun a c => by rw [map_add, mul_add]) ?_ x
  intro a
  let inc : U.coeff →+* T := ι
  change D (inc (U.polynomial b) * inc a) = inc (U.polynomial b) * D (inc a)
  have hd (y : U.coeff) : D (inc y) = inc (U.partialOp i y) :=
    toricPadicDerivative_of U p i y
  erw [← map_mul, hd, hd, partial_fixed U i b hb, map_mul]

variable {n : ℕ}

private def weight (J : W(n)) : T :=
  ∏ j, ι (U.polynomial (C (qInt p.val) * X (J j) ^ (p.val - 1)))

private theorem derivative_weight (J : W(n)) (i : Fin l) (hi : ∀ j, J j ≠ i) (x : T) :
    toricPadicDerivative U p i (weight p U J * x) =
      weight p U J * toricPadicDerivative U p i x := by
  let b : Pol := ∏ j, C (qInt p.val) * X (J j) ^ (p.val - 1)
  have hb : jacksonShift i b = b := by
    dsimp only [b]
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp only [jacksonShift, map_mul, aeval_C, map_pow, aeval_X, ite_eq_right (hi j), algebraMap_eq]
  have hw : weight p U J = ι (U.polynomial b) := by
    let inc : U.coeff →+* T := ι
    change (∏ j, inc (U.polynomial (C (qInt p.val) * X (J j) ^ (p.val - 1)))) =
      inc (U.polynomial b)
    dsimp only [b]
    rw [map_prod, map_prod]
  rw [hw, derivative_fixed p U i b hb]

private theorem derivative_omit (J : W(n+1)) (j : Fin (n+1)) (x : T) :
    toricPadicDerivative U p (J j)
      (weight p U (j.succAboveOrderEmb.trans J) * toricPadicOperation U p x) =
      weight p U J * toricPadicOperation U p (toricPadicDerivative U p (J j) x) := by
  have hw : weight p U J = ι (U.polynomial (C (qInt p.val) * X (J j) ^ (p.val - 1))) *
      weight p U (j.succAboveOrderEmb.trans J) :=
    Fin.prod_univ_succAbove
      (fun t => ι (U.polynomial (C (qInt p.val) * X (J t) ^ (p.val - 1)))) j
  rw [derivative_weight p U (j.succAboveOrderEmb.trans J) (J j)
    (fun t => J.injective.ne (Fin.succAbove_ne j t)),
    toricPadicOperation_jackson, hw, mul_left_comm, mul_assoc]

end Exterior

private def action (n : ℕ) (x : (Kp).X n) : (Kp).X n :=
  (coeff p U n).symm fun J => weight p U J * toricPadicOperation U p (coeff p U n x J)

private theorem coeff_action (n : ℕ) (x : (Kp).X n) (J : W(n)) :
    coeff p U n (action p U n x) J =
      weight p U J * toricPadicOperation U p (coeff p U n x J) := by
  rw [action, AddEquiv.apply_symm_apply]

private theorem action_add (n : ℕ) (x y : (Kp).X n) :
    action p U n (x + y) = action p U n x + action p U n y := by
  apply (coeff p U n).injective
  funext J
  rw [coeff_action, map_add, Pi.add_apply, map_add, mul_add, map_add, Pi.add_apply,
    coeff_action, coeff_action]

private theorem action_smul (n : ℕ) (s : Sh) (x : (Kp).X n) :
    action p U n (s • x) = qPow (p : ℕ) s • action p U n x := by
  obtain ⟨u, hu⟩ := qPow_X (p.val : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
  apply (coeff p U n).injective
  funext J
  rw [coeff_action, coeff_smul, map_mul, toricPadicOperation_base U p _ hu,
    coeff_smul, coeff_action, mul_left_comm]

private theorem action_d (n : ℕ) (x : (Kp).X n) :
    action p U (n+1) ((Kp).d n (n+1) x) = (Kp).d n (n+1) (action p U n x) := by
  apply (coeff p U (n+1)).injective
  funext J
  rw [coeff_action, coeff_d, coeff_d, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, mul_smul_comm, coeff_action, derivative_omit]

/-- Paper: Proposition I.3.5.2.2, p. 101. Frobenius on the termwise h- then
p-completed complex K of all the variables, semilinear over q ↦ qᵖ. -/
public def cochain : Kp ⟶ (σ(p)).obj Kp :=
  CochainComplex.ofHom (fun n =>
    ModuleCat.ofHom (X := ((Kp).X n : Type))
      (Y := ((ModuleCat.restrictScalars (qPow (p : ℕ))).obj ((Kp).X n) : Type))
      { toFun := action p U n, map_add' := action_add p U n, map_smul' := action_smul p U n })
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => action_d p U n x))

/-- Paper: Proposition I.3.5.2.2, p. 101. Each increasing wedge contributes
one factor [p]q Xᵢ^(p−1) per index, including auxiliary presentation variables. -/
public theorem coeff_cochain (n : ℕ) (x : (Kp).X n) (J : W(n)) :
    coeff p U n ((cochain p U).f n x) J =
      (∏ j, ι (U.polynomial (C (qInt p.val) * X (J j) ^ (p.val - 1)))) *
        toricPadicOperation U p (coeff p U n x J) :=
  coeff_action p U n x J

/-- Paper: Proposition I.3.5.2.2, p. 101. In degree zero the cochain action
is exactly toric Frobenius on the ordinary p-adic coefficient ring. -/
public theorem coeff_cochain_zero (x : (Kp).X 0) (J : W(0)) :
    coeff p U 0 ((cochain p U).f 0 x) J = toricPadicOperation U p (coeff p U 0 x J) := by
  refine (coeff_cochain p U 0 x J).trans ?_
  rw [Fin.prod_univ_zero, one_mul]

end Coordinates

end Masullo.ADII.Scholze.FrobeniusK
