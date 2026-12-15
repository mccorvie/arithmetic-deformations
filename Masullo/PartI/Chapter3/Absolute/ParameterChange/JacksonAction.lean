module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.JacksonAction.Operators
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing

/-! Proposition I.3.5.2.2 (Conjecture 6.2), p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).

The framed map ψ on the h-completed Jackson complex of a constant lift.
The coefficient action fixes the constant algebra and sends q to q^b.
On exterior symbols it is followed by the product of the inverse operators.
The comparison with the action on the common complex is a separate assertion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Masullo.ADII.Affine
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)

namespace JacksonAction

section Scalars

variable {R : Type} [CommRing R] [Algebra S R]
local notation "T" => hat(R)

private def scalar (R : Type) [CommRing R] [Algebra S R] : Sh →ₐ[S] hat(R) :=
  AdicCompletion.mapₐ (Algebra.ofId S R) (by
    apply Ideal.span_le.mpr
    rintro _ rfl
    exact Ideal.mem_span_singleton_self _)

private theorem scalar_smul {D : Type} (s : Sh) (x : D → T) :
    s • AdicCompletion.of Ih (D → T) x =
      AdicCompletion.of Ih (D → T) (fun j => scalar R s * x j) := by
  let : Algebra Sh T := (scalar R).toRingHom.toAlgebra
  have : IsScalarTower S Sh T :=
    IsScalarTower.of_algebraMap_eq' (scalar R).comp_algebraMap.symm
  rw [← AdicCompletion.of_smul (I := Ih) (Submodule.fg_span_singleton _) s x]
  exact congrArg (AdicCompletion.of Ih (D → T)) (funext fun j => Algebra.smul_def s (x j))

private theorem scalar_complete : IsAdicComplete ((Ih).map (algebraMap S T)) T := by
  have hI : (Ih).map (algebraMap S R) = hIdeal(R) :=
    (Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)
  rw [IsScalarTower.algebraMap_eq S R T, ← Ideal.map_map, hI]
  exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)

/-- S-linearity suffices for all the correction operators on h-complete coefficients. -/
private theorem map_scalar (f : Module.End S T) (s : Sh) (x : T) :
    f (scalar R s * x) = scalar R s * f x := by
  let : Algebra Sh T := (scalar R).toRingHom.toAlgebra
  have : IsScalarTower S Sh T :=
    IsScalarTower.of_algebraMap_eq' (scalar R).comp_algebraMap.symm
  have : IsAdicComplete Ih T :=
    (IsAdicComplete.map_algebraMap_iff («S» := T) Ih T).mp scalar_complete
  have he (y : T) : scalar R s * y = s • y := (Algebra.smul_def s y).symm
  apply AdicCompletion.of_injective Ih T
  have hs := AdicCompletion.of_smul (I := Ih) (Submodule.fg_span_singleton _) s (N := T)
  rw [he, he, ← AdicCompletion.map_of, hs, map_smul, AdicCompletion.map_of, hs]

private theorem zpow_mod_h (b : ℤ) (u : Tˣ) (hu : (u : T) = algebraMap S T Polynomial.X) :
    (↑(u ^ b) : T) - 1 ∈ (Ih).map (algebraMap S T) := by
  let J := (Ih).map (algebraMap S T)
  let π := Ideal.Quotient.mk J
  have hq : Units.map π.toMonoidHom u = 1 := by
    apply Units.ext
    change π (u : T) = 1
    rw [hu, ← sub_eq_zero, ← map_one π, ← map_sub, ← map_one (algebraMap S T), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self h))
  have he : Units.map π.toMonoidHom (u ^ b) = 1 := by rw [map_zpow, hq, one_zpow]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, sub_eq_zero]
  exact congrArg Units.val he

private theorem scalar_substitution (b : ℤ) (f : T →+* T)
    (hq : ∃ q : IsUnit (algebraMap S T Polynomial.X),
      f (algebraMap S T Polynomial.X) = ↑(q.unit ^ b)) (s : Sh) :
    f (scalar R s) = scalar R (qPow b s) := by
  let i := (scalar R).toRingHom
  let J := (Ih).map (algebraMap S T)
  have : IsAdicComplete J T := scalar_complete
  have hi (a) : i (algebraMap S Sh a) = algebraMap S T a := (scalar R).commutes a
  obtain ⟨q, hq⟩ := hq
  have he : (f.comp i).comp (algebraMap S Sh) = (i.comp (qPow b)).comp (algebraMap S Sh) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    obtain ⟨u, hu⟩ := qPow_X b
    have heq : Units.map i.toMonoidHom u.unit = q.unit := Units.ext (hi _)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      hi, hu, hq, ← heq, ← map_zpow]
    rfl
  have hle : (Ih).map ((f.comp i).comp (algebraMap S Sh)) ≤ J := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro x hx
    obtain rfl : x = h := hx
    change f (i (algebraMap S Sh h)) ∈ J
    rw [hi,
      show algebraMap S T h = algebraMap S T Polynomial.X - 1 from
        (map_sub (algebraMap S T) Polynomial.X 1).trans (by rw [map_one]), map_sub, map_one, hq]
    exact zpow_mod_h b q.unit q.unit_spec
  suffices f.comp i = i.comp (qPow b) from RingHom.congr_fun this s
  apply AdicCompletion.ringHom_ext (I := Ih) (J := J) (Submodule.fg_span_singleton _) _ _ he
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
    exact hle
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← he]
    exact hle

end Scalars

section Coefficients

variable (A : SmoothZ) (b : ℤ) {d : ℕ}
local notation "R" => S ⊗[ℤ] A.obj
local notation "T" => hat(R)

/-- An integer invertible on A remains invertible on its constant lift and completion. -/
theorem unit (A : SmoothZ) (b : ℤ) (hb : IsUnit (b : A.obj)) :
    IsUnit (b : hat(S ⊗[ℤ] A.obj)) := by
  let i := (algebraMap (S ⊗[ℤ] A.obj) hat(S ⊗[ℤ] A.obj)).comp
    (Algebra.TensorProduct.includeRight : A.obj →ₐ[ℤ] S ⊗[ℤ] A.obj).toRingHom
  have hu := hb.map i
  rwa [map_intCast] at hu

local notation "W(" n ")" => (Fin n ↪o Fin d)

/-- Paper: Proposition I.3.5.2.2, p. 101. Act on a coefficient by the substitution,
then apply the inverse factors on the given exterior symbol. -/
def onSymbol (hb : IsUnit (b : A.obj)) (E : EtaleFrame d R)
    {n : ℕ} (J : W(n)) : T →+ T :=
  (weight E b (unit A b hb) J).toAddMonoidHom.comp (constantAction A b hb).toRingHom.toAddMonoidHom

/-- Evaluation of the additive coefficient action. -/
theorem onSymbol_apply (hb : IsUnit (b : A.obj)) (E : EtaleFrame d R)
    {n : ℕ} (J : W(n)) (x : T) :
    onSymbol A b hb E J x = weight E b (unit A b hb) J (constantAction A b hb x) := by
  rfl

private theorem onSymbol_scalar (hb : IsUnit (b : A.obj)) (E : EtaleFrame d R)
    {n : ℕ} (J : W(n)) (s : Sh) (x : T) :
    onSymbol A b hb E J (scalar R s * x) =
      scalar R (qPow b s) * onSymbol A b hb E J x := by
  have he : constantAction A b hb (scalar R s) = scalar R (qPow b s) :=
    scalar_substitution b (constantAction A b hb).toRingHom (constantAction_spec A b hb).2 s
  rw [onSymbol_apply, map_mul, he, map_scalar, onSymbol_apply]

/-- Paper: Proposition I.3.5.2.2, p. 101. A constant coordinate is fixed by the
substitution, so the signed chain rule holds for every omitted index. -/
theorem onSymbol_partial (hb : IsUnit (b : A.obj)) (E : EtaleFrame d R)
    (hc : ∀ i, ∃ a : A.obj, E.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    {n : ℕ} (J : W(n+1)) (j : Fin (n+1)) (x : T) :
    E.partialOp (J j) (onSymbol A b hb E (j.succAboveOrderEmb.trans J) x) =
      onSymbol A b hb E J (E.partialOp (J j) x) := by
  apply derivative_omit E b (unit A b hb) (constantAction A b hb).toRingHom _
    (constantAction_shift A b hb E hc) J j x
  intro i
  obtain ⟨a, ha⟩ := hc i
  have ht : E.t i = algebraMap R T (1 ⊗ₜ a) := congrArg _ ha
  rw [ht]
  exact (constantAction_spec A b hb).1 a

end Coefficients

section Forms

variable (A : SmoothZ) (b : ℤ) {d k : ℕ}
local notation "R" => S ⊗[ℤ] A.obj
local notation "T" => hat(R)
local notation "W(" n ")" => (Fin n ↪o Fin d)
local notation "K(" P ")" => Functor.obj Hh (EtaleFrame.L (FramedPresentation.toEtaleFrame P))

private def inner (P : FramedPresentation d k R) (n : ℕ) : (W(n) → T) ≃+ K(P).X n :=
  (LinearEquiv.ofBijective (AdicCompletion.of Ih (P.L.X n))
    (P.etale_terms_complete n)).toAddEquiv

/-- Paper: Proposition I.3.5.2.2, p. 101. The operator on the actual completed
terms. The completion unit is bijective in every degree by Proposition I.3.2.3.1. -/
def action (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (n : ℕ) (x : K(P).X n) : K(P).X n :=
  inner A P n fun J => onSymbol A b hb P.toEtaleFrame J ((inner A P n).symm x J)

/-- Compute the operator using the completion unit in each degree. -/
theorem action_of (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (n : ℕ) (x : W(n) → T) :
    action A b hb P n (AdicCompletion.of Ih (P.L.X n) x) =
      AdicCompletion.of Ih (P.L.X n) (fun J => onSymbol A b hb P.toEtaleFrame J (x J)) := by
  change action A b hb P n (inner A P n x) = inner A P n _
  rw [action, AddEquiv.symm_apply_apply]

private theorem action_add (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (n : ℕ) (x y : K(P).X n) :
    action A b hb P n (x + y) = action A b hb P n x + action A b hb P n y := by
  rw [action, action, action, ← map_add]
  congr 1
  funext J
  rw [map_add, Pi.add_apply, map_add, Pi.add_apply]

/-- The action is semilinear over the full h-completed scalar ring. -/
theorem action_smul (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (n : ℕ) (s : Sh) (x : K(P).X n) :
    action A b hb P n (s • x) = qPow b s • action A b hb P n x := by
  obtain ⟨y, rfl⟩ := (inner A P n).surjective x
  have hs (a : Sh) (z : W(n) → T) :
      a • inner A P n z = inner A P n (fun j => scalar R a * z j) := scalar_smul a z
  rw [hs, action, AddEquiv.symm_apply_apply, action, AddEquiv.symm_apply_apply, hs]
  exact congrArg (inner A P n) (funext fun j => onSymbol_scalar A b hb P.toEtaleFrame j s (y j))

/-- Paper: Proposition I.3.5.2.2, p. 101. Each termwise map is bijective,
by invertibility of the substitution and all the factors on each symbol. -/
theorem action_bijective (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R) (n : ℕ) :
    Function.Bijective (action A b hb P n) := by
  let f (x : W(n) → T) := fun J => onSymbol A b hb P.toEtaleFrame J (x J)
  have hj (J : W(n)) : Function.Bijective (onSymbol A b hb P.toEtaleFrame J) := by
    exact (weight_bijective P.toEtaleFrame b (unit A b hb) J).comp
      (constantAction A b hb).bijective
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact funext fun J => (hj J).injective (congrFun he J)
    · intro y
      choose z hz using fun J => (hj J).surjective (y J)
      exact ⟨z, funext hz⟩
  exact (inner A P n).bijective.comp (hf.comp (inner A P n).symm.bijective)

private theorem d_inner (P : FramedPresentation d k R) (n : ℕ) (x : W(n) → T) :
    K(P).d n (n+1) (inner A P n x) =
      inner A P (n+1) (jacksonDifferential P.partialOp n x) := by
  have hd : P.L.d n (n+1) = ModuleCat.ofHom (jacksonDifferential P.partialOp n) :=
    CochainComplex.of_d (fun l => ModuleCat.of S (W(l) → T))
      (fun l => ModuleCat.ofHom (jacksonDifferential P.partialOp l)) n
  change AdicCompletion.map Ih (P.L.d n (n+1)).hom (AdicCompletion.of Ih (P.L.X n) x) = _
  erw [AdicCompletion.map_of, hd]
  rfl

/-- Paper: Proposition I.3.5.2.2, p. 101. The map commutes with the differential
on all completed forms, including every exterior sign. -/
theorem action_d (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) (n : ℕ) (x : K(P).X n) :
    action A b hb P (n+1) (K(P).d n (n+1) x) =
      K(P).d n (n+1) (action A b hb P n x) := by
  obtain ⟨y, rfl⟩ := (inner A P n).surjective x
  rw [d_inner, action, AddEquiv.symm_apply_apply, action, AddEquiv.symm_apply_apply, d_inner]
  apply congrArg (inner A P (n+1))
  funext J
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [onSymbol_partial A b hb P.toEtaleFrame hc]

/-- Paper: Proposition I.3.5.2.2, p. 101. The semilinear map on the nonnegative
Jackson complex, with the target action twisted by q ↦ q^b. -/
def cochain (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) :
    K(P) ⟶ ((ModuleCat.restrictScalars (qPow b)).mapHomologicalComplex (.up ℕ)).obj K(P) :=
  CochainComplex.ofHom (fun n =>
    ModuleCat.ofHom (X := (K(P).X n : Type))
      (Y := ((ModuleCat.restrictScalars (qPow b)).obj (K(P).X n) : Type))
      { toFun := action A b hb P n
        map_add' := action_add A b hb P n
        map_smul' := action_smul A b hb P n })
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => action_d A b hb P hc n x))

/-- The components of the nonnegative cochain map are the completed operators. -/
theorem cochain_apply (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) (n : ℕ) (x : K(P).X n) :
    (cochain A b hb P hc).f n x = action A b hb P n x := by
  rfl

end Forms

end JacksonAction

section Extension

open JacksonAction HomologicalComplex

variable (A : SmoothZ) (b : ℤ) {d k : ℕ}
local notation "R" => S ⊗[ℤ] A.obj
local notation "T" => hat(R)
local notation "K(" P ")" => Functor.obj Hh (EtaleFrame.L (FramedPresentation.toEtaleFrame P))

/-- Paper: Proposition I.3.5.2.2 (Conjecture 6.2), p. 101. The framed map ψ
on the completed Aomoto–Jackson complex, extended by zero to integer degrees. -/
def framedJacksonAction (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) :
    K(P).extend ComplexShape.embeddingUpNat ⟶
      ((ModuleCat.restrictScalars (qPow b)).mapHomologicalComplex (.up ℤ)).obj
        (K(P).extend ComplexShape.embeddingUpNat) :=
  extendMap (cochain A b hb P hc) ComplexShape.embeddingUpNat ≫
    (mapHomologicalComplexExtendIso (ModuleCat.restrictScalars (qPow b))
      K(P) ComplexShape.embeddingUpNat).hom

/-- Reading the components through the extension isomorphisms recovers the
action on all completed terms. -/
theorem framedJacksonAction_apply (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) (n : ℕ) (x : K(P).X n) :
    (K(P).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
      ((framedJacksonAction A b hb P hc).f (n : ℤ)
        ((K(P).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv x)) =
      action A b hb P n x := by
  let e := ComplexShape.embeddingUpNat
  have hn : e.f n = (n : ℤ) := rfl
  let f := cochain A b hb P hc
  rw [framedJacksonAction, extendMap_mapHomologicalComplexExtendIso_f
    (ModuleCat.restrictScalars (qPow b)) K(P) f e hn]
  let i := K(P).extendXIso e hn
  change i.hom (i.inv (f.f n (i.hom (i.inv x)))) = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact cochain_apply A b hb P hc n x

/-- Paper: Proposition I.3.5.2.2, p. 101. The framed semilinear automorphism
is an isomorphism to the complex with scalars restricted along q ↦ q^b. -/
theorem framedJacksonAction_isIso (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) :
    IsIso (framedJacksonAction A b hb P hc) := by
  let f := cochain A b hb P hc
  have hf (n : ℕ) : IsIso (f.f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (action_bijective A b hb P n)
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  rw [framedJacksonAction, isIso_comp_right_iff]
  exact (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)).map_isIso f

/-- Paper: Proposition I.3.5.2.2, p. 101. On the coefficient of J, the map is
the product of Uᵢ⁻¹ over i in J after the substitution s_b. -/
theorem framedJacksonAction_of (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) (n : ℕ)
    (x : (Fin n ↪o Fin d) → T) :
    (K(P).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).hom
      ((framedJacksonAction A b hb P hc).f (n : ℤ)
        ((K(P).extendXIso ComplexShape.embeddingUpNat (i := n) (i' := (n : ℤ)) rfl).inv
          (AdicCompletion.of Ih (P.L.X n) x))) =
      AdicCompletion.of Ih (P.L.X n) (fun J =>
        weight P.toEtaleFrame b (JacksonAction.unit A b hb) J (constantAction A b hb (x J))) := by
  exact (framedJacksonAction_apply A b hb P hc n (AdicCompletion.of Ih (P.L.X n) x)).trans
    ((action_of A b hb P n x).trans
      (congrArg (AdicCompletion.of Ih (P.L.X n)) (funext fun J =>
        onSymbol_apply A b hb P.toEtaleFrame J (x J))))

/-- Paper: Proposition I.3.5.2.2, p. 101. The degree-zero equation of
`exists_qPowerAction_framed` for the specific map ψ. The empty product
on the only exterior symbol leaves exactly the substitution on the lift. -/
theorem framedJacksonAction_deg0 (hb : IsUnit (b : A.obj)) (P : FramedPresentation d k R)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a) (x : T) :
    (((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
      ((framedJacksonAction A b hb P hc).f (0 : ℤ)
        ((((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
          (AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => x)))) =
      AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => constantAction A b hb x) := by
  refine (framedJacksonAction_of A b hb P hc 0 (fun _ => x)).trans ?_
  refine congrArg (AdicCompletion.of Ih (P.L.X 0)) (funext fun J => ?_)
  rw [weight_zero, one_apply_eq_self]

end Extension

/-- Paper: Proposition I.3.5.2.2 (Conjecture 6.2), p. 101. Existence of ψ with the
degree-zero equation in `exists_qPowerAction_framed`. This part uses only
invertibility on A and the constancy of the specified frame coordinates. -/
theorem exists_qPowerAction_framed_jackson (b : ℤ) :
    ∀ (A : SmoothZ) (hb : IsUnit (b : A.obj)) {d k : ℕ}
      (P : FramedPresentation d k (S ⊗[ℤ] A.obj))
      (_ : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a),
      let Rσ := ModuleCat.restrictScalars.{0} (qPow b)
      let extL := ((Hh).obj P.L).extend ComplexShape.embeddingUpNat
      ∃ ψ : extL ⟶ (Rσ.mapHomologicalComplex (.up ℤ)).obj extL,
        ∀ x : hat(S ⊗[ℤ] A.obj),
          (((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom
            (ψ.f (0 : ℤ)
              ((((Hh).obj P.L).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).inv
                (AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => x)))) =
            AdicCompletion.of (Ideal.span (Set.singleton h)) _ (fun _ => constantAction A b hb x) := by
  intro A hb d k P hc
  exact ⟨framedJacksonAction A b hb P hc, framedJacksonAction_deg0 A b hb P hc⟩

end Masullo.ADII.Scholze
