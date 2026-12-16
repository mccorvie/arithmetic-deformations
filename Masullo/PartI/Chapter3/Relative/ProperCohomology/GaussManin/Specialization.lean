module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Projection
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ConnectionModel
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.5.2, p. 109. Pass directly from normalized Taylor cochains
to the fixed strict relative model, and then along its own reduction arrow. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open Hab
variable (V : generators F E) (n : ℕ)
local notation "N[" E "," n "]" => (Functor.obj (nerve F E) ⦋n⦌ : CommAlgCat Habiro)
local notation "H[" V "," n "]" => ToricPresentation.habiroEnvelope (toric F V ⦋n⦌)

open AlgebraicTopology HomologicalComplex
open scoped TensorProduct

section Normalization

variable {B : Type} [CommRing B] (Y : CosimplicialObject (ModuleCat.{0} B))

private theorem terms (k : ℕ) : RelNormalization.term Y k = RelativeTotal.term Y k := by
  cases k <;> rfl

private def termsIso (k : ℕ) :
    (RelNormalization.complex Y).X k ≅ (RelativeTotal.normalized Y).X k :=
  (LinearEquiv.ofEq _ _ (terms Y k)).toModuleIso

private theorem termsIso_inc (k : ℕ) :
    (termsIso Y k).hom ≫ ((RelativeTotal.inclusion B).app Y).f k =
      (RelNormalization.inclusion Y).f k := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  exact (RelativeTotal.inclusion_val Y k _).trans (RelNormalization.inclusion_apply Y k x).symm

private theorem inc_mono (k : ℕ) : Mono (((RelativeTotal.inclusion B).app Y).f k) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  exact Subtype.ext ((RelativeTotal.inclusion_val Y k x).symm.trans
    (h.trans (RelativeTotal.inclusion_val Y k y)))

/-- The two normalizations impose exactly the same kernel conditions
and restrict the very same alternating differential. -/
def normalizationIso : RelNormalization.complex Y ≅ RelativeTotal.normalized Y :=
  HomologicalComplex.Hom.isoOfComponents (termsIso Y) (fun a b _ => by
    have := inc_mono Y b
    apply (cancel_mono (((RelativeTotal.inclusion B).app Y).f b)).mp
    let i := (RelativeTotal.inclusion B).app Y
    exact (Category.assoc _ _ _).trans ((congrArg ((termsIso Y a).hom ≫ ·)
      (i.comm a b).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (termsIso_inc Y a)).trans (((RelNormalization.inclusion Y).comm a b).trans
      ((congrArg (_ ≫ ·) (termsIso_inc Y b).symm).trans (Category.assoc _ _ _).symm))))))

theorem normalizationIso_inc :
    (normalizationIso Y).hom ≫ (RelativeTotal.inclusion B).app Y =
      RelNormalization.inclusion Y := by
  ext k : 1
  exact termsIso_inc Y k

theorem normalizationIso_natural {Y Z : CosimplicialObject (ModuleCat.{0} B)} (u : Y ⟶ Z) :
    RelNormalization.map u ≫ (normalizationIso Z).hom =
      (normalizationIso Y).hom ≫ (normalization B).map u := by
  have h : RelNormalization.map u ≫ (normalizationIso Z).hom ≫ (RelativeTotal.inclusion B).app Z =
      (normalizationIso Y).hom ≫ (normalization B).map u ≫ (RelativeTotal.inclusion B).app Z := by
    erw [normalizationIso_inc, RelNormalization.map_inclusion, (RelativeTotal.inclusion B).naturality u,
      ← Category.assoc, normalizationIso_inc]
  ext k : 1
  have := inc_mono Z k
  apply (cancel_mono (((RelativeTotal.inclusion B).app Z).f k)).mp
  erw [← Category.assoc, ← Category.assoc (normalizationIso Y).hom] at h
  exact HomologicalComplex.congr_hom h k

end Normalization

local notation "RQ" => Polynomial ℤ ⊗[ℤ] R
local notation "Ad" => AdicCompletion (Ideal.span {algebraMap (Polynomial ℤ) (RQ) h}) (RQ)

/-- The Taylor model with its normalized connection is naturally isomorphic
to the strict relative model via the common normalization. -/
def modelIso : RelativeNerve.normalized F ≅ relativeComplex F :=
  NatIso.ofComponents (F := RelativeNerve.normalized F)
    (G := taylorFunctor F ⋙ normalization (Ad)) (fun E => normalizationIso (taylorModules F E))
    (fun f => normalizationIso_natural ((taylorFunctor F).map f)) ≪≫
  Functor.isoWhiskerRight (taylorModulesIso F) (normalization (Ad)) ≪≫ relativeNormalizationIso F

local notation "T[" E "]" => (Functor.obj (RelativeNerve.normalized F) E)
local notation "K[" E "]" => (Functor.obj (specialModules F ⋙ normalization R) E)

/-- The actual reduction of the common complex after the model identification. -/
@[expose] def reduction : RelativeNerve.normalized F ⟶ (specialModules F ⋙ normalization R) ⋙
    (ModuleCat.restrictScalars (constAug R)).mapHomologicalComplex (.up ℕ) :=
  (modelIso F).hom ≫ reduceCochains F

/-- The common complex specializes on representatives by taking the first
Taylor residue, without any choice of a cohomology isomorphism. -/
theorem reduction_val (E : Sm) (x : T[E].X n) :
    ((RelativeTotal.inclusion R).app ((specialModules F).obj E)).f n
      (((reduction F).app E).f n x) =
      specializeAt F E ⦋n⦌ ((RelNormalization.inclusion (taylorModules F E)).f n x) := by
  let Y := taylorModules F E
  let u := (taylorModulesIso F).hom.app E
  let a := (relativeNormalizationIso F).app E
  have h : (modelIso F).hom.app E ≫ a.inv ≫ (RelativeTotal.inclusion (Ad)).app
      ((relativeModules F).obj E) =
      RelNormalization.inclusion Y ≫ (alternatingCofaceMapComplex _).map u := by
    change ((normalizationIso Y).hom ≫ (normalization (Ad)).map u ≫ a.hom) ≫ _ = _
    erw [Category.assoc, Category.assoc _ a.hom, a.hom_inv_id_assoc,
      (RelativeTotal.inclusion (Ad)).naturality u, ← Category.assoc, normalizationIso_inc]
    rfl
  refine (RelativeTotal.inclusion_val ((specialModules F).obj E) n _).trans
    ((reduceCochains_val F E n (((modelIso F).hom.app E).f n x)).trans ?_)
  apply congrArg (specializeAt F E ⦋n⦌)
  rw [← Category.assoc] at h
  exact (RelativeTotal.inclusion_val ((relativeModules F).obj E) n _).symm.trans
    ((ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) x).trans
      (taylorModulesIso_hom_apply F E ⦋n⦌ _))

theorem specialize_partial (E : Sm) (i : Fin d)
    (x : AdicCompletion (taylorIdeal N[E,n]) N[E,n]) :
    specializeAt F E ⦋n⦌ (adicPartial (nervePartial F E ⦋n⦌ i) x) =
      derivative F n E i (specializeAt F E ⦋n⦌ x) := by
  let J := taylorIdeal N[E,n]
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J 1 x)
  exact (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one
    (adicPartial_eval (nervePartial F E ⦋n⦌ i) 1 x a ha.symm)).trans
    ((derivative_reduce F n E i a).symm.trans
      (congrArg (derivative F n E i) (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one ha.symm).symm))

theorem reduction_D (E : Sm) (i : Fin d) (x : T[E].X n) :
    ((RelativeTotal.inclusion R).app ((specialModules F).obj E)).f n
      (((reduction F).app E).f n (((normalizedConnection F E).term n).D i x)) =
      derivative F n E i (((RelativeTotal.inclusion R).app ((specialModules F).obj E)).f n
        (((reduction F).app E).f n x)) := by
  rw [reduction_val, reduction_val]
  exact (congrArg (specializeAt F E ⦋n⦌) (normalizedConnection_D F E n i x)).trans
    ((specialize_partial F n E i _).trans (congrArg (derivative F n E i)
      (congrArg (specializeAt F E ⦋n⦌) (RelNormalization.inclusion_apply (taylorModules F E) n x).symm)))


/-- The absolute representative of a normalized Taylor cochain. -/
@[expose] def lift (E : Sm) (x : T[E].X n) : Ω[E,n] :=
  absolute F n E (((RelativeTotal.inclusion R).app ((specialModules F).obj E)).f n
    (((reduction F).app E).f n x))

theorem project_lift (E : Sm) (x : T[E].X n) :
    project n E (lift F n E x) = ((specialToForms F).app E).f n (((reduction F).app E).f n x) :=
  project_normalized F n E _


private theorem restrict_d {B C : Type} [CommRing B] [CommRing C] (b : B →+* C)
    {X : CochainComplex (ModuleCat.{0} B) ℕ} {Y : CochainComplex (ModuleCat.{0} C) ℕ}
    (g : X ⟶ ((ModuleCat.restrictScalars b).mapHomologicalComplex (.up ℕ)).obj Y)
    {Z : CochainComplex (ModuleCat.{0} C) ℕ} (u : Y ⟶ Z) (n : ℕ) (x : X.X n) :
    Z.d n (n+1) (u.f n (g.f n x)) = u.f (n+1) (g.f (n+1) (X.d n (n+1) x)) :=
  (ConcreteCategory.congr_hom (u.comm n (n+1)) (g.f n x)).trans
    (congrArg (u.f (n+1)) (ConcreteCategory.congr_hom (g.comm n (n+1)) x))

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The base-first differential
identity on the actual normalized Taylor complex through its comparison with
the fixed strict model. The operators are those inducing the q-connection. -/
theorem lift_d (E : Sm) (x : T[E].X n) :
    deRhamDifferential (A := ℤ) n (lift F n E x) =
      lift F (n+1) E (T[E].d n (n+1) x) +
        ∑ i, dt F n E i (lift F n E (((normalizedConnection F E).term n).D i x)) := by
  let u := (RelativeTotal.inclusion R).app ((specialModules F).obj E)
  let g := (reduction F).app E
  refine (absolute_d F n E (u.f n (g.f n x))).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (absolute F (n+1) E) (restrict_d (constAug R) (X := T[E]) (Y := K[E]) g u n x)
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (dt F n E i) (congrArg (absolute F n E) (reduction_D F n E i x).symm)

theorem lift_cycle (E : Sm) (x : T[E].X n) (hx : T[E].d n (n+1) x = 0) :
    deRhamDifferential (A := ℤ) n (lift F n E x) =
      ∑ i, dt F n E i (lift F n E (((normalizedConnection F E).term n).D i x)) := by
  have h : lift F (n+1) E 0 = 0 := by
    let u := (RelativeTotal.inclusion R).app ((specialModules F).obj E)
    let g := (reduction F).app E
    exact (congrArg (fun z => absolute F (n+1) E (u.f (n+1) z))
      (map_zero (g.f (n+1)).hom)).trans
      ((congrArg (absolute F (n+1) E) (map_zero (u.f (n+1)).hom)).trans (map_zero _))
  rw [lift_d, hx, h, zero_add]

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
