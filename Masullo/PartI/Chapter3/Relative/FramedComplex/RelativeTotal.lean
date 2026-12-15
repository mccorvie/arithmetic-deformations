module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Linear
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.CompletedBase
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalars
import StacksFrontier.Homology.DerivedComplete.PrincipalRecurrence

/-! Complete, Part I, Chapter 3.

ADII v1 Theorem 9.3.1, pp. 26–27. Complete (I.3.5.4.2) and (I.3.5.5.1),
pp. 106–107. Affine relative totalization and completion, at the level
of complexes of modules. The two limits are computed in D(ℋ). -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Limits Pretriangulated Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "L" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro) ⋙
  DerivedCategory.Q)

/-- Paper: Complete (I.3.5.5.1), p. 107. A strict nonnegative representative
over R⟦h⟧, functorial on the entire affine category. -/
@[expose] def relativeComplex : Sm ⥤ CochainComplex (ModuleCat.{0} (A)) ℕ :=
  linearize (strict F) (strictScalars F)

/-- The underlying Habiro complex is the normalization of the expanded nerve. -/
def restrictionIso :
    relativeComplex F ⋙ (ModuleCat.restrictScalars (ground R)).mapHomologicalComplex (.up ℕ) ≅
      strict F :=
  linearizeIso (strict F) (strictScalars F) (ground R) (strictScalars_ground F)

/-- The R⟦h⟧-linear structure realizes the compatible lifts on the base nerve. -/
theorem restrictionIso_smul (E : Sm) (n : ℕ) (r : A) (x : ((relativeComplex F).obj E).X n) :
    ((restrictionIso F).hom.app E).f n (r • x) =
      ((strictScalars F r).asHom.app E).f n (((restrictionIso F).hom.app E).f n x) :=
  linearizeIso_smul (strict F) (strictScalars F) (ground R) (strictScalars_ground F) E n r x

/-- Restrict the representative to ℋ and pass to the derived category. -/
@[expose] def underlying : Sm ⥤ D :=
  (relativeComplex F ⋙
    (ModuleCat.restrictScalars (ground R)).mapHomologicalComplex (.up ℕ)) ⋙ L

/-- Restriction followed by extension by zero and localization. -/
@[expose] def underlyingIso : underlying F ≅ model F :=
  Functor.isoWhiskerRight (restrictionIso F) (L)

/-- The canonical comparison with the two successive derived completions. -/
def relativeIso : taylor F ≅ underlying F :=
  (model_comparison F).exists.choose ≪≫ (underlyingIso F).symm

/-- The unit into the strict complex is the actual expansion on cochains. -/
@[expose] def relativeUnit : total F ⟶ underlying F :=
  modelUnit F ≫ (underlyingIso F).inv

theorem relativeIso_fac :
    (cyclotomicUnit F ≫ taylorUnit F) ≫ (relativeIso F).hom = relativeUnit F := by
  rw [relativeIso, Iso.trans_hom, ← Category.assoc, (model_comparison F).exists.choose_spec]
  rfl

/-- The direct comparison induces the same map on the original totalization. -/
theorem direct_relative_fac :
    directUnit F ≫ (comparison F ≪≫ relativeIso F).hom = relativeUnit F := by
  rw [Iso.trans_hom, ← Category.assoc, comparison_fac, relativeIso_fac]

/-- Paper: Complete (I.3.5.4.2) and (I.3.5.5.1), pp. 106–107.
The strict cyclotomic and relative complexes realize the two displayed
Milnor limits. The latter also realizes the direct Taylor limit. -/
theorem relative_limits (E : Sm) :
    IsDerivedLimit (derivedQuotientTower ((total F).obj E) a a_dvd_succ)
      (DerivedCategory.Q.obj ((crystallineComplex F).obj E)) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj
      (DerivedCategory.Q.obj ((crystallineComplex F).obj E))) ((underlying F).obj E) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E))
      ((underlying F).obj E) := by
  exact ⟨crystallineComplex_limit F E,
    transportLimit (Iso.refl _) ((underlyingIso F).app E) (model_limits F E).2.2,
    transportLimit (Iso.refl _) ((relativeIso F).symm.app E) (direct_polynomial_limit F E)⟩

/-- The actual expansion is invertible on the full diagram of derived
reductions, including precision zero and all transition morphisms. -/
theorem relativeUnit_towers :
    IsIso (Functor.whiskerRight (relativeUnit F)
      (tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))) ∧
    IsIso (Functor.whiskerRight (relativeUnit F) (tensorTower polynomialTower)) := by
  rw [relativeUnit, Functor.whiskerRight_comp, Functor.whiskerRight_comp]
  have := (modelUnit_tower F)
  have : IsIso (Functor.whiskerRight (modelUnit F)
      (tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    exact fun E => taylor_map_iso (modelUnit_mod_h F E)
  constructor <;> infer_instance

/-- The R⟦h⟧ action on the derived image of the expanded nerve. -/
@[expose] def modelScalars : (A) →+* CategoryTheory.End (model F) :=
  (push (strict F) (L)).comp (strictScalars F)

theorem modelUnit_base_linear (r : (baseSystem d).limit) :
    (totalScalars F r).asHom ≫ modelUnit F =
      modelUnit F ≫ (modelScalars F (baseTaylor F r)).asHom := by
  have he := congrArg (fun f => Functor.whiskerRight f (L)) (strictUnit_base_linear F r)
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp] at he
  exact he

/-- On the second derived limit the completed polynomial action is identified
with the restriction of the R⟦h⟧ action on the strict representative. -/
theorem relativeIso_base_linear (r : (baseSystem d).limit) :
    (taylorScalars F r).asHom ≫ (relativeIso F).hom ≫
        (underlyingIso F).hom =
      ((relativeIso F).hom ≫ (underlyingIso F).hom) ≫
        (modelScalars F (baseTaylor F r)).asHom := by
  have he : (cyclotomicUnit F ≫ taylorUnit F) ≫ (relativeIso F).hom ≫
      (underlyingIso F).hom = modelUnit F := by
    rw [← Category.assoc, relativeIso_fac, relativeUnit, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  apply (taylorCyclotomicUnit_bijective_diagram (total F) (Y := model F)
    (model_complete F)).injective
  change (cyclotomicUnit F ≫ taylorUnit F) ≫ _ =
    (cyclotomicUnit F ≫ taylorUnit F) ≫ _
  have hu : (cyclotomicUnit F ≫ taylorUnit F) ≫
      (taylorScalars F r).asHom =
      (totalScalars F r).asHom ≫ cyclotomicUnit F ≫ taylorUnit F := by
    rw [Category.assoc, ← taylorUnit_linear, ← Category.assoc, ← cyclotomicUnit_linear,
      Category.assoc]
  rw [← Category.assoc, hu, Category.assoc, he, modelUnit_base_linear,
    ← Category.assoc (cyclotomicUnit F ≫ taylorUnit F), he]

theorem modelUnit_linear (p : P[d]) :
    (totalScalars F ((baseSystem d).of p)).asHom ≫ modelUnit F =
      modelUnit F ≫ (modelScalars F (algebraMap (RQ) (A) (F.liftMap p))).asHom := by
  simpa only [baseTaylor_of] using modelUnit_base_linear F ((baseSystem d).of p)

/-- In particular the original polynomial action agrees under the comparison. -/
theorem relativeIso_linear (p : P[d]) :
    (taylorScalars F ((baseSystem d).of p)).asHom ≫ (relativeIso F).hom ≫
        (underlyingIso F).hom =
      ((relativeIso F).hom ≫ (underlyingIso F).hom) ≫
        (modelScalars F (algebraMap (RQ) (A) (F.liftMap p))).asHom := by
  simpa only [baseTaylor_of] using relativeIso_base_linear F ((baseSystem d).of p)

/-- The cyclotomic unit on strict representatives is induced by the
chain map into the Milnor complex. -/
@[expose] def firstUnit : total F ⟶ crystallineComplex F ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (Functor.whiskerLeft (complex F)
    cyclotomicCompletionComplexUnit) DerivedCategory.Q

/-- The second unit on the derived images of the strict representatives. -/
def secondUnit : crystallineComplex F ⋙ DerivedCategory.Q ⟶ underlying F :=
  (crystallineComplex_comparison F).exists.choose.inv ≫ taylorUnit F ≫ (relativeIso F).hom

/-- Factoring the actual expansion through the first Milnor limit. -/
theorem units_fac : firstUnit F ≫ secondUnit F = relativeUnit F := by
  rw [firstUnit, ← (crystallineComplex_comparison F).exists.choose_spec, secondUnit,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, relativeIso_fac]

/-- The map into the strict Milnor complex induces an equivalence on
the full aᵣ diagram. -/
theorem firstUnit_tower :
    IsIso (Functor.whiskerRight (firstUnit F) (tensorTower (quotientTower a a_dvd_succ))) := by
  rw [firstUnit, ← (crystallineComplex_comparison F).exists.choose_spec,
    Functor.whiskerRight_comp]
  have := cyclotomicUnit_tower F
  infer_instance

/-- Both units on the strict representatives are equivalences after
derived reduction to the tower of polynomial Taylor coefficients. -/
theorem units_polynomial_towers :
    IsIso (Functor.whiskerRight (firstUnit F) (tensorTower polynomialTower)) ∧
    IsIso (Functor.whiskerRight (secondUnit F) (tensorTower polynomialTower)) := by
  have := (cyclotomicUnit_taylor_towers F).2
  have := (taylorUnit_taylor_towers F).2
  rw [firstUnit, ← (crystallineComplex_comparison F).exists.choose_spec, secondUnit,
    Functor.whiskerRight_comp, Functor.whiskerRight_comp, Functor.whiskerRight_comp]
  constructor <;> infer_instance

/-- The two finite comparisons compose to the one induced by expansion,
as maps of diagrams in the algebra and in the precision. -/
theorem units_tower_fac :
    Functor.whiskerRight (firstUnit F) (tensorTower polynomialTower) ≫
        Functor.whiskerRight (secondUnit F) (tensorTower polynomialTower) =
      Functor.whiskerRight (relativeUnit F) (tensorTower polynomialTower) := by
  rw [← Functor.whiskerRight_comp, units_fac]

section
open HomologicalComplex DerivedCompleteRecurrence

local notation "U" => ModuleCat.restrictScalars (ground R)
local notation "emb" => ComplexShape.embeddingUpNat

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The affine additive construction
as a functor with values in the derived category over R⟦h⟧. -/
@[expose] def relativeDerived : Sm ⥤ DerivedCategory (ModuleCat.{0} (A)) :=
  (relativeComplex F ⋙ (emb).extendFunctor _) ⋙ DerivedCategory.Q

/-- Derived restriction along the Taylor map agrees naturally with
restriction of the strict nonnegative model. -/
def restrictDerivedIso :
    relativeDerived F ⋙ (U).mapDerivedCategory ≅ underlying F :=
  let X := relativeComplex F
  let e : (X ⋙ (emb).extendFunctor _) ⋙ (U).mapHomologicalComplex (.up ℤ) ≅
      (X ⋙ (U).mapHomologicalComplex (.up ℕ)) ⋙ (emb).extendFunctor _ :=
    NatIso.ofComponents (fun E => (mapHomologicalComplexExtendIso (U) (X.obj E) (emb)).symm)
      (fun f => mapHomologicalComplexExtendIso_inv_naturality (U) _ (X.map f) (emb))
  Functor.isoWhiskerLeft (X ⋙ (emb).extendFunctor _) (U).mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight e DerivedCategory.Q

/-- The relative complex is derived h-complete over R⟦h⟧ itself. -/
theorem relative_complete (E : Sm) :
    IsDerivedComplete (Ideal.span {algebraMap S (A) h}) ((relativeDerived F).obj E) := by
  let X := (relativeDerived F).obj E
  have hr : IsDerivedCompleteAt ((U).mapDerivedCategory.obj X) H :=
    (isDerivedCompleteAt_iff_of_iso
      ((restrictDerivedIso F).app E ≪≫ (underlyingIso F).app E) H).mpr (model_complete F E)
  have ht : IsDerivedCompleteAt X (ground R H) :=
    (isIso_oneSubSmulShift_derived_restrictScalars_iff Habiro (A) (ground R) X H).mp hr
  rw [ground_of, ← IsScalarTower.algebraMap_apply] at ht
  obtain ⟨J, _, hJ⟩ := exists_isRadical_ideal_isDerivedCompleteAt (A) X
  have hs : Ideal.span {algebraMap S (A) h} ≤ J :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((hJ _).mpr ht))
  exact fun x hx => (hJ x).mp (hs hx)

/-- Both Taylor formulas hold after derived restriction of the R⟦h⟧ complex. -/
theorem relativeDerived_limits (E : Sm) :
    IsDerivedLimit ((tensorTower polynomialTower).obj ((crystalline F).obj E))
      ((U).mapDerivedCategory.obj ((relativeDerived F).obj E)) ∧
    IsDerivedLimit ((tensorTower polynomialTower).obj ((total F).obj E))
      ((U).mapDerivedCategory.obj ((relativeDerived F).obj E)) := by
  let e := (restrictDerivedIso F).app E ≪≫ (relativeIso F).symm.app E
  exact ⟨transportLimit (Iso.refl _) e (taylor_limit F E),
    transportLimit (Iso.refl _) e (direct_polynomial_limit F E)⟩

end

end Masullo.ADII.Scholze.RelativeTotal
