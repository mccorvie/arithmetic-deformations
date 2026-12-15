module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.TaylorNatural

/-!
# The affine Taylor comparison as a natural isomorphism

Complete, Proposition I.3.2.1.3, p. 84. We prove the second equivalence of
the displayed formula on underlying complexes over the Habiro ring. Its
map is characterized by compatibility with the comparison of the common
presentations. Identifying the source with cohomology of the site and
comparing multiplicative structures are separate assertions.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNatural

open CategoryTheory _root_.Masullo.ADII.Affine

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "Sm" => smoothRings.FullSubcategory

/-- The two completion maps on the common affine model. -/
@[expose] def completedUnit : uncompleted ⟶ habiroCohomology ⋙ taylorCompletionFunctor :=
  habiroCohomologyUnit ≫ Functor.whiskerLeft habiroCohomology taylorCompletionUnit

/-- Any model of the affine nerve inducing an isomorphism after derived
reduction by h has the same universal arrows to h-complete complexes. -/
theorem unit_bijective_of_reduction {C : Sm ⥤ D} (u : uncompleted ⟶ C)
    (hr : IsIso (Functor.whiskerRight u (derivedReduction H)))
    (A : Sm) (Y : D) (hY : IsDerivedCompleteAt Y H) :
    Function.Bijective (fun g : (C ⋙ taylorCompletionFunctor).obj A ⟶ Y =>
      (u ≫ Functor.whiskerLeft C taylorCompletionUnit).app A ≫ g) := by
  have hi : IsIso ((derivedReduction H).map (u.app A)) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight u (derivedReduction H)) A
  have h₁ := bijective_precomp_of_taylor_reduction hi hY
  have h₂ := taylorCompletionUnit_bijective (C.obj A) hY
  change Function.Bijective (fun g : taylorCompletionFunctor.obj (C.obj A) ⟶ Y =>
    (u.app A ≫ taylorCompletionUnit.app (C.obj A)) ≫ g)
  simp only [Category.assoc]
  exact h₁.comp h₂

/-- The composite of the two units is universal for a derived h-complete target. -/
theorem completedUnit_bijective (A : Sm) (Y : D) (hY : IsDerivedCompleteAt Y H) :
    Function.Bijective (fun g : (habiroCohomology ⋙ taylorCompletionFunctor).obj A ⟶ Y =>
      completedUnit.app A ≫ g) := by
  have hi := isIso_habiroCohomologyUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at hi
  exact unit_bijective_of_reduction habiroCohomologyUnit hi A Y hY

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The natural equivalence of the
derived Taylor completion of affine Habiro cohomology with the normalized
complex restricted to Habiro scalars is uniquely determined on the
uncompleted comparison of common presentations. -/
theorem existsUnique_completedComparison :
    ∃! e : habiroCohomology ⋙ taylorCompletionFunctor ≅ restrictedCochains,
      completedUnit ≫ e.hom = comparison :=
  comparison_iso completedUnit
    (fun A => taylorCompletion_complete (isTaylorCompletion_obj (habiroCohomology.obj A))
      _ (Ideal.mem_span_singleton_self _)) completedUnit_bijective

/-- The affine Taylor comparison, natural for all smooth ℤ-algebras. -/
def completedComparison :
    habiroCohomology ⋙ taylorCompletionFunctor ≅ restrictedCochains :=
  existsUnique_completedComparison.exists.choose

/-- The comparison agrees with the map on presentations after precomposition
with the cyclotomic and Taylor completion units. -/
theorem completedComparison_fac :
    completedUnit ≫ completedComparison.hom = comparison :=
  existsUnique_completedComparison.exists.choose_spec

/-- The same comparison for the strict Milnor complex. Its map is fixed
by the actual natural transformation of cochain complexes. -/
theorem existsUnique_complexComparison :
    let C := habiroCohomologyComplex ⋙ DerivedCategory.Q
    let u := Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q
    ∃! e : C ⋙ taylorCompletionFunctor ≅ restrictedCochains,
      (u ≫ Functor.whiskerLeft C taylorCompletionUnit) ≫ e.hom = comparison := by
  let C := habiroCohomologyComplex ⋙ DerivedCategory.Q
  let u := Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q
  have hi := isIso_habiroCohomologyComplexUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at hi
  exact comparison_iso (u ≫ Functor.whiskerLeft C taylorCompletionUnit)
    (fun A => taylorCompletion_complete (isTaylorCompletion_obj (C.obj A))
      _ (Ideal.mem_span_singleton_self _)) (unit_bijective_of_reduction u hi)

end Masullo.ADII.Hab.TaylorNatural
