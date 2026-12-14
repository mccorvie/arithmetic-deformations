module

public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothTests
public import Masullo.ArithmeticDeformations.II.Sec7g_TestExact
import Masullo.ArithmeticDeformations.II.Sec7g_DiagonalTotal

/-!
# Additive descent on the smooth affine site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956, especially
947 and 955). Evaluation on the small model of smooth affines recovers the
affine cochain diagram. The inverse counit compares the two products of
complexes, naturally for all simplex operators and compatibly with the
augmentations. Totalization therefore transports affine descent to the site.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite Masullo.ADII.Affine

local notation "Sm" => smoothRings.FullSubcategory
attribute [local instance] cochainProducts

variable {B : Type} [CommRing B] (F : Sm ⥤ CochainComplex (ModuleCat.{0} B) ℕ)

/-- Paper: Theorem 7.3.1, p. 16. The presheaf complex on the affine basis
of the big smooth site given by a functor on smooth ℤ-algebras. -/
@[expose] def presheafComplex : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} B) ℕ where
  X n := equiv.leftOp.functor ⋙ F ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft equiv.leftOp.functor
    (Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j))
  shape i j hij := by
    apply NatTrans.ext
    funext X
    exact (F.obj (equiv.leftOp.functor.obj X)).shape i j hij
  d_comp_d' i j k _ _ := by
    apply NatTrans.ext
    funext X
    exact (F.obj (equiv.leftOp.functor.obj X)).d_comp_d i j k

/-- Sections on a chart are the coefficient complex of its representing ring. -/
theorem evalAt_presheafComplex (X : C) :
    evalAt (presheafComplex F) X = F.obj (equiv.functor.obj X).unop := rfl

/-- Restriction is the cochain map induced by the corresponding ring map. -/
theorem restrictAlong_presheafComplex {X Y : C} (f : Y ⟶ X) :
    restrictAlong (presheafComplex F) f = F.map (equiv.leftOp.functor.map f.op) := rfl

/-- The section diagram recovers the original composite functor. -/
theorem sectionDiagram_presheafComplex :
    sectionDiagram (presheafComplex F) = equiv.leftOp.functor ⋙ F := rfl

/-- Taking products of the inverse counit on coefficients identifies the
two section functors naturally for all maps of affine families. -/
def chartFamiliesIso :
    onFamilies F ≅ chartFamilies.op ⋙
      (FormalCoproduct.evalOp C _).obj (sectionDiagram (presheafComplex F)) :=
  (FormalCoproduct.evalOp Smᵒᵖ (CochainComplex (ModuleCat.{0} B) ℕ)).mapIso
    (Functor.isoWhiskerLeft (opOpEquivalence Sm).functor
      (Functor.isoWhiskerRight equiv.leftOp.counitIso.symm F))

variable {A : C} (V : AffineHypercover (U.obj A))

/-- Restrict the product comparison to the whole cosimplicial diagram. -/
@[expose] def testLevelsIso : V.U.rightOp ⋙ onFamilies F ≅ (test V).levels (presheafComplex F) :=
  Functor.isoWhiskerLeft V.U.rightOp (chartFamiliesIso F)

/-- The comparison at each factor is induced by the inverse counit. -/
theorem testLevelsIso_hom_π (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (testLevelsIso F V).hom.app p ≫
      Pi.π (fun j => evalAt (presheafComplex F) (((test V).U.obj (op p)).obj j)) i =
        Pi.π (fun j => F.obj ((V.U.obj (op p)).obj j).unop) i ≫
          F.map (equiv.leftOp.counitIso.inv.app ((V.U.obj (op p)).obj i).unop) :=
  Pi.map_π (fun j => F.map (equiv.leftOp.counitIso.inv.app ((V.U.obj (op p)).obj j).unop)) i

/-- The product comparison sends the affine augmentation to the canonical
augmentation by restrictions along the projections of the test. -/
theorem augmentFamilies_test :
    augmentFamilies F (equiv.functor.obj A).unop V ≫ (testLevelsIso F V).hom =
      (test V).augmentation (presheafComplex F) := by
  refine (test V).eq_augmentation (presheafComplex F) _ fun p i => ?_
  erw [NatTrans.comp_app, Category.assoc, testLevelsIso_hom_π]
  exact augmentFamilies_test_π V F p i

/-- The edge map to the total complex of chart sections is the affine edge
map followed by the totalization of the product comparison. -/
theorem totalAugmentation_test :
    totalAugmentation (augmentFamilies F (equiv.functor.obj A).unop V) ≫
        (additiveTotal B).map (testLevelsIso F V).hom =
      totalAugmentation ((test V).augmentation (presheafComplex F)) := by
  refine (totalAugmentation_naturality _ _ (𝟙 _) _ ?_).trans (Category.id_comp _)
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact augmentFamilies_test F V

/-- The two total augmentations detect the same quasi-isomorphism condition. -/
theorem quasiIso_totalAugmentation_test_iff :
    QuasiIso (totalAugmentation ((test V).augmentation (presheafComplex F))) ↔
      QuasiIso (totalAugmentation (augmentFamilies F (equiv.functor.obj A).unop V)) := by
  rw [← totalAugmentation_test]
  exact quasiIso_iff_comp_right _ ((additiveTotal B).map (testLevelsIso F V).hom)

/-- Paper: Theorem 7.3.1, p. 16. The augmentation by restrictions on the
chosen charts is a quasi-isomorphism after additive totalization. -/
theorem quasiIso_totalAugmentation_test_cochains :
    QuasiIso (totalAugmentation ((test V).augmentation (presheafComplex cochains))) :=
  (quasiIso_totalAugmentation_test_iff cochains V).mpr
    (affine_additive_descent (equiv.functor.obj A).unop V)

/-- Paper: Theorem 7.3.1, p. 16. The cochain presheaf on the smooth
affine site satisfies every test coming from an affine étale hypercover. -/
theorem test_satisfies_cochains : (test V).Satisfies (presheafComplex cochains) :=
  ((test V).satisfies_iff _).mpr (quasiIso_totalAugmentation_test_cochains V)

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

/-- A second complex satisfying the affine hypercover tests has common
refinements with the cochains as required by `quasiIso_of_common_tests`. -/
theorem common_tests_cochains {L : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} Sh) ℕ}
    (hL : ∀ (X : C) (W : AffineHypercover (U.obj X)), (test W).Satisfies L)
    (X : C) (S : Sieve X) (hS : S ∈ etaleTopology X) :
    ∃ T : SiteTest X, T.Refines S ∧ T.Satisfies (presheafComplex cochains) ∧ T.Satisfies L := by
  obtain ⟨W, hW⟩ := exists_test_refines hS
  exact ⟨test W, hW, test_satisfies_cochains W, hL X W⟩

end Masullo.ADII.Descent.SmallCharts
