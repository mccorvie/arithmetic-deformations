module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Row
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartTests
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Total
import Masullo.PartI.Chapter3.EtaleDescent.Affine.InjectiveTotal
import Masullo.PartI.Chapter3.EtaleDescent.Affine.KernelTotal
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26, via §7.3. Compare a single
coefficient on an affine chart with an injective complex on that
chart's small étale site. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent EtaleNerve
open scoped Simplicial
attribute [local instance] cochainProducts

local notation "upN" => ComplexShape.up ℕ
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "CxZ" => CochainComplex ModZ ℕ
variable {Y : smoothSchemes.FullSubcategory} (U : Y.obj.AffineEtale)
local notation "Z" => Scheme.Spec.obj U.left
local notation "sp" => Scheme.AffineEtale.Spec Z

private def origin : (Z).AffineEtale :=
  Scheme.AffineEtale.mk (𝟙 (Spec U.left.unop))

private def originIso : (chartCompose U).obj (origin U) ≅ U :=
  MorphismProperty.CostructuredArrow.isoMk (Iso.refl U.left) trivial trivial
    (congrArg (· ≫ U.hom) (Scheme.Spec.map_id U.left))

variable (V : AffineHypercover (Scheme.Spec.obj U.left))

private def toOrigin (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (chartFamily V (op p)).obj i ⟶ origin U :=
  MorphismProperty.CostructuredArrow.homMk ((chartTest U V).π p i).left trivial
    ((Category.comp_id _).trans (chartTest_π_spec U V p i))

private theorem toOrigin_comp (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (chartCompose U).map (toOrigin U V p i) ≫ (originIso U).hom = (chartTest U V).π p i := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact Category.comp_id ((chartTest U V).π p i).left

private theorem toOrigin_spec (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (sp).map (toOrigin U V p i) = chartι V (op p) i ≫ levelToBase V p := by
  apply MorphismProperty.Over.Hom.ext
  exact chartTest_π_spec U V p i

variable {B : Type} [CommRing B]
    (K : CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) ℕ)
    (q : ℕ) (J : CochainComplex (Sheaf (Scheme.Spec.obj U.left).smallEtaleTopology
      (ModuleCat.{0} ℤ)) ℕ)
local notation "T" => chartTest U V
local notation "res" => ModuleCat.restrictScalars (algebraMap ℤ B)
local notation "sE" => HomologicalComplex.eval (ModuleCat B : Type 1) upN q ⋙ res ⋙ CochainComplex.single₀ ModZ
local notation "P" => Functor.op (chartCompose U) ⋙ sectionDiagram K
local notation "sD" => Functor.op (sp) ⋙ Functor.obj (sheafToPresheaf _ _) (sectionSheaf J)

private def productIso :
    (T).levels K ⋙ sE ≅ (chartProducts V CxZ).obj ((P) ⋙ sE) :=
  (Stacks.CechPushforward.cosimplicialObjectFunctorCompWhiskeringIso (sE) (charts V)).app (P)

private theorem productIso_π (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (productIso U V K q).hom.app p ≫
      Pi.π (fun j => (sE).obj (evalAt K (((T).U.obj (op p)).obj j))) i =
    (sE).map (Pi.π (fun j => evalAt K (((T).U.obj (op p)).obj j)) i) :=
  piComparison_comp_π _ _ _

private def sliceMap (c : (P) ⋙ (sE) ⟶ sD) :
    (T).levels K ⋙ (sE) ⟶ levelSections J V :=
  (productIso U V K q).hom ≫ (chartProducts V _).map c ≫ (chartEvaluationIso V (sectionSheaf J)).inv

private theorem sliceMap_π (c : (P) ⋙ (sE) ⟶ sD) (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (sliceMap U V K q J c).app p ≫ (sectionSheaf J).obj.map (chartι V (op p) i).op =
      (sE).map (Pi.π (fun j => evalAt K (((T).U.obj (op p)).obj j)) i) ≫
        c.app (op ((chartFamily V (op p)).obj i)) := by
  erw [← chartEvaluationIso_hom_π, sliceMap, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [show ((chartProducts V CxZ).map c).app p =
      Limits.Pi.map (fun j => c.app (op ((chartFamily V (op p)).obj j))) from rfl,
    Pi.map_π, ← Category.assoc, productIso_π]
  rfl

private theorem sliceMap_quasiIso (c : (P) ⋙ (sE) ⟶ sD) (hc : ∀ W, QuasiIso (c.app W))
    (p : SimplexCategory) : QuasiIso ((sliceMap U V K q J c).app p) := by
  have h : QuasiIso (((chartProducts V _).map c).app p) := quasiIso_discrete_limit
    (D := Discrete.functor fun j => ((P) ⋙ sE).obj (op ((chartFamily V (op p)).obj j)))
    (E := Discrete.functor fun j => (sD).obj (op ((chartFamily V (op p)).obj j)))
    (Discrete.natTrans fun j => c.app (op ((chartFamily V (op p)).obj j.as))) (fun _ => hc _)
  exact quasiIso_comp ((productIso U V K q).hom.app p)
    (((chartProducts V _).map c).app p ≫ (chartEvaluationIso V (sectionSheaf J)).inv.app p)
    (hφ' := quasiIso_comp _ _ (hφ := h)
      (hφ' := quasiIso_of_isIso ((chartEvaluationIso V (sectionSheaf J)).inv.app p)))

private def sliceBase (c : (P) ⋙ (sE) ⟶ sD) :
    (sE).obj (evalAt K U) ⟶ baseSections J :=
  (sE).map ((sectionDiagram K).map (originIso U).hom.op) ≫ c.app (op (origin U))

private theorem sliceSquare (c : (P) ⋙ (sE) ⟶ sD) :
    singleAugmentation ((T).augmentation K) q ≫ sliceMap U V K q J c =
      (Functor.const SimplexCategory).map (sliceBase U K q J c) ≫ sectionsAugmentation J V := by
  refine NatTrans.ext (funext fun p => ?_)
  apply (cancel_mono ((chartEvaluationIso V (sectionSheaf J)).hom.app p)).mp
  refine Pi.hom_ext (f := fun j => (sD).obj (op ((chartFamily V (op p)).obj j))) _ _ fun i => ?_
  erw [Category.assoc, chartEvaluationIso_hom_π]
  conv_rhs => erw [Category.assoc, chartEvaluationIso_hom_π]
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, sliceMap_π]
  conv_rhs => erw [Category.assoc]
  let W := (chartFamily V (op p)).obj i
  change (sE).map (((T).augmentation K).app p) ≫ _ =
    sliceBase U K q J c ≫ (sectionSheaf J).obj.map (levelToBase V p).op ≫ _
  erw [← Category.assoc, ← Functor.map_comp, SiteTest.augmentation_π, ← toOrigin_comp,
    ← Functor.map_comp, ← op_comp, ← toOrigin_spec]
  change ((sectionDiagram K) ⋙ sE).map (_ ≫ _).op ≫ c.app (op W) =
    (((sectionDiagram K) ⋙ sE).map (originIso U).hom.op ≫ c.app (op (origin U))) ≫
      (sD).map (toOrigin U V p i).op
  rw [op_comp, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (c.naturality (toOrigin U V p i).op)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. To prove exactness of an augmented row,
it suffices to resolve its values on the affine étale charts over `U` by
sections of a complex of injectives on the small étale site of `U`. -/
theorem quasiIso_chartRow_of_resolution (c : (P) ⋙ (sE) ⟶ sD)
    (hc : ∀ W, QuasiIso (c.app W)) (hj : ∀ n, Injective (J.X n)) :
    QuasiIso (rowAugmentation ((T).augmentation K) q) := by
  apply quasiIso_row_of_total_single
  have hb : QuasiIso (sliceBase U K q J c) := by
    exact quasiIso_comp ((sE).map ((sectionDiagram K).map (originIso U).hom.op))
      (c.app (op (origin U))) (hφ' := hc _)
  exact (totalAugmentation_quasiIso_iff_of_square _ _ _ _ (sliceSquare U V K q J c)
    hb (sliceMap_quasiIso U V K q J c hc)).mpr (quasiIso_injective_total J V hj)

end Masullo.ADII.Scholze.Projectivity
