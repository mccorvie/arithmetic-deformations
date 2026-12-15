module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Multiplication
import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageComparison
import Masullo.PartI.Chapter1.TaylorModel.DeRham.FlatSlots
import Masullo.PartI.Chapter1.TaylorModel.DeRham.ColumnComparison
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Imports
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Cochains
import Masullo.PartI.Chapter1.TaylorModel.DeRham.RowMaps
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Total

/-! Taylor model for §I.1.7.2. The multiplication homotopy and the natural classical comparison.

The starting point is the Taylor-completed cosimplicial complex over Ŝ.
The proof constructs a natural comparison with the de Rham complex for
smooth ℤ-algebras. The change of coefficients from the Habiro ring in
Proposition I.1.7.2.1 requires an additional comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits SimplexCategory
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory

section

open ClassicalCech
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
local notation "rowZero" => Functor.mapHomologicalComplex (CochainComplex.single₀ (ModuleCat ℤ)) upN

private def forms (A : SmoothZ) (q : ℕ) : ModuleCat.{0} A.obj :=
  ModuleCat.of A.obj (⋀[A.obj]^q (KaehlerDifferential ℤ A.obj))

private def formPull {A B : SmoothZ} (f : A ⟶ B) (q : ℕ) :
    forms A q →ₛₗ[f.hom.hom] forms B q where
  toFun := (deRhamMap f).f q
  map_add' := map_add _
  map_smul' a x := map_smulₛₗ (ClassicalCech.Vertical.formPull f q) a x

/-- Paper: Proposition I.1.7.2.1, p. 50. W in fixed form degree, functorial
in all smooth algebras, normalized in the old copies. -/
private def formRows (q : ℕ) : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj A := rowComplex A (forms A q)
  map f := rowComplexMap f (formPull f q)
  map_id A := by
    apply rowComplexMap_id
    intro x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (deRhamMap_id A) q) x
  map_comp f g := by
    apply rowComplexMap_comp
    intro x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (deRhamMap_comp f g) q) x

/-- The inclusion of forms into the rows is strictly natural in A. -/
private def formAugmentation (q : ℕ) :
    deRham ⋙ HomologicalComplex.eval (ModuleCat ℤ) upN q ⋙ CochainComplex.single₀ _ ⟶ formRows q where
  app A := rowAugmentation A (forms A q)
  naturality _ _ f := rowAugmentation_naturality f (formPull f q) ((deRhamMap f).f q) (fun _ => rfl)

private theorem formAugmentation_quasiIso (q : ℕ) (A : SmoothZ) :
    QuasiIso ((formAugmentation q).app A) :=
  rowAugmentation_quasiIso A (forms A q)

-- One stage per algebra suffices. The selected stages need not form a functor.
private theorem quasiIso_comparison_of_stage (A : SmoothZ) (V : generatingSets A.obj)
    (hι : QuasiIso (normalizeMap (colimit.ι (stages A) V)))
    (hV : QuasiIso (descend (stageEvaluation A V))) : QuasiIso (comparison.app A) := by
  have hstage := quasiIso_reducedStage A V hι
  rw [← comparison_stage A V] at hV
  exact (quasiIso_iff_comp_left
    (((ModuleCat.extendScalars completedBaseAug).mapHomologicalComplex upN).map
      (normalizeMap (colimit.ι (stages A) V))) (comparison.app A)).mp hV

/-- Paper: Proposition I.1.7.2.1, p. 50. Given the partial differential on
the normalized rows, it suffices to compare one finite stage at each algebra
and to check the column augmentation in each horizontal degree. The row
quasi-isomorphisms follow from the first-to-last fold. -/
private theorem reduction_as_diagrams_of_classical
    (hstage : ∀ A : SmoothZ, ∃ V : generatingSets A.obj,
      QuasiIso (normalizeMap (colimit.ι (stages A) V)) ∧
      QuasiIso (descend (stageEvaluation A V)))
    (d : VerticalDifferential deRham formRows formAugmentation)
    (u : integral ⋙ rowZero ⟶ d.bicomplex)
    (hu : ∀ A p, QuasiIso ((u.app A).f p)) :
    ∃ (W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : reduced ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)) := by
  refine ⟨d.bicomplex ⋙ HomologicalComplex₂.totalFunctor (ModuleCat ℤ) upN upN upN,
    comparison ≫ fromRow u, fromColumn (D := d.bicomplex) d.augmentation, fun A => ?_,
    d.quasiIso formAugmentation_quasiIso⟩
  obtain ⟨V, hι, hV⟩ := hstage A
  have hcomp := quasiIso_comparison_of_stage A V hι hV
  have hrow := fromRow_quasiIso u hu A
  exact quasiIso_comp (comparison.app A) ((fromRow u).app A)

end

open ClassicalCech in
/-- Paper: Proposition I.1.7.2.1, p. 50. The classical comparison can be chosen
as a single zigzag of natural cochain maps on the whole category, each a
quasi-isomorphism at every object. Restriction therefore works on arbitrary diagrams. -/
theorem reduction_as_diagrams :
    ∃ (W : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : reduced ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)) :=
  reduction_as_diagrams_of_classical stage_comparisons flatSlotConnections.vertical
    (flatSlotConnections.oldInclude slotConnection_oldSlot)
    (fun A p => flatSlotConnections.oldInclude_quasiIso slotConnection_oldSlot A p
      (Column.fullInclude_quasiIso A p))

end Masullo.ADII.Affine
