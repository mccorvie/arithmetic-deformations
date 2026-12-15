module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.RowRefinement
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.FormsSheaf
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.ModuleAcyclic
import Masullo.PartI.Chapter3.EtaleDescent.Affine.InjectiveTotal
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Total
import Masullo.PartI.Chapter3.EtaleDescent.Affine.RowRefinement_Imports
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! Theorem I.3.2.1.4, p. 84. Compare one coefficient row with its additive total. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII.Affine
local notation "upN" => ComplexShape.up ℕ
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
attribute [local instance] cochainProducts ToricPresentation.affineTensorSigns

variable {B : Type} [CommRing B]
local notation "M" => ModuleCat B
local notation "single" => CochainComplex.single₀ M
local notation "Alt" => alternatingCofaceMapComplex M
local notation "Cpx" => CochainComplex M ℕ
local notation "singleRows" => Functor.obj (CosimplicialObject.whiskering M Cpx) single

private def oneRow :
    Alt ⟶ singleRows ⋙ additiveTotal B :=
  ClassicalCech.fromRow (L := Alt)
    (D := singleRows ⋙ alternatingCofaceMapComplex _)
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso single).hom

private theorem oneRow_quasiIso (K : SimplexCategory ⥤ M) :
    QuasiIso (oneRow.app K) := by
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso single
  exact ClassicalCech.fromRow_quasiIso (L := Alt)
    (D := singleRows ⋙ alternatingCofaceMapComplex _) e.hom
    (fun X p => by infer_instance) K

variable (F : Sm ⥤ ModuleCat.{0} B) {U V : SimplicialObject (FormalCoproduct.{0} Aff)}

private theorem single_products : IsIso (onFamiliesComparison F single) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro W
  exact inferInstanceAs (IsIso (piComparison single (fun i => F.obj (W.unop.obj i).unop)))

private def singleComparison (U : SimplicialObject (FormalCoproduct.{0} Aff)) :
    ((singleRows).obj (U.rightOp ⋙ onFamilies F)) ≅ U.rightOp ⋙ onFamilies (F ⋙ single) := by
  have := single_products F
  exact Functor.isoWhiskerLeft U.rightOp (asIso (onFamiliesComparison F single))

private theorem singleComparison_map (g : U ⟶ V) :
    (singleRows).map (Functor.whiskerRight g.rightOp (onFamilies F)) ≫ (singleComparison F U).hom =
      (singleComparison F V).hom ≫ Functor.whiskerRight g.rightOp (onFamilies (F ⋙ single)) := by
  apply NatTrans.ext
  funext a
  exact (onFamiliesComparison F single).naturality (g.app (op a)).op

/-- Paper: Theorem I.3.2.1.4, p. 84. A refinement equivalence on the total
for a single sheaf gives the equivalence on its alternating cochains. -/
theorem alternatingPullback_quasiIso_of_single (g : U ⟶ V)
    (h : QuasiIso (additivePullback (F ⋙ single) g)) :
    QuasiIso (alternatingPullback F g) := by
  let a := Functor.whiskerRight g.rightOp (onFamilies F)
  have h₁ : QuasiIso ((additiveTotal B).map ((singleRows).map a)) := by
    rw [← quasiIso_iff_comp_right _ ((additiveTotal B).map (singleComparison F U).hom),
      ← Functor.map_comp, singleComparison_map, Functor.map_comp]
    apply (quasiIso_iff_comp_left ((additiveTotal B).map (singleComparison F V).hom)
      (additivePullback (F ⋙ single) g)).mpr
    exact h
  have := oneRow_quasiIso (V.rightOp ⋙ onFamilies F)
  have := oneRow_quasiIso (U.rightOp ⋙ onFamilies F)
  change QuasiIso ((Alt).map a)
  rw [← quasiIso_iff_comp_right _ (oneRow.app (U.rightOp ⋙ onFamilies F)), oneRow.naturality]
  exact quasiIso_comp _ ((additiveTotal B).map ((singleRows).map a))


namespace EtaleNerve

local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "forgetZ" => forget₂ ModZ (AddCommGrpCat : Type 1)
variable {Y : smoothSchemes.FullSubcategory}
    {G : Sm ⥤ ModZ}
    {P : Sheaf Y.obj.smallEtaleTopology ModZ}
    (e : (restrictCharts Y ℤ).obj P ≅ chartRings Y ⋙ G)
    (I : InjectiveResolution P)

local notation "ι" => Scheme.AffineEtale.Spec Y.obj
local notation "sZ" => CochainComplex.single₀ ModZ

private def chartSingleMap (T : Y.obj.AffineEtaleᵒᵖ) :
    (G ⋙ sZ).obj ((chartRings Y).obj T) ⟶ (sectionSheaf I.cocomplex).obj.obj ((ι).op.obj T) :=
  (sZ).map (e.inv.app T) ≫ moduleResolutionSectionsMap I ((ι).obj T.unop)

private theorem chartSingleMap_naturality {T W : Y.obj.AffineEtaleᵒᵖ} (g : T ⟶ W) :
    (G ⋙ sZ).map ((chartRings Y).map g) ≫ chartSingleMap e I W =
      chartSingleMap e I T ≫ (sectionSheaf I.cocomplex).obj.map ((ι).op.map g) := by
  unfold chartSingleMap
  have he := congrArg (sZ).map (e.inv.naturality g)
  rw [Functor.map_comp, Functor.map_comp] at he
  erw [Functor.comp_map, ← Category.assoc]
  erw [he, Category.assoc, Category.assoc]
  exact congrArg ((sZ).map (e.inv.app T) ≫ ·)
    (moduleResolutionSectionsMap_naturality I ((ι).map g.unop))

private def singleResolution :
    chartComplex Y (G ⋙ sZ) ⟶
      ((restrictCharts Y ℤ).mapHomologicalComplex upN).obj I.cocomplex where
  f q :=
    { app T := (chartSingleMap e I T).f q
      naturality _ _ g := HomologicalComplex.congr_hom (chartSingleMap_naturality e I g) q }
  comm' i j _ := by
    apply NatTrans.ext
    funext T
    exact (chartSingleMap e I T).comm i j

/-- Paper: Theorem I.3.2.1.4, p. 84. On any one coefficient sheaf whose
positive cohomology vanishes on the affine charts, the map of alternating
cochains of families is a quasi-isomorphism for every refinement. -/
theorem alternatingPullback_quasiIso_of_acyclic (e : (restrictCharts Y ℤ).obj P ≅ chartRings Y ⋙ G)
    {U V : AffineHypercover Y.obj} (g : U.U ⟶ V.U)
    (hg : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation)
    (h : ∀ (T : Y.obj.AffineEtale) (n : ℕ), 0 < n →
      IsZero (Sheaf.H'.{0} ((sheafCompose Y.obj.smallEtaleTopology forgetZ).obj P) n ((ι).obj T))) :
    QuasiIso (alternatingPullback G g) := by
  let I := injectiveResolution P
  apply alternatingPullback_quasiIso_of_single
  refine quasiIso_additivePullback_of_resolution (singleResolution e I) g hg
    (fun q => by infer_instance) ?_
  intro T
  change QuasiIso (chartSingleMap e I T)
  unfold chartSingleMap
  apply (quasiIso_iff_comp_left _ _).mpr
  exact quasiIso_moduleResolutionSectionsMap I ((ι).obj T.unop) (h T.unop)

/-- Paper: Theorem I.3.2.1.4, p. 84. It suffices to verify affine vanishing
one sheaf of ordinary forms at a time. The maps compared here are the actual
pullbacks on products, including for infinite families. -/
theorem deRham_quasiIso_of_forms_acyclic {U V : AffineHypercover Y.obj}
    (g : U.U ⟶ V.U) (hg : Functor.whiskerRight g realizeFamily ≫ V.augmentation = U.augmentation)
    (h : ∀ (q : ℕ) (T : Y.obj.AffineEtale) (n : ℕ), 0 < n →
      IsZero (Sheaf.H'.{0} ((sheafCompose Y.obj.smallEtaleTopology forgetZ).obj
        (etaleFormsSheaf Y q)) n ((ι).obj T))) :
    QuasiIso (additivePullback deRham g) :=
  additivePullback_quasiIso_of_forms deRham g fun q =>
    alternatingPullback_quasiIso_of_acyclic (G := deRham ⋙ HomologicalComplex.eval ModZ upN q)
      (etaleFormsSheafIso Y q) g hg (h q)

end EtaleNerve

end Masullo.ADII.Descent
