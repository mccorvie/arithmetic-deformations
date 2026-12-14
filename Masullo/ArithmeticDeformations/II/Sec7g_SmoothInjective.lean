module

public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSums
public import Masullo.ArithmeticDeformations.II.Sec7g_SmoothSatisfies
import Masullo.ArithmeticDeformations.II.Sec7g_SmoothInjective_Imports

/-!
# Injective coefficients on the smooth affine site

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956,
especially 947, 951 and 955). Sheafification identifies the Hom complex
of the free abelian sheaf nerve with alternating restricted sections.
Restriction to the summands yields the product formula over any scheme.
On a chart, Yoneda identifies the augmentation with the test projections.
Applying this calculation in each coefficient degree gives the injective
resolution of the affine cochains on the big smooth site.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.SmallCharts

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII.Affine
open CategoryTheory.SimplicialObject.Augmented AffineBar.Representables
open scoped Simplicial

local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)
local notation "upN" => ComplexShape.up ℕ

section Restricted

variable (I : Sheaf etaleTopology Ab₀)

/-- The sheafification adjunction identifies Hom from the free sheaf
on a restricted representable with restricted sections. -/
private def freeSectionsIso (Y : Scheme.{0}) :
    (preadditiveYoneda.obj I).obj
      (op ((Presheaf.freeAbelianSheaf etaleTopology).obj
        ((Presheaf.restrictedYoneda U).obj Y))) ≅
      (restrictedSections U I.obj).obj (op Y) :=
  ((sheafificationAdjunction etaleTopology Ab₀).homAddEquiv
    ((Presheaf.restrictedYoneda U).obj Y ⋙ AddCommGrpCat.free) I).toAddCommGrpIso

private theorem freeSectionsIso_naturality {Y Z : Scheme.{0}} (g : Y ⟶ Z) :
    (preadditiveYoneda.obj I).map
        ((Presheaf.freeAbelianSheaf etaleTopology).map
          ((Presheaf.restrictedYoneda U).map g)).op ≫ (freeSectionsIso I Y).hom =
      (freeSectionsIso I Z).hom ≫ (restrictedSections U I.obj).map g.op := by
  apply ConcreteCategory.hom_ext
  intro f
  exact (sheafificationAdjunction etaleTopology Ab₀).homEquiv_naturality_left
    (Functor.whiskerRight ((Presheaf.restrictedYoneda U).map g) AddCommGrpCat.free) f

variable {X : Scheme.{0}} (V : AffineHypercover X)

/-- Precomposition with the face differential becomes the alternating
sum of pullbacks, with the same signs. -/
private theorem freeSectionsIso_d (n : ℕ) :
    (freeSectionsIso I (realizeFamily.obj (V.U.obj (op ⦋n⦌)))).hom ≫
        ((alternatingCofaceMapComplex _).obj
          ((V.U ⋙ realizeFamily).rightOp ⋙ restrictedSections U I.obj)).d n (n + 1) =
      ((freeAbelianSheafHomCx etaleTopology (augmented V)).obj I).d n (n + 1) ≫
        (freeSectionsIso I (realizeFamily.obj (V.U.obj (op ⦋n + 1⦌)))).hom := by
  rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d, freeAbelianSheafHomCx_obj_d]
  simp only [SimplicialObject.freeAbelianSheafComplexFunctor, Functor.comp_obj,
    alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD,
    AlternatingCofaceMapComplex.objD, op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
  erw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  exact congrArg (fun f => (-1 : ℤ) ^ i.val • f)
    (freeSectionsIso_naturality I (SimplicialObject.δ (V.U ⋙ realizeFamily) i)).symm

private def restrictedCochainsIso :
    (freeAbelianSheafHomCx etaleTopology (augmented V)).obj I ≅
      (alternatingCofaceMapComplex _).obj
        ((V.U ⋙ realizeFamily).rightOp ⋙ restrictedSections U I.obj) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => freeSectionsIso I (realizeFamily.obj (V.U.obj (op ⦋n⦌))))
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      exact freeSectionsIso_d I V i)

/-- Paper: Theorem 7.3.1, p. 16. The augmentation into alternating
restricted sections on the entire schemes of the hypercover. -/
def restrictedSectionsAugmentation :
    (CochainComplex.single₀ _).obj ((restrictedSections U I.obj).obj (op X)) ⟶
      (alternatingCofaceMapComplex _).obj
        ((V.U ⋙ realizeFamily).rightOp ⋙ restrictedSections U I.obj) :=
  (CochainComplex.single₀ _).map (freeSectionsIso I X).inv ≫
    freeAbelianSheafEpsNat etaleTopology (augmented V) I ≫ (restrictedCochainsIso I V).hom

private theorem eps_restriction :
    (freeAbelianSheafEpsNat etaleTopology (augmented V) I).f 0 ≫
        (restrictedCochainsIso I V).hom.f 0 =
      (freeSectionsIso I X).hom ≫
        (restrictedSections U I.obj).map (V.augmentation.app (op ⦋0⦌)).op := by
  rw [freeAbelianSheafEpsNat, HomologicalComplex.mkHomFromSingle_f,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom, Category.id_comp]
  exact freeSectionsIso_naturality I (V.augmentation.app (op ⦋0⦌))

/-- The map in degree zero is pullback by the structure map of the zeroth level. -/
theorem restrictedSectionsAugmentation_f_zero :
    (restrictedSectionsAugmentation I V).f 0 =
      (restrictedSections U I.obj).map (V.augmentation.app (op ⦋0⦌)).op := by
  erw [restrictedSectionsAugmentation, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero, eps_restriction, Iso.inv_hom_id_assoc]

/-- Paper: Theorem 7.3.1, p. 16. Injective abelian sheaves compute
restricted sections over an arbitrary scheme from its realized levels. -/
theorem quasiIso_restrictedSectionsAugmentation [Injective I] :
    QuasiIso (restrictedSectionsAugmentation I V) := by
  erw [restrictedSectionsAugmentation, quasiIso_iff_comp_left, quasiIso_iff_comp_right]
  exact SmallCharts.quasiIso_freeAbelianSheafEpsNat V I

/-- Paper: Theorem 7.3.1, p. 16. The augmentation into alternating
cochains of the products of restricted sections on affine components. -/
def restrictedSectionsFamilyAugmentation :
    (CochainComplex.single₀ _).obj ((restrictedSections U I.obj).obj (op X)) ⟶
      (alternatingCofaceMapComplex _).obj
        (V.U.rightOp ⋙ onFamilies ((spec).rightOp ⋙ restrictedSections U I.obj)) :=
  restrictedSectionsAugmentation I V ≫
    (alternatingCofaceMapComplex _).map
      (Functor.whiskerLeft V.U.rightOp (restrictedSectionsOnFamiliesIso I).hom)

/-- Restrict first to the zeroth level and then to all its components. -/
theorem restrictedSectionsFamilyAugmentation_f_zero :
    (restrictedSectionsFamilyAugmentation I V).f 0 =
      (restrictedSections U I.obj).map (V.augmentation.app (op ⦋0⦌)).op ≫
        (restrictedSectionsFamilyIso I (V.U.obj (op ⦋0⦌))).hom := by
  rw [restrictedSectionsFamilyAugmentation, HomologicalComplex.comp_f,
    restrictedSectionsAugmentation_f_zero]
  exact congrArg ((restrictedSections U I.obj).map (V.augmentation.app (op ⦋0⦌)).op ≫ ·)
    (congrArg Iso.hom (restrictedSectionsOnFamiliesIso_app I (V.U.obj (op ⦋0⦌))))

/-- The coordinate at a vertex is restriction along its map to the base. -/
theorem restrictedSectionsFamilyAugmentation_f_zero_π (i : (V.U.obj (op ⦋0⦌)).I) :
    (restrictedSectionsFamilyAugmentation I V).f 0 ≫
        Pi.π (fun j => (restrictedSections U I.obj).obj
          (op ((spec).obj ((V.U.obj (op ⦋0⦌)).obj j)))) i =
      (restrictedSections U I.obj).map
        (Sigma.ι (fun j => (spec).obj ((V.U.obj (op ⦋0⦌)).obj j)) i ≫
          V.augmentation.app (op ⦋0⦌)).op := by
  let P := V.U.obj (op ⦋0⦌)
  let f := (restrictedSections U I.obj).map (V.augmentation.app (op ⦋0⦌)).op
  rw [restrictedSectionsFamilyAugmentation_f_zero]
  exact (Category.assoc f (restrictedSectionsFamilyIso I P).hom (Pi.π _ i)).trans
    ((congrArg (f ≫ ·) (restrictedSectionsFamilyIso_hom_π I P i)).trans
      ((restrictedSections U I.obj).map_comp (V.augmentation.app (op ⦋0⦌)).op
        (Sigma.ι (fun j => (spec).obj (P.obj j)) i).op).symm)

/-- Paper: Theorem 7.3.1, p. 16. For every affine étale hypercover of
any scheme and every injective abelian sheaf on smooth charts, the
canonical map to alternating cochains of component sections is a
quasi-isomorphism. -/
theorem quasiIso_restrictedSectionsFamilyAugmentation [Injective I] :
    QuasiIso (restrictedSectionsFamilyAugmentation I V) := by
  rw [restrictedSectionsFamilyAugmentation, quasiIso_iff_comp_right]
  exact quasiIso_restrictedSectionsAugmentation I V

end Restricted

section Charts

variable (I : Sheaf etaleTopology Ab₀) {X : C} (V : AffineHypercover (U.obj X))

private theorem chart_pullback_comp {Y : C} {Z : Scheme.{0}} (f : U.obj Y ⟶ Z)
    (g : Z ⟶ U.obj X) (p : Y ⟶ X) (e : f ≫ g = U.map p) :
    (restrictedSections U I.obj).map g.op ≫ (restrictedSections U I.obj).map f.op ≫
        (restrictedSectionsChartIso I.obj).hom.app (op Y) =
      (restrictedSectionsChartIso I.obj).hom.app (op X) ≫ I.obj.map p.op := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, e]
  exact (restrictedSectionsChartIso I.obj).hom.naturality p.op

/-- Restricting a section to a component and evaluating on its chosen
chart agrees with the restriction along the corresponding test projection. -/
theorem restrictedSectionsChartFamilyIso_test_π (p : SimplexCategory) (i : (V.U.obj (op p)).I) :
    (restrictedSections U I.obj).map (V.augmentation.app (op p)).op ≫
        (restrictedSectionsChartFamilyIso I).hom.app (op (V.U.obj (op p))) ≫
          Pi.π (fun j => I.obj.obj (op (equiv.inverse.obj ((V.U.obj (op p)).obj j)))) i =
      (restrictedSectionsChartIso I.obj).hom.app (op X) ≫ I.obj.map ((test V).π p i).op := by
  rw [restrictedSectionsChartFamilyIso_hom_π]
  exact chart_pullback_comp I _ (V.augmentation.app (op p)) ((test V).π p i)
    ((Category.assoc _ _ _).trans (test_π_spec V p i).symm)

/-- Paper: Theorem 7.3.1, p. 16. On a chart the augmentation takes
sections of the sheaf itself to alternating cochains of chart values. -/
def chartSectionsAugmentation :
    (CochainComplex.single₀ _).obj (I.obj.obj (op X)) ⟶
      (alternatingCofaceMapComplex _).obj
        (V.U.rightOp ⋙ onFamilies (equiv.inverse.rightOp ⋙ I.obj)) :=
  (CochainComplex.single₀ _).map ((restrictedSectionsChartIso I.obj).inv.app (op X)) ≫
    restrictedSectionsAugmentation I V ≫ (alternatingCofaceMapComplex _).map
      (Functor.whiskerLeft V.U.rightOp (restrictedSectionsChartFamilyIso I).hom)

/-- The chart augmentation has the prescribed restriction at each vertex. -/
theorem chartSectionsAugmentation_f_zero_π (i : (V.U.obj (op ⦋0⦌)).I) :
    (chartSectionsAugmentation I V).f 0 ≫
        Pi.π (fun j => I.obj.obj (op (equiv.inverse.obj ((V.U.obj (op ⦋0⦌)).obj j)))) i =
      I.obj.map ((test V).π ⦋0⦌ i).op := by
  erw [chartSectionsAugmentation, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    CochainComplex.single₀_map_f_zero, restrictedSectionsAugmentation_f_zero,
    Category.assoc, Category.assoc]
  exact (congrArg ((restrictedSectionsChartIso I.obj).inv.app (op X) ≫ ·)
    (restrictedSectionsChartFamilyIso_test_π I V ⦋0⦌ i)).trans
      ((restrictedSectionsChartIso I.obj).inv_hom_id_app_assoc _ _)

/-- Paper: Theorem 7.3.1, p. 16. An injective abelian sheaf satisfies the
alternating cochain test on every smooth affine chart. -/
theorem quasiIso_chartSectionsAugmentation [Injective I] :
    QuasiIso (chartSectionsAugmentation I V) := by
  erw [chartSectionsAugmentation, quasiIso_iff_comp_left, quasiIso_iff_comp_right]
  exact quasiIso_restrictedSectionsAugmentation I V

end Charts

section Rows

variable {R : Type} [CommRing R] {X : C} (T : SiteTest X)
local notation "Mod" => (ModuleCat R : Type 1)
local notation "G" => (forget₂ Mod Ab₀)
local notation "ev" => HomologicalComplex.eval Mod upN
attribute [local instance] cochainProducts

variable (K : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{0} R) ℕ) (q : ℕ)

/-- Evaluation at the coefficient degree and forgetting scalars both
preserve products and the alternating sums of the coface maps. -/
private def abelianRowIso :
    ((G).mapHomologicalComplex upN).obj ((additiveBicomplex (T.levels K)).flip.X q) ≅
      (FormalCoproduct.cochainComplexFunctor T.U).obj (K.X q ⋙ G) :=
  (Stacks.CechPushforward.cochainComplexFunctorCompMapHomologicalComplexIso
    (ev q ⋙ G) T.U).app (sectionDiagram K)

private theorem abelianRowIso_hom_f (p : ℕ) :
    (abelianRowIso T K q).hom.f p =
      piComparison (ev q ⋙ G) (fun j => evalAt K ((T.U.obj (op ⦋p⦌)).obj j)) :=
  Category.id_comp _

private theorem abelianRowIso_augmentation_π (i : (T.U.obj (op ⦋0⦌)).I) :
    (G).map ((rowAugmentation (T.augmentation K) q).f 0) ≫
        (abelianRowIso T K q).hom.f 0 ≫
          Pi.π (fun j => (G).obj ((K.X q).obj (op ((T.U.obj (op ⦋0⦌)).obj j)))) i =
      (G).map ((K.X q).map (T.π ⦋0⦌ i).op) := by
  erw [rowAugmentation_f_zero, abelianRowIso_hom_f, piComparison_comp_π]
  exact ((ev q ⋙ G).map_comp ((T.augmentation K).app ⦋0⦌)
    (Pi.π (fun j => evalAt K ((T.U.obj (op ⦋0⦌)).obj j)) i)).symm.trans
      (congrArg (ev q ⋙ G).map (T.augmentation_π K ⦋0⦌ i))

/-- A cochain map out of the base abelian group is the underlying row
augmentation if its vertex projections are the prescribed restrictions. -/
private theorem quasiIso_row_of_abelian
    (a : (CochainComplex.single₀ _).obj ((G).obj ((K.X q).obj (op X))) ⟶
      (FormalCoproduct.cochainComplexFunctor T.U).obj (K.X q ⋙ G))
    (hπ : ∀ i : (T.U.obj (op ⦋0⦌)).I,
      a.f 0 ≫ Pi.π (fun j => (G).obj ((K.X q).obj (op ((T.U.obj (op ⦋0⦌)).obj j)))) i =
        (G).map ((K.X q).map (T.π ⦋0⦌ i).op)) (ha : QuasiIso a) :
    QuasiIso (rowAugmentation (T.augmentation K) q) := by
  let e := (HomologicalComplex.singleMapHomologicalComplex G upN 0).app ((evalAt K X).X q)
  let f := ((G).mapHomologicalComplex upN).map (rowAugmentation (T.augmentation K) q)
  have he : e.inv ≫ f ≫ (abelianRowIso T K q).hom = a := by
    apply HomologicalComplex.from_single_hom_ext
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    have h0 : e.inv.f 0 = 𝟙 _ := rfl
    erw [h0, Category.id_comp]
    refine Pi.hom_ext (f := fun j => (G).obj ((K.X q).obj (op ((T.U.obj (op ⦋0⦌)).obj j)))) _ _
      fun i => ?_
    exact (Category.assoc _ _ _).trans ((abelianRowIso_augmentation_π T K q i).trans (hπ i).symm)
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ G).mp
  exact (quasiIso_iff_of_arrow_mk_iso f a
    (Arrow.isoMk e (abelianRowIso T K q) ((Iso.inv_comp_eq e).mp he).symm)).mpr ha

end Rows

section Resolution

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "ModSh" => (ModuleCat Sh : Type 1)

/-- Paper: Theorem 7.3.1, p. 16. Each coefficient degree of an injective
complex on the smooth site satisfies the alternating hypercover test. -/
theorem quasiIso_rowAugmentation_test_injective
    (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ) (hJ : ∀ q, Injective (J.X q))
    (X : C) (V : AffineHypercover (U.obj X)) (q : ℕ) :
    QuasiIso (rowAugmentation ((test V).augmentation
      (((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J)) q) := by
  let I := (sheafCompose etaleTopology (forget₂ ModSh Ab₀)).obj (J.X q)
  have : Injective I := injective_forgetScalars_X J hJ q
  exact quasiIso_row_of_abelian (test V)
    (((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J) q
    (chartSectionsAugmentation I V) (chartSectionsAugmentation_f_zero_π I V)
    (quasiIso_chartSectionsAugmentation I V)

/-- Paper: Theorem 7.3.1, p. 16. Every termwise injective nonnegative
complex of module sheaves on the smooth affine site satisfies every
affine étale hypercover test on its underlying presheaf complex. -/
theorem test_satisfies_injective
    (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ) (hJ : ∀ q, Injective (J.X q))
    (X : C) (V : AffineHypercover (U.obj X)) :
    (test V).Satisfies
      (((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J) :=
  ((test V).satisfies_iff _).mpr
    (totalAugmentation_quasiIso _ (quasiIso_rowAugmentation_test_injective J hJ X V))

/-- Paper: Theorem 7.3.1, p. 16. The affine cochains admit a
quasi-isomorphism of presheaf complexes to the underlying complex of a
nonnegative complex of injective module sheaves on the smooth site. -/
theorem exists_injective_resolution_cochains :
    ∃ (J : CochainComplex (Sheaf etaleTopology ModSh) ℕ)
      (i : presheafComplex cochains ⟶
        ((sheafToPresheaf etaleTopology ModSh).mapHomologicalComplex upN).obj J),
      QuasiIso i ∧ ∀ q, Injective (J.X q) :=
  exists_resolution_cochains test_satisfies_injective

end Resolution

end Masullo.ADII.Descent.SmallCharts
