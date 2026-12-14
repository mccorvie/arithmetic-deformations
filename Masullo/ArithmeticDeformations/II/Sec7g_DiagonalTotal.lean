module

public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
import Masullo.ArithmeticDeformations.II.Sec7g_DiagonalTotal_Imports

/-! ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–951).

The normalized diagonal and the total complex of normalized coefficients
detect the same augmentation quasi-isomorphisms. We compare the two maps
on alternating cochains, keeping the outer degree as the hypercover degree.
For an affine hypercover the product comparison then gives the augmentation
with values in products of the individual cochain complexes. -/

noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology Masullo.ADII.Affine
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "mods" => (forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh))

section Edge

open EilenbergZilber
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ToricPresentation.affineTensorSigns

variable {R : Type} [CommRing R]

private theorem quasiIso_square {K L M N : CochainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (g : M ⟶ N) (i : K ⟶ M) (j : L ⟶ N)
    (comm : f ≫ j = i ≫ g) (hi : QuasiIso i) (hj : QuasiIso j) :
    QuasiIso f ↔ QuasiIso g := by
  rw [← quasiIso_iff_comp_right f j, comm, quasiIso_iff_comp_left]

variable {D E : SimplexCategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ}

private theorem map_outer_zero (v : D ⟶ E) (n : ℕ) :
    (additiveBicomplex D).ιTotal upN 0 n n (Nat.zero_add n) ≫ ((additiveTotal R).map v).f n =
      (v.app ⦋0⦌).f n ≫ (additiveBicomplex E).ιTotal upN 0 n n (Nat.zero_add n) :=
  HomologicalComplex₂.ιTotal_map _ _ ((alternatingCofaceMapComplex _).map v)
    upN 0 n n (Nat.zero_add n)

variable {Y : SimplexCategory ⥤ ModuleCat.{0} R}
    {B : SimplexCategory × SimplexCategory ⥤ ModuleCat.{0} R}
    (u : (outerConstant R).obj Y ⟶ B)

-- The edge is characterized by inclusion of the outer degree-zero summand.
private theorem edge_square {K : CochainComplex (ModuleCat.{0} R) ℕ}
    (b : (Functor.const SimplexCategory).obj K ⟶ D)
    (i : K ⟶ (alternatingCofaceMapComplex _).obj Y) (j : D ⟶ (inner R).obj B)
    (comm : b.app ⦋0⦌ ≫ j.app ⦋0⦌ = i ≫ ((inner R).map u).app ⦋0⦌) :
    totalAugmentation b ≫ (additiveTotal R).map j = i ≫ edge Y ≫ (simple R).map u := by
  apply HomologicalComplex.hom_ext
  intro n
  have h : (b.app ⦋0⦌).f n ≫ (j.app ⦋0⦌).f n = i.f n ≫ (((inner R).map u).app ⦋0⦌).f n :=
    congrArg (fun f => f.f n) comm
  erw [HomologicalComplex.comp_f, totalAugmentation_f, Category.assoc, map_outer_zero,
    ← Category.assoc, h, HomologicalComplex.comp_f, HomologicalComplex.comp_f, edge_f,
    Category.assoc]
  exact congrArg (i.f n ≫ ·) (map_outer_zero ((inner R).map u) n).symm

private theorem diagonal_iff_edge :
    QuasiIso ((EilenbergZilber.diagonal R).map u) ↔ QuasiIso (edge Y ≫ (simple R).map u) := by
  have := edge_quasiIso Y
  exact (quasiIso_square _ _ _ _ ((comparison R).naturality u)
    (comparison_quasiIso _) (comparison_quasiIso _)).symm.trans
    (quasiIso_iff_comp_left (edge Y) ((simple R).map u)).symm

end Edge

section Augmentation

variable {X : SimplexCategory ⥤ CommAlgCat.{0} Sh}
    {F : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (a : (Functor.const SimplexCategory).obj X ⟶ F)

private def onProduct : CategoryTheory.Prod.snd _ _ ⋙ X ⟶ Functor.uncurry.obj F where
  app p := (a.app p.1).app p.2
  naturality p q u := by
    have e := (Functor.uncurry.map a).naturality u
    change (𝟙 _ ≫ X.map u.2) ≫ _ = _ at e
    rw [Category.id_comp] at e
    exact e

/-- Restrict an outer augmentation to simultaneous equal degrees. -/
@[expose] public def diagonalized : X ⟶ Functor.diag SimplexCategory ⋙ Functor.uncurry.obj F where
  app t := (a.app t).app t
  naturality s t f := by
    have e : a.app t = a.app s ≫ F.map f := (Category.id_comp _).symm.trans (a.naturality f)
    exact ((a.app t).naturality f).trans
      ((congrArg (· ≫ _) (NatTrans.congr_app e s)).trans (Category.assoc _ _ _))

/-- Normalize the inner cosimplicial algebra at each outer degree of the cone. -/
@[expose] public def normalizedAugmentation :
    (Functor.const SimplexCategory).obj (normalization.obj X) ⟶ F ⋙ normalization where
  app t := normalizeMap (a.app t)
  naturality s t f := by
    have e : a.app t = a.app s ≫ F.map f := (Category.id_comp _).symm.trans (a.naturality f)
    exact (Category.id_comp _).trans ((congrArg normalizeMap e).trans (normalizeMap_comp _ _))

open EilenbergZilber

private def moduleAugmentation :
    (outerConstant Sh).obj (X ⋙ mods) ⟶ Functor.uncurry.obj F ⋙ mods :=
  Functor.whiskerRight (onProduct a) mods

variable (F) in
private def innerIso :
    F ⋙ alternatingModuleCochains ≅ (inner Sh).obj (Functor.uncurry.obj F ⋙ mods) :=
  Functor.isoWhiskerRight (Functor.currying.unitIso.app F) alternatingModuleCochains

-- Return to the curried diagram after applying the normalization inclusion.
variable (F) in
private def toInner :
    F ⋙ normalization ⟶ (inner Sh).obj (Functor.uncurry.obj F ⋙ mods) :=
  Functor.whiskerLeft F normalizationInclusion ≫ (innerIso F).hom

variable (F) in
private theorem quasiIso_toInner : QuasiIso ((additiveTotal Sh).map (toInner F)) := by
  apply quasiIso_additiveTotal_map
  intro t
  have hi : QuasiIso ((innerIso F).hom.app t) := by infer_instance
  exact quasiIso_comp (normalizationInclusion.app (F.obj t)) ((innerIso F).hom.app t)
    (hφ := quasiIso_normalizationInclusion (F.obj t)) (hφ' := hi)

private theorem toInner_augmentation (t : SimplexCategory) :
    (normalizedAugmentation a).app t ≫ (toInner F).app t =
      normalizationInclusion.app X ≫ ((inner Sh).map (moduleAugmentation a)).app t := by
  change normalizeMap (a.app t) ≫ normalizationInclusion.app (F.obj t) ≫ (innerIso F).hom.app t = _
  have e : normalizeMap (a.app t) ≫ normalizationInclusion.app (F.obj t) =
      normalizationInclusion.app X ≫ alternatingModuleCochains.map (a.app t) :=
    normalizationInclusion.naturality (a.app t)
  erw [← Category.assoc, e, Category.assoc]

/-- Paper: Theorem 7.3.1, p. 16. For any augmented bicosimplicial algebra,
normalizing the diagonal augmentation gives a quasi-isomorphism exactly when
the edge map to the total complex of the normalized coefficients does. -/
public theorem diagonalized_quasiIso_iff :
    QuasiIso (normalizeMap (diagonalized a)) ↔
      QuasiIso (totalAugmentation (normalizedAugmentation a)) := by
  refine Iff.trans ?_ ((diagonal_iff_edge (moduleAugmentation a)).trans ?_)
  · exact quasiIso_square _ _ _ _ (normalizationInclusion.naturality (diagonalized a))
      (quasiIso_normalizationInclusion _) (quasiIso_normalizationInclusion _)
  · exact (quasiIso_square _ _ _ _
      (edge_square (moduleAugmentation a) (normalizedAugmentation a)
        (normalizationInclusion.app X) (toInner F) (toInner_augmentation a ⦋0⦌))
      (quasiIso_normalizationInclusion X) (quasiIso_toInner F)).symm

end Augmentation

section Affine

attribute [local instance] cochainProducts normalizedFamilies_isIso

variable (A : smoothRings.FullSubcategory) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))

/-- For the affine cone, projection to the product of normalized complexes
identifies the total augmentation with the one for affine cochains. -/
public theorem normalizedAugmentation_products :
    totalAugmentation (normalizedAugmentation (affineAugmentation A U)) ≫
        (additiveTotal Sh).map
          (Functor.whiskerLeft U.U.rightOp (onFamiliesComparison commonFunctor normalization)) =
      totalAugmentation (augmentFamilies cochains A U) := by
  refine (totalAugmentation_naturality _ _ (𝟙 _) _ ?_).trans (Category.id_comp _)
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact NatTrans.ext (funext fun t => normalize_affineAugmentation A U t)

/-- Paper: Theorem 7.3.1, p. 16. The canonical diagonal detects descent
for the actual product of the affine cochains in each hypercover degree. -/
public theorem diagonalAugmentation_quasiIso_iff_additive :
    QuasiIso (normalizeMap (diagonalAugmentation A U)) ↔
      QuasiIso (totalAugmentation (augmentFamilies cochains A U)) := by
  refine (diagonalized_quasiIso_iff (affineAugmentation A U)).trans ?_
  rw [← normalizedAugmentation_products]
  exact (quasiIso_iff_comp_right _ ((additiveTotal Sh).map
    (Functor.whiskerLeft U.U.rightOp (onFamiliesComparison commonFunctor normalization)))).symm

/-- Paper: Theorem 7.3.1, p. 16. The affine cochain augmentation to the
additive total complex is a quasi-isomorphism for every affine hypercover. -/
public theorem affine_additive_descent :
    QuasiIso (totalAugmentation (augmentFamilies cochains A U)) :=
  (diagonalAugmentation_quasiIso_iff_additive A U).mp
    ((affine_hyperdescent_iff A U).mp (affine_hyperdescent A U))

end Affine

end Masullo.ADII.Descent
