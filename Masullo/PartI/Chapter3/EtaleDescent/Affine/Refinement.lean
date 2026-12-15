module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Additive
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveReduction
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveRegular
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveTransport
import Masullo.PartI.Chapter3.EtaleDescent.Affine.AdditiveNormalization
import Masullo.PartI.Chapter3.EtaleDescent.Affine.EilenbergZilber
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness

/-! Theorem I.3.2.1.4, p. 84. Detect refinement quasi-isomorphisms
on the ordinary de Rham simple complexes. The comparison works over
an arbitrary base and uses the maps of the given simplicial families. -/

noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Aff" => Smᵒᵖ
local notation "upN" => ComplexShape.up ℕ
local notation "red" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug) upN
local notation "mods" => forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh)
attribute [local instance] ToricPresentation.affineTensorSigns cochainProducts

section Families
variable {U V : SimplicialObject (FormalCoproduct.{0} Aff)} (g : U ⟶ V)

private def double (U : SimplicialObject (FormalCoproduct.{0} Aff)) :=
  Functor.uncurry.obj (U.rightOp ⋙ onFamilies commonFunctor) ⋙ mods

private def doubleMap : double V ⟶ double U :=
  Functor.whiskerRight (Functor.uncurry.map
    (Functor.whiskerRight g.rightOp (onFamilies commonFunctor))) (mods)

private theorem square {K L A B : CochainComplex (ModuleCat.{0} Sh) ℕ}
    (f : K ⟶ L) (g : A ⟶ B) (i : K ⟶ A) (j : L ⟶ B)
    (e : f ≫ j = i ≫ g) (hi : QuasiIso ((red).map i)) (hj : QuasiIso ((red).map j)) :
    QuasiIso ((red).map f) ↔ QuasiIso ((red).map g) := by
  rw [← quasiIso_iff_comp_right _ ((red).map j), ← Functor.map_comp, e,
    Functor.map_comp, quasiIso_iff_comp_left]

private theorem reduced_diagonal_normalization :
    QuasiIso ((red).map (normalizeMap (diagonalMap g))) ↔
      QuasiIso ((red).map ((EilenbergZilber.diagonal Sh).map (doubleMap g))) := by
  have hin (W : SimplicialObject (FormalCoproduct.{0} Aff)) :=
    regular_reduction_quasiIso (normalizationInclusion.app (diagonal W))
      (normalizedDiagonal_h_regular W) (alternatingDiagonal_h_regular W)
      (quasiIso_normalizationInclusion (diagonal W))
  exact square _ _ _ _ (normalizationInclusion.naturality (diagonalMap g)) (hin V) (hin U)

private theorem reduced_diagonal_simple :
    QuasiIso ((red).map ((EilenbergZilber.diagonal Sh).map (doubleMap g))) ↔
      QuasiIso ((red).map ((EilenbergZilber.simple Sh).map (doubleMap g))) := by
  have hez (W : SimplicialObject (FormalCoproduct.{0} Aff)) :=
    regular_reduction_quasiIso ((EilenbergZilber.comparison Sh).app (double W))
      (alternatingSimple_h_regular W) (alternatingDiagonal_h_regular W)
      (EilenbergZilber.comparison_quasiIso (double W))
  exact (square _ _ _ _ ((EilenbergZilber.comparison Sh).naturality (doubleMap g))
    (hez V) (hez U)).symm

private def familyIso (D : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    (additiveTotal Sh).obj (D ⋙ alternatingModuleCochains) ≅
      (EilenbergZilber.simple Sh).obj (Functor.uncurry.obj D ⋙ mods) :=
  (additiveTotal Sh).mapIso (Functor.isoWhiskerRight (Functor.currying.unitIso.app D)
    alternatingModuleCochains)

private theorem family_naturality {D E : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh}
    (f : D ⟶ E) :
    (additiveTotal Sh).map (Functor.whiskerRight f alternatingModuleCochains) ≫
      (familyIso E).hom =
    (familyIso D).hom ≫ (EilenbergZilber.simple Sh).map
      (Functor.whiskerRight (Functor.uncurry.map f) (mods)) := by
  have h := congrArg (fun k => (additiveTotal Sh).map
    (Functor.whiskerRight k alternatingModuleCochains)) (Functor.currying.unitIso.hom.naturality f)
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp,
    Functor.map_comp, Functor.map_comp] at h
  exact h

private theorem reduced_simple_family :
    QuasiIso ((red).map ((EilenbergZilber.simple Sh).map (doubleMap g))) ↔
      QuasiIso ((red).map ((additiveTotal Sh).map
        (Functor.whiskerRight (Functor.whiskerRight g.rightOp (onFamilies commonFunctor))
          alternatingModuleCochains))) :=
  (square _ _ _ _ (family_naturality (Functor.whiskerRight g.rightOp (onFamilies commonFunctor)))
    (by infer_instance) (by infer_instance)).symm

private theorem reduced_normalization_arrow (W : SimplicialObject (FormalCoproduct.{0} Aff)) :
    QuasiIso ((red).map (additiveNormalization W)) :=
  regular_reduction_quasiIso (additiveNormalization W)
    (additiveSections_h_regular W) (alternatingSimple_h_regular W)
    (quasiIso_additiveNormalization W)

private theorem reduced_simple_normalization :
    QuasiIso ((red).map ((EilenbergZilber.simple Sh).map (doubleMap g))) ↔
      QuasiIso ((red).map (additivePullback cochains g)) := by
  refine (reduced_simple_family g).trans ?_
  exact (square _ _ _ _ (additiveNormalization_naturality g)
    (reduced_normalization_arrow V) (reduced_normalization_arrow U)).symm

/-- After reduction the normalized diagonal detects exactly the same
quasi-isomorphisms as the simple complex of reduced coefficients. -/
public theorem diagonalMap_reduced_iff :
    QuasiIso ((red).map (normalizeMap (diagonalMap g))) ↔
      QuasiIso (additivePullback reduced g) := by
  refine (reduced_diagonal_normalization g).trans ((reduced_diagonal_simple g).trans
    ((reduced_simple_normalization g).trans ?_))
  rw [← quasiIso_iff_comp_right _ (additiveSectionsReductionIso U).hom,
    additiveSectionsReductionIso_naturality, quasiIso_iff_comp_left]

end Families

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

public theorem hypercover_complete {X : Scheme.{0}} (U : AffineHypercover X) :
    IsDerivedComplete (Ideal.span {algebraMap S Sh h})
      (DerivedCategory.Q.obj ((sections U).extend ComplexShape.embeddingUpNat)) := by
  apply complete_normalized_diagonal (U.U.rightOp ⋙ onFamilies commonFunctor)
  intro a
  let V := U.U.obj (op a)
  exact complete_normalized_product (fun i ↦ common (V.obj i).unop) _
    (fun i ↦ cochains_complete (V.obj i).unop)

/-- Paper: Theorem I.3.2.1.4, p. 84. The diagram comparison of Proposition I.1.7.2.1, p. 50
and invariance of de Rham hypercover cochains under this map imply
invariance of the original diagonal. -/
public theorem refinement_of_additive
    (hspan : ∃ (W : Sm ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
      (i : reduced ⟶ W) (j : deRham ⟶ W),
      (∀ A, QuasiIso (i.app A)) ∧ (∀ A, QuasiIso (j.app A)))
    {X : Scheme.{0}} {U V : AffineHypercover X} (g : U.U ⟶ V.U)
    (hforms : QuasiIso (additivePullback deRham g)) :
    QuasiIso (normalizeMap (diagonalMap g)) :=
  refinement_of_reduction g (hypercover_complete U) (hypercover_complete V)
    ((diagonalMap_reduced_iff g).mpr ((additivePullback_reduced_quasiIso_iff hspan g).mpr hforms))

end Masullo.ADII.Descent
