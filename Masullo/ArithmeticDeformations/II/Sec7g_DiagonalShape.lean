module

public import Masullo.ArithmeticDeformations.II.Sec7g_DiagonalTotal
import Masullo.ArithmeticDeformations.II.Sec7g_AdditiveNormalization
import Masullo.ArithmeticDeformations.II.Sec7g_EilenbergZilber

/-!
# The diagonal and the simple complex of normalized rows

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956).

Use the comparisons of `Sec7g_DiagonalTotal` on the objects themselves.
Both normalization inclusions become invertible in the derived category,
and Eilenberg–Zilber connects their targets. The outer simplicial degree
is the first degree of the total complex. No augmentation is required.
-/

noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Masullo.ADII.Affine

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Algs" => CommAlgCat Sh
local notation "diagAlg" =>
  Functor.obj (Functor.whiskeringLeft _ _ Algs) (Functor.diag SimplexCategory)
local notation "rows" => Functor.whiskeringRight SimplexCategory
  (SimplexCategory ⥤ Algs) (CochainComplex (ModuleCat Sh) ℕ)

attribute [local instance] HasDerivedCategory.standard

section Comparison

private def derivedIso {C : Type*} [Category* C]
    {F G : C ⥤ CochainComplex (ModuleCat.{0} Sh) ℕ}
    (f : F ⟶ G) (hf : ∀ X, QuasiIso (f.app X)) :
    F ⋙ (Qh) ≅ G ⋙ (Qh) := by
  have : IsIso (Functor.whiskerRight f (Qh)) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro X
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff (f.app X) ComplexShape.embeddingUpNat).mpr (hf X))
  exact asIso (Functor.whiskerRight f (Qh))

private def diagonalInclusionIso :
    normalization ⋙ (Qh) ≅ alternatingModuleCochains ⋙ (Qh) :=
  derivedIso normalizationInclusion quasiIso_normalizationInclusion

private def simpleComparisonIso :
    EilenbergZilber.simple Sh ⋙ (Qh) ≅ EilenbergZilber.diagonal Sh ⋙ (Qh) :=
  derivedIso (EilenbergZilber.comparison Sh) EilenbergZilber.comparison_quasiIso

private def rowInclusionIso :
    (rows).obj normalization ⋙ additiveTotal Sh ⋙ (Qh) ≅
      (rows).obj alternatingModuleCochains ⋙ additiveTotal Sh ⋙ (Qh) :=
  derivedIso (Functor.whiskerRight ((rows).map normalizationInclusion) (additiveTotal Sh))
    (fun F => quasiIso_additiveTotal_map (Functor.whiskerLeft F normalizationInclusion)
      (fun t => quasiIso_normalizationInclusion (F.obj t)))

local notation "mods" =>
  (forget₂ Algs (AlgCat Sh) ⋙ forget₂ (AlgCat Sh) (ModuleCat Sh))

/-- Paper: Theorem 7.3.1, p. 16. The normalized diagonal of a bicosimplicial
algebra is naturally isomorphic in the derived category to the simple complex
formed by normalizing in the inner direction and taking alternating cofaces
in the outer direction. -/
public def diagonalTotalNatIso :
    Functor.uncurry ⋙ diagAlg ⋙ normalization ⋙ (Qh) ≅
      (rows).obj normalization ⋙ additiveTotal Sh ⋙ (Qh) :=
  Functor.isoWhiskerLeft (Functor.uncurry ⋙ diagAlg) diagonalInclusionIso ≪≫
    Functor.isoWhiskerLeft (Functor.uncurry ⋙ (Functor.whiskeringRight _ _ _).obj mods)
      simpleComparisonIso.symm ≪≫
    (Functor.isoWhiskerRight Functor.currying.unitIso
      ((rows).obj alternatingModuleCochains ⋙ additiveTotal Sh ⋙ (Qh))).symm ≪≫
    rowInclusionIso.symm

end Comparison

/-- Paper: Theorem 7.3.1, p. 16. The object comparison for an arbitrary
bicosimplicial algebra over the completed base. -/
public theorem diagonalTotal_iso
    (F : SimplexCategory ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh) :
    Nonempty ((Qh).obj (normalize (Functor.diag _ ⋙ Functor.uncurry.obj F)) ≅
      (Qh).obj ((additiveTotal Sh).obj (F ⋙ normalization))) :=
  ⟨diagonalTotalNatIso.app F⟩

section Families

attribute [local instance] cochainProducts normalizedFamilies_isIso

local notation "Aff" => smoothRings.FullSubcategoryᵒᵖ

-- The product comparison acts before totalization, naturally in the whole family diagram.
private def familyNatIso :
    (Functor.whiskeringRight SimplexCategory _ _).obj (onFamilies commonFunctor) ⋙
      Functor.uncurry ⋙ diagAlg ⋙ normalization ⋙ (Qh) ≅
    (Functor.whiskeringRight SimplexCategory _ _).obj (onFamilies cochains) ⋙
      additiveTotal Sh ⋙ (Qh) :=
  Functor.isoWhiskerLeft
      ((Functor.whiskeringRight SimplexCategory _ _).obj (onFamilies commonFunctor))
      diagonalTotalNatIso ≪≫
    Functor.isoWhiskerRight
      ((Functor.whiskeringRight SimplexCategory _ _).mapIso
        (asIso (onFamiliesComparison commonFunctor normalization))) (additiveTotal Sh ⋙ (Qh))

/-- Paper: Theorem 7.3.1, p. 16. On any simplicial family of smooth affines,
identify the normalized diagonal with the additive total of the products
of the affine cochains in each simplicial degree. -/
public def diagonalShapeIso (V : SimplicialObject (FormalCoproduct.{0} Aff)) :
    (Qh).obj (normalize (diagonal V)) ≅
      (Qh).obj ((additiveTotal Sh).obj (V.rightOp ⋙ onFamilies cochains)) :=
  familyNatIso.app V.rightOp

/-- The comparison intertwines diagonal and additive pullbacks along all
simplicial maps of affine families. -/
public theorem diagonalShapeIso_naturality
    {U V : SimplicialObject (FormalCoproduct.{0} Aff)} (g : U ⟶ V) :
    (Qh).map (normalizeMap (diagonalMap g)) ≫ (diagonalShapeIso U).hom =
      (diagonalShapeIso V).hom ≫ (Qh).map (additivePullback cochains g) :=
  familyNatIso.hom.naturality g.rightOp

/-- Paper: Theorem 7.3.1, p. 16. The two cochain models represent isomorphic
derived objects for every simplicial family, without a covering hypothesis. -/
public theorem diagonalShape (V : SimplicialObject (FormalCoproduct.{0} Aff)) :
    Nonempty ((Qh).obj (normalize (diagonal V)) ≅
      (Qh).obj ((additiveTotal Sh).obj (V.rightOp ⋙ onFamilies cochains))) :=
  ⟨diagonalShapeIso V⟩

end Families

end Masullo.ADII.Descent
