module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryTriangle
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoverySpan

/-! Complete II.3.8.4.1. Compute the derived sections of the fibre
of a sheafified endomorphism on the resolution of its coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Category Pretriangulated HomologicalComplex DerivedCategory
open PrimeComparison.EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard
universe u

variable {A C : Type*} [Category* A] [Abelian A] [Category* C] [Abelian C]
    [EnoughInjectives C] (F : A ⥤ C) [F.Additive] (G : C ⥤ AddCommGrpCat.{u+1}) [G.Additive]
    {M L : A} (g : M ⟶ M) (I : InjectiveResolution (F.obj M))
    (v : InjectiveResolution.Hom I I (F.map g))

private theorem difference :
    Q.map (𝟙 _ - extendMap ((G.mapHomologicalComplex _).map v.hom)
        ComplexShape.embeddingUpNat) ≫ (resolutionIso G I).hom =
      (resolutionIso G I).hom ≫ (derivedValue G).map (F.map (𝟙 M - g)) := by
  have : (derivedValue G).Additive := by unfold derivedValue; infer_instance
  erw [Functor.map_sub, Functor.map_sub, Functor.map_sub,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Preadditive.sub_comp, Preadditive.comp_sub, id_comp, comp_id, resolutionIso_naturality G v]

/-- The identification retains the specified endomorphism, including
the sign in the mapping cocone. -/
public def resolutionFibre (f : L ⟶ M) (h : f ≫ (𝟙 M - g) = 0) :
    fixed ((G.mapHomologicalComplex _).map v.hom) ≅
      (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj
        (ResidueFibre.fibre ((ShortComplex.mk f (𝟙 M - g) h).map F)) :=
  fibreIso _ G _ (resolutionIso G I) (resolutionIso G I) (difference F G g I v)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
