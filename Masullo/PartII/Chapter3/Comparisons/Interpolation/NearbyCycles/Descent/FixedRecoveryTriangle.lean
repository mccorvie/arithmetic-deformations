module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularImage
public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Derived

/-! Complete II.3.8.4.1. The fibre of the action on a resolution
computes the derived image of the fibre of the original action. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Category Pretriangulated CochainComplex DerivedCategory
open PrimeComparison.EtaleCoefficients
universe u

variable {C B : Type*} [Category* C] [Abelian C] [Category* B] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B] [EnoughInjectives C]

section
variable (s : ShortComplex C)
local notation "M" => CategoryTheory.Functor.map (CochainComplex.singleFunctor C 0) (ShortComplex.g s)
local notation "fibTerm" => DerivedCategory.Plus.Q.obj (ResidueFibre.fibre s)
local notation "mid" => Functor.obj (DerivedCategory.Plus.singleFunctor C 0) (ShortComplex.X₂ s)
local notation "lastTerm" => Functor.obj (DerivedCategory.Plus.singleFunctor C 0) (ShortComplex.X₃ s)
local notation "T" => Q.mapTriangle.obj (mappingCocone.triangle (M))

private def fibreBoundary : lastTerm ⟶ fibTerm⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage ((T).mor₃ ≫
    (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app fibTerm)

private theorem fibreBoundary_map :
    DerivedCategory.Plus.ι.map (fibreBoundary s) ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app fibTerm = (T).mor₃ := by
  erw [fibreBoundary, Functor.map_preimage, assoc, Iso.inv_hom_id_app, comp_id]

private def fibreTriangle : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk (X := fibTerm) (Y := mid) (Z := lastTerm)
    (ObjectProperty.homMk (T).mor₁)
    ((DerivedCategory.Plus.singleFunctor C 0).map s.g) (fibreBoundary s)

private theorem distinguished : fibreTriangle s ∈ distTriang _ := by
  rw [← DerivedCategory.Plus.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ (mappingCocone_triangle_distinguished (M)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (comp_id _).trans (id_comp _).symm
  · exact (comp_id _).trans (id_comp _).symm
  · exact (congrArg ((DerivedCategory.Plus.ι.mapTriangle.obj (fibreTriangle s)).mor₃ ≫ ·)
      ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map_id _)).trans
      ((comp_id _).trans ((fibreBoundary_map s).trans (id_comp _).symm))

/-- Any identification of the two derived values carrying the arrow
to a cochain map identifies the derived fibre with its mapping cocone. -/
public def fibreIso (G : C ⥤ B) [G.Additive]
    {K L : CochainComplex B ℤ} (g : K ⟶ L)
    (i : Q.obj K ≅ (derivedValue G).obj s.X₂)
    (j : Q.obj L ≅ (derivedValue G).obj s.X₃)
    (h : Q.map g ≫ j.hom = i.hom ≫ (derivedValue G).map s.g) :
    Q.obj (mappingCocone g) ≅
      (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj
        (ResidueFibre.fibre s) := by
  let F := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let U := Q.mapTriangle.obj (mappingCocone.triangle g)
  let V := F.mapTriangle.obj (fibreTriangle s)
  let e : U.rotate ≅ V.rotate := isoTriangleOfIso₁₂ _ _
    (rot_of_distTriang _ (mappingCocone_triangle_distinguished g))
    (rot_of_distTriang _ (F.map_distinguished _ (distinguished s))) i j h
  exact Triangle.π₁.mapIso ((rotate _).preimageIso (X := U) (Y := V) e)

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
