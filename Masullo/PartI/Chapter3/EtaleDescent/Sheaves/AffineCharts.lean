module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Core
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Imports
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Classes
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Derived
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.Homology.ExtendScalars.Flat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! §I.3.2.1. Affine charts on the small étale site. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Theorem I.3.2.1.4, p. 84. Smooth integral schemes serve as the bases
of the small étale sites, including fibres at q equal to one. -/
@[expose] def smoothSchemes : ObjectProperty Scheme.{0} := fun X => Smooth (specZIsTerminal.from X)

variable (Y : smoothSchemes.FullSubcategory)

/-- Paper: Theorem I.3.2.1.4, p. 84. On the affine basis of a smooth scheme's
small étale site every coordinate ring is smooth over ℤ. -/
theorem smooth_chart (U : Y.obj.AffineEtale) : Algebra.Smooth ℤ U.left.unop := by
  have hY : Smooth (specZIsTerminal.from Y.obj) := Y.property
  have hU : Etale U.hom := U.prop
  have h1 : Smooth (U.hom ≫ specZIsTerminal.from Y.obj) := inferInstance
  have h2 : U.hom ≫ specZIsTerminal.from Y.obj =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ U.left.unop)) := specZIsTerminal.hom_ext _ _
  rw [h2, HasRingHomProperty.Spec_iff (P := @Smooth)] at h1
  exact RingHom.smooth_algebraMap.mp h1

/-- Paper: Theorem I.3.2.1.4, p. 84. Restriction of the affine functors to the
basis takes every chart morphism to its ring pullback. -/
@[expose] def chartRings : Y.obj.AffineEtaleᵒᵖ ⥤ smoothRings.FullSubcategory where
  obj U := ⟨U.unop.left.unop, smooth_chart Y U.unop⟩
  map f := ObjectProperty.homMk f.unop.left.unop

/-- Paper: Theorem I.3.2.1.4, p. 84. The presheaf complex on the affine basis is
formed from the values and differentials of the affine diagram. -/
@[expose] def chartComplex {B : Type} [CommRing B]
    (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) ℕ where
  X n := chartRings Y ⋙ F ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft (chartRings Y) (Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j))
  shape i j hij := by apply NatTrans.ext; funext U; exact (F.obj ((chartRings Y).obj U)).shape i j hij
  d_comp_d' i j k _ _ := by apply NatTrans.ext; funext U; exact (F.obj ((chartRings Y).obj U)).d_comp_d i j k

/-- Paper: Theorem I.3.2.1.4, p. 84. Restrict an étale sheaf to its presheaf
of sections on the affine basis. -/
@[expose] def restrictCharts (B : Type) [CommRing B] :=
  sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj).op

instance instRestrictChartsZeroSec7h (B : Type) [CommRing B] : (restrictCharts Y B).PreservesZeroMorphisms where
  map_zero _ _ := rfl

end Masullo.ADII.Descent
