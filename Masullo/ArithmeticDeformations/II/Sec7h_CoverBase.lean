module

public import Masullo.ArithmeticDeformations.II.Sec7h_Charts
import Masullo.ArithmeticDeformations.II.Sec7h_CoverBase_Imports

/-! ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–956).
Smoothness of the base follows from the degree-zero étale cover. -/

public section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial

section

/-- The structure map of a disjoint union of smooth affines is smooth over ℤ. -/
private theorem smooth_family_to_specZ (V : FormalCoproduct.{0} smoothRings.FullSubcategoryᵒᵖ)
    (p : realizeFamily.obj V ⟶ Spec (.of ℤ)) : Smooth p := by
  let f (i : V.I) := Spec.map (CommRingCat.ofHom (algebraMap ℤ (V.obj i).unop.obj))
  rw [specZIsTerminal.hom_ext p (Sigma.desc f)]
  have : IsZariskiLocalAtSource @Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := @RingHom.Smooth)
  refine IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) fun i => ?_
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (V.obj i).unop.property)

end

/-- Paper: Theorem 7.3.1, p. 16. A scheme admitting an affine étale hypercover
by smooth ℤ-algebras is itself smooth over ℤ. Smoothness descends along the
surjective étale augmentation in degree zero (Stacks Project, Tag 02KM). -/
theorem AffineHypercover.smooth_base {X : Scheme.{0}} (U : AffineHypercover X) :
    smoothSchemes X := by
  let p := U.augmentation.app (op ⦋0⦌)
  have : Surjective p := ⟨augmentation_zero_surjective U⟩
  have : Etale p := U.etale 0
  have : Smooth (p ≫ specZIsTerminal.from X) :=
    smooth_family_to_specZ (U.U.obj (op ⦋0⦌)) _
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth p (specZIsTerminal.from X)

end Masullo.ADII.Descent
