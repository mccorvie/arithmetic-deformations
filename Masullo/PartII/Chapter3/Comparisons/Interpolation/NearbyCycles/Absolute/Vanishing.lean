module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections
import Masullo.PartII.Chapter3.Comparisons.Classical.ArtinSchreier.Affine
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology

/-! Complete II.3.8.4.1. Concentration of mod-p étale cohomology on an
affine in characteristic p with surjective Artin–Schreier map. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Absolute
open AlgebraicGeometry CategoryTheory Category Limits PrimeComparison ArtinSchreier
open EtaleCoefficients HomologicalComplex CochainComplex
attribute [local instance] HasDerivedCategory.standard
universe u

private theorem epi_single {A B : AddCommGrpCat.{u}} (f : A ⟶ B) [Epi f] (i : ℤ) :
    Epi (homologyMap ((singleFunctor _ 0).map f) i) := by
  by_cases hi : i = 0
  · subst i
    exact epi_of_epi_fac (singleObjHomologySelfIso_inv_naturality
      (ComplexShape.up ℤ) 0 f)
  · exact ⟨fun a b _ => (isZero_single_obj_homology (ComplexShape.up ℤ) 0 B i hi).eq_of_src a b⟩

private theorem fibre {A B : AddCommGrpCat.{u}} (f : A ⟶ B) [Epi f]
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).obj
      (DerivedCategory.Q.obj (mappingCocone ((singleFunctor _ 0).map f)))) := by
  let g := (singleFunctor _ 0).map f
  let T := mappingCocone.triangle g
  have hT := DerivedCategory.mappingCocone_triangle_distinguished g
  have : Epi (homologyMap T.mor₂ (i - 1)) := epi_single f (i - 1)
  have hδ := homologyMap_homologyδOfTriangle T hT (i - 1) i
  have : Mono (homologyMap T.mor₁ i) :=
    (homologyMap_exact₁_of_distTriang T hT (i - 1) i).mono_g
      ((cancel_epi (homologyMap T.mor₂ (i - 1))).mp (hδ.trans (comp_zero.symm)))
  exact (IsZero.of_mono (homologyMap T.mor₁ i)
    (isZero_single_obj_homology (ComplexShape.up ℤ) 0 A i hi)).of_iso
      ((DerivedCategory.homologyFunctorFactors _ i).app _)

/-- Surjectivity on the coordinate ring kills the degree-one obstruction.
The statement includes negative degrees and uses the full small étale site. -/
public theorem value_vanish (A : CommRingCat.{u}) {p : ℕ} (hp : p.Prime) (hz : (p : A) = 0)
    (hs : Function.Surjective (fun y : A => y - y ^ p)) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u+1} i).obj (value (Spec A) p)) := by
  let I := coefficientResolution (Spec A) p
  let t := identityTerminal (Spec A)
  let e := (modelIso I t).symm ≪≫ affineIso A hp hz I _ t
  let g := AddCommGrpCat.uliftFunctor.{u+1,u}.map (oneSubFrobenius A hp hz)
  have : Epi g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨b⟩
    obtain ⟨y, hy⟩ := hs b
    exact ⟨⟨y⟩, congrArg ULift.up hy⟩
  exact (fibre g i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e)

end Masullo.ADIV.Interpolation.NearbyCycles.Absolute
