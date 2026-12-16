module

public import Masullo.AppendixA.Relative.GaussManin
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Corollary

/-! The ordinary Gauss–Manin clause of Complete A.7.3.12 for the
specific strict model constructed in I.3.5.5.1. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory AlgebraicGeometry
open Masullo.ADII.Scholze (ZFrame relCoh relDeRhamCoh constAug)
open Masullo.ADII.Scholze.RelativeTotal (relativeComplex)
open Masullo.ADII.Scholze.SpecialComparison.GaussManin

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] [IsProper f]

/-- Paper: Complete Proposition A.7.3.12, p. 581. On the fixed model
the operators in the specialization statement are the ordinary
Gauss–Manin operators from the base-differential filtration. -/
theorem scholze_gauss_manin_comparison
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n))
    (j : ℤ) :
    ∃ ι : (ModuleCat.extendScalars (constAug R)).obj (relCoh f (relativeComplex F) j) ≅
        relDeRhamCoh f j,
      Specializes F (fun v ↦ (((ModuleCat.extendRestrictScalarsAdj (constAug R)).unit.app _ ≫
        (ModuleCat.restrictScalars (constAug R)).map ι.hom).hom v : relDeRhamCoh f j))
          (gaussManin F f j) ∧
      (∀ i k v, gaussManin F f j i (gaussManin F f j k v) =
        gaussManin F f j k (gaussManin F f j i v)) ∧
      ∀ i (r : R) v, gaussManin F f j i (r • v) =
        baseDerivative F i r • v + r • gaussManin F f j i v := by
  obtain ⟨e, _, h⟩ := proper_boundary F f j hp
  exact ⟨e, ⟨globalConnection F f j, fun i x => (h i x).symm.trans (gaussManin_apply F f j i _).symm⟩,
    gaussManin_comm F f j hp, gaussManin_leibniz F f j hp⟩

end Masullo.ADI.Scholze
