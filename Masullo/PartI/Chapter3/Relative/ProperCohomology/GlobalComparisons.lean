module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Relative
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge

/-! Complete I.3.5.5.1. The global assertion for a relative model.

On the small étale site the two comparison maps are quasi-isomorphisms
on affine charts by descent. Evaluating their chosen resolutions gives
the sections used in the finite diagram argument. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory AlgebraicGeometry Masullo.ADII.Higher
open Masullo.ADII.Descent EtaleNerve
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {R : Type} [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    {d : ℕ} {F : ZFrame d R}
    {K : (smoothAlgebras R).FullSubcategory ⥤ ChainAlgebra (CommRingCat.of Ah(R))}
    {G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}

namespace Projectivity

open GlobalRational

private def chosenSectionsIso {B : Type} [CommRing B]
    (L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) :
    resolutionSections f L ≅ relEtaleSections f L := by
  rw [relEtaleSections_choice]
  exact Iso.refl _

private theorem formsOnCharts (F : ZFrame d R) :
    AffineComparison f (relDeRham R) (exists_relResolution f (relDeRham R)).choose := by
  refine relChartComparison_quasiIso f _ (smoothScheme_of_frame f F)
    (relEtaleComplex_choice f _) ?_
  intro U V
  let T := chartTest (Y := ⟨X, smoothScheme_of_frame f F⟩) U V
  refine (T.satisfies_iff _).mpr (totalAugmentation_quasiIso _ fun n => ?_)
  exact quasiIso_relativeForms (Y := ⟨X, smoothScheme_of_frame f F⟩) U f n (RingHom.id R)
    (fun g => relDeRhamMap_choice g) V

/-- Paper: Complete, Theorem I.3.5.5.1, pp. 107–108. For every relative
model the smooth proper global sections are derived complete, reduce to
relative de Rham cohomology and satisfy the compatible rational comparison
at every precision. -/
theorem globalComparisons_of_model [IsProper f] (hm : IsRelativeComplexModel F K G) :
    GlobalComparisons f G := by
  refine GlobalComparisons.of_derived f G (complete_relEtaleSections f F G hm)
    (GlobalFibre.relEtaleSections_specialFibre f hm) ?_
  exact rational_of_model f hm
    (relChartComparison_quasiIso f G (smoothScheme_of_frame f F)
      (relEtaleComplex_choice f G)
      (relChart_satisfies f F G hm fun g => relDeRhamMap_choice g))
    (formsOnCharts f F) (chosenSectionsIso f G) (chosenSectionsIso f (relDeRham R))

end Projectivity

/-- Paper: Complete, Theorem I.3.5.5.1, p. 108. The global projectivity
assertion follows from the relative model under the stated hypotheses on
de Rham cohomology. -/
theorem properProjective_of_model (hm : IsRelativeComplexModel F K G) :
    ProperProjective G := by
  refine properProjective_of_globalComparisons F G ?_
  intro X f _ _ _
  exact Projectivity.globalComparisons_of_model f hm

end Masullo.ADII.Scholze
