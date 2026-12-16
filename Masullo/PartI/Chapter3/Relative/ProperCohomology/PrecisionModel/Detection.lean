module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Zero
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.HZero
import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.FirstRing

/-! Degree-zero injectivity on the actual Taylor comparison at
every rational precision, ADII 9.3.1, Complete I.3.5.5.1, p. 108. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Precision

open CategoryTheory AlgebraicTopology

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E : (smoothAlgebras R).FullSubcategory}

local notation "g[" i "]" => RingHom.comp (ratPrecMap R i) (constIncl R)
local notation "SN" => Functor.obj (specialModules F) E
local notation "raw" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) (SN)

open HomologicalComplex
variable (E)

/-- The alternating special comparison is injective on H⁰. -/
theorem ordinary_mono_zero : Mono (homologyMap ((ordinary F).app E) 0) := by
  refine rational_mono_zero (g[1]) (raw) (rational R 1) (first_localization R)
    ((ordinary F).app E) (fun x hx hd => ?_)
  exact ordered_zero F x ((ordinaryDegree_gen F E 0 x).symm.trans hx) hd

private theorem first_mono_zero : Mono (homologyMap ((finiteComparison F 1).app E) 0) := by
  obtain ⟨u, hu, he⟩ := factor_first F E
  rw [← he, homologyMap_comp]
  have := ordinary_mono_zero F E
  infer_instance

/-- Paper: ADII (9.3.1), p. 27. At every finite rational precision
the natural Taylor map is injective on degree-zero cohomology. -/
theorem finite_mono_zero (m : ℕ) :
    Mono (homologyMap ((finiteComparison F m).app E) 0) :=
  (kernelAtZero_iff_mono _).mp (finite_kernel_at F E 0
    ((kernelAtZero_iff_mono _).mpr (first_mono_zero F E)) m)

end Masullo.ADII.Scholze.RelativeTotal.Precision
