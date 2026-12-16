module

public import Masullo.AppendixA.Relative.Construction.AlgebraLaws
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ChainModel
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction

/-! The strict algebra of the special fibre of the expanded relative nerve. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory HomologicalComplex Masullo.ADII.Higher
open Masullo.ADII (h)
open Masullo.ADII.Hab
open Masullo.ADII.Scholze RelativeTotal RelativeNerve
open Masullo.ADII.Scholze.RelFrame.Precision (gen map_gen)
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
local notation "oneI" => FintypeCat.of (Fin 1)

section
variable {T V : Type} [CommRing T] [CommRing V] (π : T →+* V)
local notation "U" => ModuleCat.restrictScalars π
local notation "D" => totalDerivedExtensionScalars π

/-- Under the derived adjunction the ordinary extension unit gives
exactly the canonical derived comparison map. -/
theorem adjoint_unit (P : CochainComplex (ModuleCat.{0} T) ℤ) :
    ((D).adjunction.homEquiv _ _).symm
      (DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj π).mapHomologicalComplex
        (ComplexShape.up ℤ)).unit.app P) ≫ (U).mapDerivedCategoryFactors.inv.app _) =
        (D).comparison.app P := by
  apply ((D).adjunction.homEquiv _ _).injective
  erw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  exact (@derivedExtensionScalarsAdjunction_unit_app.{0,0,0} _ _ _ _ π _ _
    (D).functor (D).comparison (D).isLeftDerived P).symm

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "K" => chainModel F
local notation "U" => ModuleCat.restrictScalars (constAug R)
local notation "D" => totalDerivedExtensionScalars (constAug R)

theorem aug_surj (R : Type) [CommRing R] : Function.Surjective (constAug R) :=
  fun r => ⟨constIncl R r, constAug_constIncl r⟩

/-- Each positive level computes derived specialization by ordinary reduction. -/
theorem levels_compute (E : Sm) :
    ComputesLevels («A» := CommRingCat.of (A)) (B := CommRingCat.of R) (constAug R) ((K).obj E) := by
  intro I _
  let e := RingHom.quotientKerEquivOfSurjective (aug_surj R)
  exact isIso_baseChange_comparison_comp_flat (Ideal.Quotient.mk (RingHom.ker (constAug R)))
    e.toRingHom (.of_bijective e.bijective) _
    (Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ (RelativeTotal.ker_constAug R)
      (parameter_regular R) _ (RelativeAlgebra.level_regular ((relativeNerve F).obj E) _
        (relativeNerve_regular F E) I))

/-- The actual levelwise strict reduction of the relative chain model. -/
@[expose] def reduced : Sm ⥤ ChainAlgebra (CommRingCat.of R) :=
  quotientAlgebra («A» := CommRingCat.of (A)) (B := CommRingCat.of R) (constAug R) K (aug_surj R) (levels_compute F)

@[expose] def reduction (E : Sm) (I : FintypeCat.{0}) (n : ℤ) :
    (((K).obj E).level I).X n →+ (((reduced F).obj E).level I).X n :=
  gen (constAug R) _

theorem reduction_preserves (E : Sm) :
    PreservesAlgebra (constAug R) ((K).obj E) ((reduced F).obj E) (reduction F E) :=
  preserves_algebra («A» := CommRingCat.of (A)) (B := CommRingCat.of R) (constAug R) _ (aug_surj R) (levels_compute F E)

theorem reduction_natural {E E' : Sm} (f : E ⟶ E') (I : FintypeCat.{0}) (n : ℤ) x :
    ((((reduced F).map f).app I).f n).hom (reduction F E I n x) =
      reduction F E' I n (((((K).map f).app I).f n).hom x) :=
  map_gen (constAug R) ((((K).map f).app I).f n) x

theorem reduction_adjoint (E : Sm) :
    ∃ ρC : ((K).obj E).level oneI ⟶ ((U).mapHomologicalComplex (.up ℤ)).obj
      (((reduced F).obj E).level oneI),
      (∀ n x, (ρC.f n).hom x = reduction F E oneI n x) ∧
      IsIso (((D).adjunction.homEquiv _ _).symm
        (DerivedCategory.Q.map ρC ≫ (U).mapDerivedCategoryFactors.inv.app _)) := by
  refine ⟨((ModuleCat.extendRestrictScalarsAdj (constAug R)).mapHomologicalComplex
    (ComplexShape.up ℤ)).unit.app _, fun n x => rfl, ?_⟩
  erw [adjoint_unit]
  exact levels_compute F E _ ⟨0⟩

end Masullo.ADI.Scholze.Construction
