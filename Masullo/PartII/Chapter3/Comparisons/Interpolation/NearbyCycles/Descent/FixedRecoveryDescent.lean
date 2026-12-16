module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryRow
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcEvaluationRow

/-! Complete II.3.8.4.1. Descent for injective complexes on perfect
marked tests, computed by the given presentation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology PrimeComparison
open scoped Simplicial
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T} (he : H = Ideal.span {e})
    (D : RelativeCech p R)

local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)

open LiftConstants ResidueFibre Generic HomologicalComplex
attribute [local instance] AffineCris.cochainSigns

variable (I : CochainComplex (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) ℕ)

/-- Sections of a sheaf complex on the perfected simplices. -/
@[expose] public def diagram : SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  simplices he D ⋙ (((sheafToPresheaf _ _).mapHomologicalComplex _).obj I).asFunctor

/-- Projection of compatible families on the universal terms. -/
@[expose] public def augmentation :
    (Functor.const SimplexCategory).obj (((sections p R).mapHomologicalComplex _).obj I) ⟶
      diagram he D I where
  app a :=
    { f := fun i ↦ limit.π (I.X i).obj ((simplices he D).obj a)
      comm' := fun _ _ _ ↦ (limMap_π (I.d _ _).hom _).symm }
  naturality a b θ := by
    erw [Functor.const_obj_map, Category.id_comp]
    apply HomologicalComplex.hom_ext
    intro i
    exact (limit.w (I.X i).obj ((simplices he D).map θ)).symm

/-- The row calculation uses only injectivity of the sheaf in one degree. -/
public theorem rows (n : ℕ) [Injective (I.X n)] :
    QuasiIso (rowAugmentation (augmentation he D I) n) := by
  have := injective (I.X n)
  let a := augmentation he D I
  let u := ArcResolution.evaluateRow (diagram he D I) n
  apply (quasiIso_iff_comp_right (rowAugmentation a n) u.hom).mp
  exact row he D (I.X n).obj _ (ArcResolution.evaluateRow_zero a n)

/-- The total augmentation computes sections of a complex of injectives
on the marked site. Exactness of ordinary global sections is not required. -/
public theorem descent [∀ n, Injective (I.X n)] :
    QuasiIso (totalAugmentation (augmentation he D I)) :=
  totalAugmentation_quasiIso _ (fun n ↦ rows he D I n)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
