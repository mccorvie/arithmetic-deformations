module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Inversion
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! Complete II.3.8.4.1. Reduction equivalences in the bounded below
derived category are preserved by triangulated functors. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Category Pretriangulated CochainComplex DerivedCategory
open PrimeComparison.FiniteFixed LiftConstants
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- If derived reduction inverts f then any additive triangulated
functor from the bounded below category has the same property. -/
public theorem preserve (m : ℕ) {X Y : DerivedCategory.Plus C} (f : X ⟶ Y)
    (F : DerivedCategory.Plus C ⥤ DerivedCategory D)
    [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (hf : IsIso ((PrimeComparison.FiniteFixed.derivedReduction m).map (DerivedCategory.Plus.ι.map f))) :
    IsIso ((PrimeComparison.FiniteFixed.derivedReduction m).map (F.map f)) := by
  obtain ⟨Z, g, k, ht⟩ := distinguished_cocone_triangle f
  let t := Triangle.mk f g k
  let I := DerivedCategory.Plus.ι (C := C)
  have hi : IsIso (m • 𝟙 (I.obj Z)) :=
    (Primary.reduction_iff m _ (I.map_distinguished t ht)).mp hf
  have : IsIso (m • 𝟙 Z) := by
    have : IsIso (I.map (m • 𝟙 Z)) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      exact hi
    exact isIso_of_fully_faithful I _
  apply Primary.reduction_of_triangle m _ (F.map_distinguished t ht)
  change IsIso (m • 𝟙 (F.obj Z))
  rw [← F.map_id, ← Functor.map_nsmul]
  infer_instance

/-- Apply a bounded below right derived functor to an actual
cochain comparison invertible after derived reduction. -/
public theorem right_derived [EnoughInjectives C] (m : ℕ)
    {K L : CochainComplex.Plus C} (f : K ⟶ L)
    (G : C ⥤ D) [G.Additive] (h : QuasiIso ((reduction m).map f.hom)) :
    IsIso ((PrimeComparison.FiniteFixed.derivedReduction m).map
      ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
        (DerivedCategory.Plus.Q.map f))) :=
  preserve m (DerivedCategory.Plus.Q.map f) (G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)
    ((isIso_derivedReduction_map_iff m f.hom).mpr h)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
