module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRegular
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Cone

/-! Complete II.3.8.4.1. A reduction test on the actual map from
degree-zero cycles to integral étale sections. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Category Limits Pretriangulated DerivedCategory HomologySequence
open AlgebraicGeometry PrimeComparison.EtaleCoefficients PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => homologyFunctor AddCommGrpCat i

/-- Positive-degree integral cohomology admits unique division by m
whenever the positive finite-coefficient groups vanish. -/
public theorem divide (Y : Scheme.{u}) (m : ℕ) [NeZero m]
    (hz : ∀ i : ℤ, 0 < i → IsZero ((H i).obj (value Y m))) (i : ℤ) (hi : 0 < i) :
    IsIso (m • 𝟙 ((H i).obj (integralValue Y))) := by
  let t := Triangle.mk (m • 𝟙 (integralValue Y)) (fromIntegral Y m) (integralBoundary Y m)
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul]
  have : Epi ((H i).map (m • 𝟙 (integralValue Y))) :=
    (epi_homologyMap_mor₁_iff t (integral_triangle Y m) i).mpr ((hz i hi).eq_of_tgt _ _)
  have : Mono ((H i).map (m • 𝟙 (integralValue Y))) := by
    by_cases h : i = 1
    · subst i
      exact regular_one Y m
    exact (mono_homologyMap_mor₁_iff t (integral_triangle Y m) (i-1) i).mpr
      ((hz (i-1) (by omega)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

private theorem transport {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    (m : ℕ) (e : X ≅ Y) (h : IsIso (m • 𝟙 X)) : IsIso (m • 𝟙 Y) := by
  rw [← isIso_comp_left_iff e.hom, Preadditive.comp_nsmul, comp_id,
    ← id_comp e.hom, ← Preadditive.nsmul_comp]
  infer_instance

private theorem invert (m : ℕ) (t : Triangle (DerivedCategory AddCommGrpCat.{u}))
    (ht : t ∈ distTriang _)
    (a : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj t.obj₁))
    (b : ∀ i : ℤ, i < 0 → IsZero ((H i).obj t.obj₂))
    (h : IsIso ((H 0).map t.mor₁))
    (d : ∀ i : ℤ, 0 < i → IsIso (m • 𝟙 ((H i).obj t.obj₂))) :
    IsIso (m • 𝟙 t.obj₃) := by
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hm (j : ℤ) : Mono ((H j).map t.mor₁) := by
    by_cases hj : j = 0
    · subst j; infer_instance
    exact ⟨fun _ _ _ ↦ (a j hj).eq_of_tgt _ _⟩
  have zero := (mono_homologyMap_mor₁_iff t ht i (i+1)).mp (hm _)
  by_cases hi : 0 < i
  · have : Mono ((H i).map t.mor₂) :=
      (mono_homologyMap_mor₂_iff t ht i).mpr ((a i hi.ne').eq_of_src _ _)
    have : Epi ((H i).map t.mor₂) := (epi_homologyMap_mor₂_iff t ht i (i+1)).mpr zero
    have := isIso_of_mono_of_epi ((H i).map t.mor₂)
    exact transport m (asIso ((H i).map t.mor₂)) (d i hi)
  have he : Epi ((H i).map t.mor₁) := by
    by_cases hj : i = 0
    · subst i; infer_instance
    exact ⟨fun _ _ _ ↦ (b i (by omega)).eq_of_src _ _⟩
  have hz : IsZero ((H i).obj t.obj₃) :=
    (exact₃ t ht i (i+1)).isZero_X₂ ((epi_homologyMap_mor₁_iff t ht i).mp he) zero
  exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero

/-- It suffices to identify degree zero and check concentration
for the finite étale coefficients. -/
public theorem criterion (Y : Scheme.{u}) (m : ℕ) [NeZero m]
    (hz : ∀ i : ℤ, 0 < i → IsZero ((H i).obj (value Y m)))
    {A K : DerivedCategory AddCommGrpCat.{u+1}} (f : A ⟶ K)
    (e : K ≅ integralValue Y)
    (a : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj A))
    (b : ∀ i : ℤ, i < 0 → IsZero ((H i).obj K))
    (h : IsIso ((H 0).map f)) :
    IsIso ((derivedReduction m).map f) := by
  obtain ⟨Z, g, l, ht⟩ := distinguished_cocone_triangle f
  apply Primary.reduction_of_triangle m _ ht
  exact invert m _ ht a b h fun i hi ↦
    transport m ((H i).mapIso e.symm) (divide Y m hz i hi)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
