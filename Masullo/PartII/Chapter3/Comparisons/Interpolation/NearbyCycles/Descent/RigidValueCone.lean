module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcConeDivision

/-! Complete II.3.8.4.1. Reduction of maps between complexes with no first
cohomology torsion. The degree-zero comparison is functorial in the map. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidValue
universe u


open CategoryTheory Limits CochainComplex DerivedCategory HomologySequence
open PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
local notation:max "H" i:arg => DerivedCategory.homologyFunctor AddCommGrpCat i

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

private theorem reflects (m : ℕ) {A B : AddCommGrpCat.{u}} (g : A ⟶ B)
    (hg : IsIso g) : ArcFinite.ReflectsDivision m g := by
  rintro x ⟨y, hy⟩
  refine ⟨inv g y, ?_⟩
  rw [← map_nsmul, hy, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id]
  rfl

private theorem onto (m : ℕ) (f : K ⟶ L) (h : IsIso ((H 0).map (Q.map f)))
    (hr : Mono ((H 1).map (m • 𝟙 (Q.obj L)))) :
    Epi ((H 0).map (Q.map ((reduction m).map f))) := by
  have ht := mappingCone_triangle_distinguished (m • 𝟙 L)
  have hm : Mono ((H 1).map (Q.map (m • 𝟙 L))) := by
    rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have he : Epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 L)))) :=
    (epi_homologyMap_mor₂_iff _ ht 0 1).mpr ((mono_homologyMap_mor₁_iff _ ht 0 1).mp hm)
  have e : mappingCone.inr (m • 𝟙 K) ≫ (reduction m).map f =
      f ≫ mappingCone.inr (m • 𝟙 L) :=
    (mappingCone.triangleMap (m • 𝟙 K) (m • 𝟙 L) f f (by simp)).comm₂
  have : Epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 K))) ≫
      (H 0).map (Q.map ((reduction m).map f))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, e, Q.map_comp, Functor.map_comp]
    infer_instance
  exact epi_of_epi ((H 0).map (Q.map (mappingCone.inr (m • 𝟙 K)))) _

/-- For two reductions concentrated in degree zero, an isomorphism on integral
degree zero suffices if the first cohomology groups have no m-torsion. -/
public theorem quasi (m : ℕ) (f : K ⟶ L) (h : IsIso ((H 0).map (Q.map f)))
    (hk : Mono ((H 1).map (m • 𝟙 (Q.obj K)))) (hl : Mono ((H 1).map (m • 𝟙 (Q.obj L))))
    (ak : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj (Q.obj ((reduction m).obj K))))
    (al : ∀ i : ℤ, i ≠ 0 → IsZero ((H i).obj (Q.obj ((reduction m).obj L)))) :
    QuasiIso ((reduction m).map f) := by
  rw [← isIso_Q_map_iff_quasiIso AddCommGrpCat]
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro i
  by_cases hi : i = 0
  · subst i
    have := ArcFinite.cone m f (reflects m _ h) hk
    have := onto m f h hl
    exact isIso_of_mono_of_epi _
  exact isIso_of_source_target_iso_zero _ (ak i hi).isoZero (al i hi).isoZero

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidValue
