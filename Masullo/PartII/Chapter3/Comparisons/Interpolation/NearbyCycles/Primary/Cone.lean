module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage

/-! Complete II.3.8.4.1. Inverting p on a cone detects arrows inverted
by derived reduction. -/
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary

open CategoryTheory Category Pretriangulated CochainComplex DerivedCategory
open PrimeComparison.FiniteFixed
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

private theorem reduction_of_cone (p : ℕ) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : IsIso (p • 𝟙 (Q.obj (mappingCone f)))) :
    IsIso ((derivedReduction p).map (Q.map f)) := by
  rw [isIso_derivedReduction_map_iff, ← isIso_Q_map_iff_quasiIso C]
  have e : mappingCone.map f f (p • 𝟙 K) (p • 𝟙 L) (by simp) = p • 𝟙 (mappingCone f) := by
    ext i
    simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]
  have hz : Limits.IsZero (Q.obj (mappingCone (p • 𝟙 (mappingCone f)))) := by
    apply Triangle.isZero₃_of_isIso₁ _ (mappingCone_triangle_distinguished (p • 𝟙 (mappingCone f)))
    change IsIso (Q.map (p • 𝟙 (mappingCone f)))
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact h
  rw [← e] at hz
  apply (Triangle.isZero₃_iff_isIso₁ _
    (mappingCone_triangle_distinguished ((reduction p).map f))).mp
  exact hz.of_iso (Q.mapIso (exchangeIso f f (p • 𝟙 K) (p • 𝟙 L) (by simp)).symm)

/-- Reduction inverts the first arrow of a triangle whose third object
admits division by p. -/
public theorem reduction_of_triangle (p : ℕ) (T : Triangle (DerivedCategory C))
    (ht : T ∈ distTriang _) (h : IsIso (p • 𝟙 T.obj₃)) :
    IsIso ((derivedReduction p).map T.mor₁) := by
  obtain ⟨K, L, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).mp ht
  have h₃ : IsIso (p • 𝟙 (Q.obj (mappingCone f))) := by
    change IsIso (p • 𝟙 (Q.mapTriangle.obj (mappingCone.triangle f)).obj₃)
    rw [← isIso_comp_left_iff e.hom.hom₃, Preadditive.comp_nsmul, comp_id,
      ← id_comp e.hom.hom₃, ← Preadditive.nsmul_comp]
    infer_instance
  have h₁ := e.hom.comm₁
  change T.mor₁ ≫ e.hom.hom₂ = e.hom.hom₁ ≫ Q.map f at h₁
  have := reduction_of_cone p f h₃
  rw [← isIso_comp_right_iff _ ((derivedReduction p).map e.hom.hom₂),
    ← Functor.map_comp, h₁, Functor.map_comp]
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
