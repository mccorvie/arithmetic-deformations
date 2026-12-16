module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Cone

/-! Complete II.3.8.4.1. An arrow inverted by derived reduction
has a cone on which multiplication by the modulus is invertible. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary
open CategoryTheory Category Pretriangulated CochainComplex DerivedCategory
open PrimeComparison.FiniteFixed
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

private theorem invert_on_cone (p : ℕ) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : IsIso ((derivedReduction p).map (Q.map f))) :
    IsIso (p • 𝟙 (Q.obj (mappingCone f))) := by
  rw [isIso_derivedReduction_map_iff, ← isIso_Q_map_iff_quasiIso C] at h
  have hz := Triangle.isZero₃_of_isIso₁ _
    (mappingCone_triangle_distinguished ((reduction p).map f)) h
  have e : mappingCone.map f f (p • 𝟙 K) (p • 𝟙 L) (by simp) = p • 𝟙 (mappingCone f) := by
    ext i
    simp [mappingCone.ext_from_iff _ (i + 1) i rfl, mappingCone.map]
  have zero : Limits.IsZero (Q.obj (mappingCone (p • 𝟙 (mappingCone f)))) := by
    rw [← e]
    exact hz.of_iso (Q.mapIso (exchangeIso f f (p • 𝟙 K) (p • 𝟙 L) (by simp)))
  have hi : IsIso (Q.map (p • 𝟙 (mappingCone f))) :=
    (Triangle.isZero₃_iff_isIso₁ _
      (mappingCone_triangle_distinguished (p • 𝟙 (mappingCone f)))).mp zero
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hi
  exact hi

/-- The scalar cone exchange detects invertibility of a reduced arrow in
any distinguished triangle, without boundedness or flatness hypotheses. -/
public theorem reduction_iff (p : ℕ) (T : Triangle (DerivedCategory C))
    (ht : T ∈ distTriang _) :
    IsIso ((derivedReduction p).map T.mor₁) ↔ IsIso (p • 𝟙 T.obj₃) := by
  refine ⟨fun h ↦ ?_, reduction_of_triangle p T ht⟩
  obtain ⟨K, L, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).mp ht
  have h₁ := e.hom.comm₁
  change T.mor₁ ≫ e.hom.hom₂ = e.hom.hom₁ ≫ Q.map f at h₁
  have hf : IsIso ((derivedReduction p).map (Q.map f)) := by
    rw [← isIso_comp_left_iff ((derivedReduction p).map e.hom.hom₁),
      ← Functor.map_comp, ← h₁, Functor.map_comp]
    infer_instance
  have h₃ : IsIso (p • 𝟙 (Q.mapTriangle.obj (mappingCone.triangle f)).obj₃) :=
    invert_on_cone p f hf
  rw [← isIso_comp_right_iff _ e.hom.hom₃, Preadditive.nsmul_comp, id_comp,
    ← comp_id e.hom.hom₃, ← Preadditive.comp_nsmul]
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
