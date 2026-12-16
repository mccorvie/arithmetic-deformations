module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Complete II.3.8.4.1. For a map of short exact sequences
the comparison on cones of the second arrows detects the comparison on
their kernels. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u


open CochainComplex CochainComplex.mappingCone DerivedCategory Pretriangulated
variable {C : Type*} [Category* C] [Abelian C]
  {S T : ShortComplex (CochainComplex C ℤ)}

private def rotateMap (f : S ⟶ T) :
    triangleRotateShortComplex S.f ⟶ triangleRotateShortComplex T.f where
  τ₁ := f.τ₂
  τ₂ := mappingCone.map S.f T.f f.τ₁ f.τ₂ f.comm₁₂.symm
  τ₃ := f.τ₁⟦(1 : ℤ)⟧'
  comm₁₂ := (triangleMap _ _ _ _ f.comm₁₂.symm).comm₂.symm
  comm₂₃ := (triangleMap _ _ _ _ f.comm₁₂.symm).comm₃.symm

private theorem rotate_exact (S : ShortComplex (CochainComplex C ℤ)) :
    (triangleRotateShortComplex S.f).ShortExact :=
  shortExact_of_degreewise_shortExact _
    (fun i ↦ (triangleRotateShortComplexSplitting S.f i).shortExact)

private def bridge (S : ShortComplex (CochainComplex C ℤ)) :
    mappingCone (inr S.f) ⟶ mappingCone S.g :=
  mappingCone.map _ _ (𝟙 _) (descShortComplex S)
    ((inr_descShortComplex S).trans (Category.id_comp _).symm)

private theorem bridge_iso (h : S.ShortExact) : QuasiIso (bridge S) := by
  let := HasDerivedCategory.standard C
  apply (isIso_Q_map_iff_quasiIso C _).mp
  exact isIso₃_of_isIso₁₂ (Q.mapTriangle.map (triangleMap (inr S.f) S.g
    (𝟙 _) (descShortComplex S) ((inr_descShortComplex S).trans (Category.id_comp _).symm)))
    (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _)
    ((isIso_Q_map_iff_quasiIso C (𝟙 S.X₂)).mpr inferInstance)
    ((isIso_Q_map_iff_quasiIso C _).mpr (quasiIso_descShortComplex h))

private theorem natural (f : S ⟶ T) :
    mappingCone.map (inr S.f) (inr T.f) f.τ₂ (rotateMap f).τ₂ (rotateMap f).comm₁₂.symm ≫
      bridge T = bridge S ≫ mappingCone.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm := by
  unfold bridge
  erw [← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 1
  · rw [Category.comp_id, Category.id_comp]
  · exact map_descShortComplex S T f

/-- The cone of a surjection is its kernel shifted by one, naturally
for a diagram of short exact sequences. -/
public theorem cone_iff (f : S ⟶ T) (hs : S.ShortExact) (ht : T.ShortExact) :
    QuasiIso (mappingCone.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm) ↔ QuasiIso f.τ₁ := by
  have := bridge_iso hs
  have := bridge_iso ht
  let v := rotateMap f
  let b := mappingCone.map (inr S.f) (inr T.f) f.τ₂ v.τ₂ v.comm₁₂.symm
  have h : QuasiIso (mappingCone.map S.g T.g f.τ₂ f.τ₃ f.comm₂₃.symm) ↔ QuasiIso b := by
    rw [← quasiIso_iff_comp_left (bridge S), ← natural]
    exact quasiIso_iff_comp_right b (bridge T)
  have := quasiIso_descShortComplex (rotate_exact S)
  have := quasiIso_descShortComplex (rotate_exact T)
  refine h.trans ?_
  rw [← quasiIso_iff_comp_right b (descShortComplex (triangleRotateShortComplex T.f))]
  have eq : b ≫ descShortComplex (triangleRotateShortComplex T.f) =
      descShortComplex (triangleRotateShortComplex S.f) ≫ f.τ₁⟦(1 : ℤ)⟧' :=
    map_descShortComplex _ _ v
  rw [eq, quasiIso_iff_comp_left, CochainComplex.quasiIso_shift_iff]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
