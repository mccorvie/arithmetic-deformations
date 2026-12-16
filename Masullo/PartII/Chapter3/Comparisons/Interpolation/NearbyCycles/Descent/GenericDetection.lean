module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericLocal

/-! Complete II.3.8.4.1. An additive functor on complexes transports the
criterion for equivalence modulo m to the scalar on the cone. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Category Limits HomologicalComplex CochainComplex DerivedCategory
open PrimeComparison.FiniteFixed
section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
local notation "Z" => ComplexShape.up ℤ

private theorem conjugate [HasDerivedCategory D] (m : ℕ) {K L : DerivedCategory D} (e : K ≅ L)
    (h : IsIso (m • 𝟙 K)) : IsIso (m • 𝟙 L) := by
  rw [← isIso_comp_left_iff e.hom, Preadditive.comp_nsmul, comp_id,
    ← id_comp e.hom, ← Preadditive.nsmul_comp]
  infer_instance

private theorem cone (m : ℕ) (G : C ⥤ D) [G.Additive]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso ((reduction m).map ((G.mapHomologicalComplex Z).map f)) ↔
      QuasiIso ((G.mapHomologicalComplex Z).map (m • 𝟙 (mappingCone f))) := by
  let := HasDerivedCategory.standard D
  let F := G.mapHomologicalComplex Z
  have e := Q.mapIso (mappingCone.mapHomologicalComplexIso f G)
  have h := Primary.reduction_iff m _ (mappingCone_triangle_distinguished (F.map f))
  change IsIso ((derivedReduction m).map (Q.map (F.map f))) ↔
    IsIso (m • 𝟙 (Q.obj (mappingCone (F.map f)))) at h
  rw [isIso_derivedReduction_map_iff] at h
  rw [h, ← isIso_Q_map_iff_quasiIso D, Functor.map_nsmul, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact ⟨conjugate m e.symm, conjugate m e⟩

end

local notation "Z" => ComplexShape.up ℤ
variable {C : Type*} [Category* C]

/-- A mod-m equivalence on one covering refinement of each object
gives a mod-m equivalence of the associated sheaf complexes. -/
public theorem local_reduction (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] (m : ℕ)
    {K L : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ} (g : K ⟶ L)
    (h : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      QuasiIso ((reduction m).map
        ((((evaluation _ _).obj (Opposite.op Y)).mapHomologicalComplex Z).map g))) :
    QuasiIso ((reduction m).map (((presheafToSheaf J _).mapHomologicalComplex Z).map g)) := by
  apply (cone m _ g).mpr
  apply local_quasi J
  intro X
  obtain ⟨Y, f, hf, hy⟩ := h X
  exact ⟨Y, f, hf, (cone m _ g).mp hy⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
