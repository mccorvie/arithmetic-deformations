module

public import Masullo.AppendixA.Relative.Construction.ChartQuotient
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Cohomology of the termwise reduction at a regular element. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory AlgebraicGeometry HomologicalComplex
open Masullo.ADII.Scholze GlobalFibre RelativeNerve SpecialComparison.GaussManin

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)
  (ι : ℤ →+* A) (π : A →+* B) (t : A)

local notation "upN" => ComplexShape.up ℕ
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex (forgetChartScalars X ι) upN
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ B)) upN
local notation "P" => relChartComplex f G
local notation "Gπ" => G ⋙ CategoryTheory.Functor.mapHomologicalComplex (ModuleCat.extendScalars π) upN
local notation "L" => relChartComplex f Gπ
local notation "η" => (CategoryTheory.Adjunction.unit (ModuleCat.extendRestrictScalarsAdj π))
local notation "θ" => (CategoryTheory.Functor.map W (chartScalar X P t))

variable (j : ℤ)
local notation "M" => relCoh f G j
local notation "N" => relCoh f Gπ j
local notation "H" => chartH X j
local notation "A₁" => ModuleCat.restrictScalars ι
local notation "B₁" => ModuleCat.restrictScalars (algebraMap ℤ B)

private theorem mono_chart (hf : ι.Flat) (hr : IsSMulRegular M t) : Mono ((H).map θ) := by
  let a := (chartH_comparison ι f G hf j).val
  let g := (A₁).map (t • 𝟙 M)
  have hg : Mono g := (ModuleCat.mono_iff_injective _).mpr hr
  have ha : a.hom ≫ (H).map θ = g ≫ a.hom := ((chartH_comparison ι f G hf j).property t).symm
  have : (H).map θ = a.inv ≫ g ≫ a.hom := by rw [← ha, a.inv_hom_id_assoc]
  rw [this]
  infer_instance

private theorem transfer_kernel {B C D E : ModuleCat.{0} ℤ}
    (u : B ≅ C) (v : D ≅ E) (g : B ⟶ B) (l : C ⟶ C) (q : C ⟶ D)
    (h : g ≫ u.hom = u.hom ≫ l) (hk : ∀ y, q y = 0 → ∃ x, l x = y)
    (y : B) (hy : (u.hom ≫ q ≫ v.hom) y = 0) :
    ∃ x : B, g x = y := by
  have hv : Function.Injective v.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hu : Function.Injective u.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨z, hz⟩ := hk (u.hom y) (hv (hy.trans (map_zero v.hom.hom).symm))
  obtain ⟨x, hx⟩ := u.toLinearEquiv.surjective z
  exact ⟨x, hu ((ConcreteCategory.congr_hom h x).trans ((congrArg l hx).trans hz))⟩

/-- The map to the cohomology of termwise reduction is surjective and
has the expected kernel if the next cohomology module has no t-torsion. -/
theorem quotientH (hf : ι.Flat) (hb : (algebraMap ℤ B).Flat)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t})
    (hr : ∀ E n, IsSMulRegular ((G.obj E).X n) t)
    (hj : IsSMulRegular (relCoh f G (j+1)) t) :
    ∃ q : M ⟶ (ModuleCat.restrictScalars π).obj N, Function.Surjective q ∧
      ∀ x, q x = 0 ↔ ∃ y : M, t • y = x := by
  let a := (chartH_comparison ι f G hf j).val
  let b := (chartH_comparison (algebraMap ℤ B) f Gπ hb j).val
  let p := (H).map (quotientChart f G ι π)
  let u := a.hom ≫ p ≫ b.inv
  have hu (r : A) : (A₁).map (r • 𝟙 M) ≫ u = u ≫ (B₁).map (π r • 𝟙 N) := by
    have h := congrArg (H).map (quotientChart_scalar f G ι π r)
    rw [Functor.map_comp, Functor.map_comp] at h
    apply (cancel_mono b.hom).mp
    unfold u p
    rw [Category.assoc, Category.assoc, Category.assoc, b.inv_hom_id, Category.comp_id,
      ← Category.assoc, (chartH_comparison ι f G hf j).property r, Category.assoc, h]
    rw [Category.assoc, (chartH_comparison (algebraMap ℤ B) f Gπ hb j).property,
      Category.assoc, Category.assoc, b.inv_hom_id_assoc]
  let q : M ⟶ (ModuleCat.restrictScalars π).obj N := ModuleCat.ofHom
    (X := M) (Y := (ModuleCat.restrictScalars π).obj N)
    { toFun := fun x => u x
      map_add' := fun x y => map_add u.hom x y
      map_smul' := fun r x => ConcreteCategory.congr_hom (hu r) x }
  have h := quotientChart_exact f G ι π t hs hk hr j
  have he : Epi p := h.2 (mono_chart f G ι t (j+1) hf hj)
  refine ⟨q, (ModuleCat.epi_iff_surjective u).mp (by unfold u; infer_instance), fun x => ⟨?_, ?_⟩⟩
  · exact transfer_kernel a b.symm ((A₁).map (t • 𝟙 M)) ((H).map θ) p
      ((chartH_comparison ι f G hf j).property t) ((ShortComplex.moduleCat_exact_iff _).mp h.1) x
  · rintro ⟨y, rfl⟩
    have ht : π t = 0 := by
      apply RingHom.mem_ker.mp
      rw [hk]
      exact Ideal.subset_span rfl
    exact (q.hom.map_smul t y).trans
      ((ModuleCat.restrictScalars.smul_def π t (q y)).trans (by rw [ht, zero_smul]; rfl))

end Masullo.ADI.Scholze.Construction
