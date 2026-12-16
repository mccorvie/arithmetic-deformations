module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Abutment
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-!
# The hypercohomology sequence of a connective object

Use the canonical truncations on the bounded-below derived category. The
interval from `j` to `j+1` is the cohomology object in degree `j`, placed
in degree `j`. The full interval is the original complex.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows DerivedCategory

universe u v w t s l

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    {R : Type t} [CommRing R] [HasDerivedCategory.{l} (ModuleCat.{s} R)]
    [EnoughInjectives A] (G : A ⥤ ModuleCat.{s} R) [G.Additive] (K : Plus A)

private def truncationObject : Abelian.SpectralObject (ModuleCat.{s} R) EInt :=
  (((Plus.TStructure.t.spectralObject K).mapTriangulatedFunctor
    G.rightDerivedFunctorPlus).mapHomologicalFunctor (Plus.homologyFunctor _ 0))

private theorem successor_le {n : ℤ} {i : EInt} (h : n < i) :
    ((n + 1 : ℤ) : EInt) ≤ i := by
  induction i using WithBotTop.rec with
  | bot => simp at h
  | top => exact le_top
  | coe i =>
    rw [WithBotTop.coe_lt_coe] at h
    exact WithBotTop.coe_le_coe.mpr (by omega)

private theorem firstQuadrant [K.IsGE 0] : (truncationObject G K).IsFirstQuadrant where
  isZero₁ i j hij hj n := by
    let T := Plus.TStructure.t (C := A)
    have h := (T.eTruncGE.obj i).map_isZero (T.isZero_eTruncLT_obj_obj K 0 j hj)
    have := T.isGE_of_isZero h (n + 1)
    have := G.isGE_rightDerivedFunctorPlus_obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K)) (n + 1)
    exact Plus.isZero_homology_of_isGE (G.rightDerivedFunctorPlus.obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K))) (n + 1) n (by omega)
  isZero₂ i j hij n hi := by
    let T := Plus.TStructure.t (C := A)
    have := T.isGE_eTruncGE_obj_obj (n + 1) i (successor_le hi) ((T.eTruncLT.obj j).obj K)
    have := G.isGE_rightDerivedFunctorPlus_obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K)) (n + 1)
    exact Plus.isZero_homology_of_isGE (G.rightDerivedFunctorPlus.obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K))) (n + 1) n (by omega)

private def oneStep (i j : ℤ) :
    ((truncationObject G K).H (i + j)).obj (mk₁ (homOfLE
      (show (j : EInt) ≤ ((j + 1 : ℤ) : EInt) by simp))) ≅
      (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
        ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))) :=
  (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ (i + j)).mapIso
    ((Plus.truncGELTIsoHomologyFunctorCompSingleFunctor j).app K) ≪≫
  (Plus.singleFunctorCompHomologyFunctorShiftIso G.rightDerivedFunctorPlus i j).app _

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Hypercohomology for a
connective complex and an additive functor to modules. The spectral sequence
is constructed by applying the right derived functor to truncation triangles.
The model `M` identifies the groups on which to realize the filtration. -/
public theorem hypercohomology [K.IsGE 0] (M : ℕ → ModuleCat.{s} R)
    (e : ∀ d : ℕ, Nonempty ((Plus.homologyFunctor _ d).obj
      (G.rightDerivedFunctorPlus.obj K) ≅ M d)) :
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{s} R),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
        (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule R (M d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d → ∀ (r : ℤ) (_hr : (d : ℤ) + 2 ≤ r),
          Nonempty ((E.page r (by omega)).X (i,j) ≅
            ModuleCat.of R (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  let X := truncationObject G K
  have : X.IsFirstQuadrant := firstQuadrant G K
  obtain ⟨h₂, hF⟩ := firstQuadrant_abutment X M e
  exact ⟨X.E₂SpectralSequenceNat, fun i j => ⟨(h₂ i j).some ≪≫ oneStep G K i j⟩, hF⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
