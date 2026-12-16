module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularSquare
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueComparison

/-! Complete II.3.8.4.1. The map to the fibre given by the zero
homotopy is compatible with regular reduction. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
universe u

open CategoryTheory Limits Preadditive LiftConstants HomologicalComplex CochainComplex
variable {C : Type*} [Category* C] [Abelian C] {m : ℕ}
variable {S T : ShortComplex (CochainComplex C ℤ)}
open HomComplex PrimeComparison.FiniteFixed
attribute [local implicit_reducible] mappingCocone

/-- The canonical map associated to the zero composite, with no choices. -/
@[expose] public def into (S : ShortComplex (CochainComplex C ℤ)) :
    S.X₁ ⟶ mappingCocone S.g :=
  mappingCocone.lift _ S.f 0 (by simp [S.zero])

/-- First projection of this lift. -/
public theorem into_fst (S : ShortComplex (CochainComplex C ℤ)) :
    into S ≫ mappingCocone.fst S.g = S.f :=
  mappingCocone.lift_fst _ _ _ _

private theorem into_component (S : ShortComplex (CochainComplex C ℤ)) (i : ℤ) :
    (into S).f i = S.f.f i ≫ (mappingCocone.inl S.g).v i i (add_zero _) := by
  rw [← Category.comp_id ((into S).f i), ← mappingCocone.id_X S.g i (i + -1) rfl]
  simp [into, comp_add, ← Category.assoc]

/-- Naturality in all three terms, including the shift of the second one. -/
public theorem into_natural (u : S ⟶ T) :
    into S ≫ (mappingCone.map S.g T.g u.τ₂ u.τ₃ u.comm₂₃.symm)⟦(-1 : ℤ)⟧' =
      u.τ₁ ≫ into T := by
  ext i
  have h := HomologicalComplex.congr_hom u.comm₁₂ i
  rw [comp_f, comp_f] at h
  erw [comp_f, comp_f, into_component, into_component, ← Category.assoc (u.τ₁.f i), h, Category.assoc, Category.assoc]
  simp [mappingCocone.inl, mappingCone.map,
    Cochain.rightShift_v (n := -1) _ _ _ _ i _ _ (i + -1) (by lia)]

/-- Reduction of the canonical arrow into a fibre can be tested
on the canonical arrow into the corresponding reduced fibre. -/
public theorem into_iff (u : S ⟶ T) (h₁ : Presents m u.τ₁)
    (h₂ : Presents m u.τ₂) (h₃ : Presents m u.τ₃) :
    QuasiIso ((reduction m).map (into S)) ↔ QuasiIso (into T) :=
  reduction_iff _ _ _ _ (into_natural u) h₁ (present_fibre _ _ _ _ u.comm₂₃.symm h₂ h₃)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ResidueFibre
