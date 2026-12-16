module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LocalZero
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Complete II.3.8.4.1. Testing isomorphisms after sheafification
on arbitrary products of cells. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti
universe u

variable (p : ℕ) [Fact p.Prime]
variable [HasSheafify (topology.{u} p) AddCommGrpCat.{u+1}]

/-- An isomorphism on products of cells gives rise to
an isomorphism after sheafification, by killing both obstructions. -/
public theorem iso_of_products {F G : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}} (f : F ⟶ G)
    (h : ∀ (ι : Type u) (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsCell p (A i)],
      IsIso (f.app (op (op (CommRingCat.of (∀ i, A i)))))) :
    IsIso ((presheafToSheaf (topology p) AddCommGrpCat.{u+1}).map f) := by
  let S := presheafToSheaf (topology.{u} p) AddCommGrpCat.{u+1}
  have hm : Mono (S.map f) := by
    apply (Preadditive.mono_iff_isZero_kernel _).mpr
    refine IsZero.of_iso ?_ (PreservesKernel.iso S f).symm
    apply sheafify_zero_on_products
    intro ι A _ _
    let U := op (op (CommRingCat.of (∀ i, A i)))
    let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj U
    have : IsIso (E.map f) := h ι A
    exact (isZero_kernel_of_mono (E.map f)).of_iso (PreservesKernel.iso E f)
  have he : Epi (S.map f) := by
    apply (Preadditive.epi_iff_isZero_cokernel _).mpr
    refine IsZero.of_iso ?_ (PreservesCokernel.iso S f).symm
    apply sheafify_zero_on_products
    intro ι A _ _
    let U := op (op (CommRingCat.of (∀ i, A i)))
    let E := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj U
    have : IsIso (E.map f) := h ι A
    exact (isZero_cokernel_of_epi (E.map f)).of_iso (PreservesCokernel.iso E f)
  exact Balanced.isIso_of_mono_of_epi (S.map f)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
