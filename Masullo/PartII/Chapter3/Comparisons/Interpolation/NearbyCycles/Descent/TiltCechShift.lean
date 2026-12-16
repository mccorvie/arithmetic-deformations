module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechLift
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoverySections

/-! Complete II.3.8.4.1. Stability of the Čech basis property under
dimension shifting along injective sheaves. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory Limits Opposite
variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology Cᵒᵖ}
    [HasSheafify J AddCommGrpCat.{u+1}]

local notation "F(" A ")" => opOp C ⋙ A

private theorem on_sections {S : ShortComplex (Sheaf J AddCommGrpCat.{u+1})} (hS : S.ShortExact) (Z : C) :
    Function.Injective (S.f.hom.app (op (op Z))) ∧
      Function.Exact (S.f.hom.app (op (op Z))) (S.g.hom.app (op (op Z))) := by
  let E := sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op (op Z))
  have he := hS.exact.map_of_mono_of_preservesKernel E hS.mono_f (by infer_instance)
  have := hS.mono_f
  exact ⟨(AddCommGrpCat.mono_iff_injective (E.map S.f)).mp (by infer_instance),
    (ShortComplex.ab_exact_iff_function_exact _).mp he⟩

/-- If a kernel admits a basis of exact Čech rows, taking sections
preserves surjectivity and the quotient by the kernel in an injective
sheaf admits the same kind of basis. -/
public theorem CechBasis.shift {S : ShortComplex (Sheaf J AddCommGrpCat.{u+1})} (hS : S.ShortExact)
    [Injective S.X₂] (ha : CechBasis J (F(S.X₁.obj))) :
    (∀ Z : C, Epi (S.g.hom.app (op (op Z)))) ∧ CechBasis J (F(S.X₃.obj)) := by
  have hi := fun Z ↦ (on_sections hS Z).1
  have he := fun Z ↦ (on_sections hS Z).2
  have hl := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u+1} S.g).mpr hS.epi_g
  have hg := ha.surj S.f S.g hi he hl
  refine ⟨fun Z ↦ (AddCommGrpCat.epi_iff_surjective _).mpr (hg Z), ?_⟩
  intro X U hu
  obtain ⟨Y, f, D, hf, hc, h⟩ := ha X U hu
  have := FixedRecovery.injective S.X₂
  exact ⟨Y, f, D, hf, hc, D.quotient (Functor.whiskerLeft (opOp C) S.f.hom)
    (Functor.whiskerLeft (opOp C) S.g.hom) hi he hg h (D.injective_positive _)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
