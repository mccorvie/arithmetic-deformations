module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Inversion
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Complete II.3.8.4.1. Single covering refinements detect quasi-isomorphisms
of presheaf maps after sheafification. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
universe u

open CategoryTheory Limits Opposite HomologicalComplex
variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}]

private theorem zero (F : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      IsZero (F.obj (op Y))) :
    IsZero ((presheafToSheaf J _).obj F) := by
  rw [IsZero.iff_id_eq_zero]
  let E := (presheafToSheaf J _).obj F
  apply ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv F E).injective
  suffices ∀ a b : F ⟶ E.obj, a = b from this _ _
  intro a b
  apply NatTrans.ext
  funext X
  obtain ⟨Y, f, hf, hy⟩ := h X.unop
  apply E.property.hom_ext_ofArrows (fun _ : Unit ↦ f) hf
  intro i
  rw [← a.naturality f.op, ← b.naturality f.op, hy.eq_of_src (a.app _) (b.app _)]

private theorem iso {F G : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (g : F ⟶ G)
    (h : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      IsIso (g.app (op Y))) :
    IsIso ((presheafToSheaf J _).map g) := by
  let S := presheafToSheaf J AddCommGrpCat.{u}
  have : Mono (S.map g) := by
    apply (Preadditive.mono_iff_isZero_kernel _).mpr
    refine IsZero.of_iso (zero J _ ?_) (PreservesKernel.iso S g).symm
    intro X
    obtain ⟨Y, f, hf, hy⟩ := h X
    let E := (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op Y)
    have : IsIso (E.map g) := hy
    exact ⟨Y, f, hf, (isZero_kernel_of_mono (E.map g)).of_iso (PreservesKernel.iso E g)⟩
  have : Epi (S.map g) := by
    apply (Preadditive.epi_iff_isZero_cokernel _).mpr
    refine IsZero.of_iso (zero J _ ?_) (PreservesCokernel.iso S g).symm
    intro X
    obtain ⟨Y, f, hf, hy⟩ := h X
    let E := (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op Y)
    have : IsIso (E.map g) := hy
    exact ⟨Y, f, hf, (isZero_cokernel_of_epi (E.map g)).of_iso (PreservesCokernel.iso E g)⟩
  exact Balanced.isIso_of_mono_of_epi (S.map g)

private theorem mapped {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (S : A ⥤ B) [S.Additive] [S.PreservesHomology] {X Y : ShortComplex A} (f : X ⟶ Y) :
    ShortComplex.QuasiIso (S.mapShortComplex.map f) ↔
      IsIso (S.map (ShortComplex.homologyMap f)) := by
  rw [ShortComplex.quasiIso_iff]
  exact (MorphismProperty.isomorphisms B).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (ShortComplex.homologyFunctorIso S)).app (Arrow.mk f))

/-- Test a complex of presheaves on one covering arrow per object. -/
public theorem local_quasi {I : Type*} {c : ComplexShape I}
    {K L : HomologicalComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) c} (g : K ⟶ L)
    (h : ∀ X : C, ∃ (Y : C) (f : Y ⟶ X), Sieve.ofArrows _ (fun _ : Unit ↦ f) ∈ J X ∧
      QuasiIso ((((evaluation _ _).obj (op Y)).mapHomologicalComplex c).map g)) :
    QuasiIso (((presheafToSheaf J _).mapHomologicalComplex c).map g) := by
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff]
  let r := (shortComplexFunctor _ c j).map g
  apply (mapped (presheafToSheaf J _) r).mpr
  apply iso J
  intro X
  obtain ⟨Y, f, hf, hy⟩ := h X
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op Y)
  exact ⟨Y, f, hf, (mapped E r).mp ((quasiIsoAt_iff _ j).mp ((quasiIso_iff _).mp hy j))⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericZero
