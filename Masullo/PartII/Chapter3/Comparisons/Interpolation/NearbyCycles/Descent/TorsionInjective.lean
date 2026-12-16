module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Complete II.3.8.4.1. Injectives on any site give divisible
groups of sections. The free abelian sheaf on a representable has
injective multiplication by every nonzero positive integer. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits
open Opposite
universe u v w


variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max v w}]

private def free (X : C) : Cᵒᵖ ⥤ AddCommGrpCat.{max v w} :=
  yoneda.obj X ⋙ uliftFunctor.{w,v} ⋙ AddCommGrpCat.free

private theorem regular (m : ℕ) (hm : m ≠ 0) (X : C) :
    Mono (m • 𝟙 (free.{u,v,w} X)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  let A := ULift.{w} (U.unop ⟶ X)
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{max v w}).obj U
  change Mono (E.map (m • 𝟙 (free.{u,v,w} X)))
  rw [Functor.map_nsmul, E.map_id]
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro x y h
  change m • (x : FreeAddCommGroup A) = m • y at h
  apply (FreeAddCommGroup.equivFinsupp A).injective
  apply nsmul_right_injective hm
  let e := FreeAddCommGroup.equivFinsupp A
  exact (map_nsmul e m (x : FreeAddCommGroup A)).symm.trans
    ((congrArg e h).trans (map_nsmul e m (y : FreeAddCommGroup A)))

private def point {X : C} (F : Cᵒᵖ ⥤ AddCommGrpCat.{max v w}) (x : F.obj (op X)) :
    free X ⟶ F where
  app U := AddCommGrpCat.ofHom
    (FreeAddCommGroup.lift (fun v : ULift.{w} (U.unop ⟶ X) ↦ F.map v.down.op x))
  naturality U V g := by
    apply AddCommGrpCat.hom_ext
    apply FreeAddCommGroup.lift_ext
    intro v
    change FreeAddCommGroup.lift (fun r : ULift.{w} (V.unop ⟶ X) ↦ F.map r.down.op x)
        (FreeAddCommGroup.of (ULift.up (g.unop ≫ v.down))) =
      F.map g (FreeAddCommGroup.lift (fun r : ULift.{w} (U.unop ⟶ X) ↦ F.map r.down.op x)
        (FreeAddCommGroup.of v))
    rw [FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of]
    exact ConcreteCategory.congr_hom (F.map_comp v.down.op g) x

/-- Surjectivity on sections uses injectivity against the multiplication
map on the free sheaf of the representing object. -/
public theorem epi_sections (m : ℕ) (hm : m ≠ 0)
    (F : Sheaf J AddCommGrpCat.{max v w}) [Injective F] (X : C) :
    Epi (m • 𝟙 (F.obj.obj (op X))) := by
  let L := presheafToSheaf J AddCommGrpCat.{max v w}
  let P := free.{u,v,w} X
  have : Mono (m • 𝟙 P) := regular m hm X
  have hi : Mono (m • 𝟙 (L.obj P)) := by
    have h : Mono (L.map (m • 𝟙 P)) := inferInstance
    rw [Functor.map_nsmul, L.map_id] at h
    exact h
  let e := (sheafificationAdjunction J AddCommGrpCat.{max v w}).homAddEquiv P F
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨g, hg⟩ := Injective.factors (e.symm (point F.obj x)) (m • 𝟙 (L.obj P))
  rw [Preadditive.nsmul_comp, Category.id_comp] at hg
  let z : P.obj (op X) := FreeAddCommGroup.of (ULift.up (𝟙 X))
  refine ⟨(e g).app _ z, ?_⟩
  have h := congrArg (fun f ↦ (e f).app (op X) z) hg
  dsimp only at h
  rw [map_nsmul, AddEquiv.apply_symm_apply] at h
  refine h.trans ?_
  change FreeAddCommGroup.lift (fun r : ULift.{w} (X ⟶ X) ↦ F.obj.map r.down.op x)
    (FreeAddCommGroup.of (ULift.up (𝟙 X))) = _
  rw [FreeAddCommGroup.lift_apply_of]
  exact ConcreteCategory.congr_hom (F.obj.map_id (op X)) x

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
