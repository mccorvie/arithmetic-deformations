module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Restriction

/-! Complete I.3.5.6.1, pp. 110–112. The finite projective cartesian
module of a quasi-nilpotent connection on the source-frame tests. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
variable {X Y : ObjectProperty.FullSubcategory (framed F p)}

/-- After extension of scalars, the restriction is the comparison
isomorphism under the canonical identification of iterated tensors. -/
theorem res_adjoint (M : QObj F) (f : X ⟶ Y) :
    ((extendRestrictScalarsAdj f.hom.map).homEquiv _ _).symm (res M f) =
      (extendScalarsComp X.obj.lift f.hom.map).inv.app M.M ≫
        (pdTaylorIso (endpoints f)).hom.app M := by
  refine (((extendRestrictScalarsAdj f.hom.map).homEquiv
    ((extendScalars X.obj.lift).obj M.M) ((extendScalars Y.obj.lift).obj M.M)).symm_apply_eq).mpr ?_
  refine ExtendScalars.hom_ext fun v => ?_
  refine (res_gen M f v).trans ?_
  let e := extendScalarsComp X.obj.lift f.hom.map
  let w := gen (f.hom.map.comp X.obj.lift) M.M v
  rw [← pdTaylorIso_hom_app]
  change (pdTaylorIso (endpoints f)).hom.app M w =
    (pdTaylorIso (endpoints f)).hom.app M
      (e.inv.app M.M (gen f.hom.map _ (gen X.obj.lift M.M v)))
  have he : e.hom.app M.M w = gen f.hom.map _ (gen X.obj.lift M.M v) :=
    extendScalarsComp_hom_app_one_tmul X.obj.lift f.hom.map M.M v
  rw [← he, ← ModuleCat.comp_apply, Iso.hom_inv_id_app]
  rfl

theorem res_natural {M N : QObj F} (u : M ⟶ N) (f : X ⟶ Y) :
    res M f ≫ (restrictScalars f.hom.map).map
        ((extendScalars Y.obj.lift).map (ModuleCat.ofHom u.f)) =
      (extendScalars X.obj.lift).map (ModuleCat.ofHom u.f) ≫ res N f := by
  refine ExtendScalars.hom_ext fun v => ?_
  change (extendScalars Y.obj.lift).map (ModuleCat.ofHom u.f) (res M f (gen X.obj.lift M.M v)) =
    res N f (gen X.obj.lift N.M (u.f v))
  rw [res_gen, res_gen]
  exact congrArg (fun z => z (gen (f.hom.map.comp X.obj.lift) M.M v))
    (pdTaylorTransport_natural (endpoints f) u).symm

/-- The ring diagram is the restriction of the complete q-PD tests
to the full subcategory with a toric lift of F. -/
@[expose] def rings (F : ZFrame d R) (p : ℕ) [Fact p.Prime] :
    ((framed F p).FullSubcategory)ᵒᵖᵒᵖ ⥤ CommRingCat.{0} :=
  (framed F p).ι.op.op ⋙ PDChart.rings R p

/-- Evaluation and transport on this full diagram. -/
@[expose] def presheaf (p : ℕ) [Fact p.Prime] (M : QObj F) :
    PresheafOfModulesOfCommRing.{0} (rings F p) where
  obj X := (extendScalars X.unop.unop.obj.lift).obj M.M
  map f := res M f.unop.unop
  map_id X := res_id M X.unop.unop
  map_comp f g := res_comp M f.unop.unop g.unop.unop

private theorem finite_projective (M : QObj F) (X : ObjectProperty.FullSubcategory (framed F p)) :
    Module.Finite X.obj.test.B ((extendScalars X.obj.lift).obj M.M) ∧
    Module.Projective X.obj.test.B ((extendScalars X.obj.lift).obj M.M) := by
  let := X.obj.lift.toAlgebra
  have : Module.Finite Ah(R) M.M := M.finite
  have : Module.Projective Ah(R) M.M := M.projective
  exact ⟨inferInstanceAs (Module.Finite X.obj.test.B (X.obj.test.B ⊗[Ah(R)] M.M)),
    inferInstanceAs (Module.Projective X.obj.test.B (X.obj.test.B ⊗[Ah(R)] M.M))⟩

/-- The Taylor presheaf is finite projective and cartesian. -/
theorem finiteCartesian (p : ℕ) [Fact p.Prime] (M : QObj F) :
    Site.finiteCartesian (rings F p) (presheaf p M) := by
  refine ⟨?_, fun X => finite_projective M X.unop.unop⟩
  intro X Y f
  let s := f.unop.unop
  change IsIso (((extendRestrictScalarsAdj s.hom.map).homEquiv _ _).symm (res M s))
  rw [res_adjoint]
  exact Iso.isIso_hom (((extendScalarsComp X.unop.unop.obj.lift s.hom.map).app M.M).symm ≪≫
    (pdTaylorIso (endpoints s)).app M)

/-- Paper: Complete I.3.5.6.1, p. 110 and I.3.5.7, p. 112.
The Taylor coaction attaches a finite projective cartesian module
on the source-frame tests to each quasi-nilpotent connection. -/
@[expose] def attach (F : ZFrame d R) (p : ℕ) [Fact p.Prime] :
    QObj F ⥤ (Site.finiteCartesian (rings F p)).FullSubcategory where
  obj M := ⟨presheaf p M, finiteCartesian p M⟩
  map u := ObjectProperty.homMk
    { app := fun X => (extendScalars X.unop.unop.obj.lift).map (ModuleCat.ofHom u.f)
      naturality := fun f => res_natural u f.unop.unop }
  map_id M := by
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    exact (QObj.forget F ⋙ extendScalars X.unop.unop.obj.lift).map_id M
  map_comp u v := by
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    exact (QObj.forget F ⋙ extendScalars X.unop.unop.obj.lift).map_comp u v

end Masullo.ADII.Scholze.TaylorCrystal
