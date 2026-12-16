module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MixedIso

/-! Complete I.3.5.7. Horizontal maps descend to maps of the invariant modules. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {M N : QObj F} (g : M ⟶ N)

/-- The map of evaluations on the source-framed site. -/
@[expose] def pointMap (U : (framed F p).FullSubcategory) :
    (system p M).obj U ⟶ (system p N).obj U :=
  (extendScalars U.obj.lift).map (ModuleCat.ofHom g.f)

theorem pointMap_move {U V : (framed F p).FullSubcategory}
    (a : U ⟶ V) (x : (system p M).obj U) :
    pointMap g V ((system p M).move a x) =
      (system p N).move a (pointMap g U x) :=
  congrArg (fun h => h x) (res_natural g a)

variable {X : PDChart R p} {U : (framed F p).FullSubcategory} (u : X ⟶ U.obj)

theorem fixed_pointMap (x : (system p M).fixed u) :
    pointMap g U x.val ∈ (system p N).fixed u := by
  intro V a b he
  exact (pointMap_move g a x.val).symm.trans
    ((congrArg (pointMap g V) (x.property a b he)).trans (pointMap_move g b x.val))

/-- The map of invariant sections on any test with a framed cover. -/
@[expose] def invariantMap : (system p M).down u ⟶ (system p N).down u :=
  ModuleCat.ofHom (X := ↥((system p M).fixed u)) (Y := ↥((system p N).fixed u))
    { toFun x := ⟨pointMap g U x.val, fixed_pointMap g u x⟩
      map_add' x y := Subtype.ext (map_add (pointMap g U).hom x.val y.val)
      map_smul' r x := Subtype.ext (map_smul (pointMap g U).hom (u.map r) x.val) }

theorem invariantMap_descend {Y : PDChart R p} {V : (framed F p).FullSubcategory}
    (v : Y ⟶ V.obj) (a : X ⟶ Y) (f : U ⟶ V) (hf : u ≫ f.hom = a ≫ v)
    (x : (system p M).down u) :
    invariantMap g v ((system p M).descend u v a f hf x) =
      (system p N).descend u v a f hf (invariantMap g u x) :=
  Subtype.ext (pointMap_move g f ((system p M).inc u x))

end Masullo.ADII.Scholze.TaylorCrystal
