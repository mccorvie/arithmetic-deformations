module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantComparison
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cartesian

/-! Complete I.3.5.7. Descent of restriction maps between the equalizers.
All lifts over the given arrow induce the same restriction. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  (S : System F p) {X Y Z : PDChart R p}
  {U V W : (framed F p).FullSubcategory}
  (u : X ⟶ U.obj) (v : Y ⟶ V.obj) (w : Z ⟶ W.obj)
  (a : X ⟶ Y) (f : U ⟶ V) (hf : u ≫ f.hom = a ≫ v)

include hf in
theorem move_stable (x : S.fixed u) : S.move f x.val ∈ S.fixed v := by
  intro T g h he
  have ht : u ≫ (f ≫ g).hom = u ≫ (f ≫ h).hom := by
    change u ≫ f.hom ≫ g.hom = u ≫ f.hom ≫ h.hom
    rw [← Category.assoc,← Category.assoc,hf,Category.assoc,Category.assoc,he]
  exact (S.move_comp f g x.val).symm.trans
    ((x.property (f ≫ g) (f ≫ h) ht).trans (S.move_comp f h x.val))

/-- Module on the unframed chart defined by invariant sections over the cover. -/
@[expose] def down : ModuleCat.{0} X.test.B := ModuleCat.of X.test.B (S.fixed u)

/-- Inclusion of the equalizer on underlying modules. -/
@[expose] def inc : S.down u ⟶ (restrictScalars u.map).obj (S.obj U) :=
  ModuleCat.ofHom (X := ↥(S.fixed u)) (Y := (restrictScalars u.map).obj (S.obj U))
    (S.fixed u).subtype

/-- Descended restriction along any square between covers. -/
@[expose] def descend (hsq : u ≫ f.hom = a ≫ v) :
    S.down u ⟶ (restrictScalars a.map).obj (S.down v) :=
  ModuleCat.ofHom (X := ↥(S.fixed u)) (Y := (restrictScalars a.map).obj (S.down v))
    { toFun x := ⟨S.move f x.val, S.move_stable u v a f hsq x⟩
      map_add' x y := Subtype.ext (map_add (S.move f).hom x.val y.val)
      map_smul' r x := by
        have he : f.hom.map (u.map r) = v.map (a.map r) :=
          congrArg (fun z => PDChart.Hom.map z r) hsq
        apply Subtype.ext
        exact (map_smul (S.move f).hom (u.map r) x.val).trans
          (congrArg (fun c : V.obj.test.B => c • (show S.obj V from S.move f x.val)) he) }

include hf in
theorem descend_independent (g : U ⟶ V) (hg : u ≫ g.hom = a ≫ v) :
    S.descend u v a f hf = S.descend u v a g hg :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (x.property f g (hf.trans hg.symm)))

theorem descend_id (x : S.down u) :
    S.descend u u (𝟙 X) (𝟙 U) ((Category.comp_id u).trans (Category.id_comp u).symm) x = x :=
  Subtype.ext (S.move_id U x.val)

include hf in
theorem descend_comp (b : Y ⟶ Z) (g : V ⟶ W) (hg : v ≫ g.hom = b ≫ w)
    (hfg : u ≫ (f ≫ g).hom = (a ≫ b) ≫ w) (x : S.down u) :
    S.descend u w (a ≫ b) (f ≫ g) hfg x =
      S.descend v w b g hg (S.descend u v a f hf x) :=
  Subtype.ext (S.move_comp f g x.val)

end Masullo.ADII.Scholze.TaylorCrystal.System
