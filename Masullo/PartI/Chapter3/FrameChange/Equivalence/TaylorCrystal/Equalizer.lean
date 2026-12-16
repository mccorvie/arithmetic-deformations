module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Attachment

/-! Complete I.3.5.7, p. 112. Equalizers for descent from the diagram
of source-frame points. Only arrows over the target chart enter. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {X : PDChart R p} {Y Z W : ObjectProperty.FullSubcategory (framed F p)}
  (M : QObj F)

/-- Restriction viewed on underlying elements. -/
@[expose] def move (f : Y ⟶ Z) :
    (extendScalars Y.obj.lift).obj M.M → (extendScalars Z.obj.lift).obj M.M :=
  res M f

theorem move_comp (f : Y ⟶ Z) (g : Z ⟶ W) (x : (extendScalars Y.obj.lift).obj M.M) :
    move M (f ≫ g) x = move M g (move M f x) :=
  congrArg (fun z => z x) (res_comp M f g)

theorem move_smul (f : Y ⟶ Z) (r : Y.obj.test.B) (x : (extendScalars Y.obj.lift).obj M.M) :
    move M f (r • x) = f.hom.map r • move M f x :=
  map_smul (res M f).hom r x

variable (u : X ⟶ Y.obj)

/-- The simultaneous equalizer in the actual module over the cover.
The two restrictions are compared on each source-frame chart over X. -/
@[expose] def invariant : Submodule X.test.B
    ((restrictScalars u.map).obj ((extendScalars Y.obj.lift).obj M.M)) where
  carrier := {x | ∀ ⦃T : (framed F p).FullSubcategory⦄ (f g : Y ⟶ T),
    u ≫ f.hom = u ≫ g.hom → move M f x = move M g x}
  zero_mem' := by
    intro T f g _
    exact (map_zero (res M f).hom).trans (map_zero (res M g).hom).symm
  add_mem' := by
    intro x y hx hy T f g h
    exact (map_add (res M f).hom x y).trans
      ((congrArg₂ (· + ·) (hx f g h) (hy f g h)).trans (map_add (res M g).hom x y).symm)
  smul_mem' := by
    intro r x hx T f g h
    have he : f.hom.map (u.map r) = g.hom.map (u.map r) :=
      congrArg (fun z => PDChart.Hom.map z r) h
    exact (move_smul M f (u.map r) x).trans
      ((congrArg₂ (· • ·) he (hx f g h)).trans (move_smul M g (u.map r) x).symm)

private def fromSubmodule {B : Type} [CommRing B] (N : ModuleCat.{0} B) (W : Submodule B N) :
    ModuleCat.of B W ⟶ N := ModuleCat.ofHom W.subtype

/-- The canonical scalar-extension comparison from the equalizer.
Its invertibility is one of the effectiveness questions for the mixed cover. -/
def comparison :
    (extendScalars u.map).obj (ModuleCat.of X.test.B (invariant M u)) ⟶
      (extendScalars Y.obj.lift).obj M.M :=
  ((extendRestrictScalarsAdj u.map).homEquiv _ _).symm
    (fromSubmodule ((restrictScalars u.map).obj ((extendScalars Y.obj.lift).obj M.M)) (invariant M u))

/-- The adjoint comparison sends a generator to the corresponding vector. -/
theorem comparison_gen (z : invariant M u) :
    comparison M u (gen u.map _ z) = z.val := by
  let N := (restrictScalars u.map).obj ((extendScalars Y.obj.lift).obj M.M)
  let j := fromSubmodule N (invariant M u)
  exact congrArg (fun f => f z) (((extendRestrictScalarsAdj u.map).homEquiv _
    ((extendScalars Y.obj.lift).obj M.M)).apply_symm_apply j)

/-- All elements of the equalizer have a well-defined value at every
source-frame test that admits a factorization through u. -/
theorem independence (z : invariant M u) (f g : Y ⟶ Z)
    (h : u ≫ f.hom = u ≫ g.hom) :
    move M f z.val = move M g z.val := z.property f g h

end Masullo.ADII.Scholze.TaylorCrystal
