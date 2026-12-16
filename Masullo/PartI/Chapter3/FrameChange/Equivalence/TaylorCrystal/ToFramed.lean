module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PlaceNatural
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ModuleAverage

/-! Complete I.3.5.7, p. 112. Restriction from a descended pair
to an arbitrary test with a source-frame point. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e k l m : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R} {J : ZFrame l R} {K : ZFrame m R}
  (S : System F p) (B : MixedTest G H p) (D : MixedTriple F G H p)
  (U : MixedTest J K p) (W : MixedTriple F J K p)
  {X Y : (framed F p).FullSubcategory}

def overTest (f : pair B ⟶ X.obj) : triple D ⟶ X :=
  (factor B D (X := X) f).exists.choose

theorem overTest_comm (f : pair B ⟶ X.obj) :
    includePair B D ≫ (overTest B D (X := X) f).hom = f :=
  (factor B D (X := X) f).exists.choose_spec.1

namespace System

def toTest (f : pair B ⟶ X.obj) :
    S.down (includePair B D) ⟶ (restrictScalars f.map).obj (S.obj X) :=
  let u := includePair B D
  let w := overTest B D (X := X) f
  ModuleCat.ofHom (X := ↥(S.fixed u)) (Y := (restrictScalars f.map).obj (S.obj X))
    { toFun x := S.move w x.val
      map_add' _ _ := (S.move w).hom.map_add _ _
      map_smul' r x := by
        have he : w.hom.map (u.map r) = f.map r :=
          congrArg (fun z => PDChart.Hom.map z r) (overTest_comm B D (X := X) f)
        exact ((S.move w).hom.map_smul (u.map r) x.val).trans
          (congrArg (fun c : X.obj.test.B => c • (show S.obj X from S.move w x.val)) he) }

theorem toTest_cartesian (f : pair B ⟶ X.obj) :
    IsIso (extension f.map (S.toTest B D (X := X) f)) :=
  cartesian_comp (includePair B D).map (overTest B D (X := X) f).hom.map
    (S.inc (includePair B D)) (S.move _) (congrArg PDChart.Hom.map (overTest_comm B D (X := X) f))
    _ (fun _ => rfl) (mixed_fixed_effective B D S).2.2 (S.cartesian _)

theorem toTest_eq (f : pair B ⟶ X.obj) (w : triple D ⟶ X)
    (hw : includePair B D ≫ w.hom = f) (x : S.pairObj B D) :
    (show S.obj X from S.toTest B D (X := X) f x) =
      S.go w (S.inc (includePair B D) x) :=
  (show S.fixed (includePair B D) from x).property _ w
    ((overTest_comm B D (X := X) f).trans hw.symm)

theorem toTest_post (f : pair B ⟶ X.obj) (g : X ⟶ Y)
    (h : pair B ⟶ Y.obj) (hh : f ≫ g.hom = h) (x : S.pairObj B D) :
    (show S.obj Y from S.toTest B D (X := Y) h x) =
      S.go g (S.toTest B D (X := X) f x) := by
  let w := overTest B D (X := X) f
  have ht : includePair B D ≫ (w ≫ g).hom = h := by
    change includePair B D ≫ w.hom ≫ g.hom = h
    rw [← Category.assoc,overTest_comm,hh]
  exact (S.toTest_eq B D h _ ht x).trans (S.go_comp w g _)

theorem toTest_pre (a : pair B ⟶ pair U) (f : pair U ⟶ X.obj)
    (h : pair B ⟶ X.obj) (hh : a ≫ f = h) (x : S.pairObj B D) :
    (show S.obj X from S.toTest B D (X := X) h x) =
      S.toTest U W (X := X) f (S.restrict B D U W a x) := by
  obtain ⟨v, hv, _⟩ := (factor B D (X := triple W) (a ≫ includePair U W)).exists
  let w := overTest U W (X := X) f
  have ht : includePair B D ≫ (v ≫ w).hom = h := by
    change includePair B D ≫ v.hom ≫ w.hom = h
    rw [← Category.assoc,hv,Category.assoc,overTest_comm,hh]
  rw [S.restrict_eq B D U W a v hv]
  exact (S.toTest_eq B D h _ ht x).trans (S.go_comp v w _)

end System
end Masullo.ADII.Scholze.TaylorCrystal
