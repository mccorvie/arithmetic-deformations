module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.RingTheory.RingHom.ArcCover
import Mathlib.RingTheory.RingHomProperties

/-! Base change of an arc cover and its Čech terms for Complete II.3.8.4.1, p. 211. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeArrow

open CategoryTheory Limits
universe u

variable {B C : CommRingCat.{u}} (f : B ⟶ C)

/-- Pull a fixed affine cover back to each algebra over its base. -/
@[expose] public def change : Under B ⥤ Arrow CommRingCat.{u} where
  obj T := Arrow.mk (pushout.inl T.hom f)
  map {R T} a := Arrow.homMk a.right ((Under.pushout f).map a).right
    (congrArg (fun k : R ⟶ ((Under.pushout f ⋙ Under.map f).obj T) => k.right)
      ((Under.mapPushoutAdj f).unit.naturality a))
  map_id T := Arrow.hom_ext _ _ rfl
    (congrArg (fun k : (Under.pushout f).obj T ⟶ (Under.pushout f).obj T => k.right)
      ((Under.pushout f).map_id T))
  map_comp {R _ T} a b := Arrow.hom_ext _ _ rfl
    (congrArg (fun k : (Under.pushout f).obj R ⟶ (Under.pushout f).obj T => k.right)
      ((Under.pushout f).map_comp a b))

/-- Base change preserves arc covers. -/
public theorem arc (hf : f.hom.IsArcCover) (T : Under B) :
    ((change f).obj T).hom.hom.IsArcCover :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.IsArcCover.isStableUnderBaseChange).of_isPushout
      (IsPushout.of_hasPushout T.hom f) hf

private theorem head_map {D : Type (u+1)} [Category.{u} D] [HasColimits D]
    {r t : Arrow D} (a : r ⟶ t) (n : SimplexCategory) :
    r.augmentedCechConerve.hom.app n ≫ (Arrow.mapCechConerve a).app n =
      a.left ≫ t.augmentedCechConerve.hom.app n :=
  WidePushout.head_desc (fun _ : Fin (n.len + 1) => r.hom) _ _ _

/-- A fixed degree of the Čech conerve of the base-changed map, as a base algebra. -/
@[expose] public def term (n : SimplexCategory) : Under B ⥤ Under B where
  obj T := Under.mk (T.hom ≫ ((change f).obj T).augmentedCechConerve.hom.app n)
  map {R T} a := Under.homMk ((Arrow.mapCechConerve ((change f).map a)).app n) (by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (R.hom ≫ ·) (head_map ((change f).map a) n)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ ((change f).obj T).augmentedCechConerve.hom.app n) (Under.w a))
  map_id T := (Under.forget B).map_injective
    (((change f ⋙ CosimplicialObject.cechConerve) ⋙
      (evaluation _ _).obj n).map_id T)
  map_comp a b := (Under.forget B).map_injective
    (((change f ⋙ CosimplicialObject.cechConerve) ⋙
      (evaluation _ _).obj n).map_comp a b)

/-- The Čech augmentation is natural in the algebra over the base. -/
@[expose] public def toTerm (n : SimplexCategory) : 𝟭 (Under B) ⟶ term f n where
  app T := Under.homMk (((change f).obj T).augmentedCechConerve.hom.app n) rfl
  naturality _ _ a := by
    exact (Under.forget B).map_injective (head_map ((change f).map a) n).symm

private theorem change_pushout {R T : Under B} (a : R ⟶ T) :
    IsPushout ((change f).obj R).hom ((change f).map a).left
      ((change f).map a).right ((change f).obj T).hom := by
  refine IsPushout.of_top ?_ (Arrow.w ((change f).map a)).symm
    (IsPushout.of_hasPushout R.hom f).flip
  change IsPushout f (R.hom ≫ a.right)
    (((Under.pushout f).obj R).hom ≫ ((Under.pushout f).map a).right) (pushout.inl T.hom f)
  rw [Under.w a, Under.w]
  exact (IsPushout.of_hasPushout T.hom f).flip

section

variable {D : Type (u+1)} [Category.{u} D] [HasColimits D]

/-- On each leg, extend a compatible pair of maps across the original pushout. -/
private theorem wide_square {X Y Z W : D} {g : X ⟶ Y} {k : X ⟶ Z}
    {l : Y ⟶ W} {h : Z ⟶ W} (p : IsPushout g k l h) (J : Type)
    (q : widePushout _ _ (fun _ : J => g) ⟶ widePushout _ _ (fun _ : J => h))
    (w : WidePushout.head (fun _ : J => g) ≫ q = k ≫ WidePushout.head (fun _ : J => h))
    (e : ∀ j : J, WidePushout.ι (fun _ => g) j ≫ q = l ≫ WidePushout.ι (fun _ => h) j) :
    IsPushout (WidePushout.head (fun _ : J => g)) k q (WidePushout.head (fun _ : J => h)) := by
  let G := fun _ : J => g
  let H := fun _ : J => h
  let S := PushoutCocone (WidePushout.head G) k
  have compat (s : S) (j : J) : g ≫ WidePushout.ι G j ≫ s.inl = k ≫ s.inr := by
    rw [← Category.assoc, WidePushout.arrow_ι G j, s.condition]
  let leg (s : S) (j : J) := p.desc _ _ (compat s j)
  let d (s : S) := WidePushout.desc (arrows := H) s.inr (leg s)
    (fun j => p.inr_desc _ _ (compat s j))
  have dj (s : S) (j : J) : WidePushout.ι H j ≫ d s = leg s j :=
    WidePushout.ι_desc H _ _ _ j
  have dh (s : S) : WidePushout.head H ≫ d s = s.inr := WidePushout.head_desc H _ _ _
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk w d ?_ dh ?_)
  · intro s
    apply WidePushout.hom_ext G
    · intro j
      rw [← Category.assoc, e, Category.assoc, dj]
      exact p.inl_desc _ _ (compat s j)
    · rw [← Category.assoc, w, Category.assoc, dh, s.condition]
  · intro s m hm hn
    apply WidePushout.hom_ext H
    · intro j
      rw [dj]
      apply p.hom_ext
      · rw [← Category.assoc, ← e, Category.assoc, hm]
        exact (p.inl_desc _ _ (compat s j)).symm
      · rw [← Category.assoc, WidePushout.arrow_ι H j, hn]
        exact (p.inr_desc _ _ (compat s j)).symm
    · exact hn.trans (dh s).symm

private theorem cech_square {r t : Arrow D} (a : r ⟶ t)
    (p : IsPushout r.hom a.left a.right t.hom) (n : SimplexCategory) :
    IsPushout (r.augmentedCechConerve.hom.app n) a.left
      ((Arrow.mapCechConerve a).app n) (t.augmentedCechConerve.hom.app n) :=
  wide_square p (Fin (n.len + 1)) _ (head_map a n)
    (fun j => WidePushout.ι_desc (fun _ => r.hom) _ _ _ j)

end

/-- Each degree of the Čech conerve commutes with further base change. -/
public theorem term_pushout (n : SimplexCategory) {R T : Under B} (a : R ⟶ T) :
    IsPushout ((toTerm f n).app R).right a.right
      ((term f n).map a).right ((toTerm f n).app T).right :=
  cech_square ((change f).map a) (change_pushout f a) n

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeArrow
