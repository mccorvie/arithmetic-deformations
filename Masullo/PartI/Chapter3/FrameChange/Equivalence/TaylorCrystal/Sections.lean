module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cover
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Equalizer

/-! Complete I.3.5.7, p. 112. The equalizer on the mixed triple
computes all compatible families on source-frame charts over a pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat
variable {d e k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (M : QObj F) (A : MixedTest G H p) (E : MixedTriple F G H p)

/-- A section on the source-frame diagram above the pair. -/
@[ext] structure Family where
  val : ∀ (X : (framed F p).FullSubcategory), (pair A ⟶ X.obj) →
    (extendScalars X.obj.lift).obj M.M
  compat : ∀ {X Y : (framed F p).FullSubcategory} (u : X ⟶ Y) (f : pair A ⟶ X.obj),
    move M u (val X f) = val Y (f ≫ u.hom)

variable {X Y : ObjectProperty.FullSubcategory (framed F p)}

/-- Restrict a family to the mixed triple. -/
def onTriple (s : Family M A) : invariant M (includePair A E) :=
  ⟨s.val _ (includePair A E), fun _ f g h =>
    (s.compat f _).trans ((congrArg (s.val _) h).trans (s.compat g _).symm)⟩

private def lift (f : pair A ⟶ X.obj) : triple E ⟶ X :=
  (factor A E f).exists.choose

private theorem lift_spec (f : pair A ⟶ X.obj) :
    includePair A E ≫ (lift A E f).hom = f := (factor A E f).exists.choose_spec.1

/-- A vector satisfying the descent equations gives a compatible
family by restriction to any chosen extension of the target points. -/
def family (z : invariant M (includePair A E)) : Family M A where
  val _ f := move M (lift A E f) z.val
  compat {X Y} u f := by
    refine (move_comp M (lift A E f) u z.val).symm.trans ?_
    apply independence M (includePair A E) z
    exact (Category.assoc (includePair A E) (lift A E f).hom u.hom).symm.trans
      ((congrArg (· ≫ u.hom) (lift_spec A E f)).trans (lift_spec A E _).symm)

/-- The equalizer on one triple is equivalent to the compatible
families on all source-frame tests over the pair. This step makes no
faithful-flatness or effectiveness assumption. -/
def familyEquiv : Family M A ≃ invariant M (includePair A E) where
  toFun := onTriple M A E
  invFun := family M A E
  left_inv s := by
    apply Family.ext
    funext X f
    exact (s.compat (lift A E f) (includePair A E)).trans (congrArg (s.val X) (lift_spec A E f))
  right_inv z := by
    apply Subtype.ext
    exact (independence M _ z (lift A E (includePair A E)) (𝟙 _)
      ((lift_spec A E (includePair A E)).trans (Category.comp_id _).symm)).trans
      (congrArg (fun f => f z.val) (res_id M (triple E)))

end Masullo.ADII.Scholze.TaylorCrystal
