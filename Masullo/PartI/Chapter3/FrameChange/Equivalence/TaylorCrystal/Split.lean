module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Sections

/-! Complete I.3.5.7, p. 112. Effectiveness of the Taylor equalizer
when the pair already has a source-frame point. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
variable {d k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {X Y : ObjectProperty.FullSubcategory (framed F p)} (M : QObj F) (u : X ⟶ Y)

private theorem image (x : (extendScalars X.obj.lift).obj M.M) :
    res M u x ∈ invariant M u.hom := by
  intro T f g h
  have he : u ≫ f = u ≫ g := by apply ObjectProperty.hom_ext; exact h
  exact (move_comp M u f x).symm.trans
    ((congrArg (fun v => move M v x) he).trans (move_comp M u g x))

private def restrictRange {B : Type} [CommRing B] {P Q : ModuleCat.{0} B} (f : P ⟶ Q)
    (W : Submodule B Q) (h : ∀ x, f x ∈ W) : P ⟶ ModuleCat.of B W :=
  ModuleCat.ofHom (f.hom.codRestrict W h)

/-- Restriction from a source-frame chart factors through the equalizer. -/
def sectionMap :
    (extendScalars X.obj.lift).obj M.M ⟶ ModuleCat.of X.obj.test.B (invariant M u.hom) :=
  restrictRange (res M u) (invariant M u.hom) (image M u)

private theorem back (w : Y ⟶ X) (hw : u ≫ w = 𝟙 X)
    (x : (extendScalars X.obj.lift).obj M.M) : move M w (move M u x) = x :=
  (move_comp M u w x).symm.trans ((congrArg (fun v => move M v x) hw).trans
    (congrArg (fun v => v x) (res_id M X)))

theorem sectionMap_isIso (w : Y ⟶ X) (hw : u ≫ w = 𝟙 X) : IsIso (sectionMap M u) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    exact (back M u w hw x).symm.trans
      ((congrArg (fun z : invariant M u.hom => move M w z.val) h).trans (back M u w hw y))
  · intro z
    refine ⟨move M w z.val, Subtype.ext ?_⟩
    have he : u.hom ≫ (w ≫ u).hom = u.hom ≫ (𝟙 Y.obj) :=
      congrArg (fun f : X ⟶ Y => f.hom) (show u ≫ w ≫ u = u ≫ 𝟙 Y by
        rw [← Category.assoc, hw, Category.id_comp, Category.comp_id])
    exact (move_comp M w u z.val).symm.trans
      ((independence M u.hom z (w ≫ u) (𝟙 Y) he).trans
        (congrArg (fun v => v z.val) (res_id M Y)))

/-- For split arrows on the toric diagram, descent recovers a finite
projective module and its comparison with the cover is invertible. -/
theorem split_effective (w : Y ⟶ X) (hw : u ≫ w = 𝟙 X) :
    Module.Finite X.obj.test.B (invariant M u.hom) ∧
      Module.Projective X.obj.test.B (invariant M u.hom) ∧
      IsIso (comparison M u.hom) := by
  have hi := sectionMap_isIso M u w hw
  let e := (asIso (sectionMap M u)).toLinearEquiv
  obtain ⟨hf, hp⟩ := (finiteCartesian p M).2 (Opposite.op (Opposite.op X))
  have : Module.Finite X.obj.test.B ((extendScalars X.obj.lift).obj M.M) := hf
  have : Module.Projective X.obj.test.B ((extendScalars X.obj.lift).obj M.M) := hp
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv' e, ?_⟩
  let c := (extendScalars u.hom.map).map (sectionMap M u)
  have he : c ≫ comparison M u.hom =
      ((extendRestrictScalarsAdj u.hom.map).homEquiv _ _).symm (res M u) := by
    refine ExtendScalars.hom_ext fun v => ?_
    refine (comparison_gen M u.hom (sectionMap M u v)).trans ?_
    exact (congrArg (fun f => f v)
      (((extendRestrictScalarsAdj u.hom.map).homEquiv _ _).apply_symm_apply (res M u))).symm
  have ht : IsIso (c ≫ comparison M u.hom) := by
    rw [he]
    exact (finiteCartesian p M).1 u.op.op
  exact IsIso.of_isIso_comp_left c _

/-- In particular the mixed triple gives effective descent along the
last two projections when the first projection of the pair is a
source-frame point. The second frame of the pair can be unrelated. -/
theorem effective_on_source {H : ZFrame k R} (A : MixedTest F H p) (E : MixedTriple F F H p) :
    Module.Finite (pair A).test.B (invariant M (includePair A E)) ∧
      Module.Projective (pair A).test.B (invariant M (includePair A E)) ∧
      IsIso (comparison M (includePair A E)) := by
  let X : (framed F p).FullSubcategory := ⟨pair A, A.endpoints.x⟩
  let i : X ⟶ triple E := ObjectProperty.homMk (includePair A E)
  obtain ⟨w, ⟨hw, _⟩, _⟩ := factor A E (X := X) (𝟙 (pair A))
  have hi : i ≫ w = 𝟙 X := by apply ObjectProperty.hom_ext; exact hw
  exact split_effective M i w hi


/-- The image in the equalizer has underlying section given by Taylor restriction. -/
theorem sectionMap_val (x : (extendScalars X.obj.lift).obj M.M) :
    (show invariant M u.hom from sectionMap M u x).val = res M u x := by rfl

end Masullo.ADII.Scholze.TaylorCrystal
