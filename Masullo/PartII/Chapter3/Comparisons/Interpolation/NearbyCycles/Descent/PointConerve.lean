module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRestriction

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Algebra.Category.Ring.Colimits

/-! Complete II.3.8.4.1. The canonical map from the ordinary
Čech conerve of the perfected cover to the perfected residue terms. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
open TauCeti CategoryTheory Coherent Reflection PrimeComparison Generic
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)

open scoped Simplicial
open Limits
variable {e : T}

/-- Forget the perfected terms down to residue rings. -/
@[expose] public def rings (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    CosimplicialObject CommRingCat.{u} :=
  terms he D ⋙ perfectResidue p R

/-- The augmentation of the perfected terms. -/
@[expose] public def marks (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    (Functor.const SimplexCategory).obj (CommRingCat.of R) ⟶ rings he D :=
  Functor.whiskerLeft (terms he D) (perfectMarking p R)

/-- The single map used to form the ordinary Čech conerve. -/
@[expose] public def cover (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    Arrow CommRingCat.{u} :=
  Arrow.mk ((marks he D).app ⦋0⦌)

/-- The comparison out of the ordinary repeated pushout sends each
copy to the corresponding vertex, in all degrees. -/
@[expose] public def compare (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    (cover he D).cechConerve ⟶ rings he D :=
  (CosimplicialObject.equivalenceRightToLeft (cover he D)
    (⟨_, _, marks he D⟩ : CosimplicialObject.Augmented CommRingCat.{u}) (𝟙 _)).right

/-- Inclusion of a vertex into the ordinary Čech ring. -/
@[expose] public def leg (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (a : SimplexCategory) (i : Fin (a.len + 1)) :
    (rings he D).obj ⦋0⦌ ⟶ (cover he D).cechConerve.obj a :=
  WidePushout.ι (fun _ : Fin (a.len + 1) ↦ (cover he D).hom) i

/-- The comparison preserves the augmentation. -/
public theorem compare_head (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (a : SimplexCategory) :
    (cover he D).augmentedCechConerve.hom.app a ≫ (compare he D).app a =
      (marks he D).app a := by
  erw [compare, CosimplicialObject.equivalenceRightToLeft_right_app,
    Arrow.augmentedCechConerve_hom_app, WidePushout.head_desc]
  exact Category.id_comp _

/-- Restriction of the comparison to one copy. -/
public theorem compare_leg (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (a : SimplexCategory) (i : Fin (a.len+1)) :
    leg he D a i ≫ (compare he D).app a =
      (rings he D).map (SimplexCategory.const ⦋0⦌ a i) := by
  erw [leg, compare, CosimplicialObject.equivalenceRightToLeft_right_app, WidePushout.ι_desc]
  exact Category.id_comp _

/-- Every leg is a morphism over R. -/
public theorem leg_over (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (a : SimplexCategory) (i : Fin (a.len+1)) :
    (marks he D).app ⦋0⦌ ≫ leg he D a i =
      (cover he D).augmentedCechConerve.hom.app a :=
  WidePushout.arrow_ι (fun _ : Fin (a.len+1) ↦ (cover he D).hom) i

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Points
