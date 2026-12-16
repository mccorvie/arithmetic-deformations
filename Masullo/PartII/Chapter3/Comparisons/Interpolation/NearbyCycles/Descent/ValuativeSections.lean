module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeBoolean
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.Basic

/-! Complete II.3.8.4.1. Product sections and their images at ultrafilters
for functors on algebras over a fixed base. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
universe u

open CategoryTheory Limits ValuativeBoolean
universe v
variable {B : CommRingCat.{u}} {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)]
    (b : B ⟶ CommRingCat.of (∀ i, A i))

/-- A morphism under the base ring with source the given algebra. -/
@[expose] public def over {T : CommRingCat.{u}} (g : CommRingCat.of (∀ i, A i) ⟶ T) :
    Under.mk b ⟶ Under.mk (b ≫ g) :=
  Under.homMk g rfl

/-- Projection to a subproduct. -/
@[expose] public def proj (s : Set ι) :
    CommRingCat.of (∀ i, A i) ⟶ CommRingCat.of (∀ i : s, A i.val) :=
  CommRingCat.ofHom (RingHom.pi fun i ↦ Pi.evalRingHom A i.val)

/-- Projection to a quotient indexed by one ultrafilter. -/
@[expose] public def quotient (U : Ultrafilter ι) :
    CommRingCat.of (∀ i, A i) ⟶ CommRingCat.of ((∀ i, A i) ⧸ ideal A U) :=
  CommRingCat.ofHom (Ideal.Quotient.mk _)

variable (F : Under B ⥤ AddCommGrpCat.{v})

/-- Agreement after restriction to the indicated coordinates. -/
@[expose] public def Agree (s : Set ι) (x y : F.obj (Under.mk b)) : Prop :=
  F.map (over A b (proj A s)) x = F.map (over A b (proj A s)) y

/-- A restriction of equal sections remains equal. -/
public theorem smaller (s t : Set ι) (h : s ⊆ t) (x y : F.obj (Under.mk b))
    (ht : Agree A b F t x y) : Agree A b F s x y := by
  let a : CommRingCat.of (∀ i : t, A i.val) ⟶ CommRingCat.of (∀ i : s, A i.val) :=
    CommRingCat.ofHom (RingHom.pi fun i ↦ Pi.evalRingHom (fun j : t ↦ A j.val) ⟨i.val, h i.property⟩)
  let d : Under.mk (b ≫ proj A t) ⟶ Under.mk (b ≫ proj A s) := Under.homMk a rfl
  have e : over A b (proj A s) = over A b (proj A t) ≫ d := rfl
  unfold Agree at ht ⊢
  rw [e, F.map_comp, ConcreteCategory.comp_apply, ht, ConcreteCategory.comp_apply]

/-- The finite gluing and filtered-colimit properties needed for cohomology
on a product. Every class in the ultraproduct lifts, and equality there is
witnessed on a member of the ultrafilter. -/
public structure LocalData : Prop where
  empty : ∀ x y, Agree A b F ∅ x y
  all : ∀ x y, Agree A b F Set.univ x y → x = y
  sep : ∀ s t, Disjoint s t → ∀ x y,
    Agree A b F s x y → Agree A b F t x y → Agree A b F (s ∪ t) x y
  glue : ∀ s t, Disjoint s t → ∀ x y, ∃ z, Agree A b F s z x ∧ Agree A b F t z y
  onto : ∀ U, Function.Surjective (F.map (over A b (quotient A U)))
  germ : ∀ U x y, F.map (over A b (quotient A U)) x = F.map (over A b (quotient A U)) y →
    ∃ s ∈ U, Agree A b F s x y

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeDetection
