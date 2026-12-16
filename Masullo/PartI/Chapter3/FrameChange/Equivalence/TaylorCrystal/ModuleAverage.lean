module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.System
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DualRestriction

/-! Complete I.3.5.6.1. Extension of scalar averaging to the fibres of
a cartesian system. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest Module

variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} (S : System F p) {X Y Z : (framed F p).FullSubcategory} (f : X ⟶ Y)

@[expose] def go : S.obj X →+ S.obj Y := (S.move f).hom.toAddMonoidHom

theorem go_smul (x : X.obj.test.B) (m : S.obj X) :
    S.go f (x • m) = f.hom.map x • S.go f m := map_smul (S.move f).hom x m

theorem go_comp (g : Y ⟶ Z) (m : S.obj X) :
    S.go (f ≫ g) m = S.go g (S.go f m) := S.move_comp f g m

theorem induct (P : S.obj Y → Prop)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hm : ∀ (w : Y.obj.test.B) (m : S.obj X), P (w • S.go f m)) (y : S.obj Y) : P y := by
  let r := f.hom.map
  let := r.toAlgebra
  let : Module X.obj.test.B (S.obj Y) := Module.compHom _ r
  have : IsScalarTower X.obj.test.B Y.obj.test.B (S.obj Y) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h := (baseChange_iff r (S.move f)).mpr (S.cartesian f)
  obtain ⟨z,rfl⟩ := h.equiv.surjective y
  induction z using TensorProduct.inductionOn with
  | add _ _ hi hj => rw [map_add]; exact ha _ _ hi hj
  | tmul w x => rw [h.equiv_tmul]; exact hm w x

theorem integrate (L : Y.obj.test.B →+ X.obj.test.B)
    (hL : ∀ a b, L (f.hom.map a * b) = a * L b) :
    ∃ u : S.obj Y →+ S.obj X, ∀ (w : Y.obj.test.B) (m : S.obj X),
      u (w • S.go f m) = L w • m := by
  let r := f.hom.map
  let := r.toAlgebra
  let : Module X.obj.test.B (S.obj Y) := Module.compHom _ r
  have : IsScalarTower X.obj.test.B Y.obj.test.B (S.obj Y) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h := (baseChange_iff r (S.move f)).mpr (S.cartesian f)
  let l : Y.obj.test.B →ₗ[X.obj.test.B] X.obj.test.B :=
    { L with map_smul' := hL }
  let t := (TensorProduct.lid X.obj.test.B (S.obj X)).toLinearMap.comp (l.rTensor (S.obj X))
  refine ⟨t.toAddMonoidHom.comp h.equiv.symm.toLinearMap.toAddMonoidHom,fun w m => ?_⟩
  change t (h.equiv.symm (w • (show S.obj Y from S.move f m))) = _
  erw [← h.equiv_tmul,h.equiv.symm_apply_apply]
  rfl

end Masullo.ADII.Scholze.TaylorCrystal.System
