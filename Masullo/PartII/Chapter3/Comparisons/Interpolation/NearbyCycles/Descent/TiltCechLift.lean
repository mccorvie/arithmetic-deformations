module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechGlue

/-! Complete II.3.8.4.1. From positive Čech exactness of the kernel to
surjectivity on every group of sections. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory
variable {C : Type (u+1)} [Category.{u} C] {X Y : C} {f : X ⟶ Y}

variable (D : PowersOf f)

open Opposite
variable {J : GrothendieckTopology Cᵒᵖ}
local notation "F(" A ")" => opOp C ⋙ A

variable {A I B : Sheaf J AddCommGrpCat.{u+1}} (i : A ⟶ I) (g : I ⟶ B)
local notation "ι" => Functor.whiskerLeft (opOp C) i.hom
local notation "π" => Functor.whiskerLeft (opOp C) g.hom

private theorem lift_zero
    (hf : Sieve.ofArrows _ (fun _ : Unit ↦ f.op) ∈ J (op X))
    (hi : ∀ Z, Function.Injective ((ι).app Z))
    (he : ∀ Z, Function.Exact ((ι).app Z) ((π).app Z))
    (ha : D.Positive (F(A.obj)))
    (x : (F(B.obj)).obj X) (v : (F(I.obj)).obj Y)
    (hv : (π).app Y v = (F(B.obj)).map f x) :
    ∃ y, (π).app X y = x := by
  let w := (F(I.obj)).map (D.slot 0 0) v
  have hw : (π).app (D.obj 0) w = (F(B.obj)).map (D.base 0) x := by
    dsimp only [w]
    rw [NatTrans.naturality_apply, hv, ← ConcreteCategory.comp_apply, ← Functor.map_comp, D.over]
  obtain ⟨w', hw', h⟩ := D.correct (ι) (π) hi he ha 0 w
    (by rw [hw]; exact D.base_closed _ _)
  obtain ⟨y, hy, _⟩ := D.glue hf I w' hw'
  refine ⟨y, (D.glue hf B _ (D.base_closed (F(B.obj)) x)).unique ?_ rfl⟩
  rw [← NatTrans.naturality_apply, hy, h, hw]

/-- A local lift can be corrected to match on the overlap and
therefore glued. The single refinement may depend on the section. -/
public theorem CechBasis.surj (ha : CechBasis J (F(A.obj)))
    (hi : ∀ Z, Function.Injective ((ι).app Z))
    (he : ∀ Z, Function.Exact ((ι).app Z) ((π).app Z))
    (hg : Presheaf.IsLocallySurjective J g.hom) (X : C) :
    Function.Surjective ((π).app X) := by
  intro x
  obtain ⟨Y, f, D, ⟨v, hv⟩, hf, hD⟩ := ha X _ (Presheaf.imageSieve_mem J g.hom
    (U := op (op X)) x)
  exact lift_zero D i g hf hi he hD x v hv

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
