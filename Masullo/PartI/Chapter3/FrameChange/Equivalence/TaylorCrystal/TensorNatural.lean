module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorConstraints

/-! Complete I.3.5.6.1. Integral naturality, braiding and associativity. -/
public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "pc(" p "," B ")" => AdicCompletion (pI(p, B)) B
local notation "L(" R "," m "," p ")" => pc(p, Am(R, m))
local notation "C(" R "," m "," p ")" => Localization.Away (p : L(R, m, p))
local notation "ι(" R "," m "," p ")" => algebraMap L(R, m, p) C(R, m, p)
local notation "π(" R "," m "," p ")" =>
  RingHom.comp (algebraMap Am(R, m) L(R, m, p)) (Ideal.Quotient.mk ((hIdeal(Ah(R))) ^ m))
local notation "r(" R "," m "," p ")" => RingHom.comp ι(R, m, p) π(R, m, p)
local notation "u(" R ")" => algebraMap S Ah(R) h
open QObj
open MonoidalCategory
namespace TensorSection
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  {Φ : QObj F ⥤ QObj G}
  {b : ∀ m (X : QObj F), precTensor R m (Φ.obj X).M ≃ₗ[Bm(R,m)] precTensor R m X.M}
  {B : MixedTest F G p} {D : MixedTriple F F G p}

variable {fiber : ∀ X : QObj F, (Φ.obj X).M ≃ₗ[Ah(R)] X.M}

namespace Constraints
variable (c : Constraints Φ b)
theorem left (hl : IsLogFrameChange F G Φ fiber b)
    {X Y : QObj F} (f : X ⟶ Y) (Z : QObj F) :
    Φ.map f ▷ Φ.obj Z ≫ (c.two Y Z).hom = (c.two X Z).hom ≫ Φ.map (f ▷ Z) := by
  refine ext_pair fun v w => (Φ.obj (Y ⊗ Z)).precOf_ext fun m => (b m (Y ⊗ Z)).injective ?_
  change b m (Y ⊗ Z) (precOf m ((c.two Y Z).hom.f
    (pair (Φ.obj Y) (Φ.obj Z) ((Φ.map f).f v) w))) =
    b m (Y ⊗ Z) (precOf m ((Φ.map (f ▷ Z)).f ((c.two X Z).hom.f
      (pair (Φ.obj X) (Φ.obj Z) v w))))
  rw [c.two_spec,map_spec hl,map_spec hl,c.two_spec,natural_left]

theorem right (hl : IsLogFrameChange F G Φ fiber b)
    {X Y : QObj F} (Z : QObj F) (f : X ⟶ Y) :
    Φ.obj Z ◁ Φ.map f ≫ (c.two Z Y).hom = (c.two Z X).hom ≫ Φ.map (Z ◁ f) := by
  refine ext_pair fun w v => (Φ.obj (Z ⊗ Y)).precOf_ext fun m => (b m (Z ⊗ Y)).injective ?_
  change b m (Z ⊗ Y) (precOf m ((c.two Z Y).hom.f
    (pair (Φ.obj Z) (Φ.obj Y) w ((Φ.map f).f v)))) =
    b m (Z ⊗ Y) (precOf m ((Φ.map (Z ◁ f)).f ((c.two Z X).hom.f
      (pair (Φ.obj Z) (Φ.obj X) w v))))
  rw [c.two_spec,map_spec hl,map_spec hl,c.two_spec,natural_right]

theorem braid (hl : IsLogFrameChange F G Φ fiber b) (X Y : QObj F) :
    (c.two X Y).hom ≫ Φ.map (β_ X Y).hom =
      (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (c.two Y X).hom := by
  refine ext_pair fun v w => (Φ.obj (Y ⊗ X)).precOf_ext fun m => (b m (Y ⊗ X)).injective ?_
  change b m (Y ⊗ X) (precOf m ((Φ.map (β_ X Y).hom).f ((c.two X Y).hom.f
    (pair (Φ.obj X) (Φ.obj Y) v w)))) =
    b m (Y ⊗ X) (precOf m ((c.two Y X).hom.f (pair (Φ.obj Y) (Φ.obj X) w v)))
  rw [map_spec hl,c.two_spec,c.two_spec,TensorSection.braiding]

theorem assoc (hl : IsLogFrameChange F G Φ fiber b) (X Y Z : QObj F) :
    (c.two X Y).hom ▷ Φ.obj Z ≫ (c.two (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom =
      (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (c.two Y Z).hom ≫
        (c.two X (Y ⊗ Z)).hom := by
  refine ext_three fun v w z => (Φ.obj (X ⊗ (Y ⊗ Z))).precOf_ext fun m =>
    (b m (X ⊗ (Y ⊗ Z))).injective ?_
  change b m (X ⊗ (Y ⊗ Z)) (precOf m ((Φ.map (α_ X Y Z).hom).f
    ((c.two (X ⊗ Y) Z).hom.f (pair (Φ.obj (X ⊗ Y)) (Φ.obj Z)
      ((c.two X Y).hom.f (pair (Φ.obj X) (Φ.obj Y) v w)) z)))) =
    b m (X ⊗ (Y ⊗ Z)) (precOf m ((c.two X (Y ⊗ Z)).hom.f (pair (Φ.obj X) (Φ.obj (Y ⊗ Z))
      v ((c.two Y Z).hom.f (pair (Φ.obj Y) (Φ.obj Z) w z)))))
  rw [map_spec hl,c.two_spec,c.two_spec,c.two_spec,c.two_spec,TensorSection.associator]

end Constraints
end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
