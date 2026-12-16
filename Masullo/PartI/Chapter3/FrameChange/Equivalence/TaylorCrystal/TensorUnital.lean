module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorNatural

/-! Complete I.3.5.6.1. The unit laws. -/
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
private theorem ext_left (X Y : QObj G) {f g : unit G ⊗ X ⟶ Y}
    (he : ∀ x, f.f (pair (unit G) X (1 : Ah(R)) x) =
      g.f (pair (unit G) X (1 : Ah(R)) x)) : f = g := by
  refine ext_pair fun a x => ?_
  change Ah(R) at a
  have hs : pair (unit G) X a x = a • pair (unit G) X (1 : Ah(R)) x := by
    change a ⊗ₜ[Ah(R)] x = a • ((1 : Ah(R)) ⊗ₜ[Ah(R)] x)
    exact TensorProduct.tmul_eq_smul_one_tmul _ _
  rw [hs,map_smul,map_smul,he]

private theorem ext_right (X Y : QObj G) {f g : X ⊗ unit G ⟶ Y}
    (he : ∀ x, f.f (pair X (unit G) x (1 : Ah(R))) =
      g.f (pair X (unit G) x (1 : Ah(R)))) : f = g := by
  refine ext_pair fun x a => ?_
  change Ah(R) at a
  have hs : pair X (unit G) x a = a • pair X (unit G) x (1 : Ah(R)) := by
    change x ⊗ₜ[Ah(R)] a = a • (x ⊗ₜ[Ah(R)] (1 : Ah(R)))
    rw [← TensorProduct.tmul_smul,smul_eq_mul,mul_one]
  rw [hs,map_smul,map_smul,he]

theorem left_unit (hl : IsLogFrameChange F G Φ fiber b) (X : QObj F) :
    (λ_ (Φ.obj X)).hom =
      c.one.hom ▷ Φ.obj X ≫ (c.two (unit F) X).hom ≫ Φ.map (λ_ X).hom := by
  refine ext_left _ _ fun x => (Φ.obj X).precOf_ext fun m => (b m X).injective ?_
  change b m X (precOf m ((1 : Ah(R)) • x)) =
    b m X (precOf m ((Φ.map (λ_ X).hom).f ((c.two (unit F) X).hom.f
      (pair (Φ.obj (unit F)) (Φ.obj X) (c.one.hom.f (1 : Ah(R))) x))))
  rw [one_smul,map_spec hl]
  erw [c.two_spec m (unit F) X (c.one.hom.f (1 : Ah(R))) x,c.one_spec m]
  exact (TensorSection.left_unitor m X _).symm

theorem right_unit (hl : IsLogFrameChange F G Φ fiber b) (X : QObj F) :
    (ρ_ (Φ.obj X)).hom =
      Φ.obj X ◁ c.one.hom ≫ (c.two X (unit F)).hom ≫ Φ.map (ρ_ X).hom := by
  refine ext_right _ _ fun x => (Φ.obj X).precOf_ext fun m => (b m X).injective ?_
  change b m X (precOf m ((1 : Ah(R)) • x)) =
    b m X (precOf m ((Φ.map (ρ_ X).hom).f ((c.two X (unit F)).hom.f
      (pair (Φ.obj X) (Φ.obj (unit F)) x (c.one.hom.f (1 : Ah(R)))))))
  rw [one_smul,map_spec hl]
  erw [c.two_spec m X (unit F) x (c.one.hom.f (1 : Ah(R))),c.one_spec m]
  exact (TensorSection.right_unitor m X _).symm

end Constraints
end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
