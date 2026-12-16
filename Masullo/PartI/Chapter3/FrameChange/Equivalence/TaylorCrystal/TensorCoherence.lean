module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorRules

/-! Complete I.3.5.6.1. Tensor identities for arbitrary open sections. -/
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

variable (m : ℕ)

theorem natural_left {X Y : QObj F} (f : X ⟶ Y) (Z : QObj F)
    (x : precTensor R m X.M) (z : precTensor R m Z.M) :
    precTensorMap m (f ▷ Z).f (prod m X Z x z) =
      prod m Y Z (precTensorMap m f.f x) z := by
  induction x using induction_prec m with
  | add _ _ hx hy => rw [prod_addl,map_add,map_add,prod_addl,hx,hy]
  | gen a x =>
    rw [prod_smull,map_smul,map_smul,prod_smull]
    apply congrArg (a • ·)
    induction z using induction_prec m with
    | add _ _ hx hy => rw [prod_addr,map_add,prod_addr,hx,hy]
    | gen c z =>
      rw [prod_smulr,map_smul,prod_smulr,prod_one,precTensorMap_precOf,precTensorMap_precOf,prod_one]
      rfl

theorem natural_right {X Y : QObj F} (f : X ⟶ Y) (Z : QObj F)
    (z : precTensor R m Z.M) (x : precTensor R m X.M) :
    precTensorMap m (Z ◁ f).f (prod m Z X z x) =
      prod m Z Y z (precTensorMap m f.f x) := by
  induction x using induction_prec m with
  | add _ _ hx hy => rw [prod_addr,map_add,map_add,prod_addr,hx,hy]
  | gen a x =>
    rw [prod_smulr,map_smul,map_smul,prod_smulr]
    apply congrArg (a • ·)
    induction z using induction_prec m with
    | add _ _ hx hy => rw [prod_addl,map_add,prod_addl,hx,hy]
    | gen c z =>
      rw [prod_smull,map_smul,prod_smull,prod_one,precTensorMap_precOf,precTensorMap_precOf,prod_one]
      rfl

theorem braiding (X Y : QObj F)
    (x : precTensor R m X.M) (y : precTensor R m Y.M) :
    precTensorMap m (β_ X Y).hom.f (prod m X Y x y) = prod m Y X y x := by
  induction x using induction_prec m with
  | add _ _ hx hy => rw [prod_addl,map_add,prod_addr,hx,hy]
  | gen a x =>
    rw [prod_smull,map_smul,prod_smulr]
    apply congrArg (a • ·)
    induction y using induction_prec m with
    | add _ _ hx hy => rw [prod_addr,map_add,prod_addl,hx,hy]
    | gen c y =>
      rw [prod_smulr,map_smul,prod_smull,prod_one,precTensorMap_precOf,prod_one]
      rfl

theorem associator (X Y Z : QObj F)
    (x : precTensor R m X.M) (y : precTensor R m Y.M) (z : precTensor R m Z.M) :
    precTensorMap m (α_ X Y Z).hom.f (prod m (X ⊗ Y) Z (prod m X Y x y) z) =
      prod m X (Y ⊗ Z) x (prod m Y Z y z) := by
  induction x using induction_prec m with
  | add _ _ hx hy => rw [prod_addl,prod_addl,map_add,prod_addl,hx,hy]
  | gen a x =>
    rw [prod_smull,prod_smull,map_smul,prod_smull]
    apply congrArg (a • ·)
    induction y using induction_prec m with
    | add _ _ hx hy => rw [prod_addr,prod_addl,map_add,prod_addl,prod_addr,hx,hy]
    | gen c y =>
      rw [prod_smulr,prod_smull,map_smul,prod_smull,prod_smulr]
      apply congrArg (c • ·)
      induction z using induction_prec m with
      | add _ _ hx hy => rw [prod_addr,map_add,prod_addr,prod_addr,hx,hy]
      | gen k z =>
        rw [prod_smulr,map_smul,prod_smulr,prod_smulr,prod_one,prod_one,
          precTensorMap_precOf,prod_one,prod_one]
        rfl

theorem left_unitor (X : QObj F) (x : precTensor R m X.M) :
    precTensorMap m (λ_ X).hom.f (prod m (unit F) X
      (precOf (M := (unit F).M) m (1 : Ah(R))) x) = x := by
  induction x using induction_prec m with
  | add _ _ hx hy => rw [prod_addr,map_add,hx,hy]
  | gen a x =>
    rw [prod_smulr,map_smul,prod_one m (unit F) X (1 : Ah(R)) x,precTensorMap_precOf]
    exact congrArg (fun v => a • precOf (M := X.M) m v) (one_smul Ah(R) x)

theorem right_unitor (X : QObj F) (x : precTensor R m X.M) :
    precTensorMap m (ρ_ X).hom.f (prod m X (unit F)
      x (precOf (M := (unit F).M) m (1 : Ah(R)))) = x := by
  induction x using induction_prec m with
  | add _ _ hx hy => rw [prod_addl,map_add,hx,hy]
  | gen a x =>
    rw [prod_smull,map_smul,prod_one m X (unit F) x (1 : Ah(R)),precTensorMap_precOf]
    exact congrArg (fun v => a • precOf (M := X.M) m v) (one_smul Ah(R) x)

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
