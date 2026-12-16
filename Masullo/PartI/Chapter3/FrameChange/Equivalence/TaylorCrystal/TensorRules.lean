module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorRestriction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules

/-! Complete I.3.5.6.1. Coherence after extension to finite precision. -/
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

@[expose] def pair (X Y : QObj F) (x : X.M) (y : Y.M) : (X ⊗ Y).M := x ⊗ₜ[Ah(R)] y

@[expose] def prod (X Y : QObj F) (x : precTensor R m X.M) (y : precTensor R m Y.M) :
    precTensor R m (X ⊗ Y).M := combine X.M Y.M Bm(R,m) x y

theorem prod_one (X Y : QObj F) (x : X.M) (y : Y.M) :
    prod m X Y (precOf m x) (precOf m y) = precOf m (pair X Y x y) :=
  combine_one X.M Y.M Bm(R,m) x y

private def bilin (X Y : QObj F) :
    precTensor R m X.M →ₗ[Bm(R,m)] precTensor R m Y.M →ₗ[Bm(R,m)] precTensor R m (X ⊗ Y).M :=
  (TensorProduct.mk Bm(R,m) (Bm(R,m) ⊗[Ah(R)] X.M) (Bm(R,m) ⊗[Ah(R)] Y.M)).compr₂
    (TensorProduct.AlgebraTensorModule.distribBaseChange Ah(R) Bm(R,m) X.M Y.M).symm.toLinearMap

theorem prod_addl (X Y : QObj F) (x x' : precTensor R m X.M) (y : precTensor R m Y.M) :
    prod m X Y (x+x') y = prod m X Y x y + prod m X Y x' y := map_add ((bilin m X Y).flip y) x x'

theorem prod_addr (X Y : QObj F) (x : precTensor R m X.M) (y y' : precTensor R m Y.M) :
    prod m X Y x (y+y') = prod m X Y x y + prod m X Y x y' := map_add (bilin m X Y x) y y'

theorem prod_smull (X Y : QObj F) (a : Bm(R,m)) (x : precTensor R m X.M) (y : precTensor R m Y.M) :
    prod m X Y (a • x) y = a • prod m X Y x y := map_smul ((bilin m X Y).flip y) a x

theorem prod_smulr (X Y : QObj F) (a : Bm(R,m)) (x : precTensor R m X.M) (y : precTensor R m Y.M) :
    prod m X Y x (a • y) = a • prod m X Y x y := map_smul (bilin m X Y x) a y

@[elab_as_elim] theorem induction_prec {X : QObj F} {P : precTensor R m X.M → Prop}
    (x : precTensor R m X.M) (gen : ∀ a : Bm(R,m), ∀ v : X.M, P (a • precOf m v))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  change Bm(R,m) ⊗[Ah(R)] X.M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add x y hx hy
  | tmul a v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact gen a v

end TensorSection
end Masullo.ADII.Scholze.TaylorCrystal
