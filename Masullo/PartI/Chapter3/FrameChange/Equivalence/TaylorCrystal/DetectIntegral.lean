module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Patched
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RecoverGenerator

/-! Complete I.3.5.7. Recovery of the integral lattice at all orders. -/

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

local notation "j(" R "," m "," p ")" => IsScalarTower.toAlgHom Ah(R) L(R,m,p) C(R,m,p)
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

open QObj
variable {d e : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} {G : ZFrame e R}
  {X : QObj F} {U : ∀ p : ℕ, [Fact p.Prime] → LocalChoice F G X.M p}
  {b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M}

theorem Patched.generator (hb : Patched X U b) (m : ℕ) (v : X.M)
    (p : ℕ) [Fact p.Prime] : (U p).Integral m (b m (precOf m v)) :=
  comparison_all U m _ (hb.2.2.1 m v) p

/-- A vector in the patched coordinates is integral if its image in
each completed chart is integral. -/
theorem Patched.detect (hb : Patched X U b) (m : ℕ) (x : precTensor R m X.M)
    (hx : ∀ (p : ℕ) [Fact p.Prime], (U p).Integral m (b m x)) :
    ∃ v : X.M, precOf m v = x :=
  recover_generator X U m (b m) (hb.1 m) (hb.generator m) x hx

end Masullo.ADII.Scholze.TaylorCrystal
