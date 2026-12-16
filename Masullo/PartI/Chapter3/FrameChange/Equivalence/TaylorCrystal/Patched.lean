module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ComparisonConditions
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CongruentChanges

/-! Complete I.3.5.7. The simultaneous change of coordinates for the actual mixed comparisons. -/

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

open QObj Patching

local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m+1+1) : ℕ) : Am(R,m))

variable {d e : ℕ} {R : Type} [CommRing R] {F : ZFrame d R} {G : ZFrame e R}
  (X : QObj F) (U : ∀ p : ℕ, [Fact p.Prime] → LocalChoice F G X.M p)

/-- The conditions on the glued open changes at all precisions. -/
@[expose] def Patched
    (b : ∀ m, (Bm(R,m) ⊗[Ah(R)] X.M) ≃ₗ[Bm(R,m)] (Bm(R,m) ⊗[Ah(R)] X.M)) : Prop :=
  (∀ m (v : X.M), ∃ w : Bm(R,m) ⊗[Ah(R)] X.M, b m ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] v) = ((1 : Bm(R,m)) ⊗ₜ[Ah(R)] v) + u(R) • w) ∧
  (∀ v : X.M, b 1 (1 ⊗ₜ[Ah(R)] v) = (1 ⊗ₜ[Ah(R)] v)) ∧
  (∀ m (v : X.M), (comparisonFamily U m).Integral (b m (1 ⊗ₜ[Ah(R)] v))) ∧
  (∀ m (v : X.M), (precNext R m).toLinearMap.rTensor X.M (b (m+1) (1 ⊗ₜ[Ah(R)] v)) =
    (precWiden R m).toLinearMap.rTensor X.M (b m (1 ⊗ₜ[Ah(R)] v)))

/-- The comparison on the open set glues in every order, with
the identity at order one. -/
theorem exists_patched :
    ∃ b : ∀ m, (Bm(R,m) ⊗[Ah(R)] X.M) ≃ₗ[Bm(R,m)] (Bm(R,m) ⊗[Ah(R)] X.M),
      Patched X U b := by
  let _ := X.projective
  exact (factorialTower R X.M).exists_congruent_changes (comparisonFamily U)
    (comparison_normalized U) (comparison_compatible U) (comparison_generators U)

end Masullo.ADII.Scholze.TaylorCrystal
