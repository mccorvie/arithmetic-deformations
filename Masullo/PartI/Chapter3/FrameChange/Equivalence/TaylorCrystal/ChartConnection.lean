module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IntegralHorizontal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.OperatorsTransition
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DetectIntegral

/-! Complete I.3.5.7. Construction of the integral connection for the second frame. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
variable {d e : ℕ} {R : Type} [CommRing R]

open QObj MixedTest
variable {F : ZFrame d R} (G : ZFrame e R) (X : QObj F)

/-- Horizontal sections are tested in the actual single chart used to
normalize the open change. -/
theorem chart_horizontal (m : ℕ) (j : Fin e) (x : precTensor R m X.M)
    (p : ℕ) [Fact p.Prime] (hx : (chartChoice G X p).Integral m x) :
    (chartChoice G X p).Integral m (((precBaseChange F m X).changeFrame G).D j x) :=
  let B := mixedTest F G p
  let D := mixedTriple F F G p
  let A := mixedTest G G p
  let E := mixedTriple F G G p
  let H := Classical.choice (chart_exists (p := p) G)
  integral_horizontal B X D H A E (ordinary_one X B D H A E).choose m j x hx

theorem integral_operator
    (b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (hb : Patched X (chartChoice G X) b) (j : Fin e) (v : X.M) (m : ℕ) :
    ∃ w : X.M, precOf m w = openOperator G X b m j (precOf m v) := by
  apply hb.detect
  intro p hp
  rw [openOperator_image]
  exact chart_horizontal G X m j _ p (hb.generator m v p)

/-- For a patched family the commuting integral operators are unique. -/
theorem patched_connection
    (b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (hb : Patched X (chartChoice G X) b) :
    ∃! D : QConnection G X.M, ∀ m j v,
      precOf m (D.D j v) = openOperator G X b m j (precOf m v) :=
  existsUnique_connection G X b (operators_transition G X b hb.2.2.2)
    (integral_operator G X b hb)

/-- Paper: Complete I.3.5.6.1, pp. 114–115. The projective source
module admits a commuting connection in the second frame inducing the
transported operators at every order. -/
theorem exists_chart_connection :
    ∃ (b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M)
      (D : QConnection G X.M), Patched X (chartChoice G X) b ∧
        ∀ m j v, precOf m (D.D j v) = openOperator G X b m j (precOf m v) := by
  obtain ⟨b,hb⟩ := exists_patched X (chartChoice G X)
  obtain ⟨D,hD,_⟩ := patched_connection G X b hb
  exact ⟨b,D,hb,hD⟩

end Masullo.ADII.Scholze.TaylorCrystal
