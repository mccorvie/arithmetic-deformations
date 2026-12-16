module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.FactorialTower
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Changes

/-! Complete I.3.5.7. An open identification of the lattice at every
factorial precision, with the same reduction on the special fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
local notation "u(" R ")" => algebraMap S Ah(R) h

variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module Ah(R) M]
  [Module.Projective Ah(R) M]

/-- The open comparisons are invertible, integral in the prescribed local
coordinates, and compatible through the larger localization. The hypotheses
test the highest h-degree, the old order at the enlarged prime set, and
integrality on generators at the first order, respectively. -/
theorem exists_factorial (D : ∀ n, LocalComparison Ah(R) Bm(R,n) M)
    (hn : ∀ n, (D (n+1)).Normalized u(R) n)
    (hc : (factorialTower R M).Compatible D)
    (hk : ∀ (v : M) i, (D 1).k i (1 ⊗ₜ[Ah(R)] v) ∈ LinearMap.range ((D 1).j i)) :
    ∃ b : ∀ m, Bm(R,m) ⊗[Ah(R)] M ≃ₗ[Bm(R,m)] Bm(R,m) ⊗[Ah(R)] M,
      (∀ v : M, b 1 (1 ⊗ₜ[Ah(R)] v) = 1 ⊗ₜ[Ah(R)] v) ∧
      (∀ m (v : M), (D m).Integral (b m (1 ⊗ₜ[Ah(R)] v))) ∧
      (∀ m (v : M), (precNext R m).toLinearMap.rTensor M (b (m+1) (1 ⊗ₜ[Ah(R)] v)) =
        (precWiden R m).toLinearMap.rTensor M (b m (1 ⊗ₜ[Ah(R)] v))) :=
  (factorialTower R M).exists_changes D hn hc hk

end Masullo.ADII.Scholze.Patching
