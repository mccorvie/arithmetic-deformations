module

public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism

/-! The completed coefficient ring of §II.3.7.1. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

universe u
variable {A : Type u} [CommRing A] (G : GlobalPrism A)
local notation "baseIdeal" p => Ideal.span {((p : ℕ) : A)} ⊔ G.I

/-- Paper: §II.3.7.1, Equation (II.3.7.1.1), p. 200. The ordinary (p,I)-adic model of the primewise base B. -/
def CompletedBase (p : Nat.Primes) : Type u :=
  AdicCompletion (baseIdeal p) A

instance instCompletedBaseCommRing (p : Nat.Primes) :
    CommRing (CompletedBase G p) :=
  inferInstanceAs (CommRing (AdicCompletion (baseIdeal p) A))

instance instCompletedBaseAlgebra (p : Nat.Primes) :
    Algebra A (CompletedBase G p) :=
  inferInstanceAs (Algebra A (AdicCompletion (baseIdeal p) A))

/-- Paper: §II.3.7.1, Equation (II.3.7.1.1) (helper), p. 200. Identify the completed base, over A, with its adic model. -/
def completedBaseEquiv (p : Nat.Primes) :
    CompletedBase G p ≃ₐ[A] AdicCompletion (baseIdeal p) A :=
  AlgEquiv.refl

/-- Paper: §II.3.7.1, Equation (II.3.7.1.1) (helper), p. 200. At precision n, a coefficient in B has its
usual residue modulo the n-th power of (p,I). -/
theorem completedBaseEquiv_residue (p : Nat.Primes) (n : ℕ) (a : A) :
    AdicCompletion.evalₐ (baseIdeal p) n
      (completedBaseEquiv G p (algebraMap A (CompletedBase G p) a)) =
        Ideal.Quotient.mk ((baseIdeal p) ^ n) a :=
  AdicCompletion.evalₐ_of _ n a

end Masullo.ADIV.PrimeComparison
