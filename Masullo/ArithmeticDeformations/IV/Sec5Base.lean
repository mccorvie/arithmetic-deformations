module

public import Masullo.ArithmeticDeformations.IV.Sec1

/-! The completed coefficient ring of ADIV §5.1. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

universe u
variable {A : Type u} [CommRing A] (G : GlobalPrism A)
local notation "baseIdeal" p => Ideal.span {((p : ℕ) : A)} ⊔ G.I

/-- Paper: §5.1, p. 27. The ordinary (p,I)-adic model of the primewise base B. -/
def CompletedBase (p : Nat.Primes) : Type u :=
  AdicCompletion (baseIdeal p) A

instance instCompletedBaseCommRing (p : Nat.Primes) :
    CommRing (CompletedBase G p) :=
  inferInstanceAs (CommRing (AdicCompletion (baseIdeal p) A))

instance instCompletedBaseAlgebra (p : Nat.Primes) :
    Algebra A (CompletedBase G p) :=
  inferInstanceAs (Algebra A (AdicCompletion (baseIdeal p) A))

/-- Paper: §5.1, p. 27. Identify the completed base, over A, with its adic model. -/
def completedBaseEquiv (p : Nat.Primes) :
    CompletedBase G p ≃ₐ[A] AdicCompletion (baseIdeal p) A :=
  AlgEquiv.refl

/-- Paper: §5.1, p. 27. At precision n, a coefficient in B has its
usual residue modulo the n-th power of (p,I). -/
theorem completedBaseEquiv_residue (p : Nat.Primes) (n : ℕ) (a : A) :
    AdicCompletion.evalₐ (baseIdeal p) n
      (completedBaseEquiv G p (algebraMap A (CompletedBase G p) a)) =
        Ideal.Quotient.mk ((baseIdeal p) ^ n) a :=
  AdicCompletion.evalₐ_of _ n a

end Masullo.ADIV.PrimeComparison
