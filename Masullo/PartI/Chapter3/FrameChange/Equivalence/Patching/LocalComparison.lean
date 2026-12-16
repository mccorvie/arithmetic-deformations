module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Truncation
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Complete I.3.5.7. A family of local comparisons in chosen coordinates.
The comparison maps are written from open to completed coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct

/-- Linear data at the completed factors of an arithmetic square.
The map k is the ordinary scalar change, g includes the local change of
frame, and j is the map from the integral lattice. -/
structure LocalComparison (A B M : Type) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] where
  I : Type
  L : I → ModuleCat.{0} A
  C : I → ModuleCat.{0} A
  k : ∀ i, B ⊗[A] M →ₗ[A] C i
  g : ∀ i, B ⊗[A] M →ₗ[A] C i
  j : ∀ i, L i →ₗ[A] C i
  approx : Approximation k j

namespace LocalComparison

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (D : LocalComparison A B M)

/-- The image of a vector belongs to every prescribed integral lattice. -/
@[expose] def Integral (x : B ⊗[A] M) : Prop :=
  ∀ i, D.g i x ∈ LinearMap.range (D.j i)

/-- At the highest h-adic degree, the comparison acts by ordinary scalar change. -/
@[expose] def Normalized (h : A) (n : ℕ) : Prop :=
  ∀ i x, h ^ n • D.g i x = h ^ n • D.k i x

/-- The lower-level comparison is integral at the current set of primes. -/
@[expose] def IntegralMod (h : A) (n : ℕ) (x : B ⊗[A] M) : Prop :=
  ∀ i, ∃ y : D.L i, ∃ z : D.C i, D.g i x - D.j i y = h ^ n • z


/-- Build the tensor product comparison from additive approximation
on the coefficient rings. -/
@[expose] def ofTensor {J : Type} [Finite J] {C L : J → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module A (C i)] [∀ i, AddCommGroup (L i)] [∀ i, Module A (L i)]
    {k : ∀ i, B →ₗ[A] C i} {j : ∀ i, L i →ₗ[A] C i}
    (ha : Approximation k j) (g : ∀ i, B ⊗[A] M →ₗ[A] C i ⊗[A] M) :
    LocalComparison A B M where
  I := J
  L i := ModuleCat.of A (L i ⊗[A] M)
  C i := ModuleCat.of A (C i ⊗[A] M)
  k i := (k i).rTensor M
  g := g
  j i := (j i).rTensor M
  approx := Approximation.tensor k j ha M

end LocalComparison
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1) : ℕ) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away ((Nat.factorial (m + 1 + 1) : ℕ) : Am(R, m))
local notation "L(" A "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : A)}) A
local notation "C(" A "," p ")" => Localization.Away (p : L(A,p))
local notation "P(" m ")" => Nat.primeFactors (Nat.factorial (m + 1))

variable (R : Type) [CommRing R] (m : ℕ) (M : Type) [AddCommGroup M] [Module Ah(R) M]

/-- The arithmetic square with arbitrary comparison maps into the actual
localizations of the completions at the primes dividing (m+1)!. -/
@[expose] def factorialComparison
    (k : ∀ p : P(m), Bm(R,m) →ₐ[Ah(R)] C(Am(R,m),p))
    (g : ∀ p : P(m), Bm(R,m) ⊗[Ah(R)] M →ₗ[Ah(R)] C(Am(R,m),p) ⊗[Ah(R)] M) :
    LocalComparison Ah(R) Bm(R,m) M :=
  LocalComparison.ofTensor (factorial_approximation R m k) g

end Masullo.ADII.Scholze.Patching
