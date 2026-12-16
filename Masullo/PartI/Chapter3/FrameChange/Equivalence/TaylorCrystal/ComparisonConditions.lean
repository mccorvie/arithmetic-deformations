module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LocalChoice

/-! Complete I.3.5.7. Patching conditions for arbitrary normalized local coordinates. -/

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

open Patching
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {M : ModuleCat.{0} Ah(R)}
  (U : ∀ p : ℕ, [Fact p.Prime] → LocalChoice F G M p)

theorem factorial_normalized (n : ℕ)
    (k : ∀ p : P(n+1), Bm(R,n+1) →ₐ[Ah(R)] C(R,n+1,p))
    (f : ∀ p : P(n+1), C(R,n+1,p) ⊗[Ah(R)] M →ₗ[Ah(R)] C(R,n+1,p) ⊗[Ah(R)] M)
    (hf : ∀ p z, u(R)^n • f p z = u(R)^n • z) :
    (factorialComparison R (n+1) M k (fun p => (f p).comp ((k p).toLinearMap.rTensor M))).Normalized
      u(R) n := fun p x => hf p ((k p).toLinearMap.rTensor M x)

theorem chosen_top (B : MixedTest F G p)
    (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M)
    (hf : IdentityAtOne B ε) (n : ℕ) :
    ∀ z, u(R)^n • inverseMatrix B ε (n+1) z = u(R)^n • z :=
  matrix_normalized B ε hf n

@[expose] def familyOpen (n : ℕ) (p : P(n)) : Bm(R,n) →ₐ[Ah(R)] C(R,n,p) := by
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact (U p.val).D.openAlg n

@[expose] def familyMatrix (n : ℕ) (p : P(n)) :
    C(R,n,p) ⊗[Ah(R)] M →ₗ[Ah(R)] C(R,n,p) ⊗[Ah(R)] M := by
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact inverseMatrix (U p.val).B (U p.val).ε n

theorem family_top (n : ℕ) (p : P(n+1)) :
    ∀ z, u(R)^n • familyMatrix U (n+1) p z = u(R)^n • z := by
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact chosen_top (U p.val).B (U p.val).ε (U p.val).first n

/-- The order-one identity suffices for the highest degree condition. -/
theorem comparison_normalized (n : ℕ) :
    (comparisonFamily U (n+1)).Normalized u(R) n :=
  factorial_normalized (M := M) n (familyOpen U (n+1)) (familyMatrix U (n+1)) (family_top U n)

private theorem generator_integral {A B C L M : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing L] [Algebra A B] [Algebra A C] [Algebra A L] [AddCommGroup M] [Module A M]
    (k : B →ₐ[A] C) (j : L →ₐ[A] C) (v : M) :
    k.toLinearMap.rTensor M (1 ⊗ₜ[A] v) ∈ LinearMap.range (j.toLinearMap.rTensor M) := by
  refine ⟨1 ⊗ₜ[A] v,?_⟩
  simp only [LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,map_one]

theorem comparison_generators (v : M) (p : (comparisonFamily U 1).I) :
    (comparisonFamily U 1).k p (1 ⊗ₜ[Ah(R)] v) ∈ LinearMap.range ((comparisonFamily U 1).j p) := by
  let q : P(1) := p
  have _ : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  exact generator_integral ((U q.val).D.openAlg 1) j(R,1,q.val) v

/-- Integral in the selected coordinates at every prime, including
the primes not yet inverted. -/
theorem comparison_all (n : ℕ) (x : Bm(R,n) ⊗[Ah(R)] M)
    (hx : (comparisonFamily U n).Integral x) (p : ℕ) [Fact p.Prime] :
    localMatrix (U p).B (U p).ε (U p).D n x ∈
      LinearMap.range ((j(R,n,p)).toLinearMap.rTensor M) := by
  by_cases hn : p ∣ (n+1).factorial
  · let q : P(n) := ⟨p,Nat.mem_primeFactors.mpr
      ⟨Fact.out,hn,Nat.factorial_ne_zero _⟩⟩
    exact hx q
  exact integral_matrix (U p).B (U p).ε (U p).D hn x

theorem comparison_compatible :
    (factorialTower R M).Compatible (comparisonFamily U) := by
  intro m x y hx hy p
  let q : P(m+1) := p
  have _ : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  let V := U q.val
  exact matrix_integral V.B V.ε V.D m x y (comparison_all U m x hx q.val) hy

end Masullo.ADII.Scholze.TaylorCrystal
