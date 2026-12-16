module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CompatibleMatrix
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MatrixNormalized
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.FactorialChanges

/-! Complete I.3.5.7. Package a normalized set of chart identifications as arithmetic comparisons at the finitely many relevant primes. -/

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

@[expose] def IdentityAtOne (B : MixedTest F G p)
    (ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M) : Prop :=
  evaluate (B.diagonal 1) (B.diagonal_spec 1).1 (B.diagonal_spec 1).2.1 ε = Iso.refl _

/-- One mixed comparison in chart coordinates at a prime. -/
structure LocalChoice (F : ZFrame d R) (G : ZFrame e R) (M : ModuleCat.{0} Ah(R))
    (p : ℕ) [Fact p.Prime] where
  B : MixedTest F G p
  D : MixedTriple F F G p
  ε : (extendScalars B.right).obj M ≅ (extendScalars B.left).obj M
  first : IdentityAtOne B ε

/-- A single choice of target coordinates for the system attached
to the source object, for all precisions at p. -/
@[expose] def chartChoice (G : ZFrame e R) (X : QObj F) (p : ℕ) [Fact p.Prime] :
    LocalChoice F G X.M p :=
  let B := mixedTest F G p
  let D := mixedTriple F F G p
  let A := mixedTest G G p
  let E := mixedTriple F G G p
  let H := Classical.choice (chart_exists (p := p) G)
  let h := ordinary_one X B D H A E
  ⟨B,D,inCoordinates (H.right_spec B).2 (mixedIso X B D H A E) h.choose,h.choose_spec⟩

/-- The finite family of integral tests at order m. -/
@[expose] def comparisonFamily (U : ∀ p : ℕ, [Fact p.Prime] → LocalChoice F G M p)
    (m : ℕ) : LocalComparison Ah(R) Bm(R,m) M :=
  factorialComparison R m M (fun p => by
    letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact ((U p).D.openAlg m)) (fun p => by
    letI : Fact (Nat.Prime p.val) := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact localMatrix (U p).B (U p).ε (U p).D m)

end Masullo.ADII.Scholze.TaylorCrystal
