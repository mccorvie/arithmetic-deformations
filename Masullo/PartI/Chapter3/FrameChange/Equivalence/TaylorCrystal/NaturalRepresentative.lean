module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MixedNatural
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NaturalSpecialization
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairMove

/-! Complete I.3.5.7. Integral representatives in the target chart are natural in the module. -/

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

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {M N : QObj F} (g : M ⟶ N)
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

theorem overlap_natural (m : ℕ) (x : precTensor R m M.M) :
    D.overlap m N.M (precTensorMap m g.f x) =
    (extendScalars r(R,m,p)).map (ModuleCat.ofHom g.f) (D.overlap m M.M x) := by
  exact (congrArg (tensorIso _ (structure_eq R m p) N.M).hom
    (baseChange_natural g.f (D.openAlg m) x)).trans
    (tensorIso_natural g.f _ (structure_eq R m p) _)

theorem targetGen_natural (v : (system p M).single H A E) :
    (extendScalars B.left).map (ModuleCat.ofHom g.f) (targetGen M B D H A E v) =
      targetGen N B D H A E (singleMap g H A E v) :=
  mixedIso_natural g B D H A E (gen (H.right B) _ v)

/-- A representative on the completed target chart is sent to a
representative by the descended morphism on the single chart. -/
theorem representative_natural (m : ℕ) (x : precTensor R m M.M)
    (v : (system p M).single H A E) (h : D.overlap m M.M x =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 M.M (targetGen M B D H A E v)) :
    D.overlap m N.M (precTensorMap m g.f x) =
      moved B.left (B.diagonal m) (B.diagonal_spec m).1 N.M
        (targetGen N B D H A E (singleMap g H A E v)) := by
  rw [overlap_natural,h,← moved_natural, targetGen_natural]

end Masullo.ADII.Scholze.TaylorCrystal
