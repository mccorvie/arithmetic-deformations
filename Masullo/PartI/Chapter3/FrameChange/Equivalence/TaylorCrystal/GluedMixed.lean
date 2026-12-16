module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TraceIso

/-! Complete I.3.5.7. The integral logarithmic functor has a comparison on completed mixed tests. -/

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


namespace Glued
open QObj
variable {d e : ℕ} {R : Type} [CommRing R] (F : ZFrame d R) (G : ZFrame e R)
  (p : ℕ) [Fact p.Prime]
local notation "B" => mixedTest F G p
local notation "D" => mixedTriple F F G p
local notation "A" => mixedTest G G p
local notation "E" => mixedTriple F G G p
local notation "H" => Classical.choice (chart_exists (p := p) G)


theorem compares :
    (B).Compares (transport F G) (fun m X => change G X m) := by
  choose k hk using trace_iso F G p
  apply chart_compares B D H A E (transport F G) k (fun m X => change G X m)
    (fun m X => compatible G X m) (fun m X v => hk X m v)
    (fun X x y => trace_ext H X B D A E x y)
  intro X Y g v
  apply trace_ext H Y B D A E
  intro m
  have he := (isLog F G).2.1 m g (precOf m v)
  rw [precTensorMap_precOf] at he
  exact (representative_natural g B D H A E m _ _ (hk X m v)).symm.trans
    ((congrArg ((D).overlap m Y.M) he.symm).trans (hk Y m _))

/-- Both dilation laws and the prescribed ordinary specialization hold on every test. -/
theorem mixed : MixedTransport F G (transport F G) (fun m X => change G X m) :=
  mixedTransport_of_universal (fun p _ => ⟨mixedTest F G p,compares F G p⟩)

end Glued
end Masullo.ADII.Scholze.TaylorCrystal
