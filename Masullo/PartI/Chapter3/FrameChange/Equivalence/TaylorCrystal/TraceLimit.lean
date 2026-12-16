module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TraceSection

import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. Detecting sections and lifting a compatible system of values on the diagonal. -/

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

local notation "D(" R ")" => S ⊗[ℤ] R
local notation "J(" p "," R ")" => Ideal.span {((p : ℕ) : D(R)),algebraMap S D(R) h}
local notation "W(" p "," R ")" => AdicCompletion J(p,R) D(R)

variable {e p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {G : ZFrame e R}
    (H : Chart G p)

variable {d : ℕ} {F : ZFrame d R}
  (X : QObj F) (B : MixedTest F G p) (D : MixedTriple F F G p)
  (A : MixedTest G G p) (E : MixedTriple F G G p)
local notation "V" => System.single (system p X) H A E


theorem complete_single :
    IsAdicComplete (Ideal.span {H.a u(R)}) V := by
  have := chart_complete H
  have := H.noeth
  have := (system p X).single_finite H A E
  exact IsAdicComplete.of_finite _ _

theorem trace_ext (x y : V)
    (hx : ∀ m, traceSection H X B D A E m x = traceSection H X B D A E m y) : x = y := by
  have := complete_single H X A E
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {H.a u(R)})).mpr
  intro m
  rw [SModEq.sub_mem,← trace_quotient H X B D A E]
  exact hx m

theorem trace_limit (x : ∀ m, (extendScalars r(R,m,p)).obj X.M)
    (hi : ∀ m, ∃ y, traceSection H X B D A E m y = x m)
    (hc : ∀ m y, traceSection H X B D A E (m+1) y = x (m+1) →
      traceSection H X B D A E m y = x m) :
    ∃! y, ∀ m, traceSection H X B D A E m y = x m := by
  have := complete_single H X A E
  exact joint_lift (H.a u(R)) (traceSection H X B D A E) (trace_quotient H X B D A E) x hi hc

end Masullo.ADII.Scholze.TaylorCrystal
