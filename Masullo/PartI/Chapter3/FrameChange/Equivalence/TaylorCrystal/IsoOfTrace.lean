module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TraceSection
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IsoGenerators
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Ordinary

import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. The completed coordinate map is an isomorphism by its reduction at order one. -/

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


theorem trace_one :
    ∃ f : V ≅ (extendScalars H.a).obj X.M, ∀ v : X.M,
      traceSection H X B D A E 1 (f.inv (gen H.a X.M v)) = gen r(R,1,p) X.M v := by
  obtain ⟨f,hf⟩ := first_order X B D H A E
  refine ⟨f,fun v => ?_⟩
  have hv := hf v
  rw [inCoordinates_gen] at hv
  exact hv

theorem iso_of_trace (k : (extendScalars H.a).obj X.M ⟶ V)
    (hk : ∀ v : X.M, traceSection H X B D A E 1 (k (gen H.a X.M v)) =
      gen r(R,1,p) X.M v) : IsIso k := by
  have := H.noeth
  have := (system p X).single_finite H A E
  have := chart_complete H
  let I := Ideal.span {H.a u(R)}
  obtain ⟨f,hf⟩ := trace_one H X B D A E
  apply iso_on_generators H.a I (IsAdicComplete.le_jacobson I) k f
  intro v
  have hc := (trace_quotient H X B D A E 1 _ _).mp ((hk v).trans (hf v).symm)
  rw [pow_one] at hc
  exact hc

end Masullo.ADII.Scholze.TaylorCrystal
