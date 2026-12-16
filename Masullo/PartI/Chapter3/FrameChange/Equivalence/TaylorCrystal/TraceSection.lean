module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateZero
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IntegralHorizontal

import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Ordinary

/-! Complete I.3.5.7. Specialization of a section of the single chart on the rational diagonal. -/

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

/-- Evaluate a chart vector in the original source coordinates. -/
@[expose] def traceSection (m : ℕ) : V →+ (extendScalars r(R,m,p)).obj X.M :=
  (moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M).comp (targetGen X B D H A E)

/-- Scalar multiplication on a specified module over the overlap. -/
@[expose] def overlapScalar {T : Type} [CommRing T] (M : ModuleCat.{0} T) (z : T) (v : M) :
    M := z • v

theorem overlapScalar_zero {T : Type} [CommRing T] (M : ModuleCat.{0} T) (v : M) :
    overlapScalar M 0 v = 0 := zero_smul T v

theorem trace_scalar (m : ℕ) (z : H.T.B) (v : V) :
    traceSection H X B D A E m (z • v) =
      overlapScalar ((extendScalars r(R,m,p)).obj X.M)
        (B.diagonal m (H.right B z)) (traceSection H X B D A E m v) :=
  (congrArg (moved B.left (B.diagonal m) (B.diagonal_spec m).1 X.M)
    (targetGen_smul X B D H A E z v)).trans
    (moved_scalar B.left (B.diagonal m) (B.diagonal_spec m).1 X.M
      (H.right B z) (targetGen X B D H A E v))

theorem trace_kernel (m : ℕ) (x : V) (hx : traceSection H X B D A E m x = 0) :
    ∃ y : V, x = (H.a u(R))^m • y := by
  have := X.projective
  have : Module.Flat Ah(R) X.M := Module.Flat.of_projective
  obtain ⟨t,ht,hs,he⟩ := chart_reduction H B A m
  let f := (ordinary_one X B D H A E).choose
  have hz := coordinate_zero (H.right_spec B).2 (mixedIso X B D H A E) f
    t ht ι(R,m,p) rfl (B.diagonal m) (B.diagonal_spec m).1 (B.diagonal_spec m).2.1 he x hx
  obtain ⟨y,hy⟩ := chart_moved_kernel H X.M m t ht hs _ hz
  refine ⟨f.inv y,?_⟩
  apply (ConcreteCategory.bijective_of_isIso f.hom).injective
  rw [map_smul,Iso.inv_hom_id_apply,hy]

theorem trace_base (m : ℕ) :
    ((B.diagonal m).comp (H.right B)).comp H.a = r(R,m,p) := by
  rw [RingHom.comp_assoc,(H.right_spec B).2]
  exact (B.diagonal_spec m).2.1

theorem trace_quotient (m : ℕ) (x y : V) :
    traceSection H X B D A E m x = traceSection H X B D A E m y ↔
      x-y ∈ (Ideal.span {H.a u(R)}) ^ m • (⊤ : Submodule H.T.B V) := by
  apply quotient_congruent (H.a u(R)) (traceSection H X B D A E) m
    (trace_kernel H X B D A E m)
  intro w
  have hz : r(R,m,p) (u(R)^m) = 0 :=
    (RingHom.congr_fun (structure_eq R m p) _).trans (overlap_zero R m p)
  rw [trace_scalar,← map_pow,← RingHom.comp_apply,← RingHom.comp_apply,trace_base,
    hz,overlapScalar_zero]

end Masullo.ADII.Scholze.TaylorCrystal
