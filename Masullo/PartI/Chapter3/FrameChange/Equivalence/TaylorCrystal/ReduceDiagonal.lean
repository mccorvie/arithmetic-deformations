module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LiftIdentification
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Wider
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DiagonalExact
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TensorChange
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.CoordinateZero

import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. Transition of representatives along two consecutive rational diagonals. -/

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


open QObj

private theorem moved_congr {T L K : Type} [CommRing T] [CommRing L] [CommRing K]
    (a : T →+* L) (r : T →+* K) {u v : L →+* K} (e : u = v)
    (hu : u.comp a = r) (hv : v.comp a = r) (M : ModuleCat.{0} T)
    (x : (extendScalars a).obj M) :
    moved a u hu M x = moved a v hv M x := by
  subst v
  rfl

private theorem wide_tensor {T U W L K N : Type}
    [CommRing T] [CommRing U] [CommRing W] [CommRing L] [CommRing K] [CommRing N]
    [Algebra T U] [Algebra T W] [Algebra T L] [Algebra T K] [Algebra T N]
    (M : ModuleCat.{0} T) {l : T →+* L} {r : T →+* K}
    (hl : l = algebraMap T L) (hr : r = algebraMap T K)
    (g : L →ₐ[T] K) (hg : g.toRingHom.comp l = r) (f : U →ₐ[T] L) (k : W →ₐ[T] K)
    (a : U →ₐ[T] N) (b : W →ₐ[T] N) (hs : WideSquare M g f k a b)
    (x : U ⊗[T] M) (y : W ⊗[T] M)
    (hxy : a.toLinearMap.rTensor M x = b.toLinearMap.rTensor M y) :
    moved l g.toRingHom hg M ((tensorIso l hl M).hom (f.toLinearMap.rTensor M x)) =
      (tensorIso r hr M).hom (k.toLinearMap.rTensor M y) :=
  (tensor_change M hl hr g hg (f.toLinearMap.rTensor M x)).trans
    (congrArg (tensorIso r hr M).hom (hs y x hxy))

theorem reduce_diagonal (m : ℕ) (x : precTensor R (m+1) X.M) (y : precTensor R m X.M)
    (hxy : (precNext R m).toLinearMap.rTensor X.M x = (precWiden R m).toLinearMap.rTensor X.M y)
    (z : V) (hz : traceSection H X B D A E (m+1) z = D.overlap (m+1) X.M x) :
    traceSection H X B D A E m z = D.overlap m X.M y := by
  obtain ⟨t,g,ht,hg,hd,-⟩ := diagonal_exact B (Nat.le_succ m)
  have hr : g.comp r(R,m+1,p) = r(R,m,p) := by
    rw [← RingHom.comp_assoc,hg,RingHom.comp_assoc,ht]
  have ga : g.comp (algebraMap Ah(R) C(R,m+1,p)) = algebraMap Ah(R) C(R,m,p) := by
    rw [← structure_eq,← structure_eq,hr]
  let g' : C(R,m+1,p) →ₐ[Ah(R)] C(R,m,p) :=
    { g with commutes' := RingHom.congr_fun ga }
  let f := moved r(R,m+1,p) g hr X.M
  have e : f (traceSection H X B D A E (m+1) z) = traceSection H X B D A E m z := by
    exact (moved_twice _ (B.diagonal_spec (m+1)).1 g hr (targetGen X B D H A E z)).trans
      (moved_congr B.left r(R,m,p) hd _ (B.diagonal_spec m).1 X.M _)
  rw [← e,hz]
  exact wide_tensor X.M (structure_eq R (m+1) p) (structure_eq R m p) g' hr
    (D.openAlg (m+1)) (D.openAlg m) (precNext R m) (precWiden R m)
    (wider_square D g') x y hxy

end Masullo.ADII.Scholze.TaylorCrystal
