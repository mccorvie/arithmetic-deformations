module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PointLinear
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.IsoOfTrace
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TraceLimit

import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.7. Comparisons respecting the rational diagonal determine an integral chart isomorphism. -/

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

theorem lift_identification
    (b : ∀ m, precTensor R m X.M ≃ₗ[Bm(R,m)] precTensor R m X.M)
    (h₁ : ∀ v : X.M, b 1 (precOf 1 v) = precOf 1 v)
    (h : ∀ v : X.M, ∃ y : V, ∀ m,
      traceSection H X B D A E m y = D.overlap m X.M (b m (precOf m v))) :
    ∃ k : (extendScalars H.a).obj X.M ≅ V, ∀ m (v : X.M),
      D.overlap m X.M (b m (precOf m v)) = traceSection H X B D A E m
        (k.hom (gen H.a X.M v)) := by
  choose w hw using h
  have hu (m : ℕ) :
      ∃ f : X.M ⟶ (restrictScalars r(R,m,p)).obj ((extendScalars r(R,m,p)).obj X.M),
        ∀ v : X.M, traceSection H X B D A E m (w v) = f v := by
    obtain ⟨f,hf⟩ := point_linear X.M _ (structure_eq R m p) (D.openAlg m) (b m)
    exact ⟨f,fun v => (hw v m).trans (hf v).symm⟩
  have ha (x y : X.M) : w (x+y) = w x + w y := by
    apply trace_ext H X B D A E
    intro m
    obtain ⟨f,hf⟩ := hu m
    rw [map_add,hf,hf,hf]
    exact map_add f.hom _ _
  have hs (c : Ah(R)) (v : X.M) : w (c • v) = H.a c • w v := by
    apply trace_ext H X B D A E
    intro m
    obtain ⟨f,hf⟩ := hu m
    rw [trace_scalar,← RingHom.comp_apply,← RingHom.comp_apply,trace_base,hf,hf]
    exact map_smul f.hom c v
  let _ := H.a.toAlgebra
  obtain ⟨k,hk⟩ := from_points X.M H.a w ha hs
  have : IsIso k := by
    apply iso_of_trace H X B D A E
    intro v
    rw [hk,hw,h₁,D.overlap_gen]
  refine ⟨asIso k,fun m v => ?_⟩
  exact ((congrArg (traceSection H X B D A E m) (hk v)).trans (hw v m)).symm

end Masullo.ADII.Scholze.TaylorCrystal
