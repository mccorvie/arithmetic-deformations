module

public import Masullo.Foundations.DividedPowers.Factorial
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison
public import Masullo.PartII.Chapter3.PrimewiseComparison

namespace Masullo

open CategoryTheory Opposite AlgebraicGeometry
open Masullo.ADIV Masullo.ADIV.PrimeComparison

/-- The classical reduction step in ADII Prop. 4.2.1, using GB Def. 2.1.4. -/
@[expose] public def TargetStatement : Prop :=
  ∀ {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
    (p : ℕ), p.Prime → Function.Injective ((p : R) * ·) →
    Function.Injective ((pdSystem γ).of (p : R) * ·) ∧
      ∀ k : ℕ, Function.Bijective ((pdSystem γ).reduce ((p : R)^k))

/-- First flagship target (ADIV Theorem 3.2.2, p. 16): uniform cofinality across
all smooth schemes, affine opens, diagonal presentations, and cosimplicial degrees. -/
@[expose] public def ADIV_3_2_2_Statement : Prop :=
  ∀ {A : Type} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (h : G.IsICrystalline) (r s : ℕ+),
    r ≤ s → r.val.factorial * cofinalConstant h r ∣ s.val.factorial →
    ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
      (C : DiagonalChart f) (a : ℕ),
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level s.val ≤
        (C.weightedIdeal a N r).map (C.reduction a N)

/-- Campaign comparator target (ADIV Theorem 3.2.4, p. 17): global de Rham comparison
isomorphism compatible with restriction and the unit class. -/
@[expose] public def ADIV_3_2_4_Statement : Prop :=
  ∀ {A : Type} [CommRing A] {G : GlobalPrism A} {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)
    [Smooth f], G.IsICrystalline →
    ∃ e : (PrismaticOpen.derivedSections f N ⋙ derivedReduction G) ≅ deRhamSections f,
      (derivedReduction G).map (PrismaticOpen.unitClass f N) ≫ e.hom.app (op ⊤) =
        liftReduction (scalarReduction_exists G).exists.choose ≫ deRhamUnit f

/-- Campaign comparator target (ADIV Theorem 5.1.2, p. 28): primewise prismatic
comparison quasi-isomorphism between Čech–Alexander and completed Adams diagonal. -/
@[expose] public def ADIV_5_1_2_Statement : Prop :=
  ∀ {A : Type} [CommRing A] {G : GlobalPrism A} {N : Normalization G}
    {R : Type} [CommRing R] [Algebra (A ⧸ G.I) R] {X : Chart G R} {p : Nat.Primes}
    (F D : MarkedDiagram N X p),
    F.IsCechAlexander → D.IsAdamsDiagonal →
    ∀ (α : F.algebras ⟶ D.algebras), IsEvaluation (F := F) (D := D) α →
    let Bₚ := CompletedBase G p
    let forgetAlg := forget₂ (CommAlgCat.{0} Bₚ) (AlgCat.{0} Bₚ) ⋙
      forget₂ (AlgCat.{0} Bₚ) (ModuleCat.{0} Bₚ)
    QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Bₚ)).map
      (Functor.whiskerRight α forgetAlg))

end Masullo
