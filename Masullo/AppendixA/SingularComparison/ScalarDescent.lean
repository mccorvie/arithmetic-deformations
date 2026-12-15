module

public import Masullo.AppendixA.SingularComparison.ElementaryDivisors
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Masullo.AppendixA.SingularComparison.ScalarDescent_Imports

/-! Complete, Appendix A.

ADI v1, §7.5.1 "The support of torsion away from `q = 1`", Part 2b, pp. 99–100 (TeX lines
7431–7487): Example 7.5.1 (display (7.5.10)), faithful flatness of `D_p → A_inf` and
`D_p[1/h] → A_inf[1/μ]`, the scalar-descent helper `betti_scalar_descent` for Lemma 7.5.11
(`lem:i7-betti-descent`), and the joint non-vacuity witness for §7.5 Part 2.

Displays: (7.5.10).

Conventions are in the headers of `Sec7f` and `Sec7g`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h)
open Masullo.ADI.Globalization Masullo.ADI.Comparison Masullo.ADI.Primewise
open Masullo.ADII.Scholze (valuationRing IsRootSystem mu)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct Matrix
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "DpH[" p "]" => Localization.Away (algebraMap S (AdicCompletion (phIdeal p S) S) h)
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)

/-! ### Example 7.5.1: torsion elementary divisors -/

section TorsionExample

/-- Paper: Complete Example A.7.5.11, p. 590, display (ADI 7.5.10). First `2 × 2` differential `diag(2, 2)` over
`ℤ⟦h⟧`. -/
@[expose] def torsionMat0 : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
  !![2, 0; 0, 2]

/-- Paper: Complete Example A.7.5.11, p. 590, display (ADI 7.5.10). Second `2 × 2` differential `[[2, h], [0, 2]]`
over `ℤ⟦h⟧`. -/
@[expose] def torsionMat1 : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
  !![2, PowerSeries.X; 0, 2]

/-- Paper: Complete Example A.7.5.11, p. 590. The substitution `s_r(q) = qʳ` on `ℤ⟦h⟧` (`q = 1 + h`),
characterized by `h`-adic continuity and sending `1 + h` to `(1 + h)ʳ` (using that `1 + h` is a
unit of `ℤ⟦h⟧`). -/
theorem exists_psParamSubst (r : ℤ) :
    ∃! s : PowerSeries ℤ →+* PowerSeries ℤ,
      (∃ u : (PowerSeries ℤ)ˣ, (u : PowerSeries ℤ) = 1 + PowerSeries.X ∧
        s (1 + PowerSeries.X) = (u ^ r : (PowerSeries ℤ)ˣ)) ∧
      ∀ n : ℕ, Ideal.map s (Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n) ≤
        Ideal.span {(PowerSeries.X : PowerSeries ℤ)} ^ n := by
  sorry

/-- Paper: Complete Example A.7.5.11, p. 590. The substitution `s_r : ℤ⟦h⟧ → ℤ⟦h⟧`, `q ↦ qʳ`. -/
def psParamSubst (r : ℤ) : PowerSeries ℤ →+* PowerSeries ℤ :=
  (exists_psParamSubst r).exists.choose

/-- Paper: Complete Example A.7.5.11, p. 590. `[r]_q = (qʳ − 1)/(q − 1) ∈ ℤ⟦h⟧`, the unique element with
`h · [r]_q = s_r(h)`. -/
theorem exists_psQInt (r : ℤ) :
    ∃! a : PowerSeries ℤ, PowerSeries.X * a = psParamSubst r PowerSeries.X := by
  sorry

/-- Paper: Complete Example A.7.5.11, p. 590. The `q`-integer `[r]_q` in `ℤ⟦h⟧`. -/
def psQInt (r : ℤ) : PowerSeries ℤ :=
  (exists_psQInt r).exists.choose

/-- Paper: Complete Example A.7.5.11, p. 590. The intertwining matrix `L_r = diag(1, [r]_q)`. -/
@[expose] def torsionLr (r : ℤ) : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
  !![1, 0; 0, psQInt r]

/-- Paper: Complete Example A.7.5.11, p. 590, display (ADI 7.5.10), TeX 7433–7454. The two complexes
`D² → D²` with differentials `A₀`, `A₁` have the same special fiber, are acyclic modulo `hᵐ`
after inverting `m!` for `m ≥ 2`, admit the compatible semilinear operations `L_r` satisfying
`L_r s_r(A_j) = A_j L_r` and `[r]_q [s]_{qʳ} = [rs]_q` (which are semilinear automorphisms after
inverting `r` and completing in `h` — both the matrix determinant is a unit and the continuous
substitution `s_r` on `ℤ[1/r]⟦h⟧` is bijective — and have invertible linearization after inverting
`[p]_q` for `r = p`), yet over `L = D[1/h]` their cokernels are `(L/2L)²` and `L/4L`, which are not
isomorphic. -/
theorem torsion_example :
    torsionMat0.map PowerSeries.constantCoeff = torsionMat1.map PowerSeries.constantCoeff ∧
    (∀ m : ℕ, 2 ≤ m →
      let Qm := PowerSeries ℤ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ m}
      let φ := (algebraMap Qm (Localization.Away ((m.factorial : ℕ) : Qm))).comp
        (Ideal.Quotient.mk _)
      IsUnit (torsionMat0.map φ).det ∧ IsUnit (torsionMat1.map φ).det) ∧
    (∀ r : ℤ, r ≠ 0 →
      torsionLr r * torsionMat0.map (psParamSubst r) = torsionMat0 * torsionLr r ∧
      torsionLr r * torsionMat1.map (psParamSubst r) = torsionMat1 * torsionLr r ∧
      IsUnit (torsionLr r |>.map (PowerSeries.map (algebraMap ℤ (Localization.Away r)))).det ∧
      ∃ s : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r),
        s.comp (PowerSeries.map (algebraMap ℤ (Localization.Away r))) =
          (PowerSeries.map (algebraMap ℤ (Localization.Away r))).comp (psParamSubst r) ∧
        (∀ n : ℕ,
          Ideal.map s (Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) ≤
            Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) ∧
        (∀ s' : PowerSeries (Localization.Away r) →+* PowerSeries (Localization.Away r),
          s'.comp (PowerSeries.map (algebraMap ℤ (Localization.Away r))) =
            (PowerSeries.map (algebraMap ℤ (Localization.Away r))).comp (psParamSubst r) →
          (∀ n : ℕ,
            Ideal.map s' (Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) ≤
              Ideal.span {(PowerSeries.X : PowerSeries (Localization.Away r))} ^ n) →
          s' = s) ∧
        Function.Bijective s) ∧
    (∀ r s : ℤ, psQInt r * psParamSubst r (psQInt s) = psQInt (r * s)) ∧
    (∀ p : Nat.Primes,
      IsUnit (torsionLr p.val |>.map (algebraMap (PowerSeries ℤ)
        (Localization.Away (psQInt p.val)))).det) ∧
    (let f₀ := Matrix.toLin' (torsionMat0.map (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ)))
     let f₁ := Matrix.toLin' (torsionMat1.map (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ)))
     Nonempty (((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₀) ≃ₗ[LaurentSeries ℤ]
       ((LaurentSeries ℤ ⧸ Ideal.span {(2 : LaurentSeries ℤ)}) ×
         (LaurentSeries ℤ ⧸ Ideal.span {(2 : LaurentSeries ℤ)}))) ∧
     Nonempty (((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₁) ≃ₗ[LaurentSeries ℤ]
       (LaurentSeries ℤ ⧸ Ideal.span {(4 : LaurentSeries ℤ)})) ∧
     ¬ Nonempty (((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₀) ≃ₗ[LaurentSeries ℤ]
       ((Fin 2 → LaurentSeries ℤ) ⧸ LinearMap.range f₁))) := by
  sorry

end TorsionExample

/-! ### Lemma 7.5.11: scalar descent of the Betti elementary divisors -/

section BettiDescent

/-- Paper: Complete proof of Lemma A.7.5.12, p. 590. The coefficient map `D_p → A_inf` sending `h ↦ μ` is
faithfully flat, and remains faithfully flat after inverting `h` on the source and `μ` on the
target (`D_p[1/h] → A_inf[1/μ]`). -/
theorem periodMapDp_faithfullyFlat (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (letI : Algebra Dp[p] (Ainf(p.val, C)) := (periodMapDp p C ε hε).toAlgebra
     Module.FaithfullyFlat Dp[p] (Ainf(p.val, C))) ∧
    (letI : Algebra DpH[p] (Localization.Away (mu p.val C ε)) :=
       (periodMapDpH p C ε hε).toAlgebra
     Module.FaithfullyFlat DpH[p] (Localization.Away (mu p.val C ε))) := by
  sorry

/-- Paper: Complete Lemma A.7.5.12, p. 590 (`lem:i7-betti-descent`). The scalar-extension comparison input
at every prime `p ∤ N`: an `A_inf`-complex `K` isomorphic to `CD ⊗^L_D A_inf` whose cohomology
after inverting `μ = [ε] − 1` matches `Hⁱ(Y(ℂ), ℤ) ⊗_ℤ A_inf[1/μ]`. -/
@[expose] def HasScalarComparisons (N : ℕ+) {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) : Prop :=
  ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
      (_ : IsAlgClosed C) (_ : NormedAlgebra ℚ_[p.val] C)
      (_ : Fact ¬IsUnit ((p.val : ℕ) : valuationRing C))
      (_ : IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C))
      (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε)
      (K : CochainComplex (ModuleCat.{0} (Ainf(p.val, C))) ℤ),
      Nonempty ((totalDerivedExtensionScalars.{0, 0, 0}
          ((periodMapDp p C ε hε).comp (bettiDToDp N p hpN))).functor.obj
            (DerivedCategory.Q.obj CD) ≅ DerivedCategory.Q.obj K) ∧
      ∀ i : ℤ, Nonempty ((Localization.Away (mu p.val C ε) ⊗[Ainf(p.val, C)] K.homology i) ≃ₗ[
          Localization.Away (mu p.val C ε)]
        (Localization.Away (mu p.val C ε) ⊗[ℤ] bettiCoh g i))

-- TODO(later): derive HasScalarComparisons from proper RΓ(AΩ) and the integral étale comparison
-- after inverting μ (7.5.11).

/-- Paper: Complete Lemma A.7.5.12, p. 590, `lem:i7-betti-descent`, TeX 7456–7485 (scalar descent step).
Given `HasScalarComparisons N g CD` for a smooth proper `Y/B` and a `D`-complex `CD` realizing
`C = C_q(X)`, faithfully flat descent along `D_p[1/h] → A_inf[1/μ]` identifies the elementary
divisors and proves Conjecture 3.3: `Hⁱ(C) ⊗_D L ≃ Hⁱ(Y(ℂ), ℤ) ⊗_ℤ L`, and the `B`-module `M_i`
of Proposition 7.5.10 is isomorphic to `Hⁱ(Y(ℂ), ℤ) ⊗_ℤ B`. -/
theorem betti_scalar_descent (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD)
    (_hgeom : HasScalarComparisons N g CD) :
    letI : SMulCommClass B(N) L(N) L(N) := laurent_smulCommClass N
    ∀ i : ℤ,
      Nonempty ((L(N) ⊗[D(N)] CD.homology i) ≃ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh g i)) ∧
      ∀ (Mi : Type) [AddCommGroup Mi] [Module B(N) Mi],
        Module.Finite B(N) Mi →
        Nonempty ((L(N) ⊗[D(N)] CD.homology i) ≃ₗ[L(N)] (L(N) ⊗[B(N)] Mi)) →
        Nonempty (Mi ≃ₗ[B(N)] (B(N) ⊗[ℤ] bettiCoh g i)) := by
  sorry

end BettiDescent

/-! ### Joint non-vacuity witness for §7.5 Part 2 -/

section BettiPart2Witness

/-- Paper: ADI Lemmas 7.5.7–7.5.9, Proposition 7.5.10 and Lemma 7.5.11, pp. 98–100. Joint non-vacuity
witness: for `N = 2`, `p = 3` (`3 ∤ 2`), `C = ℂ_3` and `Y = ℙ¹_{ℤ[1/2]}`, the coefficient maps
`D → D_3 → A_inf` do not kill `h`, `HasScalarComparisons` holds at all primes away from `2`, and
`L ⊗_D H⁰(C)` and `L ⊗_ℤ H⁰(ℙ¹(ℂ), ℤ)` are nontrivial. -/
theorem bettiPart2Witness :
    let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
    letI : Fact p3.val.Prime := ⟨p3.property⟩
    let hpN : ¬ p3.val ∣ (2 : ℕ+).val := by decide
    ∃ (_ : Fact ¬IsUnit ((3 : ℕ) : valuationRing ℂ_[3]))
      (_ : IsAdicComplete (Ideal.span {((3 : ℕ) : valuationRing ℂ_[3])}) (valuationRing ℂ_[3]))
      (ε : tilt(3, ℂ_[3])) (hε : IsRootSystem 3 ℂ_[3] ε)
      (M : GlobalModel (constBaseLift (projLineBPow 2 1).hom))
      (CD : CochainComplex (ModuleCat.{0} D(2)) ℤ),
      bettiDToDp 2 p3 hpN PowerSeries.X ≠ 0 ∧
      periodMapDp p3 ℂ_[3] ε hε (bettiDToDp 2 p3 hpN PowerSeries.X) ≠ 0 ∧
      IsBettiComplex (projLineBPow 2 1).hom M CD ∧
      HasScalarComparisons 2 (projLineBPow 2 1).hom CD ∧
      Nontrivial (L(2) ⊗[D(2)] CD.homology 0) ∧
      Nontrivial (L(2) ⊗[ℤ] bettiCoh (projLineBPow 2 1).hom 0) := by
  sorry

end BettiPart2Witness

end Masullo.ADI.Scholze
