module

public import Masullo.AppendixA.SingularComparison.EllipticCurve
public import Masullo.PartI.Chapter3.Periods.PeriodRing
public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Pullbacks
import Masullo.AppendixA.SingularComparison.ElementaryDivisors_Imports

/-! Complete, Appendix A.

ADI v1, §7.5.1 "The support of torsion away from `q = 1`", Part 2a, pp. 98–99 (TeX lines
7284–7430): coefficient homomorphisms `D → D_p`, `L → D_p[1/h]`, `D_p → A_inf`, `D_p[1/h] → A_inf[1/μ]`,
Lemma 7.5.7 (`lem:i7-linear-frobenius`, display (7.5.7)), Lemma 7.5.8 (`lem:i7-local-support`),
Lemma 7.5.9 (`lem:i7-pid`) and Proposition 7.5.10 (`prop:scholze-integral-support`). Example 7.5.1,
Lemma 7.5.11 (`betti_scalar_descent`) and the joint non-vacuity witness are in `Sec7g2`.

Displays: (7.5.7) `eq:i7-linear-frobenius`.

Conventions.
* Coefficient rings `B = ℤ[1/N]`, `D = B⟦h⟧`, `L = D[1/h]` are as in `Sec7f`; `D_p = ℤ_p⟦h⟧` is
  `Dp[p]` of `Sec6a`, `d_p = [p]_q`, and `A_inf = W(𝒪^♭)`, `μ = [ε] − 1`, `ξ`, `periodBase` are
  reused from `ADII/Sec9c`.
* In Lemma 7.5.7, `RealizesFr` exposes the witnesses of `Sec7c2.FrobeniusPart` (including
  `OnChartP` against `framedFrobenius`), and `GlobalFromCharts` ties the global semilinear
  endomorphism on `K ≃ C ⊗^L_D D_p` to the affine Frobenius diagram over the affine étale basis
  `chartRings` via a homotopy limit cone before testing invertibility of its linearization after
  inverting `d`. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h qInt)
open Masullo.ADI.Globalization Masullo.ADI.Comparison Masullo.ADI.Primewise
open Masullo.ADII.Scholze (ZFrame relDeRhamCoh valuationRing IsRootSystem mu xi periodBase
  framedFrobenius)
open Masullo.ADII.Higher (ChainAlgebra IAlgebra)
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
open Masullo.ADII.Affine (smoothRings)
open Masullo.ADII.Descent (chartRings smoothSchemes)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "DpH[" p "]" => Localization.Away (algebraMap S (AdicCompletion (phIdeal p S) S) h)
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "tilt(" p "," C ")" => PreTilt (valuationRing C) p
local notation "Ainf(" p "," C ")" => WittVector p (PreTilt (valuationRing C) p)
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "oneI" => FintypeCat.of (Fin 1)

/-! ### Local and period-ring coefficient homomorphisms -/

section CoeffMaps

/-- Paper: Complete Lemma A.7.5.7, p. 588. For `p ∤ N`, the canonical `h`-adically continuous ring map
`D = B⟦h⟧ → D_p = ℤ_p⟦h⟧` extending `Ŝ → D_p` (since `N` is a unit of `D_p`). -/
theorem exists_bettiDToDp (N : ℕ+) (p : Nat.Primes) (_hpN : ¬ p.val ∣ N.val) :
    ∃! φ : D(N) →+* Dp[p],
      φ.comp (shToBettiD N) = shToDp p ∧
      ∀ n : ℕ, Ideal.map φ (Ideal.span {(PowerSeries.X : D(N))} ^ n) ≤
        Ideal.span {algebraMap S Dp[p] h} ^ n := by
  sorry

/-- Paper: Complete Lemma A.7.5.7, p. 588. The completion map `D = B⟦h⟧ → D_p = ℤ_p⟦h⟧` for `p ∤ N`. -/
def bettiDToDp (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) : D(N) →+* Dp[p] :=
  (exists_bettiDToDp N p hpN).exists.choose

/-- Paper: Complete Lemma A.7.5.7, p. 588. Characterizing lemma for `bettiDToDp`. -/
theorem bettiDToDp_spec (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    (bettiDToDp N p hpN).comp (shToBettiD N) = shToDp p ∧
      ∀ n : ℕ, Ideal.map (bettiDToDp N p hpN) (Ideal.span {(PowerSeries.X : D(N))} ^ n) ≤
        Ideal.span {algebraMap S Dp[p] h} ^ n :=
  (exists_bettiDToDp N p hpN).exists.choose_spec

/-- Paper: Complete Lemma A.7.5.9, p. 589. For `p ∤ N`, the localized ring map `L = D[1/h] → D_p[1/h]`. -/
theorem exists_bettiLToDpH (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    ∃! φ : L(N) →+* DpH[p],
      φ.comp (algebraMap D(N) L(N)) =
        (algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN) := by
  sorry

/-- Paper: Complete Lemma A.7.5.9, p. 589. The localized map `L → D_p[1/h]` for `p ∤ N`. -/
def bettiLToDpH (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) : L(N) →+* DpH[p] :=
  (exists_bettiLToDpH N p hpN).exists.choose

/-- Paper: Complete Lemma A.7.5.9, p. 589. Characterizing lemma for `bettiLToDpH`. -/
theorem bettiLToDpH_spec (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    (bettiLToDpH N p hpN).comp (algebraMap D(N) L(N)) =
      (algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN) :=
  (exists_bettiLToDpH N p hpN).exists.choose_spec

/-- Paper: Complete Lemma A.7.5.12, p. 590, and Definition 7.6.1, p. 100, display (ADI 7.6.3). The canonical
`(p, h)`-adically continuous ring map `f : D_p → A_inf` sending `q ↦ [ε]` and `h ↦ μ = [ε] − 1`,
extending `ADII.Scholze.periodBase : Ŝ → A_inf`. -/
theorem exists_periodMapDp (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    ∃! f : Dp[p] →+* Ainf(p.val, C),
      f.comp (shToDp p) = periodBase p.val C ε hε ∧
      ∀ n : ℕ, Ideal.map f (Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} ^ n) ≤
        Ideal.span {(p.val : Ainf(p.val, C)), mu p.val C ε} ^ n := by
  sorry

/-- Paper: Complete Lemma A.7.5.12 and Definition A.7.6.1, pp. 590, 591. The coefficient map `f : D_p → A_inf`,
`q ↦ [ε]`, `h ↦ μ`. -/
def periodMapDp (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) : Dp[p] →+* Ainf(p.val, C) :=
  (exists_periodMapDp p C ε hε).exists.choose

/-- Paper: Complete Lemma A.7.5.12 and Definition A.7.6.1, pp. 590, 591. Characterizing lemma for `periodMapDp`. -/
theorem periodMapDp_spec (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (periodMapDp p C ε hε).comp (shToDp p) = periodBase p.val C ε hε ∧
      ∀ n : ℕ, Ideal.map (periodMapDp p C ε hε)
          (Ideal.span {(p.val : Dp[p]), algebraMap S Dp[p] h} ^ n) ≤
        Ideal.span {(p.val : Ainf(p.val, C)), mu p.val C ε} ^ n :=
  (exists_periodMapDp p C ε hε).exists.choose_spec

/-- Paper: Complete Lemma A.7.5.12, p. 590. The localized map `D_p[1/h] → A_inf[1/μ]` induced by
`periodMapDp`. -/
theorem exists_periodMapDpH (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    ∃! f : DpH[p] →+* Localization.Away (mu p.val C ε),
      f.comp (algebraMap Dp[p] DpH[p]) =
        (algebraMap (Ainf(p.val, C)) (Localization.Away (mu p.val C ε))).comp
          (periodMapDp p C ε hε) := by
  sorry

/-- Paper: Complete Lemma A.7.5.12, p. 590. The localized coefficient map `D_p[1/h] → A_inf[1/μ]`. -/
def periodMapDpH (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    DpH[p] →+* Localization.Away (mu p.val C ε) :=
  (exists_periodMapDpH p C ε hε).exists.choose

/-- Paper: Complete Lemma A.7.5.12, p. 590. Characterizing lemma for `periodMapDpH`. -/
theorem periodMapDpH_spec (p : Nat.Primes) [Fact p.val.Prime]
    (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
    [NormedAlgebra ℚ_[p.val] C] [Fact ¬IsUnit ((p.val : ℕ) : valuationRing C)]
    [IsAdicComplete (Ideal.span {((p.val : ℕ) : valuationRing C)}) (valuationRing C)]
    (ε : tilt(p.val, C)) (hε : IsRootSystem p.val C ε) :
    (periodMapDpH p C ε hε).comp (algebraMap Dp[p] DpH[p]) =
      (algebraMap (Ainf(p.val, C)) (Localization.Away (mu p.val C ε))).comp
        (periodMapDp p C ε hε) :=
  (exists_periodMapDpH p C ε hε).exists.choose_spec

end CoeffMaps

/-! ### Lemmas 7.5.7–7.5.9 and Proposition 7.5.10: Frobenius, torsion support and PID base -/

section TorsionSupport

/-- Paper: Complete Proposition A.7.2.4 and Lemma A.7.5.7, pp. 574, 588. Exposes the witnesses `(Φp, e, Fr)` of
`Sec7c2.FrobeniusPart`: naturality of `Fr`, the natural semilinear algebra map `u : Φ → Φp`
realizing the completion unit, and chart compatibility `OnChartP` with `framedFrobenius`. -/
@[expose] def RealizesFr (Φ : SmoothZ ⥤ IAlgebra)
    (c : ∀ (R : SmoothZ) {d : ℕ} (F : ZFrame d R.obj),
      DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx F))
    (p : Nat.Primes) (L : DPCompletion p)
    (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
    (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
      Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ L.F)
    (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (Φp.obj R)) :
    Prop :=
  let U := ModuleCat.restrictScalars.{0} (shToDp p)
  let V := U.mapHomologicalComplex (.up ℤ)
  ∃ (u : ∀ (R : SmoothZ) (I : FintypeCat.{0}) (n : ℤ),
      (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n →+ ((Φp.obj R).level I).X n),
    SemilinearNatural Fr ∧
    (∀ R, PreservesAlgebra (shToDp p) ((Φ ⋙ IAlgebra.presentation.functor).obj R) (Φp.obj R) (u R)) ∧
    (∀ {R R' : SmoothZ} (f : R ⟶ R') (I : FintypeCat.{0}) (n : ℤ)
        (x : (((Φ ⋙ IAlgebra.presentation.functor).obj R).level I).X n),
      (((Φp.map f).app I).f n).hom (u R I n x) =
        u R' I n (((((Φ ⋙ IAlgebra.presentation.functor).map f).app I).f n).hom x)) ∧
    ∀ R : SmoothZ, ∃ uC : IAlgebra.underlying.obj (Φ.obj R) ⟶ V.obj ((Φp.obj R).level oneI),
      (∀ n x, (uC.f n).hom x = u R oneI n x) ∧
      (totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).adjunction.homEquiv _ _
          (L.u.app _ ≫ e.inv.app R) =
        DerivedCategory.Q.map uC ≫ U.mapDerivedCategoryFactors.inv.app _ ∧
      ∀ {d : ℕ} (F : ZFrame d R.obj),
        ∃ cp : DerivedCategory.Q.obj (V.obj ((Φp.obj R).level oneI)) ≅
            DerivedCategory.Q.obj (chartCxP p F),
          DerivedCategory.Q.map uC ≫ cp.hom =
            (c R F).hom ≫ DerivedCategory.Q.map (chartCompletion p F) ∧
          OnChartP p ((Φp.obj R).level oneI) (chartCxP p F) cp
            (fun n ↦ ⇑((Fr R).app oneI n)) (chartDeg0P p F) (framedFrobenius p F.lift)

/-- Paper: Complete Lemma A.7.5.7, p. 588. Descent of a diagram of `σ`-semilinear cochain endomorphisms
`(X, φ)` to a global semilinear endomorphism `(K, F)` via an objectwise quasi-isomorphic diagram
`T` and a homotopy limit cone `π : const K ⟶ T`. -/
@[expose] def GlobalFromCharts {J : Type*} [Category* J] {R : Type} [CommRing R]
    (σ : R →+* R) (X : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (φ : X ⟶ X ⋙ (ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ))
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (F : K ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj K) : Prop :=
  let V := (ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)
  ∃ (T : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (u : X ⟶ T) (v : T ⟶ T ⋙ V)
    (π : (Functor.const J).obj K ⟶ T),
    (∀ j, QuasiIso (u.app j)) ∧ IsHomotopyLimitCone (HomologicalComplex.quasiIso _ _) π ∧
    (∀ j, φ.app j ≫ V.map (u.app j) = u.app j ≫ v.app j) ∧
    ∀ j, F ≫ V.map (π.app j) = π.app j ≫ v.app j

/-- Paper: Complete Lemma A.7.5.7, p. 588, `lem:i7-linear-frobenius`, display (A.7.5.7), TeX 7291–7347.
For `Y` smooth and proper over `B = ℤ[1/N]`, `p ∤ N`, `CD` realizing `C = C_q(X)`, and
`d = [p]_q`: given the primewise `E∞`-algebra Frobenius `(Φp, e, Fr)` of Proposition 7.2.4
(`RealizesFr`), the global semilinear Frobenius `F : K → V(K)` descended from `Fr` on the affine
étale chart basis `chartRings` (`GlobalFromCharts`) on a representative `K ≃ C ⊗^L_D D_p` has
linearization `D_p ⊗_{D_p, φ} (C ⊗_D D_p) ⟶ C ⊗_D D_p` invertible in `D(D_p[1/d])` after
inverting `d`. -/
theorem linear_frobenius (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD)
    (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    let d := algebraMap S Dp[p] (qInt p.val)
    let CDp := (totalDerivedExtensionScalars.{0, 0, 0} (bettiDToDp N p hpN)).functor.obj
      (DerivedCategory.Q.obj CD)
    let U := ModuleCat.restrictScalars.{0} (frobDp p)
    let V := U.mapHomologicalComplex (.up ℤ)
    ∃ (hY : smoothSchemes Y) (Φ : SmoothZ ⥤ IAlgebra) (D : Action)
      (c : ∀ (R : SmoothZ) {s : ℕ} (G : ZFrame s R.obj),
        DerivedCategory.Q.obj (IAlgebra.underlying.obj (Φ.obj R)) ≅ DerivedCategory.Q.obj (chartCx G))
      (Lp : DPCompletion p)
      (Φp : SmoothZ ⥤ ChainAlgebra (CommRingCat.of Dp[p]))
      (e : Φp ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q ≅
        Φ ⋙ IAlgebra.underlying ⋙ DerivedCategory.Q ⋙ Lp.F)
      (Fr : ∀ R, ChainAlgebra.SemilinearEnd (R := CommRingCat.of Dp[p]) (frobDp p) (Φp.obj R))
      (K : CochainComplex (ModuleCat.{0} Dp[p]) ℤ) (F : K ⟶ V.obj K),
      IsScholzeFunctor Φ D ∧ RealizesFr Φ c p Lp Φp e Fr ∧
      Nonempty (DerivedCategory.Q.obj K ≅ CDp) ∧
      (let H := chartRings ⟨Y, hY⟩
       let X := H ⋙ Φp ⋙ ChainAlgebra.evaluation _
       ∃ φ : X ⟶ X ⋙ V,
         (∀ j n x, ((φ.app j).f n).hom x = (Fr (H.obj j)).app oneI n x) ∧
         GlobalFromCharts (frobDp p) X φ K F) ∧
      IsIso ((totalDerivedExtensionScalars.{0, 0, 0}
        (algebraMap Dp[p] (Localization.Away d))).functor.map
          (((totalDerivedExtensionScalars.{0, 0, 0} (frobDp p)).adjunction.homEquiv _ _).symm
            (DerivedCategory.Q.map F ≫ U.mapDerivedCategoryFactors.inv.app _))) := by
  sorry

/-- Paper: Complete Lemma A.7.5.8, p. 589, `lem:i7-local-support`, TeX 7349–7381. For `Y` smooth and proper
over `B = ℤ[1/N]`, `p ∤ N`, `CD` realizing `C = C_q(X)`, and every `i : ℤ`: the module
`Hⁱ(C) ⊗_D D_p[1/h]` is finite over `D_p[1/h]`, the only possible prime in the support of its
torsion submodule is `(p)`, and every torsion element is annihilated by a power of `p`. -/
theorem local_support (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (_hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD)
    (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) (i : ℤ) :
    letI : Algebra D(N) DpH[p] :=
      ((algebraMap Dp[p] DpH[p]).comp (bettiDToDp N p hpN)).toAlgebra
    let Mp := DpH[p] ⊗[D(N)] CD.homology i
    Module.Finite DpH[p] Mp ∧
      (∀ (P : Ideal DpH[p]) [P.IsPrime],
        Nontrivial (LocalizedModule P.primeCompl (Submodule.torsion DpH[p] Mp)) →
        P = Ideal.span {(p.val : DpH[p])}) ∧
      ∀ x : Submodule.torsion DpH[p] Mp, ∃ k : ℕ, (p.val : DpH[p]) ^ k • x = 0 := by
  sorry

end TorsionSupport

section Sec7gPidHelpers

private theorem sec7g_algebraMap_Sh_h :
    algebraMap S Sh h = algebraMap S Sh Polynomial.X - 1 := by
  rw [← map_one (algebraMap S Sh), ← map_sub]
  rfl

private theorem sec7g_shToBettiD_h (N : ℕ+) :
    shToBettiD N (algebraMap S Sh h) = (PowerSeries.X : D(N)) := by
  rw [sec7g_algebraMap_Sh_h, map_sub, map_one, (shToBettiD_spec N).1, add_sub_cancel_left]

private def sec7g_bettiToPadicInt (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) : B(N) →+* PadicInt p.val :=
  IsLocalization.Away.lift ((N : ℕ+) : ℤ) (g := Int.castRingHom (PadicInt p.val)) (by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr hpN)

private theorem sec7g_bettiToPadicInt_injective (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) : Function.Injective (sec7g_bettiToPadicInt N p hpN) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((N : ℕ+) : ℤ)) x
  have hax : sec7g_bettiToPadicInt N p hpN (algebraMap ℤ B(N) a) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  have hlift : sec7g_bettiToPadicInt N p hpN (algebraMap ℤ B(N) a) = (a : PadicInt p.val) := by
    simp [sec7g_bettiToPadicInt]
  rw [hlift] at hax
  have ha : a = 0 := Int.cast_eq_zero.mp hax
  rw [ha, map_zero] at hs
  exact (IsLocalization.map_units B(N) s).mul_left_eq_zero.mp hs

private theorem sec7g_away_isDomain (N : ℕ+) : IsDomain B(N) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Nat.cast_ne_zero.mpr N.ne_zero))

private theorem sec7g_away_isPIR (N : ℕ+) : IsPrincipalIdealRing B(N) :=
  ⟨fun I ↦ by
    rw [← IsLocalization.map_under (Submonoid.powers ((N : ℕ+) : ℤ)) B(N) I]
    exact (IsPrincipalIdealRing.principal _).map_ringHom _⟩

private theorem sec7g_dp_isDomain (p : Nat.Primes) : IsDomain Dp[p] := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, _⟩ := exists_apEquiv_adic p
  exact e.toMulEquiv.isDomain (PowerSeries (PadicInt p.val))

private theorem sec7g_dp_h_ne_zero (p : Nat.Primes) : algebraMap S Dp[p] h ≠ 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  intro h0
  have hX : (PowerSeries.X : PowerSeries (PadicInt p.val)) = 0 := by
    rw [← toAp_h p, ← he h, h0, map_zero]
  exact PowerSeries.X_ne_zero hX

private theorem sec7g_dpH_isDomain (p : Nat.Primes) : IsDomain DpH[p] := by
  have : IsDomain Dp[p] := sec7g_dp_isDomain p
  exact IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (sec7g_dp_h_ne_zero p))

private theorem sec7g_bettiDToDp_const (N : ℕ+) (p : Nat.Primes) [Fact p.val.Prime]
    (hpN : ¬ p.val ∣ N.val) (e : Dp[p] ≃+* PowerSeries (PadicInt p.val))
    (he : ∀ s : S, e (algebraMap S Dp[p] s) = toAp p s) (f : D(N)) :
    PowerSeries.constantCoeff ((e.toRingHom.comp (bettiDToDp N p hpN)) f) =
      sec7g_bettiToPadicInt N p hpN (PowerSeries.constantCoeff f) := by
  let ψ : D(N) →+* PowerSeries (PadicInt p.val) := e.toRingHom.comp (bettiDToDp N p hpN)
  have hC : ψ.comp PowerSeries.C = PowerSeries.C.comp (sec7g_bettiToPadicInt N p hpN) :=
    IsLocalization.ringHom_ext (Submonoid.powers ((N : ℕ+) : ℤ)) (RingHom.ext_int _ _)
  have hmemX : f - PowerSeries.C (PowerSeries.constantCoeff f) ∈
      Ideal.span {(PowerSeries.X : D(N))} ^ 1 := by
    rw [pow_one, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      PowerSeries.constantCoeff_C, sub_self]
  have hmemH : bettiDToDp N p hpN (f - PowerSeries.C (PowerSeries.constantCoeff f)) ∈
      Ideal.span {algebraMap S Dp[p] h} := by
    simpa only [pow_one] using
      (bettiDToDp_spec N p hpN).2 1 (Ideal.mem_map_of_mem (bettiDToDp N p hpN) hmemX)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmemH
  have hψsub : ψ (f - PowerSeries.C (PowerSeries.constantCoeff f)) = PowerSeries.X * e y := by
    change e (bettiDToDp N p hpN (f - PowerSeries.C (PowerSeries.constantCoeff f))) = _
    rw [hy, map_mul, he h, toAp_h p]
  have hc0 : PowerSeries.constantCoeff (ψ (f - PowerSeries.C (PowerSeries.constantCoeff f))) = 0 := by
    rw [hψsub, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  rw [map_sub, map_sub, sub_eq_zero] at hc0
  have hCe : ψ (PowerSeries.C (PowerSeries.constantCoeff f)) =
      PowerSeries.C (sec7g_bettiToPadicInt N p hpN (PowerSeries.constantCoeff f)) :=
    RingHom.congr_fun hC (PowerSeries.constantCoeff f)
  change PowerSeries.constantCoeff (ψ f) = _
  rw [hc0, hCe, PowerSeries.constantCoeff_C]

private theorem sec7g_bettiDToDp_X_ne_zero (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    bettiDToDp N p hpN PowerSeries.X ≠ 0 := by
  rw [← sec7g_shToBettiD_h N, ← RingHom.comp_apply, (bettiDToDp_spec N p hpN).1]
  exact (completion_witness p).2.1

private theorem sec7g_bettiDToDp_injective (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    Function.Injective (bettiDToDp N p hpN) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  let ψ : D(N) →+* PowerSeries (PadicInt p.val) := e.toRingHom.comp (bettiDToDp N p hpN)
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hψf : ψ f = 0 := by
    change e (bettiDToDp N p hpN f) = 0
    rw [hf, map_zero]
  by_contra hf0
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (PowerSeries.ext h)
  classical
  let m : ℕ := Nat.find hex
  have hm_ne : PowerSeries.coeff m f ≠ 0 := Nat.find_spec hex
  have hlt : ∀ d < m, PowerSeries.coeff d f = 0 := fun d hd ↦
    Classical.not_not.mp (Nat.find_min hex hd)
  obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.mpr hlt
  have hg_c0 : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hcoeff : PowerSeries.coeff m f = PowerSeries.coeff 0 g := by
      rw [hg, PowerSeries.coeff_X_pow_mul']
      simp
    rwa [← hcoeff]
  rw [hg, map_mul, map_pow] at hψf
  have hψX : ψ PowerSeries.X ≠ 0 := fun h0 ↦
    sec7g_bettiDToDp_X_ne_zero N p hpN (e.injective (by simpa only [ψ, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_zero] using h0))
  have hψg : ψ g = 0 := (mul_eq_zero.mp hψf).resolve_left (pow_ne_zero m hψX)
  have hc0 : sec7g_bettiToPadicInt N p hpN (PowerSeries.constantCoeff g) = 0 := by
    rw [← sec7g_bettiDToDp_const N p hpN e he g, hψg, map_zero]
  exact hg_c0 (sec7g_bettiToPadicInt_injective N p hpN (hc0.trans (map_zero _).symm))

private theorem sec7g_bettiLToDpH_injective (N : ℕ+) (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val) :
    Function.Injective (bettiLToDpH N p hpN) := by
  have : IsDomain Dp[p] := sec7g_dp_isDomain p
  have hD_inj : Function.Injective (bettiDToDp N p hpN) := sec7g_bettiDToDp_injective N p hpN
  have halg_inj : Function.Injective (algebraMap Dp[p] DpH[p]) :=
    IsLocalization.injective DpH[p]
      (powers_le_nonZeroDivisors_of_noZeroDivisors (sec7g_dp_h_ne_zero p))
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨d, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.X : D(N))) x
  have hdx : bettiLToDpH N p hpN (algebraMap D(N) L(N) d) = 0 := by
    rw [← hs, map_mul, hx, zero_mul]
  have hcomp : bettiLToDpH N p hpN (algebraMap D(N) L(N) d) =
      algebraMap Dp[p] DpH[p] (bettiDToDp N p hpN d) :=
    RingHom.congr_fun (bettiLToDpH_spec N p hpN) d
  rw [hcomp] at hdx
  have hbd0 : bettiDToDp N p hpN d = 0 := halg_inj (by rw [hdx, map_zero])
  have hd0 : d = 0 := hD_inj (by rw [hbd0, map_zero])
  rw [hd0, map_zero] at hs
  exact (IsLocalization.map_units L(N) s).mul_left_eq_zero.mp hs

private theorem sec7g_isUnit_nat_of_primes_dvd (N : ℕ+) :
    ∀ m : ℕ, m ≠ 0 → (∀ q : ℕ, q.Prime → q ∣ m → q ∣ N.val) →
      IsUnit (algebraMap ℤ B(N) (m : ℤ)) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm0 hprimes
    by_cases hm1 : m = 1
    · rw [hm1]; simp
    · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
      have hqN : q ∣ N.val := hprimes q hq hqm
      obtain ⟨k, hk⟩ := hqm
      have hunit_q : IsUnit (algebraMap ℤ B(N) (q : ℤ)) := by
        obtain ⟨t, ht⟩ := hqN
        have hNu : IsUnit (algebraMap ℤ B(N) ((N : ℕ+) : ℤ)) :=
          IsLocalization.map_units B(N) ⟨((N : ℕ+) : ℤ), Submonoid.mem_powers _⟩
        have hqt : (((N : ℕ+) : ℤ)) = (q : ℤ) * (t : ℤ) := by exact_mod_cast ht
        have hmul : algebraMap ℤ B(N) ((N : ℕ+) : ℤ) =
            algebraMap ℤ B(N) (q : ℤ) * algebraMap ℤ B(N) (t : ℤ) := by
          rw [← map_mul, ← hqt]
        rw [hmul] at hNu
        exact isUnit_of_mul_isUnit_left hNu
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hm0 hk
      have hkl : k < m := by
        calc k = 1 * k := (one_mul k).symm
          _ < q * k := Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.pos_of_ne_zero hk0)
          _ = m := hk.symm
      have hunit_k : IsUnit (algebraMap ℤ B(N) (k : ℤ)) :=
        ih k hkl hk0 fun p hp hpk ↦ hprimes p hp (hk ▸ dvd_mul_of_dvd_right hpk q)
      have hmk : (m : ℤ) = (q : ℤ) * (k : ℤ) := by exact_mod_cast hk
      rw [hmk, map_mul]
      exact hunit_q.mul hunit_k

private theorem sec7g_exists_prime_not_isUnit (N : ℕ+) {c : B(N)} (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) :
    ∃ (p : Nat.Primes) (_ : Fact p.val.Prime) (hpN : ¬ p.val ∣ N.val),
      ¬ IsUnit (sec7g_bettiToPadicInt N p hpN c) := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((N : ℕ+) : ℤ)) c
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs
    exact hc0 ((IsLocalization.map_units B(N) s).mul_left_eq_zero.mp hs)
  have hau : ¬ IsUnit (algebraMap ℤ B(N) a) := by
    intro hu
    apply hcu
    rw [← hs] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ a.natAbs ∧ ¬ p ∣ N.val := by
    by_contra h
    push Not at h
    have hunit_nat : IsUnit (algebraMap ℤ B(N) (a.natAbs : ℤ)) :=
      sec7g_isUnit_nat_of_primes_dvd N a.natAbs (Int.natAbs_ne_zero.mpr ha0) h
    rcases Int.natAbs_eq a with ha_eq | ha_eq
    · exact hau (ha_eq ▸ hunit_nat)
    · rw [ha_eq, map_neg] at hau
      exact hau hunit_nat.neg
  obtain ⟨p, hp, hpa, hpN⟩ := hex
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨⟨p, hp⟩, ⟨hp⟩, hpN, fun hu ↦ ?_⟩
  have hsu : IsUnit (sec7g_bettiToPadicInt N ⟨p, hp⟩ hpN (algebraMap ℤ B(N) (s : ℤ))) :=
    (IsLocalization.map_units B(N) s).map _
  have hprod : IsUnit (sec7g_bettiToPadicInt N ⟨p, hp⟩ hpN (algebraMap ℤ B(N) a)) := by
    rw [← hs, map_mul]; exact hu.mul hsu
  have hlift : sec7g_bettiToPadicInt N ⟨p, hp⟩ hpN (algebraMap ℤ B(N) a) = (a : PadicInt p) := by
    simp [sec7g_bettiToPadicInt]
  rw [hlift] at hprod
  have hpdvd : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
  obtain ⟨b, rfl⟩ := hpdvd
  rw [Int.cast_mul, Int.cast_natCast] at hprod
  have hpu : IsUnit (p : PadicInt p) := isUnit_of_mul_isUnit_left hprod
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff] at hpu
  exact (hp.coprime_iff_not_dvd.mp hpu) dvd_rfl

private theorem sec7g_ps_not_unit_of_const_not_unit {R : Type*} [CommRing R] [IsDomain R]
    {g : PowerSeries R} (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (hgu : ¬ IsUnit (PowerSeries.constantCoeff g))
    {k : ℕ} {h : PowerSeries R} (hgh : g * h = PowerSeries.X ^ k) : False := by
  induction k generalizing h with
  | zero =>
    rw [pow_zero] at hgh
    have hc := congrArg PowerSeries.constantCoeff hgh
    rw [map_mul, map_one] at hc
    exact hgu (IsUnit.of_mul_eq_one _ hc)
  | succ k ih =>
    have hc := congrArg PowerSeries.constantCoeff hgh
    rw [map_mul, pow_succ, map_mul, PowerSeries.constantCoeff_X, mul_zero] at hc
    have hh0 : PowerSeries.constantCoeff h = 0 := (mul_eq_zero.mp hc).resolve_left hg0
    obtain ⟨h', rfl⟩ := PowerSeries.X_dvd_iff.mpr hh0
    rw [pow_succ', ← mul_assoc, mul_comm g PowerSeries.X, mul_assoc] at hgh
    exact ih (mul_left_cancel₀ PowerSeries.X_ne_zero hgh)

private theorem sec7g_isUnit_of_tensor_quot_subsingleton {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {f : R} (hsub : Subsingleton (A ⊗[R] (R ⧸ Ideal.span {f}))) :
    IsUnit (algebraMap R A f) := by
  let Q := A ⧸ Ideal.span {algebraMap R A f}
  let πa : A →ₐ[R] Q := Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R A f})
  let mulR (a : A) : R →ₗ[R] Q :=
    { toFun := fun r ↦ πa (a * algebraMap R A r)
      map_add' := fun r₁ r₂ ↦ by rw [map_add, mul_add, map_add]
      map_smul' := fun r₁ r₂ ↦ by
        simp only [smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes]
        ring }
  have hker (a : A) : Ideal.span {f} ≤ LinearMap.ker (mulR a) := by
    intro r hr
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk _ (a * algebraMap R A r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul, mul_left_comm]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  let bil : A →ₗ[R] (R ⧸ Ideal.span {f}) →ₗ[R] Q :=
    { toFun := fun a ↦ Submodule.liftQ (Ideal.span {f}) (mulR a) (hker a)
      map_add' := fun a₁ a₂ ↦ by
        ext
        change πa ((a₁ + a₂) * algebraMap R A 1) =
          πa (a₁ * algebraMap R A 1) + πa (a₂ * algebraMap R A 1)
        rw [add_mul, map_add]
      map_smul' := fun r a ↦ by
        ext
        change πa ((r • a) * algebraMap R A 1) = r • πa (a * algebraMap R A 1)
        rw [smul_mul_assoc, map_smul] }
  let Φ : A ⊗[R] (R ⧸ Ideal.span {f}) →ₗ[R] Q := TensorProduct.lift bil
  have h0 : Φ ((1 : A) ⊗ₜ[R] Submodule.Quotient.mk (p := Ideal.span {f}) (1 : R)) = 0 := by
    rw [Subsingleton.elim ((1 : A) ⊗ₜ[R] Submodule.Quotient.mk (p := Ideal.span {f}) (1 : R)) 0,
      map_zero]
  have h1 : Ideal.Quotient.mk (Ideal.span {algebraMap R A f}) (1 : A) = 0 := by
    have hΦ : Φ ((1 : A) ⊗ₜ[R] Submodule.Quotient.mk (p := Ideal.span {f}) (1 : R)) =
        Ideal.Quotient.mk (Ideal.span {algebraMap R A f}) (1 : A) := by
      change πa ((1 : A) * algebraMap R A (1 : R)) = _
      rw [map_one, mul_one]; rfl
    rw [← hΦ]; exact h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  exact IsUnit.of_mul_eq_one c hc.symm

end Sec7gPidHelpers

section TorsionSupport

/-- Paper: Complete Lemma A.7.5.9, p. 589, `lem:i7-pid`, first assertion, TeX 7383–7403. The coefficient ring
`L = D[1/h] = B⸨h⸩` is a principal ideal domain. -/
theorem bettiL_pid (N : ℕ+) :
    IsDomain L(N) ∧ IsPrincipalIdealRing L(N) := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsPrincipalIdealRing B(N) := sec7g_away_isPIR N
  refine ⟨inferInstance, IsPrincipalIdealRing.of_prime fun Q hQ ↦ ?_⟩
  let P : Ideal D(N) := Q.comap (algebraMap D(N) L(N))
  have : P.IsPrime := hQ.comap (algebraMap D(N) L(N))
  have hXP : (PowerSeries.X : D(N)) ∉ P := by
    intro hX
    have hu : IsUnit (algebraMap D(N) L(N) PowerSeries.X) :=
      IsLocalization.map_units L(N) ⟨PowerSeries.X, Submonoid.mem_powers _⟩
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hX hu)
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (P.map PowerSeries.constantCoeff)).principal
  obtain ⟨T, hPT, _, hTcard⟩ :=
    PowerSeries.exist_eq_span_eq_ncard_of_X_notMem hXP ha.symm (Set.finite_singleton a)
  rw [Set.ncard_singleton, Set.ncard_eq_one] at hTcard
  obtain ⟨f, rfl⟩ := hTcard
  have hQeq : Q = Ideal.span {algebraMap D(N) L(N) f} := by
    have hmc : P.map (algebraMap D(N) L(N)) = Q :=
      IsLocalization.map_under (Submonoid.powers (PowerSeries.X : D(N))) L(N) Q
    rw [← hmc, hPT, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨algebraMap D(N) L(N) f, hQeq⟩⟩

/-- Paper: Complete Lemma A.7.5.9, p. 589, `lem:i7-pid`, second assertion, TeX 7384–7403. The local
completions `D_p[1/h]`, for `p ∤ N`, form a jointly faithfully flat family over `L`: each
`L → D_p[1/h]` is flat, and any `L`-module vanishing after base change to every `D_p[1/h]`
(`p ∤ N`) is zero. -/
theorem bettiL_jointly_faithfully_flat (N : ℕ+) :
    (∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
      Module.Flat L(N) DpH[p]) ∧
    ∀ (M : Type) [AddCommGroup M] [Module L(N) M],
      (∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
        letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
        Subsingleton (DpH[p] ⊗[L(N)] M)) →
      Subsingleton M := by
  have : IsDomain B(N) := sec7g_away_isDomain N
  have : IsDomain L(N) := (bettiL_pid N).1
  have : IsPrincipalIdealRing L(N) := (bettiL_pid N).2
  have hflat : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      letI : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
      Module.Flat L(N) DpH[p] := by
    intro p hpN
    let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
    have : IsDomain DpH[p] := sec7g_dpH_isDomain p
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro y ⟨⟨r, hr⟩, hry⟩
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    have hfr0 : bettiLToDpH N p hpN r ≠ 0 := fun h0 ↦
      hr0 (sec7g_bettiLToDpH_injective N p hpN (h0.trans (map_zero _).symm))
    change bettiLToDpH N p hpN r * y = 0 at hry
    exact (mul_eq_zero.mp hry).resolve_left hfr0
  refine ⟨hflat, fun M _ _ hM ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_⟩
  by_contra hm0
  let K : Submodule L(N) M := Submodule.span L(N) {m}
  let I : Ideal L(N) := LinearMap.ker (LinearMap.toSpanSingleton L(N) M m)
  obtain ⟨f, hf⟩ := (IsPrincipalIdealRing.principal I).principal
  have hfu : ¬ IsUnit f := by
    intro hu
    have h1 : (1 : L(N)) ∈ I := by
      rw [hf, Submodule.mem_span_singleton]
      obtain ⟨u, hu'⟩ := hu
      exact ⟨(u⁻¹ : L(N)ˣ), by simp [← hu']⟩
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
    exact hm0 h1
  have hunit_all : ∀ (p : Nat.Primes) (hpN : ¬ p.val ∣ N.val),
      IsUnit (bettiLToDpH N p hpN f) := by
    intro p hpN
    let : Algebra L(N) DpH[p] := (bettiLToDpH N p hpN).toAlgebra
    have : Module.Flat L(N) DpH[p] := hflat p hpN
    have hsubM : Subsingleton (DpH[p] ⊗[L(N)] M) := hM p hpN
    have hinj : Function.Injective (K.subtype.lTensor DpH[p]) :=
      Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
    have hsubK : Subsingleton (DpH[p] ⊗[L(N)] K) := hinj.subsingleton
    have heqK : (L(N) ⧸ Ideal.span {f}) ≃ₗ[L(N)] K :=
      (Submodule.quotEquivOfEq (Ideal.span {f}) I hf.symm).trans
        (LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton L(N) M m) ≪≫ₗ
          LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton (R := L(N)) (M := M) m))
    have hsubQ : Subsingleton (DpH[p] ⊗[L(N)] (L(N) ⧸ Ideal.span {f})) :=
      (heqK.lTensor DpH[p]).toEquiv.subsingleton
    exact sec7g_isUnit_of_tensor_quot_subsingleton (R := L(N)) (A := DpH[p]) hsubQ
  by_cases hf0 : f = 0
  · obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (N.val + 1)
    have hpN : ¬ p ∣ N.val := fun h ↦ by
      have := Nat.le_of_dvd N.pos h
      omega
    have : IsDomain DpH[⟨p, hp⟩] := sec7g_dpH_isDomain ⟨p, hp⟩
    have hu0 := hunit_all ⟨p, hp⟩ hpN
    rw [hf0, map_zero] at hu0
    exact not_isUnit_zero hu0
  · let g : D(N) := f.powerSeriesPart
    have hg0 : PowerSeries.constantCoeff g ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.coeff 0 f.powerSeriesPart ≠ 0
      rw [LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hf0
    have hgu : ¬ IsUnit (PowerSeries.constantCoeff g) := by
      intro hu
      apply hfu
      have hguD : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr hu
      have hguL : IsUnit (algebraMap D(N) L(N) g) := hguD.map _
      have hs_u : IsUnit (HahnSeries.single f.order (1 : B(N)) : L(N)) :=
        ⟨⟨HahnSeries.single f.order 1, HahnSeries.single (-f.order) 1, by simp, by simp⟩, rfl⟩
      have hfeq : HahnSeries.single f.order (1 : B(N)) * algebraMap D(N) L(N) g = f :=
        LaurentSeries.single_order_mul_powerSeriesPart f
      rw [← hfeq]
      exact hs_u.mul hguL
    obtain ⟨p, hpFact, hpN, hpu⟩ := sec7g_exists_prime_not_isUnit N hg0 hgu
    have huL : IsUnit (bettiLToDpH N p hpN f) := hunit_all p hpN
    have huG : IsUnit (algebraMap Dp[p] DpH[p] (bettiDToDp N p hpN g)) := by
      have hfeq : HahnSeries.single f.order (1 : B(N)) * algebraMap D(N) L(N) g = f :=
        LaurentSeries.single_order_mul_powerSeriesPart f
      rw [← hfeq, map_mul] at huL
      have hu2 : IsUnit (bettiLToDpH N p hpN (algebraMap D(N) L(N) g)) :=
        isUnit_of_mul_isUnit_right huL
      rwa [← RingHom.comp_apply, bettiLToDpH_spec N p hpN] at hu2
    obtain ⟨u, hu⟩ := huG
    obtain ⟨⟨z, ⟨_, k, rfl⟩⟩, hz⟩ :=
      IsLocalization.surj (Submonoid.powers (algebraMap S Dp[p] h)) (u⁻¹ : DpH[p]ˣ).1
    have hprod_loc : algebraMap Dp[p] DpH[p] (bettiDToDp N p hpN g * z) =
        algebraMap Dp[p] DpH[p] (algebraMap S Dp[p] h ^ k) := by
      rw [map_mul, ← hz, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
    have : IsDomain Dp[p] := sec7g_dp_isDomain p
    have halg_inj : Function.Injective (algebraMap Dp[p] DpH[p]) :=
      IsLocalization.injective DpH[p]
        (powers_le_nonZeroDivisors_of_noZeroDivisors (sec7g_dp_h_ne_zero p))
    have hprod : bettiDToDp N p hpN g * z = algebraMap S Dp[p] h ^ k := halg_inj hprod_loc
    obtain ⟨e, he⟩ := exists_apEquiv_adic p
    have he_prod : (e.toRingHom.comp (bettiDToDp N p hpN)) g * e z = PowerSeries.X ^ k := by
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
        map_pow, he h, toAp_h p] using congrArg e hprod
    have hgp0 : PowerSeries.constantCoeff ((e.toRingHom.comp (bettiDToDp N p hpN)) g) ≠ 0 := by
      rw [sec7g_bettiDToDp_const N p hpN e he g]
      exact fun h0 ↦ hg0 (sec7g_bettiToPadicInt_injective N p hpN (h0.trans (map_zero _).symm))
    have hgpu : ¬ IsUnit (PowerSeries.constantCoeff
        ((e.toRingHom.comp (bettiDToDp N p hpN)) g)) := by
      rwa [sec7g_bettiDToDp_const N p hpN e he g]
    exact sec7g_ps_not_unit_of_const_not_unit hgp0 hgpu he_prod

/-- Paper: Complete Proposition A.7.5.10, p. 589. Scalar-multiplication commutativity of `B` and `L = B⸨h⸩`
on `L` (for the `L`-module structure on `L ⊗_B M`). -/
theorem laurent_smulCommClass (N : ℕ+) : SMulCommClass B(N) L(N) L(N) :=
  ⟨fun b x y ↦ by
    change b • (x * y) = x * (b • y)
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]
    ring⟩

/-- Paper: Complete Proposition A.7.5.10, p. 589, `prop:scholze-integral-support`, TeX 7405–7429. Every
torsion elementary divisor of `Hⁱ(C) ⊗_D L` is a power of an ordinary prime `p ∤ N`, up to a
unit of `L`. Consequently `Hⁱ(C) ⊗_D L ≃ M_i ⊗_B L` for a finitely generated `B`-module `M_i`,
unique up to isomorphism, of rank `dim_ℚ Hⁱ_dR(Y_ℚ/ℚ)` (with `Hⁱ_dR(Y_ℚ/ℚ)` finite over `ℚ`). -/
theorem scholze_integral_support (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD) (i : ℤ) :
    let ML := L(N) ⊗[D(N)] CD.homology i
    letI : SMulCommClass B(N) L(N) L(N) := laurent_smulCommClass N
    (∃ (r s : ℕ) (q : Fin s → Nat.Primes) (e : Fin s → ℕ),
      (∀ k, ¬ (q k).val ∣ N.val ∧ 1 ≤ e k) ∧
      Nonempty (ML ≃ₗ[L(N)]
        ((Fin r → L(N)) × ∀ k : Fin s, L(N) ⧸ Ideal.span {((q k).val : L(N)) ^ (e k)}))) ∧
    (∃ (Mi : Type) (_ : AddCommGroup Mi) (_ : Module B(N) Mi),
      Module.Finite B(N) Mi ∧
      Nonempty (ML ≃ₗ[L(N)] (L(N) ⊗[B(N)] Mi)) ∧
      (letI : Smooth (baseChangeToRat g) := baseChangeToRat_smooth g hg
       Module.Finite ℚ (relDeRhamCoh (baseChangeToRat g) i) ∧
       Module.finrank B(N) Mi = Module.finrank ℚ (relDeRhamCoh (baseChangeToRat g) i))) ∧
    ∀ (M₁ M₂ : Type) [AddCommGroup M₁] [Module B(N) M₁] [AddCommGroup M₂] [Module B(N) M₂],
      Module.Finite B(N) M₁ → Module.Finite B(N) M₂ →
      Nonempty ((L(N) ⊗[B(N)] M₁) ≃ₗ[L(N)] (L(N) ⊗[B(N)] M₂)) →
      Nonempty (M₁ ≃ₗ[B(N)] M₂) := by
  sorry

end TorsionSupport

end Masullo.ADI.Scholze
