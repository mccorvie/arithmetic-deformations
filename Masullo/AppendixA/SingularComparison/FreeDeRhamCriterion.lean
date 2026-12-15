module

public import Masullo.AppendixA.Connections.RationalLogarithm
public import Masullo.PartI.Chapter3.Periods.BettiLattices
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Basic
import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion_Imports

/-! Complete, Appendix A.

ADI v1, §7.5 "The comparison with singular cohomology", Part 1a, pp. 96–97 (TeX lines
7093–7199): Definition 7.5.1 (`def:i7-betti`, display (7.5.1)), Lemma 7.5.2
(`lem:i7-betti-perfect`, display (7.5.2)), Proposition 7.5.3 (`prop:scholze-betti-criterion`,
display (7.5.3)) and Lemma 7.5.4 (`lem:i7-betti-lines`). Definition 7.5.5 and Lemma 7.5.6 are in
`Sec7f2`; §7.5.1 (Lemmas 7.5.7–7.5.11, Proposition 7.5.10 and Example 7.5.1) is in `Sec7g`–`Sec7g2`.

Displays: (7.5.1) `eq:i7-betti`, (7.5.2) `eq:i7-betti-rational`, (7.5.3), with `Sec7f2` covering
(7.5.4)–(7.5.5).

Conventions (whole of §7.5, files `Sec7f`, `Sec7f2`, `Sec7g`, `Sec7g2`).
* For `N : ℕ+`, `B = ℤ[1/N]` is `Localization.Away (N.val : ℤ)`, `D = B⟦h⟧` is `PowerSeries B`
  with parameter `h = PowerSeries.X`, `D_m = B[h]/(hᵐ)` is `Polynomial B ⧸ Ideal.span {X^m}` and
  `L = D[1/h]` is `LaurentSeries B` (matching `ADII/Sec9d`).
* The constant lift `X = Y ×_ℤ Spec(ℤ[q])` of a smooth proper `B`-scheme `Y` is smooth over
  `S = ℤ[q]` (not proper over `S` when `N > 1`). The `D`-complex structure on `C = C_q(X)` is
  recorded by a complex `CD` of `D`-modules whose restriction of scalars along `shToBettiD : Ŝ → D`
  is isomorphic in `D(Ŝ)` to `Cq M` (`IsBettiComplex`).
* Algebraic de Rham cohomology `Hʲ_dR(Y/B)` is `Masullo.ADII.Scholze.relDeRhamCoh` (`ADII/Sec9e2`).
  The complex analytic space `Y(ℂ)` carries the classical chart topology induced by the evaluation
  topology on affine charts `Spec A → Y_ℂ` (SGA 1, Exp. XII, §1.1), and `Hʲ(Y(ℂ), ℤ)` is its
  integral singular cohomology `Hom_ℤ(C_*(Y(ℂ); ℤ), ℤ)` (`singularCohomologyInt`, zero in negative
  degrees). -/

public section
noncomputable section
namespace Masullo.ADI.Scholze

open CategoryTheory Limits AlgebraicGeometry
open Masullo.ADII (h)
open Masullo.ADI.Globalization Masullo.ADI.Comparison
open Masullo.ADII.Scholze (relDeRhamCoh)
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "D(" N ")" => PowerSeries (Localization.Away ((N : ℕ+) : ℤ))
local notation "L(" N ")" => LaurentSeries (Localization.Away ((N : ℕ+) : ℤ))

/-! ### Classical complex points and integral singular cohomology -/

section ComplexBetti

/-- Paper: Complete Proposition A.7.5.3, p. 586. The set of `ℂ`-points `Z(ℂ)` of a `ℂ`-scheme
`f : Z ⟶ Spec ℂ`: morphisms `Spec ℂ ⟶ Z` over `Spec ℂ`. -/
@[expose] def ComplexPointSet {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of ℂ)) : Type :=
  { p : Spec (CommRingCat.of ℂ) ⟶ Z // p ≫ f = 𝟙 (Spec (CommRingCat.of ℂ)) }

/-- Paper: Complete Proposition A.7.5.3, p. 586. Evaluation of regular functions of an affine `ℂ`-scheme
`Spec A` at a `ℂ`-point, sending `p : Spec ℂ ⟶ Spec A` to the corresponding map `A → ℂ`. -/
@[expose] def affineComplexEval {A : CommRingCat.{0}} (α : CommRingCat.of ℂ ⟶ A)
    (p : ComplexPointSet (Spec.map α)) (a : A) : ℂ :=
  (Scheme.Spec.preimage p.1).unop.hom a

/-- Paper: Complete Proposition A.7.5.3, p. 586. The classical complex analytic topology on `Z(ℂ)` (SGA 1,
Exp. XII, §1.1): the finest topology making every affine open chart `Spec A → Z` over `Spec ℂ`
continuous from the evaluation topology on `(Spec A)(ℂ) ↪ (A → ℂ)`. -/
@[expose, instance_reducible] def complexPointTopology {Z : Scheme.{0}}
    (f : Z ⟶ Spec (CommRingCat.of ℂ)) :
    TopologicalSpace (ComplexPointSet f) :=
  ⨆ (A : CommRingCat.{0}) (α : CommRingCat.of ℂ ⟶ A) (j : Spec A ⟶ Z)
    (hj : j ≫ f = Spec.map α) (_ : IsOpenImmersion j),
    TopologicalSpace.coinduced
      (fun x : ComplexPointSet (Spec.map α) ↦
        (⟨x.1 ≫ j, by rw [Category.assoc, hj, x.2]⟩ : ComplexPointSet f))
      (TopologicalSpace.induced (affineComplexEval α) Pi.topologicalSpace)

/-- Paper: Complete Proposition A.7.5.3, p. 586. The topological space `Z(ℂ)` of complex points of a
`ℂ`-scheme with the classical analytic topology. -/
@[expose] def complexPointSpace {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of ℂ)) : TopCat.{0} :=
  @TopCat.of (ComplexPointSet f) (complexPointTopology f)

/-- Paper: Complete Proposition A.7.5.3, p. 586. The integral singular cochain complex
`Hom_ℤ(C_*(X; ℤ), ℤ)` of a topological space `X`. -/
@[expose] def singularCochainComplexInt (X : TopCat.{0}) :
    CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  let C := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj X
  CochainComplex.of
    (fun n ↦ ModuleCat.of ℤ (C.X n →ₗ[ℤ] ℤ))
    (fun n ↦ ModuleCat.ofHom
      { toFun := fun f ↦ f.comp (C.d (n + 1) n).hom
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
    (fun n ↦ by
      ext f x
      change f ((C.d (n + 1) n).hom ((C.d (n + 1 + 1) (n + 1)).hom x)) = 0
      have hd : C.d (n + 1 + 1) (n + 1) ≫ C.d (n + 1) n = 0 := C.d_comp_d _ _ _
      exact (congrArg f (congrArg (fun m ↦ m.hom x) hd)).trans (map_zero f))

/-- Paper: Complete Proposition A.7.5.3, p. 586. Integral singular cohomology `Hⁿ(X, ℤ)` of a topological
space `X`. -/
@[expose] def singularCohomologyInt (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  (singularCochainComplexInt X).homology n

end ComplexBetti

/-! ### Definition 7.5.1: coefficients and lifts for the singular comparison -/

section Sec7fRingHelpers

private theorem sec7f_sub_trunc_mem_span_X_pow {R : Type*} [CommRing R] (f : PowerSeries R)
    (m : ℕ) :
    f - ∑ k ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k ∈
      Ideal.span {(PowerSeries.X : PowerSeries R)} ^ m := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, map_sum]
  have hsum : ∑ i ∈ Finset.range m,
      PowerSeries.coeff k (PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i) =
      PowerSeries.coeff k f := by
    rw [Finset.sum_eq_single k]
    · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro i _ hik
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hik)]
    · intro hkm
      exact absurd (Finset.mem_range.mpr hk) hkm
  rw [hsum, sub_self]

private theorem sec7f_coeff_eq_zero_of_mem_span_X_pow {R : Type*} [CommRing R] {f : PowerSeries R}
    {m k : ℕ} (hf : f ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} ^ m) (hk : k < m) :
    PowerSeries.coeff k f = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hf
  exact hf k hk

private theorem sec7f_polyQuot_mk_eq_iff {R : Type*} [CommRing R] (m : ℕ) (p q : Polynomial R) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ m}) p =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial R) ^ m}) q ↔
      ∀ j < m, p.coeff j = q.coeff j := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_sub, sub_eq_zero]

end Sec7fRingHelpers

section BettiDefs

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). The canonical ring map `Ŝ = ℤ⟦h⟧ → D = B⟦h⟧`
sending `q ↦ 1 + h` and `h ↦ h`, continuous for the `h`-adic topologies. -/
theorem exists_shToBettiD (N : ℕ+) :
    ∃! φ : Sh →+* D(N),
      φ (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X ∧
      ∀ n : ℕ, Ideal.map φ (Ideal.span {algebraMap S Sh h} ^ n) ≤
        Ideal.span {(PowerSeries.X : D(N))} ^ n := by
  obtain ⟨e0, heh0⟩ := Masullo.ADI.completion_base
  let e : Sh ≃+* PowerSeries ℤ := e0
  have heh : e (algebraMap S Sh h) = PowerSeries.X := heh0
  have hhS : (Polynomial.X : S) = 1 + h := by
    rw [h]
    ring
  have heX : e (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X := by
    rw [hhS, map_add, map_one, map_add, map_one, heh]
  let φ : Sh →+* D(N) := (PowerSeries.map (algebraMap ℤ B(N))).comp e.toRingHom
  have hφX : φ (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X := by
    change PowerSeries.map (algebraMap ℤ B(N)) (e (algebraMap S Sh Polynomial.X)) = _
    rw [heX, map_add, map_one, PowerSeries.map_X]
  have hφh : φ (algebraMap S Sh h) = PowerSeries.X := by
    change PowerSeries.map (algebraMap ℤ B(N)) (e (algebraMap S Sh h)) = _
    rw [heh, PowerSeries.map_X]
  have hφcont : ∀ n : ℕ, Ideal.map φ (Ideal.span {algebraMap S Sh h} ^ n) ≤
      Ideal.span {(PowerSeries.X : D(N))} ^ n := by
    intro n
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, hφh,
      Ideal.span_singleton_pow]
  refine ⟨φ, ⟨hφX, hφcont⟩, ?_⟩
  intro ψ ⟨hψX, hψcont⟩
  have hS : ψ.comp (algebraMap S Sh) = φ.comp (algebraMap S Sh) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · simpa only [RingHom.comp_apply] using hψX.trans hφX.symm
  refine RingHom.ext fun x ↦ PowerSeries.ext fun k ↦ ?_
  rw [← sub_eq_zero, ← map_sub]
  let m : ℕ := k + 1
  let r : S := ∑ i ∈ Finset.range m, Polynomial.C (PowerSeries.coeff i (e x)) * h ^ i
  have her : e (algebraMap S Sh r) =
      ∑ i ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff i (e x)) * PowerSeries.X ^ i := by
    simp only [r, map_sum, map_mul, map_pow, heh]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : ∀ z : ℤ, e (algebraMap S Sh (Polynomial.C z)) = PowerSeries.C z := fun z ↦ by
      have h1 : Polynomial.C z = (z : S) := by simp only [eq_intCast]
      have h2 : PowerSeries.C z = (z : PowerSeries ℤ) := by simp only [eq_intCast]
      rw [h1, h2, map_intCast, map_intCast]
    rw [hc]
  have hd_mem : x - algebraMap S Sh r ∈ Ideal.span {algebraMap S Sh h} ^ m := by
    have h1 := sec7f_sub_trunc_mem_span_X_pow (e x) m
    rw [← her, ← map_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨w, hw⟩ := h1
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨e.symm w, e.injective ?_⟩
    rw [map_mul, map_pow, heh, e.apply_symm_apply, hw]
  have hψd : ψ (x - algebraMap S Sh r) ∈ Ideal.span {(PowerSeries.X : D(N))} ^ m :=
    hψcont m (Ideal.mem_map_of_mem ψ hd_mem)
  have hφd : φ (x - algebraMap S Sh r) ∈ Ideal.span {(PowerSeries.X : D(N))} ^ m :=
    hφcont m (Ideal.mem_map_of_mem φ hd_mem)
  have hdiff : ψ x - φ x = ψ (x - algebraMap S Sh r) - φ (x - algebraMap S Sh r) := by
    have hr : ψ (algebraMap S Sh r) = φ (algebraMap S Sh r) :=
      congrArg (fun f : S →+* D(N) ↦ f r) hS
    rw [map_sub, map_sub, hr]
    ring
  rw [hdiff]
  exact sec7f_coeff_eq_zero_of_mem_span_X_pow (Ideal.sub_mem _ hψd hφd) (Nat.lt_succ_self k)

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). The coefficient inclusion `Ŝ → D = B⟦h⟧`. -/
def shToBettiD (N : ℕ+) : Sh →+* D(N) :=
  (exists_shToBettiD N).exists.choose

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). Characterizing lemma: `shToBettiD N` sends
`q` to `1 + h` and is `h`-adically continuous. -/
theorem shToBettiD_spec (N : ℕ+) :
    shToBettiD N (algebraMap S Sh Polynomial.X) = 1 + PowerSeries.X ∧
      ∀ n : ℕ, Ideal.map (shToBettiD N) (Ideal.span {algebraMap S Sh h} ^ n) ≤
        Ideal.span {(PowerSeries.X : D(N))} ^ n :=
  (exists_shToBettiD N).exists.choose_spec

/-- Paper: Complete Definition A.7.5.1, p. 585. The canonical embedding `B = ℤ[1/N] → ℚ`. -/
def bettiToRat (N : ℕ+) : B(N) →+* ℚ :=
  IsLocalization.Away.lift (N.val : ℤ) (g := Int.castRingHom ℚ)
    (isUnit_iff_ne_zero.mpr (by simp [N.ne_zero]))

/-- Paper: Complete Definition A.7.5.1, p. 585. The canonical embedding `B = ℤ[1/N] → ℂ`. -/
def bettiToComplex (N : ℕ+) : B(N) →+* ℂ :=
  IsLocalization.Away.lift (N.val : ℤ) (g := Int.castRingHom ℂ)
    (isUnit_iff_ne_zero.mpr (by simp [N.ne_zero]))

/-- Paper: Complete Lemma A.7.5.2, p. 585, display (A.7.5.2). The canonical ring map `D = B⟦h⟧ → ℚ[h]/(hᵐ)`
extending `B → ℚ` and sending `h ↦ h mod hᵐ`. -/
theorem exists_bettiDToRatMod (N : ℕ+) (m : ℕ) :
    ∃! φ : D(N) →+* (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}),
      (∀ b : B(N), φ (PowerSeries.C b) = Ideal.Quotient.mk _ (Polynomial.C (bettiToRat N b))) ∧
      φ PowerSeries.X = Ideal.Quotient.mk _ Polynomial.X ∧
      ∀ x : D(N), x ∈ Ideal.span {(PowerSeries.X : D(N))} ^ m → φ x = 0 := by
  let I : Ideal (Polynomial ℚ) := Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}
  let P : D(N) → Polynomial ℚ := fun f ↦
    ∑ k ∈ Finset.range m, Polynomial.C (bettiToRat N (PowerSeries.coeff k f)) * Polynomial.X ^ k
  have hPcoeff : ∀ (f : D(N)) (j : ℕ), j < m →
      (P f).coeff j = bettiToRat N (PowerSeries.coeff j f) := by
    intro f j hj
    change (Polynomial.lcoeff ℚ j) (P f) = _
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, mul_one]
    · intro k _ hkj
      rw [ite_eq_right (Ne.symm hkj), mul_zero]
    · intro hjm
      exact absurd (Finset.mem_range.mpr hj) hjm
  let φ : D(N) →+* (Polynomial ℚ ⧸ I) :=
    { toFun := fun f ↦ Ideal.Quotient.mk I (P f)
      map_one' := by
        change Ideal.Quotient.mk I (P 1) = Ideal.Quotient.mk I 1
        rw [sec7f_polyQuot_mk_eq_iff]
        intro j hj
        rw [hPcoeff 1 j hj, PowerSeries.coeff_one, Polynomial.coeff_one]
        split_ifs <;> simp only [map_one, map_zero]
      map_mul' := fun f g ↦ by
        change Ideal.Quotient.mk I (P (f * g)) = Ideal.Quotient.mk I (P f * P g)
        rw [sec7f_polyQuot_mk_eq_iff]
        intro j hj
        rw [hPcoeff (f * g) j hj, PowerSeries.coeff_mul, Polynomial.coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp12 : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [map_mul, hPcoeff f p.1 (by omega), hPcoeff g p.2 (by omega)]
      map_zero' := by
        change Ideal.Quotient.mk I (P 0) = Ideal.Quotient.mk I 0
        rw [sec7f_polyQuot_mk_eq_iff]
        intro j hj
        rw [hPcoeff 0 j hj, map_zero, map_zero, Polynomial.coeff_zero]
      map_add' := fun f g ↦ by
        change Ideal.Quotient.mk I (P (f + g)) = Ideal.Quotient.mk I (P f + P g)
        rw [sec7f_polyQuot_mk_eq_iff]
        intro j hj
        rw [hPcoeff (f + g) j hj, map_add, map_add, Polynomial.coeff_add,
          hPcoeff f j hj, hPcoeff g j hj] }
  have hφC : ∀ b : B(N), φ (PowerSeries.C b) = Ideal.Quotient.mk I (Polynomial.C (bettiToRat N b)) := by
    intro b
    change Ideal.Quotient.mk I (P (PowerSeries.C b)) = _
    rw [sec7f_polyQuot_mk_eq_iff]
    intro j hj
    rw [hPcoeff _ j hj, PowerSeries.coeff_C, Polynomial.coeff_C]
    split_ifs <;> simp only [map_zero]
  have hφX : φ PowerSeries.X = Ideal.Quotient.mk I Polynomial.X := by
    change Ideal.Quotient.mk I (P PowerSeries.X) = _
    rw [sec7f_polyQuot_mk_eq_iff]
    intro j hj
    rw [hPcoeff _ j hj, PowerSeries.coeff_X, Polynomial.coeff_X]
    split_ifs <;> first | exact map_one _ | exact map_zero _ | omega
  have hφvan : ∀ x : D(N), x ∈ Ideal.span {(PowerSeries.X : D(N))} ^ m → φ x = 0 := by
    intro x hx
    change Ideal.Quotient.mk I (P x) = Ideal.Quotient.mk I 0
    rw [sec7f_polyQuot_mk_eq_iff]
    intro j hj
    rw [hPcoeff x j hj, sec7f_coeff_eq_zero_of_mem_span_X_pow hx hj, map_zero, Polynomial.coeff_zero]
  refine ⟨φ, ⟨hφC, hφX, hφvan⟩, ?_⟩
  intro ψ ⟨hψC, hψX, hψvan⟩
  ext f
  let t : D(N) := ∑ k ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k
  have hsub : ψ (f - t) = 0 := hψvan _ (sec7f_sub_trunc_mem_span_X_pow f m)
  rw [map_sub, sub_eq_zero] at hsub
  rw [hsub]
  simp only [t, map_sum, map_mul, map_pow, hψC, hψX]
  change ∑ k ∈ Finset.range m,
      Ideal.Quotient.mk I (Polynomial.C (bettiToRat N (PowerSeries.coeff k f))) *
        Ideal.Quotient.mk I Polynomial.X ^ k = Ideal.Quotient.mk I (P f)
  simp only [P, map_sum, map_mul, map_pow]

/-- Paper: Complete Lemma A.7.5.2, p. 585, display (A.7.5.2). The truncation map `D = B⟦h⟧ → ℚ[h]/(hᵐ)`. -/
def bettiDToRatMod (N : ℕ+) (m : ℕ) :
    D(N) →+* (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}) :=
  (exists_bettiDToRatMod N m).exists.choose

/-- Paper: Complete Lemma A.7.5.2, p. 585, display (A.7.5.2). Characterizing lemma for `bettiDToRatMod`. -/
theorem bettiDToRatMod_spec (N : ℕ+) (m : ℕ) :
    (∀ b : B(N), bettiDToRatMod N m (PowerSeries.C b) =
        Ideal.Quotient.mk _ (Polynomial.C (bettiToRat N b))) ∧
      bettiDToRatMod N m PowerSeries.X = Ideal.Quotient.mk _ Polynomial.X ∧
      ∀ x : D(N), x ∈ Ideal.span {(PowerSeries.X : D(N))} ^ m → bettiDToRatMod N m x = 0 :=
  (exists_bettiDToRatMod N m).exists.choose_spec

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). The constant lift `X = Y ×_ℤ Spec(ℤ[q])`
of a scheme `Y` over `B = ℤ[1/N]`. -/
@[expose] def constBaseScheme {N : ℕ+} {Y : Scheme.{0}}
    (_g : Y ⟶ Spec (CommRingCat.of B(N))) : Scheme.{0} :=
  Limits.pullback (specZIsTerminal.from Y) (specZIsTerminal.from (Spec (CommRingCat.of S)))

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). The structure morphism
`X = Y ×_ℤ Spec(ℤ[q]) → Spec(ℤ[q])`. -/
@[expose] def constBaseLift {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) :
    constBaseScheme g ⟶ Spec (CommRingCat.of S) :=
  Limits.pullback.snd _ _

/-- Paper: Complete Definition A.7.5.1, p. 585. If `Y` is smooth over `B = ℤ[1/N]`, then its constant lift
`X = Y ×_ℤ Spec(ℤ[q])` is smooth over `S = ℤ[q]`. -/
theorem constBaseLift_smooth {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (_hg : Smooth g) :
    Smooth (constBaseLift g) := by
  have : Smooth g := _hg
  have hB : Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N)))) := inferInstance
  have : Smooth (specZIsTerminal.from Y) := by
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from Y)
      (g ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ B(N))))]
    exact MorphismProperty.comp_mem _ _ _ _hg hB
  exact inferInstanceAs (Smooth (Limits.pullback.snd (specZIsTerminal.from Y) _))

/-- Paper: Complete Proposition A.7.5.10, p. 589. The rational generic fibre `Y_ℚ = Y ×_B Spec ℚ → Spec ℚ`. -/
@[expose] def baseChangeToRat {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) :
    Limits.pullback g (Spec.map (CommRingCat.ofHom (bettiToRat N))) ⟶
      Spec (CommRingCat.of ℚ) :=
  Limits.pullback.snd _ _

/-- Paper: Complete Proposition A.7.5.10, p. 589. Base change along `B → ℚ` preserves smoothness. -/
theorem baseChangeToRat_smooth {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (_hg : Smooth g) :
    Smooth (baseChangeToRat g) := by
  have : Smooth g := _hg
  exact inferInstanceAs (Smooth (Limits.pullback.snd g _))

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). A complex `CD` of `D`-modules realizes the
`D`-complex structure on `C = C_q(X)` when its restriction of scalars along `Ŝ → D` is isomorphic
in `D(Ŝ)` to `Cq M`. -/
@[expose] def IsBettiComplex {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) : Prop :=
  Nonempty (((ModuleCat.restrictScalars (shToBettiD N)).mapDerivedCategory).obj
    (DerivedCategory.Q.obj CD) ≅ DerivedCategory.Q.obj (Cq M))

/-- Paper: Complete Definition A.7.5.1, p. 585, display (ADI 7.5.1). The derived reduction `C_m = C ⊗^L_D D_m` as
the cofiber (mapping cone) of multiplication by `hᵐ` on `CD`. -/
@[expose] def bettiRed (N : ℕ+) (m : ℕ+) (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) :
    CochainComplex (ModuleCat.{0} D(N)) ℤ :=
  CochainComplex.mappingCone (((PowerSeries.X : D(N)) ^ (m : ℕ)) • 𝟙 CD)

/-- Paper: Complete Proposition A.7.5.3, p. 586. The classical complex analytic space `Y(ℂ)` of complex points
of `Y ×_B Spec ℂ`. -/
@[expose] def complexPoints {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) : TopCat.{0} :=
  complexPointSpace (Limits.pullback.snd g (Spec.map (CommRingCat.ofHom (bettiToComplex N))))

/-- Paper: Complete Proposition A.7.5.3, p. 586. Integral singular cohomology `Hʲ(Y(ℂ), ℤ)` of the complex
points `Y(ℂ)` (`0` in negative degrees). -/
@[expose] def bettiCoh {N : ℕ+} {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of B(N))) : ℤ → ModuleCat.{0} ℤ
  | Int.ofNat n => singularCohomologyInt (complexPoints g) n
  | Int.negSucc _ => ModuleCat.of ℤ PUnit

/-- Paper: Complete Lemma A.7.5.2 and Proposition A.7.5.3, pp. 585, 586. A complex of `R`-modules is perfect when
it is isomorphic in `D(R)` to a bounded complex of finite projective `R`-modules. -/
@[expose] def IsPerfectComplex (R : Type) [CommRing R]
    (C : CochainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  ∃ (P : CochainComplex (ModuleCat.{0} R) ℤ) (a b : ℤ),
    P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ n, Module.Finite R (P.X n) ∧ Module.Projective R (P.X n)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj C)

/-- Paper: Complete Proposition A.7.5.3, p. 586, display (ADI 7.5.3). The formal direct sum `⨁_j R^{b_j}[-j]`
represented by the cochain complex with degree-`j` term `R^{b_j}` and zero differentials. -/
@[expose] def freeShiftComplex (R : Type) [CommRing R] (b : ℤ → ℕ) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun j ↦ ModuleCat.of R (Fin (b j) → R)) (fun _ ↦ 0) (fun _ ↦ by simp)

end BettiDefs

/-! ### Lemma 7.5.2 and Proposition 7.5.3: perfection, rational reduction and the free criterion -/

section BettiCriterion

/-- Paper: Complete Lemma A.7.5.2, p. 585. Scalar-tower compatibility between `B → D → ℚ[h]/(hᵐ)` and the
quotient `B`-module structure on `ℚ[h]/(hᵐ)`. -/
theorem bettiDToRatMod_tower (N : ℕ+) (m : ℕ) :
    letI : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
    let Qm := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}
    letI : Algebra D(N) Qm := (bettiDToRatMod N m).toAlgebra
    IsScalarTower B(N) D(N) Qm := by
  let _ : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
  let Qm := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ m}
  let _ : Algebra D(N) Qm := (bettiDToRatMod N m).toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun b ↦ ?_
  change Ideal.Quotient.mk _ (Polynomial.C (bettiToRat N b)) =
    bettiDToRatMod N m (PowerSeries.C b)
  exact ((bettiDToRatMod_spec N m).1 b).symm

/-- Paper: Complete Lemma A.7.5.2, p. 585, `lem:i7-betti-perfect`, display (A.7.5.2) (`eq:i7-betti-rational`),
TeX 7110–7153. For `Y` smooth and proper over `B = ℤ[1/N]` and any model `M` of `𝒦_X` on
`X = Y ×_ℤ Spec(ℤ[q])`, the complex `C = C_q(X)` lifts to a perfect `D`-complex `CD` whose
reductions modulo `hᵐ` compute `C_m = C ⊗^L_{ℤ⟦h⟧} ℤ[h]/(hᵐ)`, and for every `m : ℕ+` and
`j : ℤ` its finite-precision rational cohomology is
`Hʲ(C_m) ⊗_B ℚ ≃ Hʲ_dR(Y/B) ⊗_B ℚ[h]/(hᵐ)` as `D`-modules (preserving both the `ℚ`-vector space
and `h`-action). -/
theorem betti_perfect (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g)) :
    ∃ CD : CochainComplex (ModuleCat.{0} D(N)) ℤ,
      IsBettiComplex g M CD ∧
      IsPerfectComplex D(N) CD ∧
      (∀ m : ℕ+, Nonempty (((ModuleCat.restrictScalars (shToBettiD N)).mapDerivedCategory).obj
          (DerivedCategory.Q.obj (bettiRed N m CD)) ≅
        DerivedCategory.Q.obj (derivedRed m (Cq M)))) ∧
      ∀ (m : ℕ+) (j : ℤ),
        letI : Smooth g := hg
        letI : Algebra B(N) ℚ := (bettiToRat N).toAlgebra
        letI : Module B(N) ((bettiRed N m CD).homology j) :=
          Module.compHom _ (algebraMap B(N) D(N))
        letI : IsScalarTower B(N) D(N) ((bettiRed N m CD).homology j) :=
          IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
        let Qm := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ (m : ℕ)}
        letI : Algebra D(N) Qm := (bettiDToRatMod N m).toAlgebra
        letI : IsScalarTower B(N) D(N) Qm := bettiDToRatMod_tower N m
        Nonempty ((((bettiRed N m CD).homology j) ⊗[B(N)] ℚ) ≃ₗ[D(N)]
          (Qm ⊗[B(N)] relDeRhamCoh g j)) := by
  sorry

/-- Paper: Complete Proposition A.7.5.3, p. 586, `prop:scholze-betti-criterion`, display (ADI 7.5.3),
TeX 7155–7185. For `Y` smooth and proper over `B = ℤ[1/N]` and a `D`-complex `CD` realizing
`C = C_q(X)`: `CD` is perfect over `D`; if every `Hʲ_dR(Y/B)` is free over `B` of rank `b_j`,
then `CD ≃ ⨁_j D^{b_j}[-j]` in `D(D)`; if moreover `Hʲ(Y(ℂ), ℤ) ⊗_ℤ B` is free over `B` of rank
`b_j` for every `j`, then `Hʲ(C) ⊗_D L ≃ Hʲ(Y(ℂ), ℤ) ⊗_ℤ L` as `L`-modules for every `j`
([S2, Conjecture 3.3]). -/
theorem scholze_betti_criterion (N : ℕ+) {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of B(N)))
    (hg : Smooth g) (_hp : IsProper g) (M : GlobalModel (constBaseLift g))
    (CD : CochainComplex (ModuleCat.{0} D(N)) ℤ) (_hCD : IsBettiComplex g M CD) :
    IsPerfectComplex D(N) CD ∧
      ∀ b : ℤ → ℕ,
        (∀ j : ℤ, letI : Smooth g := hg; Nonempty (relDeRhamCoh g j ≃ₗ[B(N)] (Fin (b j) → B(N)))) →
        Nonempty (DerivedCategory.Q.obj CD ≅ DerivedCategory.Q.obj (freeShiftComplex D(N) b)) ∧
        ((∀ j : ℤ, Nonempty ((B(N) ⊗[ℤ] bettiCoh g j) ≃ₗ[B(N)] (Fin (b j) → B(N)))) →
          ∀ j : ℤ, Nonempty ((L(N) ⊗[D(N)] CD.homology j) ≃ₗ[L(N)] (L(N) ⊗[ℤ] bettiCoh g j))) := by
  sorry

end BettiCriterion

/-! ### Lemma 7.5.4: products of projective lines -/

section BettiLines

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Paper: Complete Lemma A.7.5.4, p. 586. The projective line `ℙ¹_B = Proj B[x₀, x₁]` over `B = ℤ[1/N]`. -/
@[expose] def projLineB (N : ℕ+) : Over (Spec (CommRingCat.of B(N))) :=
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) B(N)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B(N)
      (MvPolynomial.homogeneousSubmodule (Fin 2) B(N) 0))))

/-- Paper: Complete Lemma A.7.5.4, p. 586. The `d`-fold product `(ℙ¹_B)^d` over `B = ℤ[1/N]`. -/
@[expose] def projLineBPow (N : ℕ+) (d : ℕ) : Over (Spec (CommRingCat.of B(N))) :=
  ∏ᶜ (fun _ : Fin d ↦ projLineB N)

/-- Paper: Complete Lemma A.7.5.4, p. 586. The Betti ranks of `(ℙ¹_B)^d`: `b_{2r} = (d choose r)` and
`b_{2r+1} = 0` (and `0` in negative degrees). -/
@[expose] def lineBetti (d : ℕ) : ℤ → ℕ
  | Int.ofNat k => if k % 2 = 0 then d.choose (k / 2) else 0
  | Int.negSucc _ => 0

section Sec7fProjHelpers

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem sec7f_homogZero_bijective (R : Type) [CommRing R] :
    Function.Bijective (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin 2) R 0)) := by
  constructor
  · intro a b hab
    have h1 : (MvPolynomial.C a : MvPolynomial (Fin 2) R) = MvPolynomial.C b :=
      congrArg Subtype.val hab
    exact MvPolynomial.C_injective (Fin 2) R h1
  · rintro ⟨p, hp⟩
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    change MvPolynomial.C (p.coeff 0) = p
    ext m
    rw [MvPolynomial.coeff_C]
    split_ifs with hm
    · rw [← hm]
    · symm
      by_contra hne
      have hdeg := hp hne
      apply hm
      ext i
      have hsum : ∑ j ∈ m.support, m j = 0 := by
        simpa only [Finsupp.weight_apply, Finsupp.sum, LinearMap.coe_comp,
          Function.comp_apply, Finsupp.coe_lsum, LinearMap.id_coe, id_eq,
          Pi.one_apply, smul_eq_mul, mul_one] using hdeg
      rw [Finsupp.coe_zero, Pi.zero_apply]
      symm
      by_cases hi : i ∈ m.support
      · have hle : m i ≤ ∑ j ∈ m.support, m j :=
          Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi
        omega
      · exact Finsupp.notMem_support_iff.mp hi

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem sec7f_projLineB_hom_eq (N : ℕ+) :
    (projLineB N).hom = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff B(N) 1 := by
  dsimp only [projLineB, Over.mk_hom, Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun b ↦ Subtype.ext ?_)
  change MvPolynomial.C b =
    (GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin 2) B(N))
      (MvPolynomial.C b)).1
  exact (DirectSum.decompose_of_mem_same _ (MvPolynomial.isHomogeneous_C (Fin 2) b)).symm

private theorem sec7f_projLineB_smooth (N : ℕ+) : Smooth (projLineB N).hom := by
  rw [sec7f_projLineB_hom_eq N]
  exact Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff B(N) 1

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem sec7f_projLineB_proper (N : ℕ+) : IsProper (projLineB N).hom := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) B(N)
  have hbij : Function.Bijective (algebraMap B(N) (𝒜 0)) := sec7f_homogZero_bijective B(N)
  have : IsScalarTower B(N) (𝒜 0) (MvPolynomial (Fin 2) B(N)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) B(N)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType B(N) (𝒜 0) (MvPolynomial (Fin 2) B(N))
  have hp1 : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  have : IsIso (CommRingCat.ofHom (algebraMap B(N) (𝒜 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap B(N) (𝒜 0)))) :=
    Scheme.Spec.map_isIso (CommRingCat.ofHom (algebraMap B(N) (𝒜 0))).op
  have hp2 : IsProper (Spec.map (CommRingCat.ofHom (algebraMap B(N) (𝒜 0)))) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ hp1 hp2

private theorem sec7f_overPi_mem {T : Scheme.{0}} (P : MorphismProperty Scheme.{0})
    (hIso : ∀ {U V : Scheme.{0}} (e : U ≅ V), P e.hom)
    (hComp : ∀ {U V W : Scheme.{0}} (f : U ⟶ V) (g : V ⟶ W), P f → P g → P (f ≫ g))
    (hPb : ∀ {U V W : Scheme.{0}} (f : U ⟶ W) (g : V ⟶ W), P f → P (pullback.snd f g))
    (X : Over T) (hX : P X.hom) (d : ℕ) :
    P (∏ᶜ (fun _ : Fin d ↦ X)).hom := by
  induction d with
  | zero =>
    let A : Over T := ∏ᶜ (fun _ : Fin 0 ↦ X)
    let hA : IsTerminal A := IsTerminal.ofUniqueHom
      (fun Y ↦ Pi.lift (fun i : Fin 0 ↦ Fin.elim0 i))
      (fun Y f ↦ Pi.hom_ext _ _ (fun i : Fin 0 ↦ Fin.elim0 i))
    let e : A ≅ Over.mk (𝟙 T) := hA.uniqueUpToIso Over.mkIdTerminal
    let eL : A.left ≅ T := (Over.forget T).mapIso e
    have hhom : A.hom = eL.hom := by
      have hw : eL.hom ≫ 𝟙 T = A.hom := e.hom.w
      rw [Category.comp_id] at hw
      exact hw.symm
    rw [hhom]
    exact hIso eL
  | succ d ih =>
    let A : Over T := ∏ᶜ (fun _ : Fin d ↦ X)
    let B : Over T := ∏ᶜ (fun _ : Fin (d + 1) ↦ X)
    let p₁ : B ⟶ A := Pi.lift (fun i : Fin d ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) i.castSucc)
    let p₂ : B ⟶ X := Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)
    let homL : B.left ⟶ pullback A.hom X.hom :=
      pullback.lift p₁.left p₂.left (p₁.w.trans p₂.w.symm)
    let Q : Over T := Over.mk (pullback.fst A.hom X.hom ≫ A.hom)
    let q : ∀ j : Fin (d + 1), Q ⟶ X :=
      Fin.lastCases
        (Over.homMk (pullback.snd A.hom X.hom) pullback.condition.symm)
        (fun i ↦ Over.homMk (pullback.fst A.hom X.hom ≫ (Pi.π (fun _ : Fin d ↦ X) i).left)
          (by rw [Category.assoc, (Pi.π (fun _ : Fin d ↦ X) i).w]; rfl))
    let ψ : Q ⟶ B := Pi.lift q
    have hψπ : ∀ j : Fin (d + 1), ψ ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) j = q j :=
      fun j ↦ limit.lift_π (Fan.mk Q q) ⟨j⟩
    have hp1π : ∀ i : Fin d, p₁ ≫ Pi.π (fun _ : Fin d ↦ X) i =
        Pi.π (fun _ : Fin (d + 1) ↦ X) i.castSucc :=
      fun i ↦ limit.lift_π (Fan.mk B (fun k : Fin d ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) k.castSucc)) ⟨i⟩
    have hhom_inv : homL ≫ ψ.left = 𝟙 B.left := by
      have heq : Over.homMk (homL ≫ ψ.left) (by
          rw [Category.assoc, ψ.w]
          change homL ≫ pullback.fst A.hom X.hom ≫ A.hom = B.hom
          rw [← Category.assoc, pullback.lift_fst, p₁.w]) = 𝟙 B := by
        apply Pi.hom_ext
        intro j
        refine Fin.lastCases ?_ ?_ j
        · apply Over.OverMorphism.ext
          change (homL ≫ ψ.left) ≫ (Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)).left =
            𝟙 B.left ≫ (Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)).left
          have hπ : ψ.left ≫ (Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)).left =
              pullback.snd A.hom X.hom := by
            have := congrArg Over.Hom.left (hψπ (Fin.last d))
            simpa only [q, Fin.lastCases_last, Over.homMk_left, Over.comp_left] using this
          rw [Category.assoc, hπ, pullback.lift_snd, Category.id_comp]
        · intro i
          apply Over.OverMorphism.ext
          change (homL ≫ ψ.left) ≫ (Pi.π (fun _ : Fin (d + 1) ↦ X) i.castSucc).left =
            𝟙 B.left ≫ (Pi.π (fun _ : Fin (d + 1) ↦ X) i.castSucc).left
          have hπ : ψ.left ≫ (Pi.π (fun _ : Fin (d + 1) ↦ X) i.castSucc).left =
              pullback.fst A.hom X.hom ≫ (Pi.π (fun _ : Fin d ↦ X) i).left := by
            have := congrArg Over.Hom.left (hψπ i.castSucc)
            simpa only [q, Fin.lastCases_castSucc, Over.homMk_left, Over.comp_left] using this
          have hp1i : p₁.left ≫ (Pi.π (fun _ : Fin d ↦ X) i).left =
              (Pi.π (fun _ : Fin (d + 1) ↦ X) i.castSucc).left :=
            congrArg Over.Hom.left (hp1π i)
          rw [Category.assoc, hπ, ← Category.assoc, pullback.lift_fst, hp1i, Category.id_comp]
      exact congrArg Over.Hom.left heq
    have hinv_hom : ψ.left ≫ homL = 𝟙 (pullback A.hom X.hom) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        have heq : ψ ≫ p₁ = Over.homMk (pullback.fst A.hom X.hom) rfl := by
          apply Pi.hom_ext
          intro i
          rw [Category.assoc, hp1π i, hψπ i.castSucc]
          apply Over.OverMorphism.ext
          simp only [q, Fin.lastCases_castSucc, Over.homMk_left, Over.comp_left]
        exact (congrArg Over.Hom.left heq).trans (Category.id_comp _).symm
      · rw [Category.assoc, pullback.lift_snd]
        have h1 := congrArg Over.Hom.left (hψπ (Fin.last d))
        have h1' : ψ.left ≫ p₂.left = pullback.snd A.hom X.hom := by
          simpa only [q, Fin.lastCases_last, Over.homMk_left, Over.comp_left, p₂] using h1
        exact h1'.trans (Category.id_comp _).symm
    let e : B.left ≅ pullback A.hom X.hom := ⟨homL, ψ.left, hhom_inv, hinv_hom⟩
    have hhom : B.hom = e.hom ≫ (pullback.snd A.hom X.hom ≫ X.hom) := by
      change B.hom = homL ≫ pullback.snd A.hom X.hom ≫ X.hom
      rw [← Category.assoc, pullback.lift_snd, p₂.w]
    rw [hhom]
    exact hComp _ _ (hIso e) (hComp _ _ (hPb A.hom X.hom ih) hX)

end Sec7fProjHelpers

/-- Paper: Complete Lemma A.7.5.4, p. 586. For every `N ≥ 1` and `d : ℕ`, `(ℙ¹_B)^d` is smooth and proper over
`B = ℤ[1/N]`, and its constant lift admits a global model of `𝒦_X`. -/
theorem projLineBPow_geometry (N : ℕ+) (d : ℕ) :
    Smooth (projLineBPow N d).hom ∧ IsProper (projLineBPow N d).hom ∧
      Nonempty (GlobalModel (constBaseLift (projLineBPow N d).hom)) := by
  have hS : Smooth (projLineBPow N d).hom :=
    sec7f_overPi_mem (@Smooth)
      (fun _ ↦ inferInstance)
      (fun _ _ hf hg ↦ MorphismProperty.comp_mem _ _ _ hf hg)
      (fun f g hf ↦ by have : Smooth f := hf; exact inferInstanceAs (Smooth (pullback.snd f g)))
      (projLineB N) (sec7f_projLineB_smooth N) d
  have hP : IsProper (projLineBPow N d).hom :=
    sec7f_overPi_mem (@IsProper)
      (fun _ ↦ inferInstance)
      (fun _ _ hf hg ↦ MorphismProperty.comp_mem _ _ _ hf hg)
      (fun f g hf ↦ by have : IsProper f := hf; exact inferInstanceAs (IsProper (pullback.snd f g)))
      (projLineB N) (sec7f_projLineB_proper N) d
  exact ⟨hS, hP, globalEtale (constBaseLift_smooth _ hS)⟩

/-- Paper: Complete Lemma A.7.5.4, p. 586, `lem:i7-betti-lines`, TeX 7187–7198. For `Y = (ℙ¹_B)^d`, both the
de Rham cohomology over `B` and the Betti cohomology with coefficients in `B` are free of rank
`b_{2r} = (d choose r)` in even degree `2r` and `0` in odd (or negative) degrees, for every
`N ≥ 1`. -/
theorem betti_lines (N : ℕ+) (d : ℕ) (j : ℤ) :
    letI : Smooth (projLineBPow N d).hom := (projLineBPow_geometry N d).1
    Nonempty (relDeRhamCoh (projLineBPow N d).hom j ≃ₗ[B(N)] (Fin (lineBetti d j) → B(N))) ∧
      Nonempty ((B(N) ⊗[ℤ] bettiCoh (projLineBPow N d).hom j) ≃ₗ[B(N)]
        (Fin (lineBetti d j) → B(N))) := by
  sorry

end BettiLines

end Masullo.ADI.Scholze
