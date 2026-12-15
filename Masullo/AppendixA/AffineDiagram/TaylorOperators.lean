module

public import Masullo.AppendixA.AffineDiagram.StringGraphs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Masullo.AppendixA.AffineDiagram.TaylorOperators_Imports

/-! Complete, Appendix A.

ADI v1, §4.2.1, p. 46: Definition 4.2.5.

Coefficients at precision `hᵐ` after inverting `m!`, `(R/hᵐR)[1/m!]`, the ordinary partial
derivatives in étale coordinates extended by formal étaleness, and the finite Taylor operators
`T_i = Σ_{a<m} hᵃ x_iᵃ/(a+1)! ∂_iᵃ`. Every denominator `(a + 1)!` with `a < m` divides `m!`, so
the operators are defined over `(R/hᵐR)[1/m!]` exactly as printed; at `m = 1` nothing is
inverted. The integral denominator bound `c_m = (m!)^{m−1}` of (4.2.19) (Lemma 4.2.11) is recorded
at the end of the file, since the evaluations of Lemma 4.2.8 use it. -/

public section
noncomputable section
namespace Masullo.ADI.AffineDiagram

open CategoryTheory
open Masullo.ADII (h jacksonComplex)
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Coefficients at precision `hᵐ` -/

section Precision

variable {A B : Type} [CommRing A] [Algebra S A] [CommRing B] [Algebra S B]

/-- Paper: Complete Definition A.4.2.5, p. 514. An `S`-algebra map carries `(hᵐ)` into `(hᵐ)`. -/
theorem hIdeal_pow_le_comap (f : A →ₐ[S] B) (m : ℕ) :
    hIdeal A ^ m ≤ (hIdeal B ^ m).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ m
  rw [hIdeal, Ideal.map_span, Set.image_singleton, AlgHom.commutes]
  exact le_rfl

/-- Paper: Complete Definition A.4.2.8, p. 514. `(hᵐ) ⊆ S` maps into `(hᵐ) ⊆ A`. -/
theorem span_le_comap_hIdeal_pow (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    Ideal.span {h ^ m} ≤ (hIdeal A ^ m).comap (algebraMap S A) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m

/-- Paper: Complete Definition A.4.2.5, p. 514. The reduction `A/hᵐA` at precision `hᵐ`. -/
@[expose] def Rm (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : Type := A ⧸ hIdeal A ^ m

instance instCommRingRmSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : CommRing (Rm A m) :=
  inferInstanceAs (CommRing (A ⧸ hIdeal A ^ m))

instance instAlgebraRmSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : Algebra S (Rm A m) :=
  inferInstanceAs (Algebra S (A ⧸ hIdeal A ^ m))

/-- Paper: Complete Definition A.4.2.8, p. 514. `A/hᵐA` is an `S_m`-algebra. -/
instance instAlgebraSmRmSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    Algebra (Sm m) (Rm A m) :=
  Ideal.Quotient.algebraQuotientOfLEComap (span_le_comap_hIdeal_pow A m)

/-- Paper: Complete Definition A.4.2.5, p. 514. The reduction map `A → A/hᵐA`. -/
@[expose] def rmMk (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : A →ₐ[S] Rm A m :=
  Ideal.Quotient.mkₐ S (hIdeal A ^ m)

/-- Paper: Complete Definition A.4.2.5, p. 514. An `S`-algebra map induces `A/hᵐA → B/hᵐB`. -/
@[expose] def rmMap (f : A →ₐ[S] B) (m : ℕ) : Rm A m →ₐ[S] Rm B m :=
  Ideal.quotientMapₐ (hIdeal B ^ m) f (hIdeal_pow_le_comap f m)

/-- Paper: Complete Definition A.4.2.5, p. 514. `rmMap` is induced by `f` on residues. -/
theorem rmMap_mk (f : A →ₐ[S] B) (m : ℕ) (a : A) : rmMap f m (rmMk A m a) = rmMk B m (f a) :=
  rfl

/-- Paper: Complete Lemma A.4.2.9, p. 514. The precision step `A/h^{m+1}A → A/hᵐA`. -/
@[expose] def rmStep (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : Rm A (m + 1) →ₐ[S] Rm A m :=
  Ideal.Quotient.factorₐ S (Ideal.pow_le_pow_right (Nat.le_succ m))

/-- Paper: Complete Lemma A.4.2.9, p. 514. The precision step is induced by the identity on residues. -/
theorem rmStep_mk (A : Type) [CommRing A] [Algebra S A] (m : ℕ) (a : A) :
    rmStep A m (rmMk A (m + 1) a) = rmMk A m a :=
  rfl

/-- Paper: Complete Definition A.4.2.5, p. 514. Coefficients at precision `hᵐ` after inverting `m!`,
`(A/hᵐA)[1/m!]`. -/
@[expose] def RmLoc (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : Type :=
  Localization.Away ((m.factorial : ℕ) : Rm A m)

instance instCommRingRmLocSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    CommRing (RmLoc A m) :=
  inferInstanceAs (CommRing (Localization.Away ((m.factorial : ℕ) : Rm A m)))

instance instAlgebraRmLocSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    Algebra (Rm A m) (RmLoc A m) :=
  inferInstanceAs (Algebra (Rm A m) (Localization.Away ((m.factorial : ℕ) : Rm A m)))

instance instIsLocRmLocSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    IsLocalization.Away ((m.factorial : ℕ) : Rm A m) (RmLoc A m) :=
  inferInstanceAs (IsLocalization.Away ((m.factorial : ℕ) : Rm A m)
    (Localization.Away ((m.factorial : ℕ) : Rm A m)))

instance instAlgebraSRmLocSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    Algebra S (RmLoc A m) :=
  ((algebraMap (Rm A m) (RmLoc A m)).comp (algebraMap S (Rm A m))).toAlgebra

instance instIsScalarTowerRmLocSec4h (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    IsScalarTower S (Rm A m) (RmLoc A m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Paper: Complete Definition A.4.2.5, p. 514. The element `a/1` of `(A/hᵐA)[1/m!]`. -/
@[expose] def rmLocOf (A : Type) [CommRing A] [Algebra S A] (m : ℕ) : Rm A m →ₐ[S] RmLoc A m :=
  IsScalarTower.toAlgHom S (Rm A m) (RmLoc A m)

/-- Paper: Complete Definition A.4.2.5, p. 514. `m!` is invertible in `(A/hᵐA)[1/m!]`. -/
theorem isUnit_factorial_rmLoc (A : Type) [CommRing A] [Algebra S A] (m : ℕ) :
    IsUnit ((m.factorial : ℕ) : RmLoc A m) := by
  have h0 : IsUnit (algebraMap (Rm A m) (RmLoc A m) ((m.factorial : ℕ) : Rm A m)) :=
    IsLocalization.Away.algebraMap_isUnit ((m.factorial : ℕ) : Rm A m)
  simpa only [map_natCast] using h0

/-- Paper: Complete Definition A.4.2.5, p. 514. The image of `m!` under `A/hᵐA → B/hᵐB → (B/hᵐB)[1/m!]` is
a unit. -/
theorem rmLocMap_isUnit (f : A →ₐ[S] B) (m : ℕ) :
    IsUnit (((algebraMap (Rm B m) (RmLoc B m)).comp (rmMap f m).toRingHom)
      ((m.factorial : ℕ) : Rm A m)) := by
  rw [map_natCast]
  exact isUnit_factorial_rmLoc B m

/-- Paper: Complete Definition A.4.2.5, p. 514. The map `(A/hᵐA)[1/m!] → (B/hᵐB)[1/m!]` induced by `f`. -/
@[expose] def rmLocMap (f : A →ₐ[S] B) (m : ℕ) : RmLoc A m →+* RmLoc B m :=
  IsLocalization.Away.lift ((m.factorial : ℕ) : Rm A m) (rmLocMap_isUnit f m)

/-- Paper: Complete Definition A.4.2.5, p. 514. `rmLocMap` extends `rmMap`. -/
theorem rmLocMap_of (f : A →ₐ[S] B) (m : ℕ) (a : Rm A m) :
    rmLocMap f m (rmLocOf A m a) = rmLocOf B m (rmMap f m a) :=
  IsLocalization.lift_eq _ a

end Precision

/-! ### Definition 4.2.5: the Taylor operators -/

section Taylor

/-- Paper: Complete Definition A.4.2.5, p. 514, display (A.4.2.6). The finite Taylor operator
`T = Σ_{a=0}^{m−1} hᵃ xᵃ/(a+1)! ∂ᵃ` attached to a coordinate `x` and a derivative `∂` on a
coefficient algebra `A`.
Deviation: `1/(a+1)!` is `Ring.inverse ((a+1)!)`; it is a genuine inverse on the algebras
`(R/hᵐR)[1/m!]` used here (`taylor_factorial_isUnit`). -/
@[expose] def taylor (A : Type) [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A) (m : ℕ) :
    A →ₗ[S] A :=
  ∑ a ∈ Finset.range m,
    (Ring.inverse (((a + 1).factorial : ℕ) : A) * algebraMap S A h ^ a * x ^ a) • D ^ a

/-- Paper: Complete Definition A.4.2.5, p. 514. The factorials `(a + 1)!`, `a < m`, of (A.4.2.6) divide `m!` and
are therefore invertible on `(A/hᵐA)[1/m!]`, so `Ring.inverse` in `taylor` is a genuine inverse
there. -/
theorem taylor_factorial_isUnit (A : Type) [CommRing A] [Algebra S A] (m a : ℕ) (ha : a < m) :
    IsUnit (((a + 1).factorial : ℕ) : RmLoc A m) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_of_lt ha)
  have hu := isUnit_factorial_rmLoc A m
  rw [hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- Paper: Complete Lemma A.4.2.12, p. 517, display (A.4.2.19) (expansion of the inverse). The inverse Taylor
operator `T⁻¹ = Σ_{k=0}^{m−1} (1 − T)ᵏ`, a finite sum since `T − 1` is nilpotent modulo
`hᵐ`. -/
@[expose] def taylorInv (A : Type) [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A) (m : ℕ) :
    A →ₗ[S] A :=
  ∑ k ∈ Finset.range m, (1 - taylor A x D m) ^ k

section Sec4hHelpers

private theorem sec4h_one_sub_taylor (A : Type) [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A)
    (m : ℕ) (hm : 0 < m) : ∃ U : A →ₗ[S] A, 1 - taylor A x D m = h • U := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨-∑ a ∈ Finset.range n,
    (Ring.inverse (((a + 1 + 1).factorial : ℕ) : A) * algebraMap S A h ^ a * x ^ (a + 1)) •
      D ^ (a + 1), ?_⟩
  rw [taylor, Finset.sum_range_succ', smul_neg, Finset.smul_sum]
  have h0 : (Ring.inverse (((0 + 1).factorial : ℕ) : A) * algebraMap S A h ^ 0 * x ^ 0) • D ^ 0
      = (1 : A →ₗ[S] A) := by
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one, pow_zero, mul_one,
      one_smul]
  rw [h0, sub_add_cancel_right]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [← smul_assoc]
  congr 1
  rw [Algebra.smul_def, pow_succ (algebraMap S A h) a]
  ring

private theorem sec4h_taylor_inv (A : Type) [CommRing A] [Algebra S A] (x : A) (D : A →ₗ[S] A)
    (m : ℕ) (hm : algebraMap S A (h ^ m) = 0) :
    taylor A x D m ∘ₗ taylorInv A x D m = LinearMap.id ∧
      taylorInv A x D m ∘ₗ taylor A x D m = LinearMap.id := by
  have hN : (1 - taylor A x D m) ^ m = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · have : Subsingleton A := by
        refine subsingleton_of_zero_eq_one ?_
        rw [← hm, pow_zero, map_one]
      exact Subsingleton.elim _ _
    · obtain ⟨U, hU⟩ := sec4h_one_sub_taylor A x D m hpos
      rw [hU, smul_pow]
      ext z
      rw [LinearMap.smul_apply, Algebra.smul_def, hm, zero_mul, LinearMap.zero_apply]
  have hT : taylor A x D m = 1 - (1 - taylor A x D m) := (sub_sub_cancel _ _).symm
  constructor
  · change taylor A x D m * taylorInv A x D m = 1
    rw [taylorInv]
    nth_rewrite 1 [hT]
    rw [mul_neg_geom_sum, hN, sub_zero]
  · change taylorInv A x D m * taylor A x D m = 1
    rw [taylorInv]
    nth_rewrite 2 [hT]
    rw [geom_sum_mul_neg, hN, sub_zero]

private theorem sec4h_hpow_rmLoc (R : Type) [CommRing R] [Algebra S R] (m : ℕ) :
    algebraMap S (RmLoc R m) (h ^ m) = 0 := by
  rw [IsScalarTower.algebraMap_apply S (Rm R m) (RmLoc R m)]
  have h0 : algebraMap S (Rm R m) (h ^ m) = 0 := by
    change Ideal.Quotient.mk (hIdeal R ^ m) (algebraMap S R (h ^ m)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) m
  rw [h0, map_zero]

/-! Commutation helpers. -/

private theorem sec4h_deriv_inverse_natCast {A : Type} [CommRing A] [Algebra S A]
    (D : Derivation S A A) (n : ℕ) : D (Ring.inverse (n : A)) = 0 := by
  by_cases hn : IsUnit (n : A)
  · have h1 : Ring.inverse (n : A) * (n : A) = 1 := Ring.inverse_mul_cancel _ hn
    rw [D.leibniz_of_mul_eq_one h1, D.map_natCast, smul_zero]
  · rw [Ring.inverse_non_unit _ hn, map_zero]

private theorem sec4h_coeff_const {A : Type} [CommRing A] [Algebra S A] (D : Derivation S A A) (x : A)
    (hx : D x = 0) (a : ℕ) :
    D (Ring.inverse (((a + 1).factorial : ℕ) : A) * algebraMap S A h ^ a * x ^ a) = 0 := by
  rw [D.leibniz, D.leibniz, D.leibniz_pow, D.leibniz_pow, hx, D.map_algebraMap,
    sec4h_deriv_inverse_natCast]
  simp only [smul_zero, add_zero]

private theorem sec4h_commute_mulLeft {A : Type} [CommRing A] [Algebra S A] (D : Derivation S A A)
    (c : A) (hc : D c = 0) : Commute (D : A →ₗ[S] A) (LinearMap.mulLeft S c) := by
  refine LinearMap.ext fun z ↦ ?_
  change D (c * z) = c * D z
  rw [D.leibniz, hc, smul_zero, add_zero, smul_eq_mul]

private theorem sec4h_taylor_commute {A : Type} [CommRing A] [Algebra S A] (x y : A)
    (D E : Derivation S A A) (hDE : Commute (D : A →ₗ[S] A) (E : A →ₗ[S] A))
    (hDy : D y = 0) (hEx : E x = 0) (m : ℕ) :
    Commute (taylor A x (D : A →ₗ[S] A) m) (taylor A y (E : A →ₗ[S] A) m) := by
  rw [taylor, taylor]
  refine Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦ ?_
  have hs : ∀ (c : A) (F : A →ₗ[S] A), c • F = LinearMap.mulLeft S c * F := fun _ _ ↦ rfl
  rw [hs, hs]
  have h1 := sec4h_commute_mulLeft D _ (sec4h_coeff_const D y hDy b)
  have h2 := sec4h_commute_mulLeft E _ (sec4h_coeff_const E x hEx a)
  have h3 : ∀ c c' : A, Commute (LinearMap.mulLeft S c) (LinearMap.mulLeft S c') :=
    fun c c' ↦ LinearMap.ext fun z ↦ mul_left_comm c c' z
  exact ((h3 _ _).mul_right (h2.symm.pow_right b)).mul_left
    ((h1.pow_left a).mul_right (hDE.pow_pow a b))

/-! Dual-number helpers. -/

private theorem sec4h_dual_lift {P R B : Type} [CommRing P] [CommRing R] [CommRing B] [Algebra S P]
    [Algebra S R] [Algebra S B] (ι : P →ₐ[S] R) (hι : ι.toRingHom.Etale) (f : R →ₐ[S] B)
    (φ0 : P →ₐ[S] TrivSqZeroExt B B) (h0 : ∀ p, (φ0 p).fst = f (ι p)) :
    ∃ φ : R →ₐ[S] TrivSqZeroExt B B, (∀ r, (φ r).fst = f r) ∧ ∀ p, φ (ι p) = φ0 p := by
  let algPR : Algebra P R := ι.toRingHom.toAlgebra
  have hE : Algebra.Etale P R := hι
  let algPB : Algebra P B := (f.toRingHom.comp ι.toRingHom).toAlgebra
  let algPE : Algebra P (TrivSqZeroExt B B) := φ0.toRingHom.toAlgebra
  let π : TrivSqZeroExt B B →ₐ[P] B :=
    { (TrivSqZeroExt.fstHom S B B).toRingHom with commutes' := fun p ↦ h0 p }
  let fP : R →ₐ[P] B := { f.toRingHom with commutes' := fun p ↦ rfl }
  have hπ : Function.Surjective π := fun b ↦ ⟨TrivSqZeroExt.inl b, rfl⟩
  have hker : IsNilpotent (RingHom.ker (π : TrivSqZeroExt B B →+* B)) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq B B⟩
  have hψ := Algebra.FormallySmooth.liftOfSurjective_apply fP π hπ hker
  refine ⟨{ (Algebra.FormallySmooth.liftOfSurjective fP π hπ hker).toRingHom with
    commutes' := fun s ↦ ?_ }, hψ, fun p ↦ (Algebra.FormallySmooth.liftOfSurjective fP π hπ hker).commutes p⟩
  have h1 : algebraMap S R s = algebraMap P R (algebraMap S P s) := (ι.commutes s).symm
  have h2 := (Algebra.FormallySmooth.liftOfSurjective fP π hπ hker).commutes (algebraMap S P s)
  change Algebra.FormallySmooth.liftOfSurjective fP π hπ hker (algebraMap S R s) = _
  rw [h1, h2]
  exact φ0.commutes s

private theorem sec4h_dual_unique {P R B : Type} [CommRing P] [CommRing R] [CommRing B] [Algebra S B]
    (ι : P →+* R) (hι : ι.Etale) (φ φ' : R →+* TrivSqZeroExt B B)
    (hfst : ∀ r, (φ r).fst = (φ' r).fst) (hι' : ∀ p, φ (ι p) = φ' (ι p)) : φ = φ' := by
  let algPR : Algebra P R := ι.toAlgebra
  have hE : Algebra.Etale P R := hι
  let algPE : Algebra P (TrivSqZeroExt B B) := (φ.comp ι).toAlgebra
  let g₁ : R →ₐ[P] TrivSqZeroExt B B := { φ with commutes' := fun p ↦ rfl }
  let g₂ : R →ₐ[P] TrivSqZeroExt B B := { φ' with commutes' := fun p ↦ (hι' p).symm }
  have hker : IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom S B B).toRingHom) :=
    ⟨2, TrivSqZeroExt.kerIdeal_sq B B⟩
  have hg := Algebra.FormallyUnramified.ext' (TrivSqZeroExt.fstHom S B B).toRingHom hker g₁ g₂ hfst
  exact RingHom.ext fun r ↦ AlgHom.congr_fun hg r

private theorem sec4h_dual_extend (R : Type) [CommRing R] [Algebra S R] (m : ℕ)
    (φ : R →ₐ[S] TrivSqZeroExt (RmLoc R m) (RmLoc R m))
    (hφ : ∀ r, (φ r).fst = rmLocOf R m (rmMk R m r)) :
    ∃ Φ : RmLoc R m →+* TrivSqZeroExt (RmLoc R m) (RmLoc R m),
      (∀ b, (Φ b).fst = b) ∧ ∀ r, Φ (rmLocOf R m (rmMk R m r)) = φ r := by
  have hk : ∀ a ∈ hIdeal R ^ m, φ.toRingHom a = 0 := by
    intro a ha
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    change φ (c * algebraMap S R h ^ m) = 0
    rw [map_mul, ← map_pow, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl', sec4h_hpow_rmLoc,
      TrivSqZeroExt.inl_zero, mul_zero]
  obtain ⟨φ1, hφ1⟩ : ∃ φ1 : Rm R m →+* TrivSqZeroExt (RmLoc R m) (RmLoc R m),
      ∀ r, φ1 (rmMk R m r) = φ r :=
    ⟨Ideal.Quotient.lift (hIdeal R ^ m) φ.toRingHom hk, fun r ↦ rfl⟩
  have hu : IsUnit (φ1 ((m.factorial : ℕ) : Rm R m)) := by
    rw [map_natCast, TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_natCast]
    exact isUnit_factorial_rmLoc R m
  have hΦ : ∀ r, IsLocalization.Away.lift ((m.factorial : ℕ) : Rm R m) hu
      (rmLocOf R m (rmMk R m r)) = φ r :=
    fun r ↦ (IsLocalization.lift_eq _ _).trans (hφ1 r)
  refine ⟨IsLocalization.Away.lift ((m.factorial : ℕ) : Rm R m) hu, fun b ↦ ?_, hΦ⟩
  have hid : (TrivSqZeroExt.fstHom S (RmLoc R m) (RmLoc R m)).toRingHom.comp
      (IsLocalization.Away.lift ((m.factorial : ℕ) : Rm R m) hu) = RingHom.id (RmLoc R m) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((m.factorial : ℕ) : Rm R m))
    apply Ideal.Quotient.ringHom_ext
    ext r
    exact (congrArg TrivSqZeroExt.fst (hΦ r)).trans (hφ r)
  exact RingHom.congr_fun hid b

private theorem sec4h_dual_of_derivation {B : Type} [CommRing B] [Algebra S B] (D : Derivation S B B) :
    ∃ Φ : B →+* TrivSqZeroExt B B, ∀ b, Φ b = TrivSqZeroExt.inl b + TrivSqZeroExt.inr (D b) := by
  refine ⟨{
    toFun := fun b ↦ TrivSqZeroExt.inl b + TrivSqZeroExt.inr (D b)
    map_one' := ?_
    map_mul' := fun a b ↦ ?_
    map_zero' := ?_
    map_add' := fun a b ↦ ?_ }, fun _ ↦ rfl⟩
  · rw [D.map_one_eq_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
  · refine TrivSqZeroExt.ext ?_ ?_
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.fst_mul]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, D.leibniz, op_smul_eq_smul]
  · rw [map_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_zero]
  · rw [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel

private theorem sec4h_dual_map {C B : Type} [CommRing C] [CommRing B] [Algebra S C] [Algebra S B]
    (f : C →ₐ[S] B) : ∃ μ : TrivSqZeroExt C C →ₐ[S] TrivSqZeroExt B B,
      ∀ w, (μ w).fst = f w.fst ∧ (μ w).snd = f w.snd := by
  refine ⟨{
    toFun := fun w ↦ TrivSqZeroExt.inl (f w.fst) + TrivSqZeroExt.inr (f w.snd)
    map_one' := ?_
    map_mul' := fun a b ↦ ?_
    map_zero' := ?_
    map_add' := fun a b ↦ ?_
    commutes' := fun s ↦ ?_ }, fun w ↦ ⟨?_, ?_⟩⟩
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [mul_comm]
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
  · simp
  · simp

end Sec4hHelpers

variable {R : Type} [CommRing R] [Algebra S R] {d : ℕ} (g : Chart S R d) (m : ℕ)

/-- Paper: Complete Definition A.4.2.5, p. 514. The étale coordinate `x_i` in `(R/hᵐR)[1/m!]`. -/
@[expose] def coordLoc (i : Fin d) : RmLoc R m := rmLocOf R m (rmMk R m (g.map (MvPolynomial.X i)))

section Sec4hPartial

private theorem sec4h_partial_exists (i : Fin d) : ∃ D : Derivation S (RmLoc R m) (RmLoc R m),
      (∀ j, D (coordLoc g m j) = if j = i then 1 else 0) ∧
        ∀ y : Rm R m, ∃ y' : Rm R m, D (rmLocOf R m y) = rmLocOf R m y' := by
  have h0 : ∀ p, ((MvPolynomial.aeval fun j ↦
        (TrivSqZeroExt.inl (rmMk R m (g.map (MvPolynomial.X j))) +
          TrivSqZeroExt.inr (if j = i then 1 else 0) :
            TrivSqZeroExt (Rm R m) (Rm R m))) p).fst = rmMk R m (g.map p) := by
    have hc : (TrivSqZeroExt.fstHom S (Rm R m) (Rm R m)).comp
        (MvPolynomial.aeval fun j ↦ (TrivSqZeroExt.inl (rmMk R m (g.map (MvPolynomial.X j))) +
          TrivSqZeroExt.inr (if j = i then 1 else 0) :
            TrivSqZeroExt (Rm R m) (Rm R m))) = (rmMk R m).comp g.map := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, TrivSqZeroExt.fstHom_apply,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      rfl
    exact fun p ↦ AlgHom.congr_fun hc p
  obtain ⟨φC, hφC1, hφC2⟩ := sec4h_dual_lift g.map g.etale _ _ h0
  obtain ⟨μ, hμ⟩ := sec4h_dual_map (rmLocOf R m)
  obtain ⟨Φ, hΦ1, hΦ2⟩ := sec4h_dual_extend R m (μ.comp φC)
    (fun r ↦ by rw [AlgHom.comp_apply, (hμ _).1, hφC1])
  have hs : ∀ s : S, (Φ (algebraMap S (RmLoc R m) s)).snd = 0 := by
    intro s
    have h1 : algebraMap S (RmLoc R m) s = rmLocOf R m (rmMk R m (algebraMap S R s)) := by
      rw [AlgHom.commutes, AlgHom.commutes]
    rw [h1, hΦ2, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_inl]
  have hmul : ∀ a b : RmLoc R m, (Φ (a * b)).snd = a • (Φ b).snd + b • (Φ a).snd := by
    intro a b
    rw [map_mul, TrivSqZeroExt.snd_mul, hΦ1, hΦ1, op_smul_eq_smul]
  refine ⟨Derivation.mk' {
    toFun := fun b ↦ (Φ b).snd
    map_add' := fun a b ↦ ?_
    map_smul' := fun s b ↦ ?_ } hmul, fun j ↦ ?_, fun y ↦ ?_⟩
  · rw [map_add, TrivSqZeroExt.snd_add]
  · change (Φ (s • b)).snd = s • (Φ b).snd
    rw [Algebra.smul_def s b, hmul, hs, smul_zero, add_zero, smul_eq_mul, ← Algebra.smul_def]
  · change (Φ (rmLocOf R m (rmMk R m (g.map (MvPolynomial.X j))))).snd = _
    rw [hΦ2, AlgHom.comp_apply, (hμ _).2, hφC2, MvPolynomial.aeval_X, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    split_ifs
    · exact map_one _
    · exact map_zero _
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective S (hIdeal R ^ m) y
    refine ⟨(φC r).snd, ?_⟩
    change (Φ (rmLocOf R m (rmMk R m r))).snd = _
    rw [hΦ2, AlgHom.comp_apply, (hμ _).2]

private theorem sec4h_partial_unique (D D' : Derivation S (RmLoc R m) (RmLoc R m))
    (hD : ∀ j, D (coordLoc g m j) = D' (coordLoc g m j)) : D = D' := by
  obtain ⟨Φ, hΦ⟩ := sec4h_dual_of_derivation D
  obtain ⟨Φ', hΦ'⟩ := sec4h_dual_of_derivation D'
  have hR : Φ.comp ((algebraMap (Rm R m) (RmLoc R m)).comp (Ideal.Quotient.mk (hIdeal R ^ m))) =
      Φ'.comp ((algebraMap (Rm R m) (RmLoc R m)).comp (Ideal.Quotient.mk (hIdeal R ^ m))) := by
    refine sec4h_dual_unique g.map.toRingHom g.etale _ _ (fun r ↦ ?_) (fun p ↦ ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hΦ, hΦ']
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]
    · have hP : (Φ.comp ((algebraMap (Rm R m) (RmLoc R m)).comp
          (Ideal.Quotient.mk (hIdeal R ^ m)))).comp g.map.toRingHom =
          (Φ'.comp ((algebraMap (Rm R m) (RmLoc R m)).comp
          (Ideal.Quotient.mk (hIdeal R ^ m)))).comp g.map.toRingHom := by
        refine MvPolynomial.ringHom_ext (fun s ↦ ?_) (fun j ↦ ?_)
        · have h1 : (algebraMap (Rm R m) (RmLoc R m)) (Ideal.Quotient.mk (hIdeal R ^ m)
              (g.map (MvPolynomial.C s))) = algebraMap S (RmLoc R m) s := by
            rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
            rfl
          change Φ ((algebraMap (Rm R m) (RmLoc R m)) (Ideal.Quotient.mk (hIdeal R ^ m)
              (g.map (MvPolynomial.C s)))) = Φ' ((algebraMap (Rm R m) (RmLoc R m))
              (Ideal.Quotient.mk (hIdeal R ^ m) (g.map (MvPolynomial.C s))))
          rw [h1, hΦ, hΦ', D.map_algebraMap, D'.map_algebraMap]
        · change Φ (coordLoc g m j) = Φ' (coordLoc g m j)
          rw [hΦ, hΦ', hD]
      exact RingHom.congr_fun hP p
  have hB : Φ = Φ' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((m.factorial : ℕ) : Rm R m))
    apply Ideal.Quotient.ringHom_ext
    exact hR
  refine Derivation.ext fun b ↦ ?_
  have h1 := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hB b)
  rw [hΦ, hΦ'] at h1
  simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    using h1

end Sec4hPartial

/-- Paper: Complete Definition A.4.2.5, p. 514. The usual partial derivative `∂_i`, extended by formal
étaleness: the unique `S`-derivation of `(R/hᵐR)[1/m!]` with `∂_i(x_j) = δ_{ij}`. -/
theorem exists_ordPartialLoc (i : Fin d) :
    ∃! D : Derivation S (RmLoc R m) (RmLoc R m), ∀ j, D (coordLoc g m j) = if j = i then 1 else 0 := by
  obtain ⟨D, hD, -⟩ := sec4h_partial_exists g m i
  exact ⟨D, hD, fun D' hD' ↦ sec4h_partial_unique g m D' D fun j ↦ (hD' j).trans (hD j).symm⟩

/-- Paper: Complete Definition A.4.2.5, p. 514. The ordinary partial derivative `∂_i` in the étale
coordinates. -/
def ordPartialLoc (i : Fin d) : Derivation S (RmLoc R m) (RmLoc R m) :=
  (exists_ordPartialLoc g m i).exists.choose

/-- Paper: Complete Definition A.4.2.5, p. 514. `∂_i(x_j) = δ_{ij}`. -/
theorem ordPartialLoc_coord (i j : Fin d) :
    ordPartialLoc g m i (coordLoc g m j) = if j = i then 1 else 0 :=
  (exists_ordPartialLoc g m i).exists.choose_spec j

section Sec4hCommute

private theorem sec4h_ordPartial_commute (i j : Fin d) :
    Commute (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m)
      (ordPartialLoc g m j : RmLoc R m →ₗ[S] RmLoc R m) := by
  have hc : ∀ (D : Derivation S (RmLoc R m) (RmLoc R m)) (k l : Fin d),
      D (if k = l then (1 : RmLoc R m) else 0) = 0 := by
    intro D k l
    split_ifs
    · exact D.map_one_eq_zero
    · exact map_zero D
  have hE : ordPartialLoc g m i + ⁅ordPartialLoc g m i, ordPartialLoc g m j⁆ =
      ordPartialLoc g m i := by
    refine (exists_ordPartialLoc g m i).unique (fun k ↦ ?_) (ordPartialLoc_coord g m i)
    rw [add_apply, Derivation.commutator_apply, ordPartialLoc_coord,
      ordPartialLoc_coord, hc, hc, sub_zero, add_zero]
  refine LinearMap.ext fun z ↦ ?_
  have h1 := congrArg (fun D : Derivation S (RmLoc R m) (RmLoc R m) ↦ D z) hE
  simp only [add_apply, Derivation.commutator_apply, add_eq_left] at h1
  exact sub_eq_zero.mp h1

end Sec4hCommute

/-- Paper: Complete Definition A.4.2.5, p. 514, display (A.4.2.6). The Taylor operator `T_i` of the étale
coordinate `x_i` at precision `hᵐ`. -/
@[expose] def taylorChart (i : Fin d) : RmLoc R m →ₗ[S] RmLoc R m :=
  taylor (RmLoc R m) (coordLoc g m i) (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) m

/-- Paper: Complete Lemma A.4.2.12, p. 517, display (A.4.2.19). The inverse Taylor operator `T_i⁻¹`. -/
@[expose] def taylorChartInv (i : Fin d) : RmLoc R m →ₗ[S] RmLoc R m :=
  taylorInv (RmLoc R m) (coordLoc g m i) (ordPartialLoc g m i : RmLoc R m →ₗ[S] RmLoc R m) m

/-- Paper: Complete Definition A.4.2.5, p. 514, display (A.4.2.6). `T_I = ∏_{i ∈ I} T_i` for an increasing
list of exterior indices `I`. -/
@[expose] def taylorSet {r : ℕ} (I : Fin r ↪o Fin d) : RmLoc R m →ₗ[S] RmLoc R m :=
  (List.ofFn fun k ↦ taylorChart g m (I k)).prod

/-- Paper: Complete Lemma A.4.2.9, p. 514. `T_I⁻¹ = ∏_{i ∈ I} T_i⁻¹`. -/
@[expose] def taylorSetInv {r : ℕ} (I : Fin r ↪o Fin d) : RmLoc R m →ₗ[S] RmLoc R m :=
  (List.ofFn fun k ↦ taylorChartInv g m (I k)).prod

/-- Paper: Complete Lemma A.4.2.6, p. 514. `T_i⁻¹` is a two-sided inverse of `T_i` (since `T_i − 1` is
nilpotent modulo `hᵐ`). -/
theorem taylorChart_inv (i : Fin d) :
    taylorChart g m i ∘ₗ taylorChartInv g m i = LinearMap.id ∧
      taylorChartInv g m i ∘ₗ taylorChart g m i = LinearMap.id :=
  sec4h_taylor_inv _ _ _ m (sec4h_hpow_rmLoc R m)

/-- Paper: Complete Lemma A.4.2.6, p. 514. The coordinate Taylor operators commute pairwise (the partial
derivatives commute and `∂_j x_i = 0` for `i ≠ j`), so `T_I` does not depend on the order of the
factors. -/
theorem taylorChart_commute (i j : Fin d) :
    taylorChart g m i ∘ₗ taylorChart g m j = taylorChart g m j ∘ₗ taylorChart g m i := by
  by_cases hij : i = j
  · rw [hij]
  · exact (sec4h_taylor_commute (coordLoc g m i) (coordLoc g m j) (ordPartialLoc g m i)
      (ordPartialLoc g m j) (sec4h_ordPartial_commute g m i j)
      ((ordPartialLoc_coord g m i j).trans (ite_eq_right (Ne.symm hij)))
      ((ordPartialLoc_coord g m j i).trans (ite_eq_right hij)) m).eq

section Sec4hWitness

private theorem sec4h_witness_hom : ∃ Ψ : RmLoc P[1] 2 →+* ZMod 9,
    Ψ (algebraMap S (RmLoc P[1] 2) h) = 3 ∧ Ψ (coordLoc (Graph.identityChart 1) 2 0) = 1 := by
  let ψS : S →+* ZMod 9 := Polynomial.eval₂RingHom (Int.castRingHom (ZMod 9)) 4
  let ψ : P[1] →+* ZMod 9 := MvPolynomial.eval₂Hom ψS fun _ ↦ 1
  have hψh : ψ (algebraMap S P[1] h) = 3 := by
    rw [MvPolynomial.algebraMap_eq]
    change MvPolynomial.eval₂ ψS (fun _ ↦ 1) (MvPolynomial.C h) = 3
    rw [MvPolynomial.eval₂_C]
    change Polynomial.eval₂ (Int.castRingHom (ZMod 9)) 4 (Polynomial.X - 1) = 3
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]
    decide
  have hk : ∀ a ∈ hIdeal P[1] ^ 2, ψ a = 0 := by
    intro a ha
    rw [hIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [map_mul, map_pow, hψh]
    have h9 : (3 : ZMod 9) ^ 2 = 0 := by decide
    rw [h9, mul_zero]
  obtain ⟨ψ1, hψ1⟩ : ∃ ψ1 : Rm P[1] 2 →+* ZMod 9, ∀ r, ψ1 (rmMk P[1] 2 r) = ψ r :=
    ⟨Ideal.Quotient.lift (hIdeal P[1] ^ 2) ψ hk, fun r ↦ rfl⟩
  have hu : IsUnit (ψ1 (((2 : ℕ).factorial : ℕ) : Rm P[1] 2)) := by
    rw [map_natCast]
    exact IsUnit.of_mul_eq_one 5 (by decide)
  refine ⟨IsLocalization.Away.lift (((2 : ℕ).factorial : ℕ) : Rm P[1] 2) hu, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply S (Rm P[1] 2) (RmLoc P[1] 2)]
    exact (IsLocalization.lift_eq _ _).trans ((hψ1 _).trans hψh)
  · refine (IsLocalization.lift_eq _ _).trans ((hψ1 _).trans ?_)
    change ψ ((Graph.identityChart 1).map (MvPolynomial.X 0)) = 1
    rw [Graph.identityChart_map]
    change MvPolynomial.eval₂ ψS (fun _ ↦ 1) (MvPolynomial.X 0) = 1
    rw [MvPolynomial.eval₂_X]

end Sec4hWitness

/-- Paper: Complete Definition A.4.2.5, p. 514. Non-vacuity: on the polynomial line at precision `h²` the
Taylor operator is not the identity (its first-order term `(h/2) x ∂` is nonzero). -/
theorem taylorChart_witness : taylorChart (Graph.identityChart 1) 2 0 ≠ LinearMap.id := by
  intro hT
  obtain ⟨Ψ, hΨh, hΨx⟩ := sec4h_witness_hom
  have h1 := LinearMap.congr_fun hT (coordLoc (Graph.identityChart 1) 2 0)
  rw [taylorChart, taylor, Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_one, one_apply_eq_self,
    Derivation.coeFn_coe, ordPartialLoc_coord, ↓reduceIte, zero_add, Nat.factorial_one,
    Nat.cast_one, Ring.inverse_one, mul_one, one_smul, smul_eq_mul, LinearMap.id_apply,
    add_eq_left] at h1
  have hu := Ring.inverse_mul_cancel _ (taylor_factorial_isUnit P[1] 2 1 (by norm_num))
  have h2 := congrArg Ψ h1
  have h3 := congrArg Ψ hu
  rw [map_mul, map_mul, hΨh, hΨx, map_zero] at h2
  rw [map_mul, map_natCast, map_one] at h3
  revert h2 h3
  generalize Ψ (Ring.inverse (((1 + 1).factorial : ℕ) : RmLoc P[1] 2)) = u
  revert u
  decide

/-- Paper: Complete Lemma A.4.2.12, p. 517, display (A.4.2.19). The uniform Taylor denominator
`c₁ = 1`, `c_m = (m!)^{m−1}` (`m ≥ 2`); the single formula `(m!)^{m−1}` covers both cases.
Forward proof: stated here because the evaluations of Lemma 4.2.8 (`Sec4j`) use it. -/
@[expose] def taylorDenom : ℕ := m.factorial ^ (m - 1)

section Sec4hDenom

/-- The subalgebra `(R/hᵐ)[h/m!]` of `(R/hᵐR)[1/m!]`. -/
private def sec4h_etaAlg (R : Type) [CommRing R] [Algebra S R] (m : ℕ) :
    Subalgebra (Rm R m) (RmLoc R m) :=
  Algebra.adjoin (Rm R m)
    {algebraMap S (RmLoc R m) h * Ring.inverse ((m.factorial : ℕ) : RmLoc R m)}

private theorem sec4h_taylor_mem {A : Type} [CommRing A] [Algebra S A] (W : Subring A) (x : A)
    (D : A →ₗ[S] A) (m : ℕ) (hD : ∀ z ∈ W, D z ∈ W)
    (hc : ∀ a < m, Ring.inverse (((a + 1).factorial : ℕ) : A) * algebraMap S A h ^ a * x ^ a ∈ W)
    (z : A) (hz : z ∈ W) : taylor A x D m z ∈ W := by
  have hpow : ∀ (a : ℕ) (z : A), z ∈ W → (D ^ a) z ∈ W := by
    intro a
    induction a with
    | zero => intro z hz; exact hz
    | succ a ih =>
      intro z hz
      rw [pow_succ]
      exact ih (D z) (hD z hz)
  rw [taylor, LinearMap.sum_apply]
  refine sum_mem fun a ha ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact W.mul_mem (hc a (Finset.mem_range.mp ha)) (hpow a z hz)

private theorem sec4h_taylorInv_mem {A : Type} [CommRing A] [Algebra S A] (W : Subring A) (x : A)
    (D : A →ₗ[S] A) (m : ℕ) (hT : ∀ z ∈ W, taylor A x D m z ∈ W)
    (z : A) (hz : z ∈ W) : taylorInv A x D m z ∈ W := by
  have hpow : ∀ (k : ℕ) (z : A), z ∈ W → ((1 - taylor A x D m) ^ k) z ∈ W := by
    intro k
    induction k with
    | zero => intro z hz; exact hz
    | succ k ih =>
      intro z hz
      rw [pow_succ]
      exact ih _ (W.sub_mem hz (hT z hz))
  rw [taylorInv, LinearMap.sum_apply]
  exact sum_mem fun k _ ↦ hpow k z hz

private theorem sec4h_list_prod_mem {A : Type} [CommRing A] [Algebra S A] (W : Subring A)
    (L : List (A →ₗ[S] A)) (hL : ∀ T ∈ L, ∀ z ∈ W, T z ∈ W) (z : A) (hz : z ∈ W) :
    L.prod z ∈ W := by
  induction L with
  | nil => exact hz
  | cons T L ih =>
    rw [List.prod_cons]
    exact hL T List.mem_cons_self _ (ih fun T' hT' ↦ hL T' (List.mem_cons_of_mem _ hT'))

private theorem sec4h_coeff_mem (R : Type) [CommRing R] [Algebra S R] (m : ℕ) (x : RmLoc R m)
    (hx : x ∈ sec4h_etaAlg R m) (a : ℕ) (ha : a < m) :
    Ring.inverse (((a + 1).factorial : ℕ) : RmLoc R m) * algebraMap S (RmLoc R m) h ^ a * x ^ a ∈
      sec4h_etaAlg R m := by
  refine mul_mem ?_ (pow_mem hx a)
  have hH : algebraMap S (RmLoc R m) h ∈ sec4h_etaAlg R m := by
    rw [IsScalarTower.algebraMap_apply S (Rm R m) (RmLoc R m)]
    exact Subalgebra.algebraMap_mem _ _
  cases a with
  | zero =>
    rw [zero_add, Nat.factorial_one, Nat.cast_one, Ring.inverse_one, pow_zero, mul_one]
    exact one_mem _
  | succ a =>
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_of_lt ha)
    have hu := isUnit_factorial_rmLoc R m
    have hn := taylor_factorial_isUnit R m (a + 1) ha
    have hinv : Ring.inverse (((a + 1 + 1).factorial : ℕ) : RmLoc R m) =
        (k : RmLoc R m) * Ring.inverse ((m.factorial : ℕ) : RmLoc R m) := by
      calc Ring.inverse (((a + 1 + 1).factorial : ℕ) : RmLoc R m)
          = Ring.inverse (((a + 1 + 1).factorial : ℕ) : RmLoc R m) *
              (((m.factorial : ℕ) : RmLoc R m) *
                Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
        _ = (Ring.inverse (((a + 1 + 1).factorial : ℕ) : RmLoc R m) *
              (((a + 1 + 1).factorial : ℕ) : RmLoc R m)) *
                ((k : RmLoc R m) * Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) := by
            rw [hk, Nat.cast_mul]
            ring
        _ = (k : RmLoc R m) * Ring.inverse ((m.factorial : ℕ) : RmLoc R m) := by
            rw [Ring.inverse_mul_cancel _ hn, one_mul]
    have hre : (k : RmLoc R m) * Ring.inverse ((m.factorial : ℕ) : RmLoc R m) *
        algebraMap S (RmLoc R m) h ^ (a + 1) = ((k : RmLoc R m) * algebraMap S (RmLoc R m) h ^ a) *
          (algebraMap S (RmLoc R m) h * Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) := by
      ring
    rw [hinv, hre]
    exact mul_mem (mul_mem (natCast_mem _ k) (pow_mem hH a))
      (Algebra.subset_adjoin (Set.mem_singleton _))

private theorem sec4h_denom_mem (R : Type) [CommRing R] [Algebra S R] (m : ℕ) (z : RmLoc R m)
    (hz : z ∈ sec4h_etaAlg R m) :
    ∃ y : Rm R m, (taylorDenom m : RmLoc R m) * z = rmLocOf R m y := by
  have hu : ((m.factorial : ℕ) : RmLoc R m) * Ring.inverse ((m.factorial : ℕ) : RmLoc R m) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_factorial_rmLoc R m)
  have hHm : algebraMap S (RmLoc R m) h ^ m = 0 := by
    rw [← map_pow]
    exact sec4h_hpow_rmLoc R m
  have hH : algebraMap S (RmLoc R m) h =
      algebraMap (Rm R m) (RmLoc R m) (algebraMap S (Rm R m) h) :=
    IsScalarTower.algebraMap_apply S (Rm R m) (RmLoc R m) h
  have hterm : ∀ t, (taylorDenom m : RmLoc R m) *
      (algebraMap S (RmLoc R m) h * Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) ^ t ∈
        (algebraMap (Rm R m) (RmLoc R m)).range := by
    intro t
    rcases lt_or_ge t m with ht | ht
    · have e : (taylorDenom m : RmLoc R m) *
          (algebraMap S (RmLoc R m) h * Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) ^ t =
          ((m.factorial : ℕ) : RmLoc R m) ^ (m - 1 - t) * algebraMap S (RmLoc R m) h ^ t := by
        have hsplit : m - 1 = (m - 1 - t) + t := by omega
        have hone : ((m.factorial : ℕ) : RmLoc R m) * (algebraMap S (RmLoc R m) h *
            Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) = algebraMap S (RmLoc R m) h := by
          rw [mul_left_comm, hu, mul_one]
        rw [taylorDenom, Nat.cast_pow]
        nth_rewrite 1 [hsplit]
        rw [pow_add, mul_assoc, ← mul_pow, hone]
      rw [e, hH]
      exact mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (RingHom.mem_range_self _ _) _)
    · have h0 : (algebraMap S (RmLoc R m) h *
          Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) ^ t = 0 := by
        rw [mul_pow, pow_eq_zero_of_le ht hHm, zero_mul]
      rw [h0, mul_zero]
      exact zero_mem _
  rw [sec4h_etaAlg, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have hmem : (taylorDenom m : RmLoc R m) * Polynomial.aeval (algebraMap S (RmLoc R m) h *
      Ring.inverse ((m.factorial : ℕ) : RmLoc R m)) p ∈
        (algebraMap (Rm R m) (RmLoc R m)).range := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine sum_mem fun t _ ↦ ?_
    rw [Algebra.smul_def, mul_left_comm]
    exact mul_mem (RingHom.mem_range_self _ _) (hterm t)
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy.symm⟩

private theorem sec4h_partial_mem (i : Fin d) (z : RmLoc R m) (hz : z ∈ sec4h_etaAlg R m) :
    ordPartialLoc g m i z ∈ sec4h_etaAlg R m := by
  obtain ⟨D, hD1, hD2⟩ := sec4h_partial_exists g m i
  have hD : ordPartialLoc g m i = D :=
    (exists_ordPartialLoc g m i).unique (ordPartialLoc_coord g m i) hD1
  rw [hD]
  refine Algebra.adjoin_induction (p := fun z _ ↦ D z ∈ sec4h_etaAlg R m) (fun x hx ↦ ?_)
    (fun c ↦ ?_) (fun x y _ _ hx hy ↦ ?_) (fun x y hx' hy' hx hy ↦ ?_) hz
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, D.leibniz, D.map_algebraMap, sec4h_deriv_inverse_natCast, smul_zero, smul_zero,
      add_zero]
    exact zero_mem _
  · obtain ⟨y', hy'⟩ := hD2 c
    change D (rmLocOf R m c) ∈ _
    rw [hy']
    exact Subalgebra.algebraMap_mem _ y'
  · rw [map_add]
    exact add_mem hx hy
  · rw [D.leibniz]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end Sec4hDenom

/-- Paper: Complete Lemma A.4.2.12, p. 517, display (A.4.2.19). `c_m` clears both finite Taylor operators
`T_I` and `T_I⁻¹`, in every exterior degree and every dimension: they carry integral
coefficients `R/hᵐR` to `c_m⁻¹ · (R/hᵐR)` inside `(R/hᵐR)[1/m!]`.
Forward proof: the printed proof is that of Lemma 4.2.11 (`Sec4l`). -/
theorem taylorDenom_clears {r : ℕ} (I : Fin r ↪o Fin d) (x : Rm R m) :
    (∃ y : Rm R m, (taylorDenom m : RmLoc R m) * taylorSet g m I (rmLocOf R m x) = rmLocOf R m y) ∧
      ∃ y : Rm R m, (taylorDenom m : RmLoc R m) * taylorSetInv g m I (rmLocOf R m x) =
        rmLocOf R m y := by
  have hx : rmLocOf R m x ∈ (sec4h_etaAlg R m).toSubring := Subalgebra.algebraMap_mem _ x
  have hT : ∀ (i : Fin d) (z : RmLoc R m), z ∈ (sec4h_etaAlg R m).toSubring →
      taylorChart g m i z ∈ (sec4h_etaAlg R m).toSubring := fun i z hz ↦
    sec4h_taylor_mem _ _ _ m (fun z hz ↦ sec4h_partial_mem g m i z hz)
      (fun a ha ↦ sec4h_coeff_mem R m (coordLoc g m i) (Subalgebra.algebraMap_mem _ _) a ha) z hz
  have hTi : ∀ (i : Fin d) (z : RmLoc R m), z ∈ (sec4h_etaAlg R m).toSubring →
      taylorChartInv g m i z ∈ (sec4h_etaAlg R m).toSubring := fun i z hz ↦
    sec4h_taylorInv_mem _ _ _ m (hT i) z hz
  constructor
  · refine sec4h_denom_mem R m _ (sec4h_list_prod_mem _ _ (fun T hT' z hz ↦ ?_) _ hx)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hT'
    exact hT _ z hz
  · refine sec4h_denom_mem R m _ (sec4h_list_prod_mem _ _ (fun T hT' z hz ↦ ?_) _ hx)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hT'
    exact hTi _ z hz

/-- Paper: Complete Lemma A.4.2.12, p. 517. Non-vacuity of the denominator: `c₃ = 36`, and `c_m ≥ 1`. -/
theorem taylorDenom_witness : taylorDenom 3 = 36 ∧ ∀ m, 0 < taylorDenom m :=
  ⟨by decide, fun m ↦ Nat.pow_pos (Nat.factorial_pos m)⟩

end Taylor

end Masullo.ADI.AffineDiagram
