module

public import Masullo.AppendixA.Primewise.BaseAndGraphs
public import Masullo.PartI.Chapter1.Envelopes.FractionAlgebras
import Masullo.AppendixA.Primewise.Envelope_Imports

/-! Complete, Appendix A.

ADI v1, §4.1, p. 40: Definition 4.1.4.

The coefficient envelope at `p`. The algebra `E^alg(P, I)` reuses the actual fractional
subalgebra `Masullo.ADII.Ambient.Ef` of ADII Proposition 2.2.1, formed for the toric
λ-structure on `S_(p)[x]`; its rectangular quotients `E^{a,m}` and the completions `E_{p,m}`,
`E_p` are limits of `Masullo.System` towers. -/

public section
noncomputable section
namespace Masullo.ADI.Primewise

open Masullo.ADII (h qInt)
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ

local instance instPrimeFactSec4b (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-! ### Definition 4.1.4: the coefficient envelope at `p` -/

section Envelope

variable (p : Nat.Primes)
local notation "Pₚ[" e "]" => MvPolynomial (Fin e) (Sp p)

section ToricHelpers

/-! The toric special λ-structure over a special torsion-free λ-base, adapted from ADII §2.1 and
ADIV §2.2 (where the corresponding helpers are private). -/

open MvPolynomial PreLambdaStructure

open MvPolynomial PreLambdaStructure

-- Newton's recurrence determines each λ-coordinate on an additively torsion-free ring.
private theorem toricAdamsCoordinates {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {a b : ℕ → A}
    (h : ∀ n, n ≠ 0 → aeval a (lambdaAdamsPoly n) = aeval b (lambdaAdamsPoly n)) :
    a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hn := h (k + 1) (Nat.succ_ne_zero k)
    rw [lambdaAdamsPoly_eq_sum, map_add, map_add, map_sum, map_sum] at hn
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
      Nat.add_sub_cancel] at hn
    have hs : ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * a (i - 1) * aeval a (lambdaAdamsPoly (k + 1 - i)) =
        ∑ i ∈ Finset.Ico 1 (k + 1),
        (-1 : A) ^ (i + 1) * b (i - 1) * aeval b (lambdaAdamsPoly (k + 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      rw [ih (i - 1) (by omega), h (k + 1 - i) (by omega)]
    rw [hs, add_right_inj, mul_assoc, mul_assoc] at hn
    have hunit : IsUnit ((-1 : A) ^ (k + 1 + 1)) := isUnit_one.neg.pow _
    exact eq_of_nsmul_eq_nsmul_of_addCommute (Nat.succ_ne_zero k) (AddCommute.all _ _)
      (by simpa only [nsmul_eq_mul] using hunit.mul_left_cancel hn)

private theorem toricIterationZeroOrder (j : ℕ) :
    lambdaIterationPoly (j + 1) 0 = if j = 0 then 1 else 0 := by
  symm
  apply eq_lambdaIterationPoly
  intro B _ s
  rw [Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero]
  cases j with
  | zero => simp only [ite_true, map_one, Nat.zero_add, Multiset.esymm_one, Multiset.sum_singleton]
  | succ j =>
    have hp : ({(1 : B)} : Multiset B).powersetCard (j + 1 + 1) = 0 :=
      Multiset.powersetCard_eq_empty _ (by simp only [Multiset.card_singleton]; omega)
    simp only [Nat.succ_ne_zero, ite_false, map_zero, Multiset.esymm, hp,
      Multiset.map_zero, Multiset.sum_zero]

-- Compare the universal λ-identities through their Adams polynomials.
private theorem toricSpecialOfAdams {A : Type*} [CommRing A] [IsAddTorsionFree A]
    (L : PreLambdaStructure A) (hline : L.IsLine 1) (ψ : ℕ → A →+* A)
    (hψ : ∀ n, n ≠ 0 → ∀ x, L.adams n x = ψ n x)
    (hcomp : ∀ n m x, n ≠ 0 → m ≠ 0 → ψ n (ψ m x) = ψ (n * m) x) : L.IsSpecial where
  isLine_one := hline
  lambda_mul n x y := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaProductPoly_zero, map_one]
    | succ n =>
      apply congrFun (toricAdamsCoordinates ?_) n
      intro k hk
      rw [← L.adams_eq_aeval_lambdaAdamsPoly, ← comp_aeval_apply,
        aeval_lambdaProductPoly_lambdaAdamsPoly]
      simp only [map_mul, aeval_rename,
        Sum.elim_comp_inl, Sum.elim_comp_inr, ← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk, map_mul]
  lambda_lambda n m x := by
    cases n with
    | zero => simp only [L.lambda_zero, lambdaIterationPoly_zero_left, map_one]
    | succ n =>
      cases m with
      | zero =>
        rw [L.lambda_zero, toricIterationZeroOrder]
        cases n with
        | zero => simp only [ite_true, map_one, L.lambda_one]
        | succ n => simpa only [Nat.succ_ne_zero, ite_false, map_zero] using
            hline.lambda_eq_zero (n := n + 1 + 1) (by omega)
      | succ m =>
        let a : ℕ → A := fun r => L.lambda (r + 1) x
        have ha (k) (hk : k ≠ 0) :
            (fun r => aeval (fun i => aeval a (lambdaIterationPoly (i + 1) (r + 1)))
              (lambdaAdamsPoly k)) = fun r => ψ k (a r) := by
          apply toricAdamsCoordinates
          intro l hl
          calc
            _ = aeval a (aeval (fun r => aeval
                  (fun i => lambdaIterationPoly (i + 1) (r + 1)) (lambdaAdamsPoly k))
                    (lambdaAdamsPoly l)) := by simp only [comp_aeval_apply]
            _ = ψ (k * l) x := by
              rw [aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly,
                ← L.adams_eq_aeval_lambdaAdamsPoly, hψ _ (mul_ne_zero hk hl)]
            _ = _ := by
              rw [← hcomp k l x hk hl, ← hψ l hl, L.adams_eq_aeval_lambdaAdamsPoly]
              exact comp_aeval_apply a (ψ k).toIntAlgHom _
        apply congrFun (toricAdamsCoordinates ?_) n
        intro k hk
        rw [← L.adams_eq_aeval_lambdaAdamsPoly, hψ k hk]
        exact (congrFun (ha k hk) m).symm

private theorem toricTorsionFree {A : Type*} [CommRing A] [hA : IsAddTorsionFree A]
    (σ : Type*) : IsAddTorsionFree (MvPolynomial σ A) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn f g _ hfg := by
    ext α
    have hcoeff := congrArg (fun p : MvPolynomial σ A => p.coeff α) hfg
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply] at hcoeff
    exact hA.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) hcoeff

/-- The toric total operation over a λ-base `A`: `∑ a_α x^α ↦ ∏ λ_{x^α t}(a_α)`. -/
private def toricTotal {A : Type*} [CommRing A] (Λ : PreLambdaStructure A) (σ : Type*) :
    Multiplicative (MvPolynomial σ A) →* PowerSeries (MvPolynomial σ A) where
  toFun f := f.toAdd.coeff.prod fun α a =>
    PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
      ((Λ.totalSeries a).map MvPolynomial.C)
  map_one' := by
    simp only [toAdd_one, AddMonoidAlgebra.coeff_zero, Finsupp.prod_zero_index]
  map_mul' f g := by
    simp only [toAdd_mul, AddMonoidAlgebra.coeff_add]
    refine Finsupp.prod_add_index' (fun α => ?_) (fun α a b => ?_)
    · rw [Λ.totalSeries_zero, map_one (PowerSeries.map MvPolynomial.C),
        map_one (PowerSeries.rescale _)]
    · rw [Λ.totalSeries_add, map_mul, map_mul]

private theorem toricTotal_monomial {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)
    (σ : Type*) (α : σ →₀ ℕ) (a : A) :
    toricTotal Λ σ (Multiplicative.ofAdd (MvPolynomial.monomial α a)) =
      PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
        ((Λ.totalSeries a).map MvPolynomial.C) := by
  simp only [toricTotal, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, MvPolynomial.monomial]
  exact Finsupp.prod_single_index (by
    rw [Λ.totalSeries_zero, map_one (PowerSeries.map MvPolynomial.C),
      map_one (PowerSeries.rescale _)])

private theorem toricTotal_constantCoeff {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)
    (σ : Type*) (f : Multiplicative (MvPolynomial σ A)) :
    PowerSeries.constantCoeff (toricTotal Λ σ f) = 1 := by
  induction f using Multiplicative.rec with
  | ofAdd p =>
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [toricTotal_monomial, PowerSeries.constantCoeff_rescale,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, Λ.constantCoeff_totalSeries, map_one]
    | add p q hp hq =>
      rw [ofAdd_add, map_mul, map_mul, hp, hq, mul_one]

private theorem toricTotal_coeff_one {A : Type*} [CommRing A] (Λ : PreLambdaStructure A)
    (σ : Type*) (f : Multiplicative (MvPolynomial σ A)) :
    PowerSeries.coeff 1 (toricTotal Λ σ f) = f.toAdd := by
  induction f using Multiplicative.rec with
  | ofAdd p =>
    induction p using MvPolynomial.induction_on' with
    | monomial α a =>
      rw [toricTotal_monomial, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        Λ.coeff_one_totalSeries, pow_one, toAdd_ofAdd, mul_comm,
        MvPolynomial.C_mul_monomial, mul_one]
    | add p q hp hq =>
      rw [ofAdd_add, map_mul, PowerSeries.coeff_one_mul, toricTotal_constantCoeff,
        toricTotal_constantCoeff, hp, hq, mul_one, mul_one, toAdd_ofAdd, toAdd_ofAdd,
        toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]

/-- The toric pre-λ structure on `A[x_σ]` over a λ-base `A`. -/
private def toricLambda {A : Type*} [CommRing A] (Λ : PreLambdaStructure A) (σ : Type*) :
    PreLambdaStructure (MvPolynomial σ A) :=
  PreLambdaStructure.ofTotalHom (toricTotal Λ σ)
    (toricTotal_constantCoeff Λ σ) (toricTotal_coeff_one Λ σ)

private theorem toricLambda_totalSeries_monomial {A : Type*} [CommRing A]
    (Λ : PreLambdaStructure A) (σ : Type*) (α : σ →₀ ℕ) (a : A) :
    (toricLambda Λ σ).totalSeries (MvPolynomial.monomial α a) =
      PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
        ((Λ.totalSeries a).map MvPolynomial.C) := by
  ext k : 1
  simp only [PreLambdaStructure.coeff_totalSeries, toricLambda,
    PreLambdaStructure.ofTotalHom_lambda, toricTotal_monomial]

private theorem toricLambda_adamsSeries_monomial {A : Type*} [CommRing A]
    (Λ : PreLambdaStructure A) (σ : Type*) (α : σ →₀ ℕ) (a : A) :
    (toricLambda Λ σ).adamsSeries (MvPolynomial.monomial α a) =
      PowerSeries.rescale (MvPolynomial.monomial α (1 : A))
        ((Λ.adamsSeries a).map MvPolynomial.C) := by
  let M : MvPolynomial σ A := MvPolynomial.monomial α 1
  have hcomm : PowerSeries.rescale (-1 : MvPolynomial σ A)
      (PowerSeries.rescale M ((Λ.totalSeries a).map MvPolynomial.C)) =
      PowerSeries.rescale M
        ((PowerSeries.rescale (-1 : A) (Λ.totalSeries a)).map MvPolynomial.C) := by
    ext k : 1
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      map_mul, map_pow, map_neg, map_one]
    ring
  symm
  rw [PreLambdaStructure.eq_adamsSeries_iff, toricLambda_totalSeries_monomial, hcomm,
    ← map_mul, ← map_mul, Λ.rescale_totalSeries_mul_adamsSeries a, map_neg, map_mul,
    PowerSeries.map_X, ← PowerSeries.derivative_map, map_neg, PowerSeries.rescale_X_mul_derivative]

private theorem toricLambda_adams_eq {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}
    (hΛ : Λ.IsSpecial) (σ : Type*) {m : ℕ} (hm : m ≠ 0) (f : MvPolynomial σ A) :
    (toricLambda Λ σ).adams m f =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (hΛ.adamsRingHom hm))
        (fun i : σ => MvPolynomial.X i ^ m) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [PreLambdaStructure.adams_apply, toricLambda_adamsSeries_monomial,
      PowerSeries.coeff_rescale, PowerSeries.coeff_map, PreLambdaStructure.coeff_adamsSeries,
      MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, hΛ.coe_adamsRingHom,
      MvPolynomial.monomial_pow, one_pow, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    have hsupp : (m • α).support = α.support := by
      ext i
      simp only [Finsupp.mem_support_iff, Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul,
        mul_ne_zero_iff]
      exact and_iff_right hm
    rw [hsupp]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul, pow_mul]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]

private theorem toricLambda_isLine_monomial {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}
    (hΛ : Λ.IsSpecial) (σ : Type*) (α : σ →₀ ℕ) :
    (toricLambda Λ σ).IsLine (MvPolynomial.monomial α (1 : A)) := by
  rw [PreLambdaStructure.isLine_iff_totalSeries, toricLambda_totalSeries_monomial,
    hΛ.isLine_one.totalSeries_eq, map_add, map_one (PowerSeries.map _), map_mul,
    PowerSeries.map_C, PowerSeries.map_X, map_add, map_one (PowerSeries.rescale _), map_mul,
    PowerSeries.rescale_C, PowerSeries.rescale_X, MvPolynomial.C_1,
    map_one (PowerSeries.C (R := MvPolynomial σ A)), one_mul]

private theorem toricLambda_isSpecial {A : Type*} [CommRing A] [IsAddTorsionFree A]
    {Λ : PreLambdaStructure A} (hΛ : Λ.IsSpecial) (σ : Type*) :
    (toricLambda Λ σ).IsSpecial := by
  let := toricTorsionFree (A := A) σ
  let ψ (n : ℕ) : MvPolynomial σ A →+* MvPolynomial σ A :=
    if hn : n = 0 then RingHom.id _ else
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (hΛ.adamsRingHom hn))
        (fun i : σ => MvPolynomial.X i ^ n)
  have hψ (n : ℕ) (hn : n ≠ 0) : ψ n = MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp (hΛ.adamsRingHom hn)) (fun i : σ => MvPolynomial.X i ^ n) := by
    simp only [ψ, hn, dite_false]
  refine toricSpecialOfAdams _ ?_ ψ (fun n hn x ↦ ?_) (fun n m x hn hm ↦ ?_)
  · simpa only [MvPolynomial.monomial_zero', map_one] using
      toricLambda_isLine_monomial hΛ σ (0 : σ →₀ ℕ)
  · rw [toricLambda_adams_eq hΛ σ hn, hψ n hn]
  · rw [hψ n hn, hψ m hm, hψ (n * m) (mul_ne_zero hn hm)]
    rw [← RingHom.comp_apply]
    refine RingHom.congr_fun ?_ x
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, hΛ.coe_adamsRingHom,
        hΛ.adams_adams]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_pow, ← pow_mul]

end ToricHelpers

section ZpHelpers

/-! `ℤ_(p)` as the subring of `ℚ` integral at `p`; it is a λ-subring of the binomial structure
since `ℤ_p` is a binomial ring. Then `S_(p)[x] ≅ ℤ_(p)[q, x]`. -/

private theorem witness_mul_p_ne_one (a : ℤ_[p.val]) : a * (p.val : ℤ_[p.val]) ≠ 1 := by
  intro h
  have h' := congrArg (PadicInt.toZMod (p := p.val)) h
  rw [map_mul, map_one, map_natCast, ZMod.natCast_self, mul_zero] at h'
  exact zero_ne_one h'

private theorem witness_isUnit_intCast (n : ℤ) (hn : ¬ (p.val : ℤ) ∣ n) :
    IsUnit (n : ℤ_[p.val]) := by
  by_contra hu
  have hm : (n : ℤ_[p.val]) ∈ IsLocalRing.maximalIdeal ℤ_[p.val] := hu
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  exact hn hm

private theorem witness_fermat (r : ℤ_[p.val]) :
    ∃ s : ℤ_[p.val], r - r ^ p.val = p.val * s := by
  have hm : r - r ^ p.val ∈ RingHom.ker (PadicInt.toZMod (p := p.val)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  exact hm

private theorem binomialRat_isSpecial : (PreLambdaStructure.binomial ℚ).IsSpecial :=
  toricSpecialOfAdams _ PreLambdaStructure.isLine_binomial_one (fun _ ↦ RingHom.id ℚ)
    (fun _ hn x ↦ PreLambdaStructure.binomial_adams_apply hn x) (fun _ _ _ _ _ ↦ rfl)

/-- `ℤ_(p) = ℚ ∩ ℤ_p`. -/
private def zpSub : Subring ℚ :=
  ((PreLambdaStructure.binomialHom (PadicInt.Coe.ringHom (p := p.val)) :
      ℤ_[p.val] →+* ℚ_[p.val]).range).comap
    (PreLambdaStructure.binomialHom (Rat.castHom ℚ_[p.val]) : ℚ →+* ℚ_[p.val])

private theorem zpSub_isLambdaSubring :
    (PreLambdaStructure.binomial ℚ).IsLambdaSubring (zpSub p) :=
  (PreLambdaStructure.binomialHom (PadicInt.Coe.ringHom (p := p.val))).isLambdaSubring_range.comap _

private theorem mem_zpSub (r : ℚ) : r ∈ zpSub p ↔ ∃ z : ℤ_[p.val], (z : ℚ_[p.val]) = r := by
  simp only [zpSub, Subring.mem_comap, RingHom.mem_range, RingHom.coe_coe,
    PreLambdaStructure.coe_binomialHom, PadicInt.Coe.ringHom_apply, Rat.coe_castHom]

private theorem zpSub_torsionFree : IsAddTorsionFree (zpSub p) where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b _ h :=
    Subtype.ext (eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
      (by simpa only [AddSubmonoidClass.coe_nsmul] using congrArg Subtype.val h))

private theorem zpSub_isLocalization :
    IsLocalization (Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n}) (zpSub p) := by
  rw [isLocalization_iff]
  refine ⟨fun y ↦ ?_, fun r ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have hle : Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n} ≤
        (IsUnit.submonoid (zpSub p)).comap (Int.castRingHom (zpSub p)).toMonoidHom := by
      refine Submonoid.closure_le.mpr fun m hm ↦ ?_
      obtain ⟨u, hu⟩ := witness_isUnit_intCast p m hm
      have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ hm (h0 ▸ dvd_zero _)
      have hinv : ((u⁻¹ : (ℤ_[p.val])ˣ) : ℤ_[p.val]) * (m : ℤ_[p.val]) = 1 := by
        rw [← hu, Units.inv_mul]
      have hmem : (m : ℚ)⁻¹ ∈ zpSub p := by
        refine (mem_zpSub p _).mpr ⟨((u⁻¹ : (ℤ_[p.val])ˣ) : ℤ_[p.val]), ?_⟩
        have h2 := congrArg (fun z : ℤ_[p.val] ↦ (z : ℚ_[p.val])) hinv
        simp only [PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_one] at h2
        rw [Rat.cast_inv, Rat.cast_intCast]
        exact eq_inv_of_mul_eq_one_left h2
      refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
      simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast,
        Subring.coe_mul, SubringClass.coe_intCast, Subring.coe_one]
      exact mul_inv_cancel₀ hm0
    simpa only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, eq_intCast, algebraMap_int_eq] using hle y.2
  · obtain ⟨z, hz⟩ := (mem_zpSub p r).mp r.2
    have hnorm : ‖((r : ℚ) : ℚ_[p.val])‖ ≤ 1 := by
      rw [← hz, ← PadicInt.norm_def]
      exact PadicInt.norm_le_one z
    have hden := PadicInt.isUnit_den (r : ℚ) hnorm
    have hd : ¬ (p.val : ℤ) ∣ ((r : ℚ).den : ℤ) := by
      intro hd
      have h1 := hden.map (PadicInt.toZMod (p := p.val))
      rw [map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (Int.natCast_dvd_natCast.mp hd)] at h1
      exact not_isUnit_zero h1
    refine ⟨((r : ℚ).num, ⟨((r : ℚ).den : ℤ), Submonoid.subset_closure hd⟩), Subtype.ext ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Subring.coe_mul, SubringClass.coe_intCast,
      Int.cast_natCast]
    exact Rat.mul_den_eq_num (r : ℚ)
  · refine ⟨1, ?_⟩
    have h1 : (x : ℚ) = y := by
      simpa only [algebraMap_int_eq, eq_intCast, SubringClass.coe_intCast] using
        congrArg Subtype.val hxy
    rw [Int.cast_inj.mp h1]

attribute [local instance] Polynomial.algebra in
private theorem spPoly_isLocalization :
    IsLocalization (primeToDenoms p) (Polynomial (zpSub p)) := by
  have := zpSub_isLocalization p
  have h1 := Polynomial.isLocalization (Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n}) (zpSub p)
  have hC : (Polynomial.C : ℤ →+* S) = Int.castRingHom S := RingHom.ext_int _ _
  rw [hC] at h1
  exact h1

attribute [local instance] Polynomial.algebra in
/-- `S_(p) ≅ ℤ_(p)[q]`. -/
private def spEquiv : Sp p ≃+* Polynomial (zpSub p) :=
  haveI := spPoly_isLocalization p
  (IsLocalization.algEquiv (primeToDenoms p) (Sp p) (Polynomial (zpSub p))).toRingEquiv

attribute [local instance] Polynomial.algebra in
private theorem spEquiv_algebraMap (s : S) :
    spEquiv p (algebraMap S (Sp p) s) = Polynomial.map (Int.castRingHom (zpSub p)) s := by
  have := spPoly_isLocalization p
  rw [spEquiv, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes, Polynomial.algebraMap_def,
    Polynomial.coe_mapRingHom, algebraMap_int_eq]

/-- `S_(p)[x] ≅ ℤ_(p)[q, x]`, with `q` the variable `none`. -/
private def toricEquiv (e : ℕ) : Pₚ[e] ≃+* MvPolynomial (Option (Fin e)) (zpSub p) :=
  (MvPolynomial.mapEquiv (Fin e) (spEquiv p)).trans
    (MvPolynomial.optionEquivRight (zpSub p) (Fin e)).symm.toRingEquiv

private theorem toricEquiv_X (e : ℕ) (i : Fin e) :
    toricEquiv p e (MvPolynomial.X i) = MvPolynomial.X (some i) := by
  rw [toricEquiv, RingEquiv.trans_apply, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivRight_X_some]

private theorem toricEquiv_q (e : ℕ) :
    toricEquiv p e (algebraMap S Pₚ[e] Polynomial.X) = MvPolynomial.X none := by
  rw [toricEquiv, RingEquiv.trans_apply, MvPolynomial.algebraMap_apply,
    MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, RingEquiv.coe_toRingHom, spEquiv_algebraMap,
    Polynomial.map_X,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivRight_X_none]

private def toricPullback {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (L : PreLambdaStructure B) : PreLambdaStructure A where
  lambda n x := f.symm (L.lambda n (f x))
  lambda_zero x := by rw [L.lambda_zero, map_one]
  lambda_one x := by rw [L.lambda_one, RingEquiv.symm_apply_apply]
  lambda_add n x y := by simp only [map_add, L.lambda_add, map_sum, map_mul]

private def toricPullbackHom {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (L : PreLambdaStructure B) : PreLambdaHom (toricPullback f L) L where
  toRingHom := f
  map_lambda' n x := f.apply_symm_apply (L.lambda n (f x))

private theorem toricPullback_lambda {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (L : PreLambdaStructure B) (n : ℕ) (x : A) :
    (toricPullback f L).lambda n x = f.symm (L.lambda n (f x)) :=
  rfl

private theorem toricPullback_isLine {A B : Type*} [CommRing A] [CommRing B] (f : A ≃+* B)
    (L : PreLambdaStructure B) {x : A} (hx : L.IsLine (f x)) : (toricPullback f L).IsLine x :=
  (PreLambdaStructure.isLine_iff _).2 fun n hn ↦ by
    rw [toricPullback_lambda, hx.lambda_eq_zero hn, map_zero]

end ZpHelpers

/-- Paper: Complete Definition A.4.1.4, p. 506. `S_(p)[x]` admits the toric special λ-structure in
which `q` and every variable are line elements. Its `p`th Adams operation is the toric
Frobenius lift (4.1.4); the structure is unique since the ring is torsion-free. -/
theorem exists_toricAmbient (e : ℕ) :
    ∃ L : ADII.Ambient Pₚ[e], ∀ i, L.lambda.IsLine (MvPolynomial.X i) := by
  let := zpSub_torsionFree p
  let ΛR := (PreLambdaStructure.binomial ℚ).restrict (zpSub p) (zpSub_isLambdaSubring p)
  have hΛR : ΛR.IsSpecial := binomialRat_isSpecial.restrict _
  let Λt := toricLambda ΛR (Option (Fin e))
  have hΛt : Λt.IsSpecial := toricLambda_isSpecial hΛR _
  let L := toricPullback (toricEquiv p e) Λt
  have hL : L.IsSpecial :=
    hΛt.of_injective (toricPullbackHom (toricEquiv p e) Λt) (toricEquiv p e).injective
  have hvar (j : Option (Fin e)) : Λt.IsLine (MvPolynomial.X j) :=
    toricLambda_isLine_monomial hΛR _ (Finsupp.single j 1)
  have hq : L.IsLine (algebraMap S Pₚ[e] Polynomial.X) :=
    toricPullback_isLine _ _ (by rw [toricEquiv_q]; exact hvar none)
  have : Module.Flat S (Sp p) := IsLocalization.flat (Sp p) (primeToDenoms p)
  let A : ADII.Ambient Pₚ[e] :=
    { lambda := L
      special := hL
      adams_q := fun n hn ↦ hq.adams_eq_pow hn
      flat := Module.Flat.trans S (Sp p) Pₚ[e] }
  refine ⟨A, fun i ↦ ?_⟩
  exact toricPullback_isLine _ _ (by rw [toricEquiv_X]; exact hvar (some i))

/-- Paper: Complete Definition A.4.1.4, p. 506. The toric λ-structure on `S_(p)[x₁, …, xₑ]`. Only its
`p`-derivation `δ`, with Frobenius `φ`, enters §4.1. -/
def toricAmbient (e : ℕ) : ADII.Ambient Pₚ[e] := (exists_toricAmbient p e).choose

local notation "Ploc[" e "]" => Localization (ADII.Ambient.denoms (toricAmbient p e) p)

/-- Paper: Complete Definition A.4.1.4, p. 506. The variables are line elements of the toric structure. -/
theorem toricAmbient_isLine (e : ℕ) (i : Fin e) :
    (toricAmbient p e).lambda.IsLine (MvPolynomial.X i) :=
  (exists_toricAmbient p e).choose_spec i

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.4). The toric Frobenius lift `φ(xᵢ) = xᵢᵖ`. -/
theorem toricFrobenius_X (e : ℕ) (i : Fin e) :
    letI := (toricAmbient p e).deltaRing p
    DeltaRing.frobenius p.val Pₚ[e] (MvPolynomial.X i) = MvPolynomial.X i ^ p.val :=
  (ADII.Ambient.frobenius_deltaRing (toricAmbient p e) p _).trans
    ((toricAmbient_isLine p e i).adams_eq_pow p.property.ne_zero)

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.4). The toric Frobenius lift `φ(q) = qᵖ`.
Together with `toricFrobenius_X` this determines `φ`, which then fixes `ℤ_(p)`. -/
theorem toricFrobenius_q (e : ℕ) :
    letI := (toricAmbient p e).deltaRing p
    DeltaRing.frobenius p.val Pₚ[e] (algebraMap S Pₚ[e] Polynomial.X) =
      (algebraMap S Pₚ[e] Polynomial.X) ^ p.val :=
  (ADII.Ambient.frobenius_deltaRing (toricAmbient p e) p _).trans
    ((toricAmbient p e).adams_q p.val p.property.ne_zero)

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.5). The ambient ring of ADII's fractional
algebra inverts every nonzero integer and every `φʲ(d)`. Over `S_(p)` this is the printed
`P_loc = P[1/p, 1/φʲ(d) : j ≥ 0]`, since the integers prime to `p` are already units. -/
theorem isLocalization_Ploc (e : ℕ) :
    IsLocalization (Submonoid.closure (insert (p.val : Pₚ[e]) (Set.range fun j : ℕ ↦
        ((toricAmbient p e).lambda.adams p.val)^[j] (algebraMap S Pₚ[e] (qInt p.val)))))
      Ploc[e] := by
  classical
  set L := toricAmbient p e
  have hpN : (p.val : Pₚ[e]) ∈ L.denoms p := by
    apply (le_sup_left : (nonZeroDivisors ℤ).map (Int.castRingHom Pₚ[e]).toMonoidHom ≤ L.denoms p)
    exact ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero
      (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩
  refine (IsLocalization.iff_of_le_of_exists_dvd _ (L.denoms p) ?_ ?_).mpr inferInstance
  · refine Submonoid.closure_le.mpr ?_
    rintro x (rfl | ⟨j, rfl⟩)
    · exact hpN
    · exact (le_sup_right : Submonoid.closure _ ≤ L.denoms p) (Submonoid.subset_closure ⟨j, rfl⟩)
  · intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Submonoid.mem_sup.mp hn
    obtain ⟨k, hk, rfl⟩ := Submonoid.mem_map.mp ha
    have hk0 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (nonZeroDivisors.ne_zero hk)
    obtain ⟨v, w, hw, hkw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p.val p.property.ne_one
    have hwu : IsUnit (w : Pₚ[e]) := by
      have hmem : ((w : ℤ) : S) ∈ primeToDenoms p :=
        ⟨(w : ℤ), Submonoid.subset_closure (fun h ↦ hw (Int.natCast_dvd_natCast.mp h)), rfl⟩
      have := (IsLocalization.map_units (Sp p) (⟨_, hmem⟩ : primeToDenoms p)).map
        (algebraMap (Sp p) Pₚ[e])
      simpa only [map_intCast, Int.cast_natCast, map_natCast] using this
    have hbM : b ∈ Submonoid.closure (insert (p.val : Pₚ[e]) (Set.range fun j : ℕ ↦
        ((toricAmbient p e).lambda.adams p.val)^[j] (algebraMap S Pₚ[e] (qInt p.val)))) :=
      Submonoid.closure_mono (Set.subset_insert _ _) hb
    refine ⟨(p.val : Pₚ[e]) ^ v * b, Submonoid.mul_mem _
      (Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_insert _ _)) _) hbM, ?_⟩
    have hdvd : (k : Pₚ[e]) ∣ (k.natAbs : Pₚ[e]) := by
      have := Int.cast_dvd_cast (α := Pₚ[e]) k (k.natAbs : ℤ) (Int.dvd_natAbs.mpr dvd_rfl)
      simpa only [Int.cast_natCast] using this
    rw [hkw, Nat.cast_mul, Nat.cast_pow] at hdvd
    have h2 : (k : Pₚ[e]) ∣ (p.val : Pₚ[e]) ^ v := (hwu.dvd_mul_right).mp hdvd
    exact mul_dvd_mul_right h2 b

variable {e : ℕ} (I : Ideal (MvPolynomial (Fin e) (Sp p)))

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.6). The algebra
`E^alg(P, I) = P[δʲ(φ(f)/d) | f ∈ I, j ≥ 0] ⊆ P_loc`, the actual fractional subalgebra of
ADII Proposition 2.2.1 for the toric structure. -/
@[expose] def envelopeAlg : Subalgebra Pₚ[e] Ploc[e] := (toricAmbient p e).Ef I p

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.6). The generators of `E^alg(P, I)` are the
iterates `δʲ(φ(f)/d)` for `f ∈ I`. -/
theorem envelopeAlg_eq_adjoin : envelopeAlg p I = Algebra.adjoin Pₚ[e]
    {z | ∃ x ∈ I, ∃ j, ((toricAmbient p e).localizationDelta p).delta^[j]
      ((toricAmbient p e).fraction p x) = z} := rfl

/-- Paper: Complete Definition A.4.1.4, p. 506. The generated algebra is `δ`-stable. -/
theorem delta_mem_envelopeAlg (x : Ploc[e]) (hx : x ∈ envelopeAlg p I) :
    ((toricAmbient p e).localizationDelta p).delta x ∈ envelopeAlg p I :=
  (toricAmbient p e).delta_mem_Ef I p x hx

/-- Paper: Complete Definition A.4.1.4, p. 506. `E^alg(P, I)` is the smallest `δ`-stable subring of
`P_loc` containing `P` and `φ(f)/d` for every `f ∈ I`. -/
theorem envelopeAlg_le (A : Subring Ploc[e])
    (hP : ∀ x : Pₚ[e], algebraMap Pₚ[e] Ploc[e] x ∈ A)
    (hf : ∀ x ∈ I, (toricAmbient p e).fraction p x ∈ A)
    (hδ : ∀ x ∈ A, ((toricAmbient p e).localizationDelta p).delta x ∈ A) :
    ((envelopeAlg p I : Set Ploc[e])) ⊆ A := by
  let B : Subalgebra Pₚ[e] Ploc[e] := { A with algebraMap_mem' := hP }
  have hle : envelopeAlg p I ≤ B := by
    rw [envelopeAlg_eq_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, j, rfl⟩
    induction j with
    | zero => exact hf x hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hδ _ ih
  exact fun z hz ↦ hle hz

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.7). Reduction of `E^alg` to the rectangular
quotient `E^{a,m}(P, I) = E^alg(P, I)/(pᵃ, hᵐ)`, which we write as the quotient by
`rectIdeal p (envelopeAlg p I) a m`. -/
@[expose] def toEnvelopeRect (a m : ℕ) :
    (envelopeAlg p I) →+* (envelopeAlg p I) ⧸ rectIdeal p (envelopeAlg p I) a m :=
  Ideal.Quotient.mk (rectIdeal p (envelopeAlg p I) a m)

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.7). `E_{p,m}(P, I) = lim_a E^{a,m}(P, I)`, the
`p`-completed envelope with `hᵐ = 0`, as compatible families of residues. -/
@[expose] def envelopeHPrec (m : ℕ) : Subring (∀ a, (envelopeAlg p I) ⧸ rectIdeal p (envelopeAlg p I) a m) :=
  (rectSystem p (envelopeAlg p I) m).limit

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.7). `E_p(P, I) = lim_m E_{p,m}(P, I)`, the
envelope complete for `(p, h)`.
Deviation: the iterated limit is formed as the diagonal limit of `E^{n,n}`; the two are
identified by `envelopeComplete_iterated`. -/
@[expose] def envelopeComplete : Subring (∀ n, (envelopeAlg p I) ⧸ rectIdeal p (envelopeAlg p I) n n) :=
  (diagSystem p (envelopeAlg p I)).limit

/-- Paper: Complete Definition A.4.1.4, p. 506. `E_{p,m}` is an `S`-algebra through the residues of `S`. -/
instance instAlgebraEnvelopeHPrecSec4b (m : ℕ) : Algebra S (envelopeHPrec p I m) :=
  ((rectSystem p (envelopeAlg p I) m).of.comp (algebraMap S (envelopeAlg p I))).toAlgebra

/-- Paper: Complete Definition A.4.1.4, p. 506. `E_p` is an `S`-algebra through the residues of `S`. -/
instance instAlgebraEnvelopeCompleteSec4b : Algebra S (envelopeComplete p I) :=
  ((diagSystem p (envelopeAlg p I)).of.comp (algebraMap S (envelopeAlg p I))).toAlgebra

/-- Paper: Complete Definition A.4.1.4, p. 506. The coordinate projection `E_{p,m} → E^{a,m}`. -/
@[expose] def hPrecToRect (m a : ℕ) : envelopeHPrec p I m →+* (envelopeAlg p I) ⧸ rectIdeal p (envelopeAlg p I) a m where
  toFun x := x.val a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Paper: Complete Definition A.4.1.4, p. 506. The transition `E_{p,m+1} → E_{p,m}`. -/
@[expose] def hPrecStep (m : ℕ) : envelopeHPrec p I (m + 1) →+* envelopeHPrec p I m :=
  (rectSystem p (envelopeAlg p I) (m + 1)).map (rectSystem p (envelopeAlg p I) m) (RingHom.id _) id monotone_id
    fun _ ↦ rectIdeal_anti p (envelopeAlg p I) le_rfl (Nat.le_succ m)

/-- Paper: Complete Definition A.4.1.4, p. 506. The projection `E_p → E_{p,m}`, reading the residue modulo
`(pᵃ, hᵐ)` from the diagonal residue at `n = a + m`. -/
@[expose] def completeToHPrec (m : ℕ) : envelopeComplete p I →+* envelopeHPrec p I m :=
  (diagSystem p (envelopeAlg p I)).map (rectSystem p (envelopeAlg p I) m) (RingHom.id _) (· + m)
    (fun _ _ hab ↦ Nat.add_le_add_right hab m)
    fun a ↦ rectIdeal_anti p (envelopeAlg p I) (Nat.le_add_right a m) (Nat.le_add_left m a)

section TowerHelpers

private theorem quotientMap_id_eq_factor {R : Type*} [CommRing R] {J K : Ideal R} (h : J ≤ K)
    (h' : J ≤ K.comap (RingHom.id R)) (x : R ⧸ J) :
    Ideal.quotientMap K (RingHom.id R) h' x = Ideal.Quotient.factor h x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, RingHom.id_apply]

private theorem hPrecStep_val (m : ℕ) (z : envelopeHPrec p I (m + 1)) (a : ℕ) :
    (hPrecStep p I m z).val a = Ideal.Quotient.factor
      (rectIdeal_anti p (envelopeAlg p I) le_rfl (Nat.le_succ m)) (z.val a) :=
  quotientMap_id_eq_factor _ _ _

private theorem completeToHPrec_val (m : ℕ) (x : envelopeComplete p I) (a : ℕ) :
    (completeToHPrec p I m x).val a = Ideal.Quotient.factor
      (rectIdeal_anti p (envelopeAlg p I) (Nat.le_add_right a m) (Nat.le_add_left m a))
      (x.val (a + m)) :=
  quotientMap_id_eq_factor _ _ _

private theorem hPrec_compat (m : ℕ) (z : envelopeHPrec p I m) {a a' : ℕ} (h : a ≤ a') :
    Ideal.Quotient.factor (rectIdeal_anti p (envelopeAlg p I) h le_rfl) (z.val a') = z.val a :=
  (rectSystem p (envelopeAlg p I) m).compat z h

private theorem complete_compat (x : envelopeComplete p I) {n n' : ℕ} (h : n ≤ n') :
    Ideal.Quotient.factor (rectIdeal_anti p (envelopeAlg p I) h h) (x.val n') = x.val n :=
  (diagSystem p (envelopeAlg p I)).compat x h

private theorem mem_envelopeComplete (x : ∀ n, envelopeAlg p I ⧸ rectIdeal p (envelopeAlg p I) n n)
    (hx : ∀ n, Ideal.Quotient.factor
      (rectIdeal_anti p (envelopeAlg p I) (Nat.le_succ n) (Nat.le_succ n)) (x (n + 1)) = x n) :
    x ∈ envelopeComplete p I := by
  exact TauCeti.mem_ringTowerLimit.mpr hx

private theorem tower_compat
    (y : {y : ∀ m, envelopeHPrec p I m // ∀ m, hPrecStep p I m (y (m + 1)) = y m})
    {m m' : ℕ} (h : m ≤ m') (a : ℕ) :
    (y.1 m).val a = Ideal.Quotient.factor (rectIdeal_anti p (envelopeAlg p I) le_rfl h)
      ((y.1 m').val a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero =>
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((y.1 (m + 0)).val a)
    rw [← hz, Ideal.Quotient.factor_mk]
    exact hz.symm
  | succ k ih =>
    rw [ih (Nat.le_add_right m k), ← y.2 (m + k), hPrecStep_val,
      Ideal.Quotient.factor_comp_apply]
    rfl

end TowerHelpers

/-- Paper: Complete Definition A.4.1.4, p. 506. The projections to the `E_{p,m}` are compatible with the
transitions. -/
theorem hPrecStep_completeToHPrec (m : ℕ) (x : envelopeComplete p I) :
    hPrecStep p I m (completeToHPrec p I (m + 1) x) = completeToHPrec p I m x := by
  apply Subtype.ext
  funext a
  rw [hPrecStep_val, completeToHPrec_val, completeToHPrec_val, Ideal.Quotient.factor_comp_apply,
    ← complete_compat p I x (Nat.le_succ (a + m)), Ideal.Quotient.factor_comp_apply]
  rfl

/-- Paper: Complete Definition A.4.1.4, p. 506, display (A.4.1.7). `E_p` is the iterated limit: its projections
identify it with the compatible families in the tower `m ↦ E_{p,m}`. -/
theorem envelopeComplete_iterated :
    Function.Bijective fun x : envelopeComplete p I ↦
      (⟨fun m ↦ completeToHPrec p I m x, fun m ↦ hPrecStep_completeToHPrec p I m x⟩ :
        {y : ∀ m, envelopeHPrec p I m // ∀ m, hPrecStep p I m (y (m + 1)) = y m}) := by
  have key (x : envelopeComplete p I) (n : ℕ) : (completeToHPrec p I n x).val n = x.val n := by
    rw [completeToHPrec_val]
    exact complete_compat p I x (Nat.le_add_right n n)
  refine ⟨fun x x' hxx' ↦ ?_, fun y ↦ ?_⟩
  · apply Subtype.ext
    funext n
    have hn := congrArg (fun z ↦ (z.1 n).val n) hxx'
    dsimp only at hn
    rwa [key, key] at hn
  · have hx : (fun n ↦ (y.1 n).val n) ∈ envelopeComplete p I := by
      refine mem_envelopeComplete p I _ fun n ↦ ?_
      rw [tower_compat p I y (Nat.le_succ n) n, ← hPrec_compat p I (n + 1) (y.1 (n + 1))
        (Nat.le_succ n), Ideal.Quotient.factor_comp_apply]
    refine ⟨⟨_, hx⟩, ?_⟩
    apply Subtype.ext
    funext m
    apply Subtype.ext
    funext a
    dsimp only
    rw [completeToHPrec_val, tower_compat p I y (Nat.le_add_left m a) a,
      ← hPrec_compat p I (a + m) (y.1 (a + m)) (Nat.le_add_right a m),
      Ideal.Quotient.factor_comp_apply]

/-- Paper: Complete Definition A.4.1.4, p. 506. The base `A_p`, in its `(p, h)`-adic model, acts on `E_p`. -/
@[expose] def apToEnvelope : (diagSystem p S).limit →+* envelopeComplete p I :=
  (diagSystem p S).map (diagSystem p (envelopeAlg p I)) (algebraMap S (envelopeAlg p I)) id monotone_id
    fun n ↦ rectIdeal_le_comap p S (algebraMap S (envelopeAlg p I)) (by rw [Algebra.algebraMap_self_apply]) n n

section WitnessHelpers

/-! Evaluation `x ↦ t, q ↦ 1` of `P_loc` into `ℚ_p` for a Teichmüller-type value `tᵖ = t`.
It commutes with the toric Frobenius, so `E^alg` lands in `ℤ_p`; this detects both claims of
the witness. -/

/-- `S_(p) → ℤ_p`, `q ↦ 1`. -/
private def witnessBase : Sp p →+* ℤ_[p.val] :=
  IsLocalization.lift (M := primeToDenoms p)
    (g := Polynomial.eval₂RingHom (Int.castRingHom ℤ_[p.val]) 1) (by
      rintro ⟨_, n, hn, rfl⟩
      have hle : Submonoid.closure {n : ℤ | ¬ (p.val : ℤ) ∣ n} ≤
          (IsUnit.submonoid ℤ_[p.val]).comap (Int.castRingHom ℤ_[p.val]).toMonoidHom :=
        Submonoid.closure_le.mpr fun m hm ↦ witness_isUnit_intCast p m hm
      have hu : IsUnit (n : ℤ_[p.val]) := hle hn
      simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast, map_intCast]
        using hu)

private theorem witnessBase_algebraMap (s : S) :
    witnessBase p (algebraMap S (Sp p) s) = Polynomial.eval₂ (Int.castRingHom ℤ_[p.val]) 1 s :=
  IsLocalization.lift_eq _ _

/-- `S_(p)[x] → ℤ_p`, `xᵢ ↦ t`, `q ↦ 1`. -/
private def witnessEval (t : ℤ_[p.val]) : Pₚ[e] →+* ℤ_[p.val] :=
  MvPolynomial.eval₂Hom (witnessBase p) fun _ ↦ t

private theorem witnessEval_algebraMap (t : ℤ_[p.val]) (s : S) :
    witnessEval (e := e) p t (algebraMap S Pₚ[e] s) =
      Polynomial.eval₂ (Int.castRingHom ℤ_[p.val]) 1 s := by
  rw [MvPolynomial.algebraMap_apply, witnessEval, MvPolynomial.eval₂Hom_C, witnessBase_algebraMap]

private theorem witnessEval_adams (t : ℤ_[p.val]) (ht : t ^ p.val = t) (x : Pₚ[e]) :
    witnessEval p t ((toricAmbient p e).lambda.adams p.val x) = witnessEval p t x := by
  let := (toricAmbient p e).deltaRing p
  rw [← ADII.Ambient.frobenius_deltaRing]
  suffices H : (witnessEval p t).comp (DeltaRing.frobenius p.val Pₚ[e]) = witnessEval p t from
    RingHom.congr_fun H x
  refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
  · have hc : ((witnessEval (e := e) p t).comp ((DeltaRing.frobenius p.val Pₚ[e]).comp
        MvPolynomial.C)) = (witnessEval (e := e) p t).comp MvPolynomial.C := by
      refine IsLocalization.ringHom_ext (primeToDenoms p) (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
      · exact RingHom.congr_fun (RingHom.ext_int (((witnessEval p t).comp
          ((DeltaRing.frobenius p.val Pₚ[e]).comp MvPolynomial.C)).comp
            ((algebraMap S (Sp p)).comp Polynomial.C))
          (((witnessEval p t).comp MvPolynomial.C).comp
            ((algebraMap S (Sp p)).comp Polynomial.C))) a
      · have hq := toricFrobenius_q p e
        rw [MvPolynomial.algebraMap_apply] at hq
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [hq, map_pow, ← MvPolynomial.algebraMap_apply, witnessEval_algebraMap,
          Polynomial.eval₂_X, one_pow]
    exact RingHom.congr_fun hc c
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [toricFrobenius_X, map_pow, witnessEval, MvPolynomial.eval₂Hom_X', ht]

private theorem witnessEval_qInt (t : ℤ_[p.val]) :
    witnessEval (e := e) p t (algebraMap S Pₚ[e] (qInt p.val)) = p.val := by
  rw [witnessEval_algebraMap, ADII.qInt_eq_sum, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_X_pow, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]

private theorem witnessEval_denoms (t : ℤ_[p.val]) (ht : t ^ p.val = t) :
    (toricAmbient p e).denoms p ≤ (IsUnit.submonoid ℚ_[p.val]).comap
      (PadicInt.Coe.ringHom.comp (witnessEval p t)).toMonoidHom := by
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rw [Submonoid.map_le_iff_le_comap]
    intro k hk
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, eq_intCast, map_intCast, isUnit_iff_ne_zero, ne_eq, Int.cast_eq_zero]
    exact nonZeroDivisors.ne_zero hk
  · rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Submonoid.mem_comap, IsUnit.mem_submonoid_iff,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_comp, Function.comp_apply]
    have hj : witnessEval p t (((toricAmbient p e).lambda.adams p.val)^[j]
        (algebraMap S Pₚ[e] (qInt p.val))) = p.val := by
      induction j with
      | zero => exact witnessEval_qInt p t
      | succ j ih => rw [Function.iterate_succ_apply', witnessEval_adams p t ht, ih]
    rw [hj, isUnit_iff_ne_zero, map_natCast, ne_eq, Nat.cast_eq_zero]
    exact p.property.ne_zero

/-- `P_loc → ℚ_p`, `xᵢ ↦ t`, `q ↦ 1`. -/
private def witnessLoc (t : ℤ_[p.val]) (ht : t ^ p.val = t) : Ploc[e] →+* ℚ_[p.val] :=
  IsLocalization.lift (M := (toricAmbient p e).denoms p)
    (g := PadicInt.Coe.ringHom.comp (witnessEval p t)) fun s ↦ witnessEval_denoms p t ht s.2

private theorem witnessLoc_algebraMap (t : ℤ_[p.val]) (ht : t ^ p.val = t) (x : Pₚ[e]) :
    witnessLoc p t ht (algebraMap Pₚ[e] Ploc[e] x) = (witnessEval p t x : ℚ_[p.val]) :=
  IsLocalization.lift_eq _ _

private theorem witnessLoc_frobenius (t : ℤ_[p.val]) (ht : t ^ p.val = t) (z : Ploc[e]) :
    letI := (toricAmbient p e).localizationDelta p
    witnessLoc p t ht (DeltaRing.frobenius p.val Ploc[e] z) = witnessLoc p t ht z := by
  let := (toricAmbient p e).deltaRing p
  let := (toricAmbient p e).localizationDelta p
  suffices H : (witnessLoc p t ht).comp (DeltaRing.frobenius p.val Ploc[e]) = witnessLoc p t ht from
    RingHom.congr_fun H z
  refine IsLocalization.ringHom_ext ((toricAmbient p e).denoms p) (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [← ((toricAmbient p e).localizationCoeff_isDeltaMap p).map_frobenius, witnessLoc_algebraMap,
    witnessLoc_algebraMap, ADII.Ambient.frobenius_deltaRing, witnessEval_adams p t ht]

private theorem witnessLoc_fraction (t : ℤ_[p.val]) (ht : t ^ p.val = t) (x : Pₚ[e]) :
    witnessLoc p t ht ((toricAmbient p e).fraction p x) * p.val = (witnessEval p t x : ℚ_[p.val]) := by
  have hmk := IsLocalization.mk'_spec (Localization ((toricAmbient p e).denoms p))
    ((toricAmbient p e).lambda.adams p.val x)
    (⟨algebraMap S Pₚ[e] (qInt p.val), (le_sup_right : Submonoid.closure _ ≤ _)
      (Submonoid.subset_closure ⟨0, rfl⟩)⟩ : (toricAmbient p e).denoms p)
  dsimp only at hmk
  have hd : witnessLoc p t ht (algebraMap Pₚ[e] Ploc[e] (algebraMap S Pₚ[e] (qInt p.val))) =
      p.val := by
    rw [witnessLoc_algebraMap, witnessEval_qInt, PadicInt.coe_natCast]
  rw [← hd, ← map_mul, ADII.Ambient.fraction, Localization.mk_eq_mk', hmk, witnessLoc_algebraMap,
    witnessEval_adams p t ht]

/-- With `t = 0`, `E^alg(P, (x₀))` lands in `ℤ_p`. -/
private theorem witnessLoc_envelopeAlg (z : Ploc[1])
    (hz : z ∈ envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])})) :
    ∃ r : ℤ_[p.val], witnessLoc p 0 (zero_pow p.property.ne_zero) z = r := by
  let := (toricAmbient p 1).localizationDelta p
  set Θ := witnessLoc p (0 : ℤ_[p.val]) (zero_pow p.property.ne_zero) (e := 1)
  let A : Subring Ploc[1] := PadicInt.Coe.ringHom.range.comap Θ
  have hA (w : Ploc[1]) : w ∈ A ↔ ∃ r : ℤ_[p.val], Θ w = r := by
    simp only [A, Subring.mem_comap, RingHom.mem_range, PadicInt.Coe.ringHom_apply, eq_comm]
  refine (hA z).mp (envelopeAlg_le p _ A (fun x ↦ ?_) (fun x hx ↦ ?_) (fun w hw ↦ ?_) hz)
  · exact (hA _).mpr ⟨_, witnessLoc_algebraMap p _ _ x⟩
  · refine (hA _).mpr ⟨0, ?_⟩
    have hx0 : witnessEval p (0 : ℤ_[p.val]) x = 0 := by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [map_mul, witnessEval, MvPolynomial.eval₂Hom_X', mul_zero]
    have h := witnessLoc_fraction p (0 : ℤ_[p.val]) (zero_pow p.property.ne_zero) x
    rw [hx0, PadicInt.coe_zero] at h
    rw [PadicInt.coe_zero]
    exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr p.property.ne_zero)
  · obtain ⟨r, hr⟩ := (hA w).mp hw
    obtain ⟨s, hs⟩ := witness_fermat p r
    refine (hA _).mpr ⟨s, ?_⟩
    have hδ := DeltaRing.frobenius_apply (p := p.val) w
    have h := congrArg Θ hδ
    rw [witnessLoc_frobenius, map_add, map_mul, map_pow, map_natCast, hr] at h
    have h2 : (p.val : ℚ_[p.val]) * Θ (DeltaRing.delta p.val w) = (p.val : ℚ_[p.val]) * s := by
      have h3 := congrArg (fun r : ℤ_[p.val] ↦ (r : ℚ_[p.val])) hs
      simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul, PadicInt.coe_natCast] at h3
      rw [← h3]
      linear_combination -h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero) h2

end WitnessHelpers

/-- Paper: Complete Definition A.4.1.4, p. 506. Joint non-vacuity: for `p` and the ideal of the variable in
`S_(p)[x]`, the adjoined element `φ(x)/d = xᵖ/[p]_q` lies in `E^alg` but not in `P`, and the
rectangular quotient at precision `(1, 1)` is nonzero. -/
theorem envelope_witness :
    ∃ x ∈ envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}),
      x ∉ Set.range (algebraMap Pₚ[1] Ploc[1]) ∧
      Nontrivial (envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}) ⧸
        rectIdeal p (envelopeAlg p (Ideal.span {(MvPolynomial.X 0 : Pₚ[1])})) 1 1) := by
  set I₀ : Ideal Pₚ[1] := Ideal.span {(MvPolynomial.X 0 : Pₚ[1])}
  have hp0 : (0 : ℤ_[p.val]) ^ p.val = 0 := zero_pow p.property.ne_zero
  refine ⟨(toricAmbient p 1).fraction p (MvPolynomial.X 0), ?_, ?_, ?_⟩
  · rw [envelopeAlg_eq_adjoin]
    exact Algebra.subset_adjoin ⟨_, Ideal.mem_span_singleton_self _, 0, rfl⟩
  · rintro ⟨y, hy⟩
    have h1 := witnessLoc_fraction (e := 1) p (1 : ℤ_[p.val]) (one_pow _) (MvPolynomial.X 0)
    have hX : witnessEval p (1 : ℤ_[p.val]) (MvPolynomial.X (0 : Fin 1)) = 1 := by
      rw [witnessEval, MvPolynomial.eval₂Hom_X']
    rw [← hy, witnessLoc_algebraMap, hX, ← PadicInt.coe_natCast, ← PadicInt.coe_mul] at h1
    exact witness_mul_p_ne_one p _ (PadicInt.ext h1)
  · rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : envelopeAlg p I₀) ∈ rectIdeal p (envelopeAlg p I₀) 1 1 := htop ▸ Submodule.mem_top
    rw [rectIdeal, pow_one, pow_one] at h1
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h1
    obtain ⟨α, hα⟩ := witnessLoc_envelopeAlg p a.1 a.2
    have hh : witnessLoc p 0 hp0 ((algebraMap S (envelopeAlg p I₀) h : envelopeAlg p I₀) : Ploc[1]) =
        0 := by
      rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply S Pₚ[1] Ploc[1],
        witnessLoc_algebraMap, witnessEval_algebraMap, h, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_one, sub_self, PadicInt.coe_zero]
    have h2 := congrArg (fun z : envelopeAlg p I₀ ↦ witnessLoc p 0 hp0 (z : Ploc[1])) hab
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubringClass.coe_natCast, Subalgebra.coe_one,
      map_add, map_mul, map_natCast, map_one, hh, mul_zero, add_zero, hα] at h2
    rw [← PadicInt.coe_natCast, ← PadicInt.coe_mul, ← PadicInt.coe_one] at h2
    exact witness_mul_p_ne_one p _ (PadicInt.ext h2)

end Envelope

end Masullo.ADI.Primewise
