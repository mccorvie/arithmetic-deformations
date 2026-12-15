module

public import Masullo.PartII.Chapter3.PrimeBase.UniversalEnvelope
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.AdicCompletion.Completeness
import StacksFrontier.Homology.DerivedComplete.CompleteAdic
import TauCeti.RingTheory.AdicCompletion.Pow

/-! The cyclotomic prism with the doubled closed fibre of ADIV Example 4.1.3. -/

noncomputable section
namespace Masullo.ADIV.Torus
open PowerSeries TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section
variable {B : Type} [CommRing B]

private theorem bounded [IsNoetherianRing B] (p : Nat.Primes) :
    ∃ c, TorsionBound p c B := by
  obtain ⟨c, hc⟩ := (LinearMap.mulLeft B (p.val : B)).eventually_iSup_ker_pow_eq.exists
  refine ⟨c, fun x ⟨n, _, hx⟩ => ?_⟩
  have h := (le_iSup (fun m : ℕ => LinearMap.ker (LinearMap.mulLeft B (p.val : B) ^ m)) n).trans hc.le
  simp only [nsmul_eq_mul, Nat.cast_pow] at hx ⊢
  simp only [LinearMap.pow_mulLeft] at h
  exact h hx

private theorem torsionFree [IsAddTorsionFree B] (k : ℕ) :
    IsAddTorsionFree (PowerSeries B ⧸ Ideal.span {(X : PowerSeries B) ^ k}) := by
  refine ⟨fun n hn x y _ h => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_nsmul, ← map_nsmul] at h
  rw [Ideal.Quotient.eq] at h ⊢
  simp only [Ideal.mem_span_singleton, X_pow_dvd_iff, map_sub, sub_eq_zero,
    map_nsmul] at h ⊢
  exact fun i hi => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (h i hi)

private theorem ker_map (p : ℕ) (f : PowerSeries B)
    (h : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : B)})) f = 0) :
    (p : PowerSeries B) ∣ f := by
  have hd (n : ℕ) : (p : B) ∣ coeff n f := by
    have e := congrArg (coeff n) h
    rwa [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at e
  choose b hb using hd
  refine ⟨mk b, PowerSeries.ext fun n => ?_⟩
  rw [← map_natCast (C : B →+* PowerSeries B), coeff_C_mul, coeff_mk, hb]

private theorem firstOrder (x : B) (hx : x ^ 2 = 0) (n : ℕ) :
    2 * QCrys.qInteger (1 + x) n = n * (2 + ((n : B) - 1) * x) := by
  have hp (m : ℕ) : (1 + x) ^ m = 1 + m * x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      linear_combination (m : B) * hx
  induction n with
  | zero => simp [QCrys.qInteger_eq_sum]
  | succ n ih =>
    rw [QCrys.qInteger_eq_sum, Finset.sum_range_succ, ← QCrys.qInteger_eq_sum, hp, Nat.cast_succ]
    linear_combination ih

end

local notation "D" => Localization.Away (2 : ℤ)
local notation "A" => PowerSeries D
local notation "t" => (X : A)
local notation "q" => (1 + t)
local notation "I" => (Ideal.span {t ^ 2})

private theorem valid (n : ℕ) : HasSubst (q ^ n - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private def ψ (n : ℕ) : A →+* A := (substAlgHom (R := D) (valid n)).toRingHom

private theorem psi_subst (n : ℕ) (x : A) : ψ n x = subst (q ^ n - 1) x :=
  congrFun (coe_substAlgHom (R := D) (valid n)) x

private theorem psi_q (n : ℕ) : ψ n q = q ^ n := by
  rw [map_add, map_one, psi_subst, subst_X (valid n), add_comm, sub_add_cancel]

private theorem psi_mul (n m : ℕ) (x : A) : ψ n (ψ m x) = ψ (n*m) x := by
  rw [psi_subst, psi_subst, subst_comp_subst_apply (valid m) (valid n),
    ← psi_subst, map_sub, map_pow, psi_q, map_one, ← pow_mul, psi_subst]

private theorem psi_frob (p : Nat.Primes) (x : A) : (p.val : A) ∣ ψ p.val x - x ^ p.val := by
  let R := D ⧸ Ideal.span {(p.val : D)}
  let π : D →+* R := Ideal.Quotient.mk _
  apply ker_map
  change PowerSeries.map π _ = _
  cases subsingleton_or_nontrivial R with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    let : Fact p.val.Prime := ⟨p.property⟩
    have : CharP R p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr (by
      rw [← map_natCast π]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    have : CharP (PowerSeries R) p.val := charP_of_injective_ringHom C_injective _
    have hπ : (frobenius R p.val).comp π = π :=
      IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) (Subsingleton.elim _ _)
    have hf : frobenius R p.val = RingHom.id R :=
      RingHom.ext fun z => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact RingHom.congr_fun hπ a
    have he : PowerSeries.map π (ψ p.val x) =
        subst (PowerSeries.map π (q ^ p.val - 1)) (PowerSeries.map π x) := by
      rw [psi_subst]
      exact PowerSeries.map_subst (valid _) x
    rw [map_sub, sub_eq_zero, he, map_pow, map_sub, map_pow, map_add, map_one, map_X,
      add_pow_char, one_pow, add_sub_cancel_left, ← expand_apply _ p.property.ne_zero,
      ← map_frobenius_expand _ p.property.ne_zero, hf, PowerSeries.map_id, id_eq]

private theorem qInteger_mod (p : Nat.Primes) :
    (p.val : A) ∣ QCrys.qInteger q p.val - t ^ (p.val - 1) := by
  let π := PowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p.val : D)}))
  apply ker_map
  have he : π (ψ p.val t - t ^ p.val) = 0 := by
    obtain ⟨a, ha⟩ := psi_frob p t
    have hz : π (p.val : A) = 0 := by
      rw [← map_natCast (C : D →+* A), PowerSeries.map_C]
      exact (congrArg C (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self (p.val : D)))).trans (map_zero _)
    rw [ha, map_mul, hz, zero_mul]
  apply mul_X_injective
  change π _ * X = 0 * X
  rw [← show π t = X from PowerSeries.map_X _, ← map_mul, zero_mul, sub_mul, ← pow_succ,
    Nat.sub_add_cancel p.property.one_le]
  have h : QCrys.qInteger q p.val * t = ψ p.val t := by
    simpa only [add_sub_cancel_left, psi_subst, subst_X (valid _)] using
      QCrys.qInteger_mul_sub_one q p.val
  rw [h, he]

private theorem oriented (p : Nat.Primes) :
    ∃ d : A, Ideal.span {d} = Ideal.span {QCrys.qInteger q p.val} ∧
      Ideal.Quotient.mk I d = p.val := by
  have h₂ : IsUnit (2 : D) := by
    simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := D) (2 : ℤ)
  let u : A := 2 + ((p.val : A) - 1) * t
  have hu : IsUnit u := isUnit_iff_constantCoeff.mpr (by unfold u; rw [map_add, map_mul, constantCoeff_X, mul_zero, add_zero, map_ofNat]; exact h₂)
  have h₂' : IsUnit (2 : A) := isUnit_iff_constantCoeff.mpr (by rw [map_ofNat]; exact h₂)
  let π := Ideal.Quotient.mk I
  refine ⟨(2 * QCrys.qInteger q p.val) * ↑hu.unit⁻¹, ?_, ?_⟩
  · rw [Ideal.span_singleton_mul_right_unit hu.unit⁻¹.isUnit, Ideal.span_singleton_mul_left_unit h₂']
  · apply (hu.map π).mul_left_inj.mp
    change π _ * π u = _ * π u
    rw [← map_mul, mul_assoc, hu.val_inv_mul, mul_one, map_mul, map_ofNat, QCrys.map_qInteger,
      map_add, map_one]
    have hπ : π t ^ 2 = 0 := (map_pow π t 2).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    simpa only [u, map_add, map_mul, map_ofNat, map_sub, map_natCast, map_one] using
      firstOrder _ hπ p.val

private theorem hfac (n : ℕ) :
    ψ n (t ^ 2) = QCrys.qInteger q n ^ 2 * t ^ 2 := by
  rw [map_pow, ← mul_pow, psi_subst, subst_X (valid n)]
  apply congrArg (· ^ 2)
  simpa only [add_sub_cancel_left] using (QCrys.qInteger_mul_sub_one q n).symm

private theorem levels (p : Nat.Primes) {r : ℕ} (hr : 2*r ≤ p.val - 1) :
    Ideal.span {QCrys.qInteger q p.val} ≤ Ideal.span {(p.val : A)} ⊔ I ^ r := by
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  rw [← sub_add_cancel (QCrys.qInteger q p.val) (t ^ (p.val - 1))]
  refine Submodule.add_mem_sup (Ideal.mem_span_singleton.mpr (qInteger_mod p)) ?_
  rw [Ideal.span_singleton_pow, ← pow_mul, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ hr

/-- Paper: Complete Example II.3.4.2.4, p. 185. The cyclotomic substitutions and the
Cartier ideals admit an orientation modulo the square of the parameter. -/
public theorem base :
    ∃ G : GlobalPrism A, Nonempty (Normalization G) ∧
      G.I = I ∧ G.IsICrystalline ∧
      ∀ p : Nat.Primes, G.J p = Ideal.span {QCrys.qInteger q p.val} ∧
        ∀ z : A, G.phi p z = subst (q ^ p.val - 1) z := by
  have : IsDomain D := IsLocalization.Away.isDomain D (by decide : (2 : ℤ) ≠ 0)
  have hinj : Function.Injective (algebraMap ℤ D) := IsLocalization.injective D
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (by decide : (2 : ℤ) ≠ 0)) :
      Submonoid.powers (2 : ℤ) ≤ nonZeroDivisors ℤ)
  have : CharZero D := charZero_of_injective_ringHom hinj
  have : IsAddTorsionFree D := ⟨fun n hn x y _ h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : D) ≠ 0) (by simpa only [nsmul_eq_mul] using h)⟩
  have : IsAddTorsionFree A := by
    refine ⟨fun n hn x y _ h => PowerSeries.ext fun i => ?_⟩
    exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
      (by simpa only [map_nsmul] using congrArg (coeff i) h)
  obtain ⟨Λ, hs, hψ⟩ := specialLambda_of_frobenius_lifts ψ (fun z => by
    rw [psi_subst, pow_one, add_sub_cancel_left, X_subst]) psi_mul psi_frob
  have he (n : ℕ) (hn : n ≠ 0) : hs.adamsRingHom hn = ψ n :=
    RingHom.ext fun z => (congrFun (hs.coe_adamsRingHom hn) z).trans (hψ n hn z)
  have hc : IsAdicComplete I A := by
    rw [← Ideal.span_singleton_pow]
    exact IsAdicComplete.pow (by decide)
  let J (p : Nat.Primes) := Ideal.span {QCrys.qInteger q p.val}
  have hj (p : Nat.Primes) : Module.Invertible A (J p) := by
    let d := QCrys.qInteger q p.val
    have hd : d ≠ 0 := by
      intro e
      have h := congrArg constantCoeff e
      rw [QCrys.map_qInteger, map_add, map_one, constantCoeff_X, add_zero,
        QCrys.qInteger_one_left, map_zero] at h
      exact p.property.ne_zero (Nat.cast_eq_zero.mp h)
    let l := LinearMap.toSpanSingleton A A d
    have hl : Function.Injective l := fun _ _ h => mul_right_cancel₀ hd h
    exact Module.Invertible.congr (LinearEquiv.ofInjective l hl ≪≫ₗ
      LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton d))
  have hr (p : Nat.Primes) : J p ≤ (Ideal.span {(p.val : A)} ⊔ I).radical := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hx : t ∈ (Ideal.span {(p.val : A)} ⊔ I).radical :=
      ⟨2, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
    rw [← sub_add_cancel (QCrys.qInteger q p.val) (t ^ (p.val - 1))]
    exact Ideal.add_mem _ (Ideal.le_radical (Ideal.mem_sup_left
      (Ideal.mem_span_singleton.mpr (qInteger_mod p)))) (Ideal.pow_mem_of_mem _ hx _
        (by have := p.property.two_le; omega))
  let G : GlobalPrism A :=
    { lambda := Λ
      special := hs
      «I» := I
      J := J
      locallyPrincipal := ⟨{1}, by simp, fun _ _ => by
        rw [Ideal.map_span, Set.image_singleton]; infer_instance⟩
      complete := (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A I A).1 hc
      cartier := hj
      map_I_le := fun p => by
        rw [he, Ideal.map_span, Set.image_singleton, hfac, Ideal.span_singleton_le_iff_mem,
          Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
      le_radical := hr
      prime_mem := fun p => by
        rw [he]
        simpa only [J, Ideal.map_span, Set.image_singleton, ← Ideal.span_insert,
          QCrys.map_qInteger, psi_q] using QCrys.natCast_mem_span_qInteger_qInteger_pow q p.val }
  choose d hd hres using oriented
  let N : Normalization G :=
    { bounded := fun p => bounded p
      noetherian := inferInstance
      complete := hc
      principal := Or.inr ⟨t ^ 2, X_pow_mul_injective, rfl⟩
      torsionFree := torsionFree 2
      adams_I := fun n hn => by
        change (I).map (hs.adamsRingHom hn) ≤ I
        rw [he, Ideal.map_span, Set.image_singleton, hfac, Ideal.span_singleton_le_iff_mem,
          Ideal.mem_span_singleton]
        exact dvd_mul_left _ _
      d := d
      generates := hd
      residue := hres }
  refine ⟨G, ⟨N⟩, rfl, ?_, fun p => ⟨rfl, fun z =>
    (RingHom.congr_fun (he p.val p.property.ne_zero) z).trans (psi_subst _ _)⟩⟩
  intro r _
  apply (Set.finite_le_nat (2*r)).of_injOn (f := fun p : Nat.Primes => p.val)
  · intro p hp
    by_contra hn
    exact hp (levels p (by change ¬ p.val ≤ 2*r at hn; omega))
  · exact fun _ _ _ _ h => Subtype.ext h

end Masullo.ADIV.Torus
