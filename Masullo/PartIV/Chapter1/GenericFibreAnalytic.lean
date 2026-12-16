module

public import Masullo.PartIV.Chapter1.GenericFibreCovers
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.RingTheory.Valuation.Continuous.Basic
import Masullo.PartIV.Chapter1.GenericFibreAnalytic_Imports

/-! Complete Remark IV.1.2.1.1, p. 380. Gauss valuations and analytic cover models. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

section

private theorem gaussContinuity {R : Type*} [CommRing R] (ν : MulRingSeminorm (PowerSeries R))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hX : ν PowerSeries.X = r)
    (hbound : ∀ f, ν f ≤ 1) :
    let I := Ideal.span {(PowerSeries.X : PowerSeries R)}
    letI := I.adicTopology
    Continuous ν := by
  let I := Ideal.span {(PowerSeries.X : PowerSeries R)}
  let : TopologicalSpace (PowerSeries R) := I.adicTopology
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr₁
  have hmem := (I.hasBasis_nhds_adic f).mem_of_mem (i := n) trivial
  filter_upwards [hmem] with g hg
  obtain ⟨d, hd, rfl⟩ := hg
  have hd' : d ∈ Ideal.span {PowerSeries.X ^ n} := by
    have hd₀ : d ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} ^ n := hd
    rwa [Ideal.span_singleton_pow] at hd₀
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hd'
  rw [Real.dist_eq]
  refine (abs_sub_map_le_sub ν _ _).trans_lt ?_
  simp only [add_sub_cancel_left, map_mul, map_pow, hX]
  exact (mul_le_of_le_one_right (pow_nonneg hr₀ n) (hbound q)).trans_lt hn

private theorem gaussGreatest {R : Type*} [NormedRing R] {r : ℝ} (hr : 0 < r)
    (f : PowerSeries R) (hf : f.IsRestricted r) :
    IsGreatest (Set.range fun i : ℕ ↦ ‖PowerSeries.coeff i f‖ * r ^ i)
      (f.gaussNorm norm r) := by
  have hbd := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hf
  refine ⟨?_, fun _ ⟨i, hi⟩ ↦ hi ▸ PowerSeries.le_gaussNorm norm r f hbd i⟩
  by_cases hf₀ : f = 0
  · refine ⟨0, ?_⟩
    simp only [hf₀, map_zero, norm_zero, zero_mul,
      PowerSeries.gaussNorm_zero norm r (norm_zero : ‖(0 : R)‖ = 0)]
  · obtain ⟨i, hi⟩ := TauCeti.PowerSeries.exists_isDistinguished hr hf hf₀
    exact ⟨i, hi.norm_coeff_mul_pow_eq⟩

private theorem gaussSeminormExists {R : Type*} [CommRing R] [Nontrivial R]
    (v : AbsoluteValue R ℝ) (hna : IsNonarchimedean v) (hint : ∀ b, v b ≤ 1)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    letI := (Ideal.span {(PowerSeries.X : PowerSeries R)}).adicTopology
    ∃ ν : MulRingSeminorm (PowerSeries R), Continuous ν ∧ IsNonarchimedean ν ∧
      (∀ f : PowerSeries R, IsGreatest
        (Set.range fun i : ℕ ↦ v (PowerSeries.coeff i f) * r ^ i) (ν f)) ∧
      ν PowerSeries.X = r ∧ ∀ b, ν (PowerSeries.C b) = v b := by
  let : NormedRing R := v.toNormedRing
  let : NormMulClass R := ⟨v.map_mul⟩
  let : IsUltrametricDist R := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hna
  have hcoeff (f : PowerSeries R) (i : ℕ) :
      v (PowerSeries.coeff i f) * r ^ i ≤ r ^ i :=
    mul_le_of_le_one_left (pow_nonneg hr₀.le i) (hint _)
  have hres (f : PowerSeries R) : f.IsRestricted r := by
    apply (PowerSeries.isRestricted_iff' r f).mpr
    exact squeeze_zero (fun i ↦ mul_nonneg (v.nonneg _) (pow_nonneg hr₀.le i))
      (hcoeff f) (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀.le hr₁)
  have hna' : IsNonarchimedean (PowerSeries.gaussNorm v r : PowerSeries R → ℝ) := fun f g ↦
    PowerSeries.gaussNorm_add_le_max v r f g hr₀.le v.nonneg hna
      (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hres f))
      (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hres g))
  have hC (b : R) : (PowerSeries.C b).gaussNorm v r = v b := by
    rw [← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.gaussNorm_monomial v b hr₀.le,
      pow_zero, mul_one]
  let ν : MulRingSeminorm (PowerSeries R) :=
    { toFun := PowerSeries.gaussNorm v r
      map_zero' := PowerSeries.gaussNorm_zero v r (map_zero v)
      map_one' := by rw [← map_one (PowerSeries.C (R := R)), hC, map_one]
      map_mul' := fun f g ↦ TauCeti.PowerSeries.gaussNorm_mul_of_isRestricted hr₀ (hres f) (hres g)
      add_le' := fun f g ↦ (hna' f g).trans (max_le_add_of_nonneg
        (PowerSeries.gaussNorm_nonneg v r f v.nonneg) (PowerSeries.gaussNorm_nonneg v r g v.nonneg))
      neg' := fun f ↦ by simp only [PowerSeries.gaussNorm_eq, map_neg, v.map_neg] }
  have hX : ν PowerSeries.X = r := calc
    ν PowerSeries.X = (PowerSeries.X : PowerSeries R).gaussNorm v r := rfl
    _ = r := by
      rw [PowerSeries.X_eq, PowerSeries.gaussNorm_monomial v 1 hr₀.le, map_one, pow_one, one_mul]
  have hbound (f : PowerSeries R) : ν f ≤ 1 := by
    obtain ⟨i, hi⟩ := (gaussGreatest hr₀ f (hres f)).1
    calc
      ν f = v (PowerSeries.coeff i f) * r ^ i := hi.symm
      _ ≤ r ^ i := hcoeff f i
      _ ≤ 1 := pow_le_one₀ hr₀.le hr₁.le
  exact ⟨ν, gaussContinuity ν hr₀.le hr₁ hX hbound, hna',
    fun f ↦ gaussGreatest hr₀ f (hres f), hX, hC⟩

end

section IntegralStructureRemark

/-- Paper: Complete Remark IV.1.2.1.1 (`iv:genplus`), p. 380. Given a nontrivial finite-place
absolute value `v` on `K` and `0 < r < 1`, the Gauss valuation
`|∑_i b_i h^i|_r = max_i |b_i|_v r^i` defines a continuous multiplicative ultrametric norm on
`PowerSeries (integralClosure ℤ K)` with `|h|_r = r` in which some nonzero integral constant
`b` satisfies `|b|_r < |h|_r`. The topology on the integral series is `h`-adic. -/
theorem gaussValuation_integralSeries_param_gt_const (K : Type u) [Field K] [CharZero K]
    (v : AbsoluteValue K ℝ) (hna : IsNonarchimedean v)
    (hint : ∀ b : integralClosure ℤ K, v (b : K) ≤ 1)
    (hnt : ∃ b : integralClosure ℤ K, b ≠ 0 ∧ v (b : K) < 1)
    (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) :
    let O := integralClosure ℤ K
    letI := (Ideal.span {(PowerSeries.X : PowerSeries O)}).adicTopology
    ∃ ν : MulRingSeminorm (PowerSeries O),
      Continuous ν ∧ IsNonarchimedean ν ∧
      (∀ f : PowerSeries O, IsGreatest
        (Set.range fun i : ℕ ↦ v ((PowerSeries.coeff i f : O) : K) * r ^ i) (ν f)) ∧
      ν PowerSeries.X = r ∧
      ∃ b : O, b ≠ 0 ∧ ν (PowerSeries.C b) < ν PowerSeries.X := by
  let w : AbsoluteValue (integralClosure ℤ K) ℝ :=
    v.comp (f := (integralClosure ℤ K).val.toRingHom) Subtype.val_injective
  have hw : IsNonarchimedean w := fun a b ↦ hna (a : K) (b : K)
  obtain ⟨ν, hc, hν, hmax, hX, hC⟩ := gaussSeminormExists w hw hint hr₀ hr₁
  obtain ⟨b, hb, hvb⟩ := hnt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr₀ hvb
  refine ⟨ν, hc, hν, hmax, hX, b ^ n, pow_ne_zero n hb, ?_⟩
  rw [hC, hX, map_pow]
  exact hn

/-- Paper: Complete Remark IV.1.2.1.1 (`iv:genplus`), p. 380. At the 2-adic
place of the rationals, the Gauss value of the constant 2 is smaller than that
of the parameter of radius 3/4. -/
theorem gaussExample :
    let O := integralClosure ℤ ℚ
    letI := (Ideal.span {(PowerSeries.X : PowerSeries O)}).adicTopology
    ∃ ν : MulRingSeminorm (PowerSeries O),
      Continuous ν ∧ IsNonarchimedean ν ∧
      (∀ f : PowerSeries O, IsGreatest
        (Set.range fun i : ℕ ↦ (padicNorm 2 ((PowerSeries.coeff i f : O) : ℚ) : ℝ) *
          (3 / 4 : ℝ) ^ i) (ν f)) ∧
      ν (PowerSeries.C (2 : O)) = 1 / 2 ∧ ν PowerSeries.X = 3 / 4 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let v := Rat.AbsoluteValue.padic 2
  let w : AbsoluteValue (integralClosure ℤ ℚ) ℝ :=
    v.comp (f := (integralClosure ℤ ℚ).val.toRingHom) Subtype.val_injective
  have hna : IsNonarchimedean w := fun a b ↦ by
    change (padicNorm 2 ((a : ℚ) + (b : ℚ)) : ℝ) ≤
      max (padicNorm 2 (a : ℚ) : ℝ) (padicNorm 2 (b : ℚ) : ℝ)
    exact_mod_cast padicNorm.nonarchimedean (p := 2) (q := (a : ℚ)) (r := (b : ℚ))
  have hbound (b : integralClosure ℤ ℚ) : w b ≤ 1 := by
    obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp b.property
    change v (b : ℚ) ≤ 1
    rw [← hn]
    exact Rat.AbsoluteValue.padic_le_one 2 n
  obtain ⟨ν, hc, hν, hmax, hX, hC⟩ :=
    gaussSeminormExists w hna hbound (r := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨ν, hc, hν, hmax, (hC 2).trans ?_, hX⟩
  change (padicNorm 2 (2 : ℚ) : ℝ) = 1 / 2
  have hp : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ :=
    padicNorm.padicNorm_p_of_prime (p := 2)
  rw [hp, Rat.cast_inv, Rat.cast_ofNat, one_div]

/-- In the Laurent field, a power series retains its coefficients at nonnegative indices. -/
lemma ofPowerSeries_coeff_nat {K : Type u} [Field K] (p : PowerSeries K) (m : ℕ) :
    (HorizontalField.toLaurentSeries K (HorizontalField.ofPowerSeries K p)).coeff (m : ℤ) =
      PowerSeries.coeff m p := by
  change (HahnSeries.embDomain Nat.castOrderEmbedding
    (HahnSeries.toPowerSeries.symm p)).coeff (Nat.castOrderEmbedding m) = _
  rw [HahnSeries.embDomain_coeff]
  rfl

/-- The inclusion of power series into the Laurent field preserves the constant coefficient. -/
lemma ofPowerSeries_coeff_zero {K : Type u} [Field K] (p : PowerSeries K) :
    (HorizontalField.toLaurentSeries K (HorizontalField.ofPowerSeries K p)).coeff 0 =
      PowerSeries.coeff 0 p :=
  ofPowerSeries_coeff_nat p 0

/-- Paper: Complete Remark IV.1.2.1.1, eq. (IV.1.2.1.2) (`iv:genrefined`), p. 380. The refined
ring of integral elements `𝓞_K + z K⟦z⟧ ⊆ K((z))`, where `𝓞_K = integralClosure ℤ K` (equal to
`𝓞_K` for a number field and `ℤ̄` for `k = H̄`). -/
@[expose] def refinedPlusSubring (K : Type u) [Field K] : Subring (HorizontalField K) where
  carrier := { f : HorizontalField K |
    f ∈ HorizontalField.powerSeriesSubring K ∧
    (HorizontalField.toLaurentSeries K f).coeff 0 ∈ integralClosure ℤ K }
  mul_mem' {f g} hf hg := by
    refine ⟨Subring.mul_mem _ hf.1 hg.1, ?_⟩
    rcases hf.1 with ⟨pf, -, rfl⟩
    rcases hg.1 with ⟨pg, -, rfl⟩
    have hf0 : PowerSeries.coeff 0 pf ∈ integralClosure ℤ K := by
      rw [← ofPowerSeries_coeff_zero pf]; exact hf.2
    have hg0 : PowerSeries.coeff 0 pg ∈ integralClosure ℤ K := by
      rw [← ofPowerSeries_coeff_zero pg]; exact hg.2
    have hmul :
        (HorizontalField.toLaurentSeries K
          (HorizontalField.ofPowerSeries K pf * HorizontalField.ofPowerSeries K pg)).coeff 0 =
        PowerSeries.coeff 0 pf * PowerSeries.coeff 0 pg := by
      rw [← map_mul, ofPowerSeries_coeff_zero (pf * pg), PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul]
    rw [hmul]
    exact Subalgebra.mul_mem _ hf0 hg0
  one_mem' := by
    refine ⟨Subring.one_mem _, ?_⟩
    change (1 : LaurentSeries K).coeff 0 ∈ integralClosure ℤ K
    simp
  add_mem' {f g} hf hg := by
    refine ⟨Subring.add_mem _ hf.1 hg.1, ?_⟩
    change (HorizontalField.toLaurentSeries K f).coeff 0 +
      (HorizontalField.toLaurentSeries K g).coeff 0 ∈ integralClosure ℤ K
    exact Subalgebra.add_mem _ hf.2 hg.2
  zero_mem' := by
    refine ⟨Subring.zero_mem _, ?_⟩
    change (0 : LaurentSeries K).coeff 0 ∈ integralClosure ℤ K
    simp
  neg_mem' {f} hf := by
    refine ⟨Subring.neg_mem _ hf.1, ?_⟩
    change -((HorizontalField.toLaurentSeries K f).coeff 0) ∈ integralClosure ℤ K
    exact Subalgebra.neg_mem _ hf.2

/-- Membership characterization for `refinedPlusSubring K = 𝓞_K + z K⟦z⟧`. -/
theorem mem_refinedPlusSubring_iff (K : Type u) [Field K] (f : HorizontalField K) :
    f ∈ refinedPlusSubring K ↔
      f ∈ HorizontalField.powerSeriesSubring K ∧
      (HorizontalField.toLaurentSeries K f).coeff 0 ∈ integralClosure ℤ K :=
  Iff.rfl

section

private def orderValuation (K : Type*) [Field K] :
    Valuation (HorizontalField K) (WithZero (Multiplicative ℤ)) :=
  Valued.v (R := LaurentSeries K)

private theorem orderValuation_le_one (K : Type*) [Field K] (x : HorizontalField K) :
    orderValuation K x ≤ 1 ↔ x ∈ HorizontalField.powerSeriesSubring K :=
  (LaurentSeries.val_le_one_iff_eq_coe K x).trans
    (HorizontalField.mem_powerSeriesSubring_iff K x).symm

private theorem orderValuation_continuous (K : Type*) [Field K] :
    (orderValuation K).IsContinuous :=
  Valued.isContinuous_v (R := LaurentSeries K)

private theorem orderValuation_X (K : Type*) [Field K] :
    orderValuation K (HorizontalField.ofPowerSeries K PowerSeries.X) = WithZero.exp (-1 : ℤ) := by
  change Valued.v (R := LaurentSeries K) (HorizontalField.toLaurentSeries K
    (HorizontalField.ofPowerSeries K PowerSeries.X)) = _
  rw [HorizontalField.toLaurentSeries_ofPowerSeries]
  simpa only [pow_one, Nat.cast_one] using LaurentSeries.valuation_X_pow (K := K) 1

private theorem orderValuation_X_lt_one (K : Type*) [Field K] :
    orderValuation K (HorizontalField.ofPowerSeries K PowerSeries.X) < 1 := by
  rw [orderValuation_X, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.mpr (by decide)

end

theorem refinedPlusSubring_isOpen (K : Type u) [Field K] :
    IsOpen ((refinedPlusSubring K : Subring (HorizontalField K)) : Set (HorizontalField K)) := by
  let z := HorizontalField.ofPowerSeries K PowerSeries.X
  have hne : orderValuation K z ≠ 0 := by
    rw [show z = HorizontalField.ofPowerSeries K PowerSeries.X from rfl, orderValuation_X]
    exact WithZero.exp_ne_zero
  apply (refinedPlusSubring K).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  refine Filter.mem_of_superset
    (((orderValuation_continuous K).isOpen_le hne).mem_nhds ?_) ?_
  · exact Set.mem_ofPred.mpr (by rw [map_zero]; exact zero_le)
  · intro f hf
    have h := Set.mem_ofPred.mp hf
    refine (mem_refinedPlusSubring_iff K f).mpr
      ⟨(orderValuation_le_one K f).mp (h.trans (orderValuation_X_lt_one K).le), ?_⟩
    have h' : Valued.v (R := LaurentSeries K) (HorizontalField.toLaurentSeries K f) ≤
        WithZero.exp (-(1 : ℤ)) := h.trans_eq (orderValuation_X K)
    have hzero :=
      (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mp h' 0 (by decide)
    rw [hzero]
    exact Subalgebra.zero_mem _

theorem refinedPlusSubring_le_powerBounded (K : Type u) [Field K] :
    letI := horizontalField_isTateRing K
    refinedPlusSubring K ≤ Huber.powerBoundedSubring (HorizontalField K) :=
  fun f hf ↦ horizontalField_le_powerBounded K ((mem_refinedPlusSubring_iff K f).mp hf).1

section

private def powerSeriesConstantTerm (K : Type*) [Field K] :
    HorizontalField.powerSeriesSubring K →+* K where
  toFun f := (HorizontalField.toLaurentSeries K f).coeff 0
  map_zero' := by simp only [Subring.coe_zero, map_zero, HahnSeries.coeff_zero]
  map_one' := by simp only [Subring.coe_one, map_one, HahnSeries.coeff_one, ite_true]
  map_add' f g := by simp only [Subring.coe_add, map_add, HahnSeries.coeff_add]
  map_mul' f g := by
    obtain ⟨p, hp⟩ := (HorizontalField.mem_powerSeriesSubring_iff K _).mp f.property
    obtain ⟨q, hq⟩ := (HorizontalField.mem_powerSeriesSubring_iff K _).mp g.property
    change (HorizontalField.toLaurentSeries K ((f : HorizontalField K) * g)).coeff 0 = _
    rw [← hp, ← hq, ← map_mul, ofPowerSeries_coeff_zero]
    simp only [ofPowerSeries_coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]

end

theorem refinedPlusSubring_isIntegrallyClosed (K : Type u) [Field K] (x : HorizontalField K)
    (hx : IsIntegral (refinedPlusSubring K) x) : x ∈ refinedPlusSubring K := by
  let P := HorizontalField.powerSeriesSubring K
  let R := refinedPlusSubring K
  let i : R →+* P := Subring.inclusion fun f hf ↦ ((mem_refinedPlusSubring_iff K f).mp hf).1
  have hPi : P.subtype.comp i = R.subtype := rfl
  have hx' : (P.subtype.comp i).IsIntegralElem x := hPi.symm ▸ hx
  have hxP : x ∈ P := horizontalField_isIntegrallyClosed K x hx'.of_comp
  let y : P := ⟨x, hxP⟩
  have hy : i.IsIntegralElem y := hx'.of_map P.subtype_injective
  let c := powerSeriesConstantTerm K
  let O := integralClosure ℤ K
  let j : R →+* O := (c.comp i).codRestrict O.toSubring fun a ↦
    ((mem_refinedPlusSubring_iff K a).mp a.property).2
  have hOj : (algebraMap O K).comp j = c.comp i := rfl
  have hcy : ((algebraMap O K).comp j).IsIntegralElem (c y) := hOj.symm ▸ hy.map c
  exact (mem_refinedPlusSubring_iff K x).mpr ⟨hxP, isIntegral_trans (R := ℤ) (A := O) _ hcy.of_comp⟩

/-- Paper: Complete Remark IV.1.2.1.1, eq. (IV.1.2.1.2) (`iv:genrefined`), p. 380. The refined
generic test `T_K^+ = Spa(K((z)), 𝓞_K + z K⟦z⟧)` over `(𝓞_K, 𝓞_K)`. -/
@[expose] def refinedGenericTest (K : Type u) [Field K] :
    UniformTateTest (integralClosure ℤ K) where
  carrier := HorizontalField K
  isTateRing := horizontalField_isTateRing K
  isUniform := horizontalField_isUniform K
  plus := refinedPlusSubring K
  isOpen_plus := refinedPlusSubring_isOpen K
  le_powerBounded := refinedPlusSubring_le_powerBounded K
  isIntegrallyClosed_plus := refinedPlusSubring_isIntegrallyClosed K
  algebraMapB := (algebraMap K (HorizontalField K)).comp (integralClosure ℤ K).val.toRingHom
  map_mem_plus b := by
    refine ⟨⟨PowerSeries.C (b : K), trivial, rfl⟩, ?_⟩
    change (HorizontalField.toLaurentSeries K
      (HorizontalField.ofPowerSeries K (PowerSeries.C (b : K)))).coeff 0 ∈ integralClosure ℤ K
    rw [ofPowerSeries_coeff_zero (PowerSeries.C (b : K)), PowerSeries.coeff_zero_C]
    exact b.property

section

private theorem parameter_mul_mem_refinedPlus (K : Type*) [Field K] (g : PowerSeries K) :
    HorizontalField.ofPowerSeries K PowerSeries.X * HorizontalField.ofPowerSeries K g ∈
      refinedPlusSubring K := by
  rw [← map_mul, mem_refinedPlusSubring_iff, ofPowerSeries_coeff_zero]
  refine ⟨(HorizontalField.mem_powerSeriesSubring_iff K _).mpr ⟨_, rfl⟩, ?_⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  exact Subalgebra.zero_mem _

private theorem valuation_parameter_mul_lt_one (K : Type*) [Field K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation (HorizontalField K) Γ₀)
    (hle : ∀ a ∈ refinedPlusSubring K, v a ≤ 1)
    (hz₀ : v (HorizontalField.ofPowerSeries K PowerSeries.X) ≠ 0)
    (hz : v (HorizontalField.ofPowerSeries K PowerSeries.X) < 1) (g : PowerSeries K) :
    v (HorizontalField.ofPowerSeries K PowerSeries.X * HorizontalField.ofPowerSeries K g) < 1 := by
  let z := HorizontalField.ofPowerSeries K PowerSeries.X
  apply (sq_lt_one_iff₀ zero_le).mp
  calc
    v (z * HorizontalField.ofPowerSeries K g) ^ 2 =
        v z * v (z * HorizontalField.ofPowerSeries K (g ^ 2)) := by
          simp only [pow_two, map_mul]
          rw [mul_mul_mul_comm, mul_assoc]
    _ ≤ v z := mul_le_of_le_one_right (pos_iff_ne_zero.mpr hz₀).le
      (hle _ (parameter_mul_mem_refinedPlus K (g ^ 2)))
    _ < 1 := hz

end

/-- Paper: Complete Remark IV.1.2.1.1 (`iv:genplus`), p. 380. For any valuation `v` on `K((z))`
(of arbitrary rank) bounded by `1` on `𝓞_K + z K⟦z⟧` with `0 < v(z) < 1`:
(i) `v(z) < v(b)` for every `b ∈ Kˣ`;
(ii) every principal unit `1 + z g` (`g ∈ K⟦z⟧`) has `v(1 + z g) = 1`.
Consequently every nonempty rational open of `T_K^+` contains the order-in-`z` point and leaves the
topological field `K((z))` unchanged, so restriction to `T_K` gives an equivalence on `D`-equivariant
finite étale covers (whose coordinate algebras are the same finite separable `K((z))`-algebras). -/
theorem refinedGenericTest_valuation_bounds (K : Type u) [Field K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (HorizontalField K) Γ₀)
    (hle : ∀ a ∈ refinedPlusSubring K, v a ≤ 1)
    (hz₀ : v (HorizontalField.ofPowerSeries K PowerSeries.X) ≠ 0)
    (hz₁ : v (HorizontalField.ofPowerSeries K PowerSeries.X) < 1) :
    (∀ b : Kˣ,
      v (HorizontalField.ofPowerSeries K PowerSeries.X) <
        v (algebraMap K (HorizontalField K) (b : K))) ∧
    (∀ g : PowerSeries K,
      v (1 + HorizontalField.ofPowerSeries K PowerSeries.X *
          HorizontalField.ofPowerSeries K g) = 1) := by
  have hstrict := valuation_parameter_mul_lt_one K v hle hz₀ hz₁
  refine ⟨fun b ↦ ?_, fun g ↦ v.map_one_add_of_lt (hstrict g)⟩
  have hb := hstrict (PowerSeries.C (b : K)⁻¹)
  rw [← HorizontalField.algebraMap_eq, map_inv₀, map_mul, map_inv₀, ← div_eq_mul_inv] at hb
  exact (div_lt_one₀ (pos_iff_ne_zero.mpr
    ((map_ne_zero v).mpr ((map_ne_zero (algebraMap K (HorizontalField K))).mpr b.ne_zero)))).mp hb

section

private theorem exists_parameter_mul_of_orderValuation_lt_one (K : Type*) [Field K]
    (x : HorizontalField K) (hx : orderValuation K x < 1) :
    ∃ p : PowerSeries K,
      x = HorizontalField.ofPowerSeries K PowerSeries.X * HorizontalField.ofPowerSeries K p := by
  obtain ⟨f, rfl⟩ := (HorizontalField.mem_powerSeriesSubring_iff K x).mp
    ((orderValuation_le_one K x).mp hx.le)
  let a := orderValuation K (HorizontalField.ofPowerSeries K f)
  have ha : a ≤ WithZero.exp (-1 : ℤ) := by
    by_cases hzero : a = 0
    · rw [hzero]
      exact zero_le
    · have hlog : WithZero.log a < (0 : ℤ) :=
        (WithZero.log_lt_iff_lt_exp hzero).mpr (by simpa only [WithZero.exp_zero] using hx)
      exact WithZero.le_exp_of_log_le (by omega)
  have hf₀ := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K (D := 1)
    (f := HorizontalField.toLaurentSeries K (HorizontalField.ofPowerSeries K f))).mp ha 0 (by decide)
  rw [ofPowerSeries_coeff_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hf₀
  obtain ⟨p, hp⟩ := PowerSeries.X_dvd_iff.mpr hf₀
  exact ⟨p, by rw [hp, map_mul]⟩

end

/-- Paper: Complete Remark IV.1.2.1.1 (`iv:genplus`), p. 380. Every nonempty rational open
`|f_j| ≤ |g| ≠ 0` of `T_K^+ = Spa(K((z)), 𝓞_K + z K⟦z⟧)` has all defining quotients `f_j / g`
in `K⟦z⟧`, so it contains the order-in-`z` point and leaves the topological field `K((z))`
unchanged; restriction to `T_K` therefore induces an equivalence on `D`-equivariant finite étale
covers. -/
theorem refinedGenericTest_rationalOpen_mem_powerSeries (K : Type u) [Field K]
    {ι : Type*} (f : ι → HorizontalField K) (g : HorizontalField K) (hg : g ≠ 0)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (HorizontalField K) Γ₀)
    (hle : ∀ a ∈ refinedPlusSubring K, v a ≤ 1)
    (hz₀ : v (HorizontalField.ofPowerSeries K PowerSeries.X) ≠ 0)
    (hz₁ : v (HorizontalField.ofPowerSeries K PowerSeries.X) < 1)
    (hrat : ∀ i : ι, v (f i) ≤ v g) :
    ∀ i : ι, f i / g ∈ HorizontalField.powerSeriesSubring K := by
  intro i
  let q := f i / g
  have hq : v q ≤ 1 := by
    change v (f i / g) ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hg))).mpr (hrat i)
  apply (orderValuation_le_one K q).mp
  by_contra! h
  have hinv : orderValuation K q⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h
  obtain ⟨p, hp⟩ := exists_parameter_mul_of_orderValuation_lt_one K q⁻¹ hinv
  have hlt := valuation_parameter_mul_lt_one K v hle hz₀ hz₁ p
  rw [← hp, map_inv₀] at hlt
  have hq₀ : q ≠ 0 := by
    intro he
    rw [he, map_zero] at h
    exact (not_lt_of_ge zero_le) h
  exact (not_le_of_gt ((inv_lt_one_iff₀.mp hlt).resolve_left
    (not_le_of_gt (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hq₀))))) hq

end IntegralStructureRemark

section AnalyticModels

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- Paper: Complete IV.1.2.1, p. 380. Every point of the pair
`(K((z)), K⟦z⟧)` has valuation ring `K⟦z⟧`. -/
theorem genericTest_order {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation (HorizontalField K) Γ₀) (hc : v.IsContinuous)
    (hb : ∀ x ∈ HorizontalField.powerSeriesSubring K, v x ≤ 1) :
    ∀ x, v x ≤ 1 ↔ x ∈ HorizontalField.powerSeriesSubring K := by
  let z := HorizontalField.ofPowerSeries K PowerSeries.X
  have hz : v z < 1 := hc.lt_one_of_isTopologicallyNilpotent
    (Valued.tendsto_zero_pow_of_v_lt_one (R := LaurentSeries K) (orderValuation_X_lt_one K))
  intro x
  refine ⟨fun hx ↦ (orderValuation_le_one K x).mp ?_, hb x⟩
  by_contra! h
  have hinv : orderValuation K x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h
  obtain ⟨p, hp⟩ := exists_parameter_mul_of_orderValuation_lt_one K x⁻¹ hinv
  have hp₁ := hb _ ((HorizontalField.mem_powerSeriesSubring_iff K _).mpr ⟨p, rfl⟩)
  have hv : (v x)⁻¹ < 1 := calc
    (v x)⁻¹ = v z * v (HorizontalField.ofPowerSeries K p) := by
      rw [← map_inv₀, hp, map_mul]
    _ ≤ v z := mul_le_of_le_one_right zero_le hp₁
    _ < 1 := hz
  have hx₀ : x ≠ 0 := by
    intro he
    rw [he, map_zero] at h
    exact (not_lt_of_ge zero_le) h
  exact (not_lt_of_ge ((one_le_inv_iff₀).mpr
    ⟨pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hx₀), hx⟩)) hv

/-- Paper: Complete IV.1.2.1, p. 380. The order valuation is continuous and every point
of the pair `(K((z)), K⟦z⟧)` is equivalent to it. -/
theorem genericTest_order_exists :
    ∃ v : Valuation (HorizontalField K) (WithZero (Multiplicative ℤ)),
      v.IsContinuous ∧ (∀ x, v x ≤ 1 ↔ x ∈ HorizontalField.powerSeriesSubring K) ∧
      ∀ {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
        (w : Valuation (HorizontalField K) Γ₀), w.IsContinuous →
        (∀ x ∈ HorizontalField.powerSeriesSubring K, w x ≤ 1) → w.IsEquiv v := by
  refine ⟨orderValuation K, orderValuation_continuous K, orderValuation_le_one K, ?_⟩
  intro Γ₀ _ w hw hb
  exact Valuation.isEquiv_iff_val_le_one.mpr fun {x} ↦
    (genericTest_order K w hw hb x).trans (orderValuation_le_one K x).symm

/-- Paper: Complete IV.1.2.1 and Remark IV.1.2.1.1, p. 380. The order point
exists and lies in every nonempty rational open of the refined pair. The
open with numerator `z²` and denominator `z` gives a witness with nonzero
denominator and value of `z` strictly between zero and one. -/
theorem refinedExample :
    ∃ v : Valuation (HorizontalField ℚ) (WithZero (Multiplicative ℤ)),
      v.IsContinuous ∧
      (∀ x, v x ≤ 1 ↔ x ∈ HorizontalField.powerSeriesSubring ℚ) ∧
      (∀ x ∈ refinedPlusSubring ℚ, v x ≤ 1) ∧
      let z := HorizontalField.ofPowerSeries ℚ PowerSeries.X
      0 < v z ∧ v z < 1 ∧ v (z ^ 2) ≤ v z := by
  refine ⟨orderValuation ℚ, orderValuation_continuous ℚ, orderValuation_le_one ℚ,
    fun x hx ↦ (orderValuation_le_one ℚ x).mpr ((mem_refinedPlusSubring_iff ℚ x).mp hx).1, ?_⟩
  have hz := orderValuation_X_lt_one ℚ
  refine ⟨?_, hz, ?_⟩
  · rw [orderValuation_X]
    exact pos_iff_ne_zero.mpr WithZero.exp_ne_zero
  · rw [map_pow, pow_two]
    exact mul_le_of_le_one_right zero_le hz.le

/-- Paper: Complete IV.1.2.1, p. 380. The integral elements in a finite
étale algebra are the integral closure of the image of the base plus ring. -/
@[expose] def modelPlus (A : Subring (HorizontalField K))
    (E : (CommAlgCat.FiniteEtale.{u} (HorizontalField K))ᵒᵖ) : Subring E.unop.obj :=
  (integralClosure (A.map (algebraMap (HorizontalField K) E.unop.obj)) E.unop.obj).toSubring

/-- Paper: Complete IV.1.2.1 and Remark IV.1.2.1.1, p. 380. Finite étale
algebras with the module topology and the canonical ring of integral elements. -/
@[expose] def analyticModel (A : Subring (HorizontalField K)) :
    ObjectProperty (CommAlgCat.FiniteEtale.{u} (HorizontalField K))ᵒᵖ := fun E ↦
  letI := moduleTopology (HorizontalField K) E.unop.obj
  ∃ (_ : IsTopologicalRing E.unop.obj) (_ : Huber.IsTateRing E.unop.obj),
    IsOpen (modelPlus K A E : Set E.unop.obj) ∧ modelPlus K A E ≤ Huber.powerBoundedSubring E.unop.obj

section

private theorem integralClosure_map_mem {R S : Type*} [CommRing R] [CommRing S]
    {A : Subring R} {B : Subring S} (φ : R →+* S) (hφ : ∀ x ∈ A, φ x ∈ B)
    {x : R} (hx : IsIntegral A x) : IsIntegral B (φ x) :=
  hx.map_of_comp_eq ((φ.comp A.subtype).codRestrict B fun a ↦ hφ a a.property) φ rfl

private theorem analyticAlgHom (A : Subring (HorizontalField K))
    (E G : (CommAlgCat.FiniteEtale.{u} (HorizontalField K))ᵒᵖ)
    (φ : G.unop.obj →ₐ[HorizontalField K] E.unop.obj) :
    letI := moduleTopology (HorizontalField K) E.unop.obj
    letI := moduleTopology (HorizontalField K) G.unop.obj
    Continuous φ ∧ ∀ x ∈ modelPlus K A G, φ x ∈ modelPlus K A E := by
  let : TopologicalSpace E.unop.obj := moduleTopology (HorizontalField K) E.unop.obj
  let : TopologicalSpace G.unop.obj := moduleTopology (HorizontalField K) G.unop.obj
  have : IsModuleTopology (HorizontalField K) E.unop.obj := ⟨rfl⟩
  have : IsModuleTopology (HorizontalField K) G.unop.obj := ⟨rfl⟩
  have : ContinuousAdd E.unop.obj := IsModuleTopology.toContinuousAdd (HorizontalField K) _
  refine ⟨IsModuleTopology.continuous_of_linearMap φ.toLinearMap, fun x hx ↦ ?_⟩
  refine integralClosure_map_mem (A := A.map (algebraMap (HorizontalField K) G.unop.obj))
    (B := A.map (algebraMap (HorizontalField K) E.unop.obj)) φ.toRingHom ?_ hx
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, (φ.commutes a).symm⟩

end

/-- Paper: Complete IV.1.2.1, p. 380. Algebraic morphisms of the ordinary
cover models are continuous and preserve integral elements. -/
theorem analyticModel_hom (A : Subring (HorizontalField K))
    (E G : (CommAlgCat.FiniteEtale.{u} (HorizontalField K))ᵒᵖ) (φ : E ⟶ G) :
    letI := moduleTopology (HorizontalField K) E.unop.obj
    letI := moduleTopology (HorizontalField K) G.unop.obj
    Continuous φ.unop.hom.hom ∧
    ∀ x ∈ modelPlus K A G, φ.unop.hom.hom x ∈ modelPlus K A E :=
  analyticAlgHom K A E G φ.unop.hom.hom

/-- Paper: Complete Remark IV.1.2.1.1, p. 380. The identity on the finite
étale algebra sends integral elements over the refined pair to integral
elements over the order point. -/
theorem refinedModelPlus_le (E : (CommAlgCat.FiniteEtale.{u} (HorizontalField K))ᵒᵖ) :
    modelPlus K (refinedPlusSubring K) E ≤
      modelPlus K (HorizontalField.powerSeriesSubring K) E := by
  have h : refinedPlusSubring K ≤ HorizontalField.powerSeriesSubring K :=
    fun x hx ↦ ((mem_refinedPlusSubring_iff K x).mp hx).1
  let f := algebraMap (HorizontalField K) E.unop.obj
  have hmap : (refinedPlusSubring K).map f ≤ (HorizontalField.powerSeriesSubring K).map f := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, h ha, rfl⟩
  intro x hx
  exact IsIntegral.map_of_comp_eq (Subring.inclusion hmap) (RingHom.id _) rfl hx

section FiniteAlgebraTopology

open Filter Topology Pointwise TauCeti.Huber

/-
Adapted from TauCeti.RingTheory.Huber.ModuleTopology.FiniteAlgebra, lines 85–188.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [Algebra A B] [TopologicalSpace B] [IsModuleTopology A B]
  [Module.Finite A B]

/-- **Pairs of definition of a finite algebra.** For every pair of definition `(A₀, I)` of `A`, a
finite `A`-algebra `B` with its natural topology has a pair of definition `(B₀, J)` whose ring of
definition contains the image of `A₀` and is integral over `A₀`. It is the multiplier ring of a
finitely generated spanning lattice containing `1`, with the extension of `I` to it. -/
private theorem exists_pairOfDefinition_isIntegral (P : PairOfDefinition A) :
    ∃ Q : PairOfDefinition B,
      (∀ a ∈ P.ringOfDefinition, algebraMap A B a ∈ Q.ringOfDefinition) ∧
        ∀ b ∈ Q.ringOfDefinition, IsIntegral P.ringOfDefinition b := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  -- the lattice `M₀`: the `A₀`-span of `1` and a finite set spanning `B` over `A`
  set T : Set B := insert 1 (s : Set B)
  have hT : T.Finite := (s.finite_toSet.insert 1)
  set M₀ : Submodule P.ringOfDefinition B := Submodule.span P.ringOfDefinition T
  have h1 : (1 : B) ∈ M₀ := Submodule.subset_span (Set.mem_insert 1 _)
  have hspan : Submodule.span A (M₀ : Set B) = ⊤ := by
    rw [Submodule.span_span_of_tower, eq_top_iff, ← hs]
    exact Submodule.span_mono (Set.subset_insert 1 _)
  have hbasis := P.hasBasis_nhds_zero_idealOfDefinition_pow_smul (Submodule.fg_span hT) hspan
  -- a power of `I` carries `M₀ * M₀` into `M₀`, so `Iʲ • M₀ ⊆ B₀`
  have hfg : (M₀ * M₀).FG := by
    rw [Submodule.span_mul_span]
    exact Submodule.fg_span (hT.mul hT)
  obtain ⟨j, hj⟩ := P.exists_pow_smul_le M₀ hfg
    (by simp only [hspan, Submodule.top_coe, Set.subset_univ])
  -- `B₀` is the underlying subring of the left order `O_l(M₀)`
  set B₀ := M₀.leftOrder.toSubring
  have hjB₀ := Submodule.smul_subset_leftOrder hj
  set J : Ideal M₀.leftOrder := P.idealOfDefinition.map (algebraMap _ M₀.leftOrder)
  refine ⟨{ ringOfDefinition := B₀
            isOpen_ringOfDefinition := B₀.toAddSubgroup.isOpen_of_mem_nhds
              (mem_of_superset (hbasis.mem_of_mem (i := j) trivial) hjB₀)
            idealOfDefinition := J
            fg_idealOfDefinition := P.fg_idealOfDefinition.map _
            isAdic_idealOfDefinition := isAdic_iff.mpr ⟨fun n ↦ ?_, fun U hU ↦ ?_⟩ },
    fun a ha ↦ M₀.leftOrder.algebraMap_mem ⟨a, ha⟩,
    fun b hb ↦ (Submodule.fg_span hT).isIntegral_of_mem_multiplierRing h1
      (by rwa [← Submodule.toSubring_leftOrder])⟩
  · -- `Jⁿ` contains the neighbourhood `I^(n + j) • M₀` of `0`
    refine (J ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
    have hmem := continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (hbasis.mem_of_mem (i := n + j) trivial) (x := (0 : B₀))
    refine mem_of_superset hmem fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Submodule.smul_subset_coe_map_pow hjB₀ n hx
    rwa [← Subtype.ext hxy]
  · -- `Jⁿ` lies in `Iⁿ • M₀`, which lies in any given neighbourhood of `0` for large `n`
    rw [nhds_induced, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨n, -, hn⟩ := hbasis.mem_iff.mp hV
    exact ⟨n, fun x hx ↦ hVU (hn (Submodule.coe_map_pow_subset h1 _ n ⟨x, hx, rfl⟩))⟩

/-- **A finite algebra over a Huber ring is a Huber ring.** If `B` is a commutative `A`-algebra,
finite as an `A`-module and carrying its natural topology, then `B` is a Huber ring. -/
private theorem isHuberRing_of_isModuleTopology [IsHuberRing A] :
    haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
    IsHuberRing B :=
  haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  ⟨IsHuberRing.nonempty_pairOfDefinition.elim fun P : PairOfDefinition A ↦
    let ⟨Q, _⟩ := exists_pairOfDefinition_isIntegral (B := B) P; ⟨Q⟩⟩

/-- **A finite algebra over a Tate ring is a Tate ring.** If `B` is a commutative `A`-algebra,
finite as an `A`-module and carrying its natural topology, then `B` is a Tate ring; the image of a
pseudouniformiser of `A` is a pseudouniformiser of `B`. -/
private theorem isTateRing_of_isModuleTopology [IsTateRing A] :
    haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
    IsTateRing B :=
  haveI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  haveI : IsHuberRing B := isHuberRing_of_isModuleTopology (A := A)
  IsTateRing.of_continuous (A := A) (φ := algebraMap A B) (continuous_algebraMap A B)

/-- **The structure map of a finite algebra preserves power-boundedness.** A power-bounded `a`
lies in a ring of definition `A₀` of `A`, and `algebraMap A B` carries `A₀` into a ring of
definition of `B`. -/
private theorem isPowerBounded_algebraMap_of_isModuleTopology [IsHuberRing A] {a : A}
    (ha : IsPowerBounded a) : IsPowerBounded (algebraMap A B a) := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  have : IsHuberRing B := isHuberRing_of_isModuleTopology (A := A)
  obtain ⟨P, haP⟩ := isPowerBounded_iff_exists_mem_ringOfDefinition.mp ha
  obtain ⟨Q, hQ, -⟩ := exists_pairOfDefinition_isIntegral (B := B) P
  exact isPowerBounded_iff_exists_mem_ringOfDefinition.mpr ⟨Q, hQ a haP⟩

/-- **The integral closure of the image of an open subring is open.** If `C` is an open subring
of a Huber ring `A`, the integral closure of its image in a finite `A`-algebra `B` with its natural
topology is open: it contains a ring of definition of `B` that is integral over a ring of
definition `A₀ ⊆ C` of `A`. -/
private theorem isOpen_integralClosure_map_algebraMap [IsHuberRing A] {C : Subring A}
    (hC : IsOpen (C : Set A)) :
    IsOpen ((integralClosure (C.map (algebraMap A B)) B).toSubring : Set B) := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A B
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le hC
  obtain ⟨Q, -, hQ⟩ := exists_pairOfDefinition_isIntegral (B := B) P
  refine AddSubgroup.isOpen_mono (H₁ := Q.ringOfDefinition.toAddSubgroup)
    (H₂ := (integralClosure (C.map (algebraMap A B)) B).toSubring.toAddSubgroup)
    (fun b hb ↦ ?_) Q.isOpen_ringOfDefinition
  -- `b` is integral over `A₀`, hence over the image of `C ⊇ A₀`
  let φ : P.ringOfDefinition →+* C.map (algebraMap A B) :=
    ((algebraMap A B).comp P.ringOfDefinition.subtype).codRestrict _
      fun a ↦ Subring.mem_map.mpr ⟨a, hP a.property, rfl⟩
  exact (hQ b hb).map_of_comp_eq φ (RingHom.id B) (RingHom.ext fun _ ↦ rfl)

end FiniteAlgebraTopology

section

private theorem analyticModel_of_open (A : Subring (HorizontalField K))
    (hA : IsOpen (A : Set (HorizontalField K)))
    (hb : letI := horizontalField_isTateRing K
          A ≤ Huber.powerBoundedSubring (HorizontalField K))
    (E : (CommAlgCat.FiniteEtale.{u} (HorizontalField K))ᵒᵖ) : analyticModel K A E := by
  let L := HorizontalField K
  let B : Type u := E.unop.obj
  let : TopologicalSpace B := moduleTopology L B
  have : IsModuleTopology L B := ⟨rfl⟩
  have : Huber.IsTateRing L := horizontalField_isTateRing K
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing L B
  have hT : Huber.IsTateRing B := isTateRing_of_isModuleTopology (A := L)
  refine ⟨inferInstance, hT, isOpen_integralClosure_map_algebraMap hA, ?_⟩
  apply Subring.integralClosure_subring_le_iff.mpr
  rintro b ⟨a, ha, rfl⟩
  exact Huber.mem_powerBoundedSubring.mpr <|
    isPowerBounded_algebraMap_of_isModuleTopology (Huber.mem_powerBoundedSubring.mp (hb ha))

private theorem modelRestrictionOfAll {C : Type*} [Category* C] {P Q : ObjectProperty C}
    (h : ∀ E, P E ∧ Q E) : ∃ i : P ≤ Q, (ObjectProperty.ιOfLE i).IsEquivalence := by
  have hPQ : P = Q := funext fun E ↦ propext ⟨fun _ ↦ (h E).2, fun _ ↦ (h E).1⟩
  exact ⟨hPQ.le, (ObjectProperty.fullSubcategoryCongr hPQ).isEquivalence_functor⟩

end

/-- Paper: Complete Remark IV.1.2.1.1, p. 380. Restriction from the refined
pair to the order point gives an equivalence on ordinary finite étale covers. -/
theorem refined_restriction :
    let P := analyticModel K (refinedPlusSubring K)
    let Q := analyticModel K (HorizontalField.powerSeriesSubring K)
    (∀ E, P E ∧ Q E) ∧ ∃ h : P ≤ Q, (ObjectProperty.ιOfLE h).IsEquivalence := by
  have h (E) : analyticModel K (refinedPlusSubring K) E ∧
      analyticModel K (HorizontalField.powerSeriesSubring K) E :=
    ⟨analyticModel_of_open K _ (refinedPlusSubring_isOpen K) (refinedPlusSubring_le_powerBounded K) E,
      analyticModel_of_open K _ (horizontalField_isOpen_powerSeries K)
        (horizontalField_le_powerBounded K) E⟩
  exact ⟨h, modelRestrictionOfAll h⟩

/-- Paper: Complete IV.1.2.1 and Remark IV.1.2.1.1, p. 380. In the
equivariant cover model the scalar action is continuous and preserves the
canonical plus ring. -/
@[expose] def equivariantAnalyticModel (A : Subring (HorizontalField K)) :
    ObjectProperty (EquivariantGenericCover F K) := fun E ↦
  letI := moduleTopology (HorizontalField K) E.alg.obj
  let B := modelPlus K A (op E.alg)
  analyticModel K A (op E.alg) ∧
    ∀ a, Continuous (E.act a) ∧ ∀ x ∈ B, E.act a x ∈ B

/-- Paper: Complete IV.1.2.1, p. 380. Equivariant algebraic morphisms
are continuous and preserve integral elements. -/
theorem equivariantAnalyticModel_hom (A : Subring (HorizontalField K))
    (E G : EquivariantGenericCover F K) (φ : E ⟶ G) :
    letI := moduleTopology (HorizontalField K) E.alg.obj
    letI := moduleTopology (HorizontalField K) G.alg.obj
    Continuous φ.toAlgHom ∧
    ∀ x ∈ modelPlus K A (op G.alg), φ.toAlgHom x ∈ modelPlus K A (op E.alg) :=
  analyticAlgHom K A (op E.alg) (op G.alg) φ.toAlgHom

section

private theorem orderValuation_scale_le (a : Kˣ) (x : HorizontalField K) (d : ℤ) :
    orderValuation K (zScaleEquiv a x) ≤ WithZero.exp (-d) ↔
      orderValuation K x ≤ WithZero.exp (-d) := by
  change Valued.v (HorizontalField.toLaurentSeries K (zScaleEquiv a x)) ≤ _ ↔
    Valued.v (HorizontalField.toLaurentSeries K x) ≤ _
  simp only [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero, zScaleEquiv_coeff,
    mul_eq_zero, Units.ne_zero, false_or]

private theorem orderValuation_scale (a : Kˣ) (x : HorizontalField K) :
    orderValuation K (zScaleEquiv a x) = orderValuation K x := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hv := (map_ne_zero (orderValuation K)).mpr hx
  have hva := (map_ne_zero (orderValuation K)).mpr ((map_ne_zero (zScaleEquiv a)).mpr hx)
  refine le_antisymm ?_ ?_
  · have h := orderValuation_scale_le K a x (-WithZero.log (orderValuation K x))
    rw [neg_neg, WithZero.exp_log hv] at h
    exact h.mpr le_rfl
  · have h := orderValuation_scale_le K a x (-WithZero.log (orderValuation K (zScaleEquiv a x)))
    rw [neg_neg, WithZero.exp_log hva] at h
    exact h.mp le_rfl

private theorem scalarAction_analytic (A : Subring (HorizontalField K))
    (hA : ∀ (b : Kˣ) x, x ∈ A → zScaleEquiv b x ∈ A)
    (E : EquivariantGenericCover F K) (a : Fˣ) :
    letI := moduleTopology (HorizontalField K) E.alg.obj
    Continuous (E.act a) ∧ ∀ x ∈ modelPlus K A (op E.alg), E.act a x ∈ modelPlus K A (op E.alg) := by
  let L := HorizontalField K
  let B : Type u := E.alg.obj
  let : TopologicalSpace B := moduleTopology L B
  have : IsModuleTopology L B := ⟨rfl⟩
  have : ContinuousAdd B := IsModuleTopology.toContinuousAdd L B
  let b := Units.map (algebraMap F K).toMonoidHom a
  let σ : L →+* L := (zScaleEquiv b).toRingHom
  let σ' : LaurentSeries K →+* LaurentSeries K := (HorizontalField.toLaurentSeries K).toRingHom.comp
    (σ.comp (HorizontalField.toLaurentSeries K).symm.toRingHom)
  have hσ : Continuous σ :=
    (Valued.continuous_of_valuation_eq (σ := σ') (orderValuation_scale K b) : Continuous σ')
  let act : B →ₛₗ[σ] B :=
    { toFun := E.act a
      map_add' := map_add (E.act a)
      map_smul' := fun l x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, E.act_algebraMap]
        rfl }
  refine ⟨IsModuleTopology.continuous_of_linearMapₛₗ hσ act, fun x hx ↦ ?_⟩
  let C := A.map (algebraMap L B)
  refine integralClosure_map_mem (A := C) (B := C) (E.act a).toRingHom ?_ hx
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨zScaleEquiv b s, hA b s hs, (E.act_algebraMap a s).symm⟩

end

/-- Paper: Complete Remark IV.1.2.1.1, p. 380. Restriction from the refined
pair to the order point gives an equivalence on equivariant finite étale covers. -/
theorem equivariant_refined_restriction :
    let P := equivariantAnalyticModel F K (refinedPlusSubring K)
    let Q := equivariantAnalyticModel F K (HorizontalField.powerSeriesSubring K)
    (∀ E, P E ∧ Q E) ∧ ∃ h : P ≤ Q, (ObjectProperty.ιOfLE h).IsEquivalence := by
  have hOrd (b : Kˣ) (x : HorizontalField K) (hx : x ∈ HorizontalField.powerSeriesSubring K) :
      zScaleEquiv b x ∈ HorizontalField.powerSeriesSubring K := by
    have h := orderValuation_scale_le K b x 0
    rw [neg_zero, WithZero.exp_zero] at h
    exact (orderValuation_le_one K _).mp (h.mpr ((orderValuation_le_one K x).mpr hx))
  have hRef (b : Kˣ) (x : HorizontalField K) (hx : x ∈ refinedPlusSubring K) :
      zScaleEquiv b x ∈ refinedPlusSubring K := by
    obtain ⟨hxP, hx₀⟩ := (mem_refinedPlusSubring_iff K x).mp hx
    refine (mem_refinedPlusSubring_iff K _).mpr ⟨hOrd b x hxP, ?_⟩
    simpa only [zScaleEquiv_coeff, zpow_zero, Units.val_one, one_mul] using hx₀
  have h (E : EquivariantGenericCover F K) :
      equivariantAnalyticModel F K (refinedPlusSubring K) E ∧
        equivariantAnalyticModel F K (HorizontalField.powerSeriesSubring K) E := by
    obtain ⟨hP, hQ⟩ := (refined_restriction K).1 (op E.alg)
    exact ⟨⟨hP, scalarAction_analytic F K _ hRef E⟩, ⟨hQ, scalarAction_analytic F K _ hOrd E⟩⟩
  exact ⟨h, modelRestrictionOfAll h⟩

end AnalyticModels

end Masullo.PartIV.Chapter1
