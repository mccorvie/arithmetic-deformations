module

public import Masullo.PartIV.Chapter1.PerfectedDisc
import Masullo.PartIV.Chapter1.GenericFibrePoint_Imports

/-! Complete IV.1.2.1, pp. 379–380. The generic point of the punctured division tower. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.1: The choice of generic fibre `T_K = Spa(K((z)), K⟦z⟧)` (pp. 379–380) -/

section GenericFieldOps

/-- Coefficientwise base change of formal Laurent series fields `K₁((z)) →+* K₂((z))` along a
ring homomorphism `f : K₁ →+* K₂`. -/
@[expose] def HorizontalField.map {K₁ K₂ : Type u} [Field K₁] [Field K₂] (f : K₁ →+* K₂) :
    HorizontalField K₁ →+* HorizontalField K₂ where
  toFun x := (HorizontalField.toLaurentSeries K₂).symm ((HorizontalField.toLaurentSeries K₁ x).map f)
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

/-- Coefficientwise scaling of a formal Laurent series `f(z) ↦ f(a · z)`. -/
@[expose] def laurentScaleFun {K : Type u} [Field K] (a : Kˣ) (f : LaurentSeries K) :
    LaurentSeries K where
  coeff n := ((a ^ n : Kˣ) : K) * f.coeff n
  isPWO_support' := by
    refine f.isPWO_support.mono fun n hn ↦ ?_
    simp only [Function.mem_support, ne_eq] at hn ⊢
    exact right_ne_zero_of_mul hn

theorem laurentScaleFun_mul {K : Type u} [Field K] (a : Kˣ) (f g : LaurentSeries K) :
    laurentScaleFun a (f * g) = laurentScaleFun a f * laurentScaleFun a g := by
  ext n
  change ((a ^ n : Kˣ) : K) * (f * g).coeff n =
    (laurentScaleFun a f * laurentScaleFun a g).coeff n
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x hx ↦ ?_
  · ext p
    simp [Finset.mem_antidiagonal, HahnSeries.mem_support, laurentScaleFun, zpow_ne_zero]
  · have hadd : x.1 + x.2 = n := (Finset.mem_antidiagonal.mp hx).2.2
    change ((a ^ n : Kˣ) : K) * (f.coeff x.1 * g.coeff x.2) =
      (((a ^ x.1 : Kˣ) : K) * f.coeff x.1) * (((a ^ x.2 : Kˣ) : K) * g.coeff x.2)
    rw [← hadd, zpow_add, Units.val_mul]
    ring

/-- Paper: Complete IV.1.2.1, p. 380. The continuous `K`-algebra automorphism of `K((z))`
given by scaling the parameter `z ↦ a · z` (multiplying the `n`-th coefficient by `a^n`). -/
@[expose] def zScaleEquiv {K : Type u} [Field K] (a : Kˣ) :
    HorizontalField K ≃ₐ[K] HorizontalField K :=
  AlgEquiv.ofCommutes
    { toFun := fun x ↦
        (HorizontalField.toLaurentSeries K).symm
          (laurentScaleFun a (HorizontalField.toLaurentSeries K x))
      invFun := fun x ↦
        (HorizontalField.toLaurentSeries K).symm
          (laurentScaleFun a⁻¹ (HorizontalField.toLaurentSeries K x))
      left_inv := fun x ↦ by
        apply (HorizontalField.toLaurentSeries K).injective
        ext n
        change ((a⁻¹ ^ n : Kˣ) : K) *
            (((a ^ n : Kˣ) : K) * (HorizontalField.toLaurentSeries K x).coeff n) =
          (HorizontalField.toLaurentSeries K x).coeff n
        rw [← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x ↦ by
        apply (HorizontalField.toLaurentSeries K).injective
        ext n
        change ((a ^ n : Kˣ) : K) *
            (((a⁻¹ ^ n : Kˣ) : K) * (HorizontalField.toLaurentSeries K x).coeff n) =
          (HorizontalField.toLaurentSeries K x).coeff n
        rw [← mul_assoc, ← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one, one_mul]
      map_mul' := fun x y ↦ laurentScaleFun_mul a x y
      map_add' := fun x y ↦ by
        apply (HorizontalField.toLaurentSeries K).injective
        ext n
        change ((a ^ n : Kˣ) : K) * (x.coeff n + y.coeff n) =
          ((a ^ n : Kˣ) : K) * x.coeff n + ((a ^ n : Kˣ) : K) * y.coeff n
        ring }
    (fun c ↦ by
      apply (HorizontalField.toLaurentSeries K).injective
      ext n
      change ((a ^ n : Kˣ) : K) * (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff n =
        (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff n
      cases n with
      | ofNat m =>
        have hcoeff :
            (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff (Int.ofNat m) =
              PowerSeries.coeff m (PowerSeries.C c) := by
          change (HahnSeries.embDomain Nat.castOrderEmbedding
            (HahnSeries.toPowerSeries.symm (PowerSeries.C c))).coeff (Nat.castOrderEmbedding m) = _
          rw [HahnSeries.embDomain_coeff]
          rfl
        rw [hcoeff]
        cases m with
        | zero => simp
        | succ m =>
          rw [PowerSeries.coeff_succ_C, mul_zero]
      | negSucc m =>
        have h0 : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C c)).coeff (Int.negSucc m) = 0 := by
          change (HahnSeries.embDomain Nat.castOrderEmbedding
            (HahnSeries.toPowerSeries.symm (PowerSeries.C c))).coeff (Int.negSucc m) = 0
          apply HahnSeries.embDomain_of_notMem_range
          intro ⟨k, hk⟩
          cases hk
        rw [h0, mul_zero])

/-- Scaling the Laurent parameter multiplies the coefficient at `n` by `a ^ n`. -/
lemma zScaleEquiv_coeff {K : Type u} [Field K] (a : Kˣ) (x : HorizontalField K) (n : ℤ) :
    (HorizontalField.toLaurentSeries K (zScaleEquiv a x)).coeff n =
      ((a ^ n : Kˣ) : K) * (HorizontalField.toLaurentSeries K x).coeff n :=
  rfl

/-- Paper: Complete IV.1.2.1, p. 380. The scaling automorphism `zScaleEquiv a` sends the parameter
`z = PowerSeries.X` to `a · z`. -/
theorem zScaleEquiv_X {K : Type u} [Field K] (a : Kˣ) :
    zScaleEquiv a (HorizontalField.ofPowerSeries K PowerSeries.X) =
      (a : K) • HorizontalField.ofPowerSeries K PowerSeries.X := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, Algebra.smul_def, map_mul, HorizontalField.algebraMap_eq,
    HorizontalField.toLaurentSeries_ofPowerSeries, HorizontalField.toLaurentSeries_ofPowerSeries,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]
  by_cases h : n = 1
  · subst n
    simp only [HahnSeries.coeff_single_same, zpow_one, mul_one]
  · rw [HahnSeries.coeff_single_of_ne h, HahnSeries.coeff_single_of_ne h, mul_zero]

section

private theorem zScaleEquiv_valuation {K : Type u} [Field K] (a : Kˣ) (f : HorizontalField K) :
    Valued.v (HorizontalField.toLaurentSeries K (zScaleEquiv a f)) =
      Valued.v (HorizontalField.toLaurentSeries K f) := by
  by_cases hf : f = 0
  · simp only [hf, map_zero]
  have hle (D : WithZero (Multiplicative ℤ)) (hD : D ≠ 0) :
      Valued.v (HorizontalField.toLaurentSeries K (zScaleEquiv a f)) ≤ D ↔
        Valued.v (HorizontalField.toLaurentSeries K f) ≤ D := by
    simp only [LaurentSeries.valuation_le_iff_coeff_lt_log_eq_zero K hD, zScaleEquiv_coeff,
      mul_eq_zero, Units.ne_zero, false_or]
  exact le_antisymm ((hle _ (by simpa only [ne_eq, map_eq_zero] using hf)).2 le_rfl)
    ((hle _ (by simpa only [ne_eq, map_eq_zero] using hf)).1 le_rfl)

end

/-- Scaling the parameter `z ↦ a · z` preserves the `z`-adic topology on `K((z))`. -/
theorem zScaleEquiv_continuous {K : Type u} [Field K] (a : Kˣ) :
    Continuous (zScaleEquiv a) := by
  refine continuous_of_continuousAt_zero (zScaleEquiv a) ?_
  intro U hU
  rw [map_zero] at hU
  have hb (s : Set (LaurentSeries K)) := Valued.mem_nhds_zero (s := s)
    (Γ₀ := WithZero (Multiplicative ℤ))
  obtain ⟨γ, hγ⟩ := (hb U).mp hU
  refine (hb _).mpr ⟨γ, fun f hf ↦ hγ ?_⟩
  let e := HorizontalField.toLaurentSeries K
  change Valued.v.restrict (e (zScaleEquiv a (e.symm f))) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, zScaleEquiv_valuation,
    ← Valuation.restrict_lt_iff_lt_embedding, e.apply_symm_apply]
  exact hf

/-- Scaling the parameter `z ↦ a · z` preserves the power series subring `K⟦z⟧`. -/
theorem zScaleEquiv_mem_plus {K : Type u} [Field K] (a : Kˣ) (f : HorizontalField K)
    (hf : f ∈ HorizontalField.powerSeriesSubring K) :
    zScaleEquiv a f ∈ HorizontalField.powerSeriesSubring K := by
  have h (x : HorizontalField K) :
      x ∈ HorizontalField.powerSeriesSubring K ↔
        Valued.v (HorizontalField.toLaurentSeries K x) ≤ 1 :=
    (HorizontalField.mem_powerSeriesSubring_iff K x).trans
      (LaurentSeries.val_le_one_iff_eq_coe K (HorizontalField.toLaurentSeries K x)).symm
  exact (h _).mpr ((zScaleEquiv_valuation a f).symm ▸ (h f).mp hf)

section

variable {K : Type u} [Field K]

private theorem ofPowerSeries_valuation_le (f : PowerSeries K) (N : ℕ) :
    Valued.v (HahnSeries.ofPowerSeries ℤ K f) ≤ WithZero.exp (-(N : ℤ)) ↔
      PowerSeries.X ^ N ∣ f := by
  rw [PowerSeries.X_pow_dvd_iff, LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]

private theorem horizontalField_mem_nhds_zero (U : Set (HorizontalField K)) :
    U ∈ nhds (0 : HorizontalField K) ↔
      ∃ N : ℕ, ∀ f : PowerSeries K,
        HorizontalField.ofPowerSeries K (PowerSeries.X ^ N * f) ∈ U := by
  have h0 := Valued.mem_nhds_zero (R := LaurentSeries K)
    (Γ₀ := WithZero (Multiplicative ℤ)) (s := U)
  refine h0.trans ?_
  constructor
  · rintro ⟨γ, hγ⟩
    have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 :=
      (map_ne_zero _).2 γ.ne_zero
    obtain ⟨n, hn⟩ : ∃ n : ℤ, MonoidWithZeroHom.ValueGroup₀.embedding γ.val = WithZero.exp n :=
      ⟨_, (WithZero.exp_log hne).symm⟩
    refine ⟨(1 - n).toNat, fun f ↦ hγ ?_⟩
    change Valued.v.restrict (HahnSeries.ofPowerSeries ℤ K _) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine (ofPowerSeries_valuation_le _ _ |>.2 (dvd_mul_right _ _)).trans_lt ?_
    rw [hn, WithZero.exp_lt_exp]
    have := Int.self_le_toNat (1 - n)
    omega
  · rintro ⟨N, hN⟩
    let v := Valued.v (R := LaurentSeries K)
    let xN := (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) ^ N
    have hval : v xN = WithZero.exp (-(N : ℤ)) := LaurentSeries.valuation_X_pow K N
    have hX : v.restrict xN ≠ 0 := by
      rw [Ne, Valuation.restrict_eq_zero_iff, hval]
      exact WithZero.exp_ne_zero
    refine ⟨Units.mk0 _ hX, fun x hx ↦ ?_⟩
    have hx' : v x < WithZero.exp (-(N : ℤ)) := by
      change v.restrict x < v.restrict xN at hx
      rwa [Valuation.restrict_lt_iff_lt_embedding, Valuation.embedding_restrict, hval] at hx
    have h1 : v x ≤ 1 := hx'.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      omega)
    obtain ⟨f, rfl⟩ := (LaurentSeries.val_le_one_iff_eq_coe K x).1 h1
    obtain ⟨g, rfl⟩ := (ofPowerSeries_valuation_le f N).1 hx'.le
    exact hN g

private theorem powerSeries_subst_X_pow_mul {b : PowerSeries K} (hb : b.constantCoeff = 0)
    (N : ℕ) (f : PowerSeries K) :
    ∃ q : PowerSeries K, (PowerSeries.X ^ N * f).subst b = PowerSeries.X ^ N * q := by
  have hs : PowerSeries.HasSubst b := .of_constantCoeff_zero' hb
  obtain ⟨b', hb'⟩ := PowerSeries.X_dvd_iff.2 hb
  refine ⟨b' ^ N * f.subst b, ?_⟩
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
  nth_rewrite 1 [hb']
  rw [mul_pow, mul_assoc]

private theorem ofPowerSeries_hasSum_subst (f : PowerSeries K) {b : PowerSeries K}
    (hb : b.constantCoeff = 0) :
    HasSum (fun k : ℕ ↦ algebraMap K (HorizontalField K) (PowerSeries.coeff k f) *
      HorizontalField.ofPowerSeries K b ^ k) (HorizontalField.ofPowerSeries K (f.subst b)) := by
  have hs : PowerSeries.HasSubst b := .of_constantCoeff_zero' hb
  let e := (HorizontalField.ofPowerSeries K).comp (PowerSeries.substAlgHom (R := K) hs).toRingHom
  have he (p : PowerSeries K) : e p = HorizontalField.ofPowerSeries K (p.subst b) :=
    congrArg (HorizontalField.ofPowerSeries K) (congrFun (PowerSeries.coe_substAlgHom hs) p)
  let p : ℕ → PowerSeries K := fun k ↦ PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k
  have hp (k : ℕ) : e (p k) = algebraMap K (HorizontalField K) (PowerSeries.coeff k f) *
      HorizontalField.ofPowerSeries K b ^ k := by
    show e (PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k) = _
    rw [map_mul, map_pow, he, he, PowerSeries.subst_C, PowerSeries.subst_X hs]
    rfl
  rw [HasSum, SummationFilter.unconditional_filter, ← tendsto_sub_nhds_zero_iff]
  intro U hU
  obtain ⟨N, hN⟩ := (horizontalField_mem_nhds_zero U).1 hU
  refine (Filter.eventually_ge_atTop (Finset.range N)).mono fun s hsN ↦ ?_
  have hdvd : PowerSeries.X ^ N ∣ (∑ k ∈ s, p k) - f := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single_of_mem m (hsN (Finset.mem_range.2 hm))]
    · show PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff m f) * PowerSeries.X ^ m) = _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_left rfl, mul_one]
    · intro k _ hk
      show PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k) = _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hk.symm, mul_zero]
  obtain ⟨g, hg⟩ := hdvd
  obtain ⟨q, hprod⟩ := powerSeries_subst_X_pow_mul hb N g
  change _ - _ ∈ U
  simp only [← hp]
  rw [← map_sum, ← he, ← map_sub, hg, he, hprod]
  exact hN _

end

section

private theorem ofPowerSeries_isTopologicallyNilpotent {K : Type u} [Field K]
    {f : PowerSeries K} (hf : f.constantCoeff = 0) :
    IsTopologicallyNilpotent (HorizontalField.ofPowerSeries K f) := by
  have hv : Valued.v (HahnSeries.ofPowerSeries ℤ K f) ≤ WithZero.exp (-(↑(1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    have h : n = 0 := by omega
    subst n
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact Valued.tendsto_zero_pow_of_le_exp_neg_one hv

private theorem powerSeries_map_constantCoeff_zero {K L : Type u} [Field K] [Field L]
    (φ : K →+* L) {f : PowerSeries K} (hf : f.constantCoeff = 0) :
    (f.map φ).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_zero]

end

/-- Restricting the discrete base ring `(B₂, B₂)` of a uniform analytic Tate test along a ring
homomorphism `φ : B₁ →+* B₂`. -/
@[expose] def UniformTateTest.restrictBase {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (φ : B₁ →+* B₂) (S : UniformTateTest B₂) : UniformTateTest B₁ where
  carrier := S.carrier
  plus := S.plus
  isOpen_plus := S.isOpen_plus
  le_powerBounded := S.le_powerBounded
  isIntegrallyClosed_plus := S.isIntegrallyClosed_plus
  algebraMapB := S.algebraMapB.comp φ
  map_mem_plus b := S.map_mem_plus (φ b)

/-- Action of base restriction on morphisms of uniform analytic Tate tests. -/
@[expose] def UniformTateTest.Hom.restrictBase {B₁ B₂ : Type u} [CommRing B₁] [CommRing B₂]
    (φ : B₁ →+* B₂) {S T : UniformTateTest B₂} (f : S ⟶ T) :
    S.restrictBase φ ⟶ T.restrictBase φ where
  toRingHom := f.toRingHom
  continuous_toRingHom := f.continuous_toRingHom
  map_mem_plus := f.map_mem_plus
  commutes := by
    change f.toRingHom.comp (S.algebraMapB.comp φ) = T.algebraMapB.comp φ
    rw [← RingHom.comp_assoc, f.commutes]

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1) (`iv:genericpoint`), p. 379. The generic fibre
affinoid test `T_K = Spa(K((z)), K⟦z⟧)` over discrete `(K, K)`. -/
@[expose] def genericTest (K : Type u) [Field K] : UniformTateTest K where
  carrier := HorizontalField K
  isTateRing := horizontalField_isTateRing K
  isUniform := horizontalField_isUniform K
  plus := HorizontalField.powerSeriesSubring K
  isOpen_plus := horizontalField_isOpen_powerSeries K
  le_powerBounded := horizontalField_le_powerBounded K
  isIntegrallyClosed_plus := horizontalField_isIntegrallyClosed K
  algebraMapB := algebraMap K (HorizontalField K)
  map_mem_plus k := ⟨PowerSeries.C k, trivial, rfl⟩

/-- The scaling morphism `z ↦ a · z` on `T_K = Spa(K((z)), K⟦z⟧)` as a morphism in
`UniformTateTest K`. -/
@[expose] def zScaleTestHom {K : Type u} [Field K] (a : Kˣ) :
    genericTest K ⟶ genericTest K where
  toRingHom := (zScaleEquiv a).toRingHom
  continuous_toRingHom := zScaleEquiv_continuous a
  map_mem_plus := zScaleEquiv_mem_plus a
  commutes := by
    ext k
    exact (zScaleEquiv a).commutes k

section GenericPointOnTower

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1) (`iv:genericpoint`), p. 379. The formal power
series `h_n = ℓ⁻¹(z / n) ∈ H⟦z⟧` expressing the division coordinates in the logarithm parameter
`z = ℓ(h)`. -/
@[expose] def genericCoordSeries {g : Ground F H} (c : CoherentGenerators g) (n : ℕ+) :
    PowerSeries H :=
  ((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).subst
    (((n : H)⁻¹) • PowerSeries.X)

/-- The base ring homomorphism `B = 𝓞_H →+* K` for an `H`-algebra field `K`. -/
@[expose] def ringOfIntegersToField (H K : Type u) [Field H] [NumberField H] [Field K]
    [Algebra H K] : 𝓞 H →+* K :=
  (algebraMap H K).comp (algebraMap (𝓞 H) H)

section

private theorem genericCoordSeries_constantCoeff {g : Ground F H}
    (c : CoherentGenerators g) (n : ℕ+) : (genericCoordSeries c n).constantCoeff = 0 := by
  apply PowerSeries.constantCoeff_subst_eq_zero
  · show PowerSeries.constantCoeff (((n : H)⁻¹) • PowerSeries.X) = 0
    rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_X, smul_zero]
  · exact PowerSeries.constantCoeff_substInvOfIsUnit _ _

end

theorem genericCoordSeries_isTopologicallyNilpotent {g : Ground F H} (c : CoherentGenerators g)
    (K : Type u) [Field K] [Algebra H K] (n : ℕ+) :
    IsTopologicallyNilpotent
      (HorizontalField.ofPowerSeries K (PowerSeries.map (algebraMap H K) (genericCoordSeries c n))) := by
  exact ofPowerSeries_isTopologicallyNilpotent
    (powerSeries_map_constantCoeff_zero _ (genericCoordSeries_constantCoeff c n))

section

private theorem genericCoordSeries_log {g : Ground F H}
    (c : CoherentGenerators g) (n : ℕ+) :
    (idealLog c).subst (genericCoordSeries c n) = (n : H)⁻¹ • PowerSeries.X := by
  have hs : PowerSeries.HasSubst ((n : H)⁻¹ • (PowerSeries.X : PowerSeries H)) :=
    PowerSeries.HasSubst.smul_X' _
  rw [genericCoordSeries, ← PowerSeries.subst_comp_subst_apply (R := H)
    (PowerSeries.HasSubst.substInvOfIsUnit (idealLog c) ((idealLog_linear c) ▸ isUnit_one)) hs,
    PowerSeries.subst_substInvOfIsUnit_right _ (idealLog_constantCoeff c), PowerSeries.subst_X hs]

end

section

private theorem powerSeries_map_subst {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (f : PowerSeries K) {b : PowerSeries K} (hb : b.constantCoeff = 0) :
    (f.subst b).map φ = (f.map φ).subst (b.map φ) :=
  PowerSeries.map_subst (.of_constantCoeff_zero' hb) f

private theorem scalarSeries_subst_genericCoordSeries {g : Ground F H}
    (c : CoherentGenerators g) (b : 𝓞 F) (n : ℕ+) :
    (scalarSeries c b).subst (genericCoordSeries c n) =
      ((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).subst
        ((algebraMap (𝓞 F) H b * (n : H)⁻¹) • PowerSeries.X) := by
  have hs : PowerSeries.HasSubst (genericCoordSeries c n) :=
    .of_constantCoeff_zero' (genericCoordSeries_constantCoeff c n)
  have ht : PowerSeries.HasSubst (algebraMap (𝓞 F) H b • idealLog c) :=
    .of_constantCoeff_zero' (by rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero])
  rw [scalarSeries, PowerSeries.subst_comp_subst_apply ht hs, PowerSeries.subst_smul hs,
    genericCoordSeries_log, smul_smul]

private theorem evalFormalEndo_genericCoordSeries {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K : Type u) [Field K] [Algebra H K] (b : 𝓞 F) (n : ℕ+) :
    ((genericTest K).restrictBase (ringOfIntegersToField H K)).evalFormalEndo
        (M.action.act b)
        (HorizontalField.ofPowerSeries K (PowerSeries.map (algebraMap H K) (genericCoordSeries c n)))
        (genericCoordSeries_isTopologicallyNilpotent c K n) =
      HorizontalField.ofPowerSeries K
        (PowerSeries.map (algebraMap H K) ((scalarSeries c b).subst (genericCoordSeries c n))) := by
  let A := (genericTest K).restrictBase (ringOfIntegersToField H K)
  let φ := algebraMap H K
  have hmap := powerSeries_map_subst φ (scalarSeries c b) (genericCoordSeries_constantCoeff c n)
  have h := ofPowerSeries_hasSum_subst (PowerSeries.map φ (scalarSeries c b))
    (powerSeries_map_constantCoeff_zero φ (genericCoordSeries_constantCoeff c n))
  have hc (k : ℕ) : algebraMap K (HorizontalField K)
      (PowerSeries.coeff k (PowerSeries.map φ (scalarSeries c b))) =
      A.algebraMapB (PowerSeries.coeff k (M.action.act b).toPowerSeries) := by
    rw [← M.action_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    rfl
  rw [← hmap] at h
  simp only [hc] at h
  exact (A.hasSum_evalFormalEndo _ _ _).unique h

end

theorem genericCoordSeries_compat {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K : Type u) [Field K] [Algebra H K] (n r : ℕ+) :
    HorizontalField.ofPowerSeries K (PowerSeries.map (algebraMap H K) (genericCoordSeries c n)) =
      ((genericTest K).restrictBase (ringOfIntegersToField H K)).evalFormalEndo
        (M.action.act (r : 𝓞 F))
        (HorizontalField.ofPowerSeries K
          (PowerSeries.map (algebraMap H K) (genericCoordSeries c (n * r))))
        (genericCoordSeries_isTopologicallyNilpotent c K (n * r)) := by
  rw [evalFormalEndo_genericCoordSeries, scalarSeries_subst_genericCoordSeries]
  have hr : (r : H) ≠ 0 := Nat.cast_ne_zero.2 r.ne_zero
  have hscale : algebraMap (𝓞 F) H (r : 𝓞 F) * ((n * r : ℕ+) : H)⁻¹ = (n : H)⁻¹ := by
    rw [map_natCast, PNat.mul_coe, Nat.cast_mul, mul_inv,
      mul_left_comm (r : H) (n : H)⁻¹, mul_inv_cancel₀ hr, mul_one]
  rw [hscale]
  rfl

section

private theorem ofPowerSeries_injective (K : Type u) [Field K] :
    Function.Injective (HorizontalField.ofPowerSeries K) := fun _ _ h ↦
  HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h

end

theorem genericCoordSeries_punctured {g : Ground F H} (c : CoherentGenerators g)
    (K : Type u) [Field K] [Algebra H K] :
    Ideal.span (Set.range fun n : ℕ+ ↦
      HorizontalField.ofPowerSeries K
        (PowerSeries.map (algebraMap H K) (genericCoordSeries c n))) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) ?_
  rw [isUnit_iff_ne_zero, Ne, map_eq_zero_iff _ (ofPowerSeries_injective K),
    map_eq_zero_iff _ (PowerSeries.map_injective (algebraMap H K) (algebraMap H K).injective)]
  intro hzero
  have h := genericCoordSeries_log c 1
  rw [hzero, PowerSeries.subst_zero_of_constantCoeff_zero (idealLog_constantCoeff c),
    PNat.one_coe, Nat.cast_one, inv_one, one_smul] at h
  exact PowerSeries.X_ne_zero h.symm

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1) (`iv:genericpoint`), p. 379. The canonical map
`T_K = Spa(K((z)), K⟦z⟧) → X` given by `h_n = ℓ⁻¹(z / n)`. -/
def genericPoint {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (K : Type u) [Field K] [Algebra H K] :
    PuncturedTowerPoint M.action ((genericTest K).restrictBase (ringOfIntegersToField H K)) where
  coord n :=
    HorizontalField.ofPowerSeries K (PowerSeries.map (algebraMap H K) (genericCoordSeries c n))
  isTopologicallyNilpotent := genericCoordSeries_isTopologicallyNilpotent c K
  compat := genericCoordSeries_compat M K
  punctured := genericCoordSeries_punctured c K

/-- Characterization of the `n`-th coordinate of `genericPoint M K`: `h_n = ℓ⁻¹(z / n)`. -/
theorem genericPoint_coord {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (K : Type u) [Field K] [Algebra H K] (n : ℕ+) :
    (genericPoint M K).coord n =
      HorizontalField.ofPowerSeries K
        (PowerSeries.map (algebraMap H K) (genericCoordSeries c n)) := (rfl)

section

open scoped MvPowerSeries.WithPiTopology

variable {K : Type u} [Field K]

private def testPowerSeriesEval (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) : PowerSeries K →+* S.plus :=
  letI : UniformSpace K := ⊥
  letI := S.isUniformAddGroup_plus
  letI := S.completeSpace_plus
  letI := S.isLinearTopology_plus
  PowerSeries.eval₂Hom (φ := S.plusRingHom) continuous_of_discreteTopology hx

private theorem testPowerSeriesEval_def (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) :
    let _ : UniformSpace K := ⊥
    ⇑(testPowerSeriesEval S x hx) = PowerSeries.eval₂ S.plusRingHom x := by
  let _ : UniformSpace K := ⊥
  let _ := S.isUniformAddGroup_plus
  let _ := S.completeSpace_plus
  let _ := S.isLinearTopology_plus
  exact PowerSeries.coe_eval₂Hom continuous_of_discreteTopology hx

private theorem testPowerSeriesEval_C (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) (k : K) :
    testPowerSeriesEval S x hx (PowerSeries.C k) = S.plusRingHom k := by
  rw [testPowerSeriesEval_def, PowerSeries.eval₂_C]

private theorem testPowerSeriesEval_X (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) :
    testPowerSeriesEval S x hx PowerSeries.X = x := by
  rw [testPowerSeriesEval_def, PowerSeries.eval₂_X]

private theorem testPowerSeriesEval_hasSum (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) (f : PowerSeries K) :
    HasSum (fun k : ℕ ↦ S.algebraMapB (PowerSeries.coeff k f) * (x : S.carrier) ^ k)
      (testPowerSeriesEval S x hx f : S.carrier) := by
  let _ : UniformSpace K := ⊥
  let _ := S.isUniformAddGroup_plus
  let _ := S.completeSpace_plus
  let _ := S.isLinearTopology_plus
  rw [testPowerSeriesEval_def]
  have h := PowerSeries.hasSum_eval₂ (φ := S.plusRingHom) continuous_of_discreteTopology hx f
  exact h.map S.plus.subtype continuous_subtypeVal

private theorem testPowerSeriesEval_continuous (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) :
    let _ : UniformSpace K := ⊥
    Continuous (testPowerSeriesEval S x hx) := by
  let _ : UniformSpace K := ⊥
  let _ := S.isUniformAddGroup_plus
  let _ := S.completeSpace_plus
  let _ := S.isLinearTopology_plus
  rw [testPowerSeriesEval_def]
  exact PowerSeries.continuous_eval₂ continuous_of_discreteTopology hx

private theorem testPowerSeriesEval_tnil (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) {f : PowerSeries K} (hf : f.constantCoeff = 0) :
    IsTopologicallyNilpotent (testPowerSeriesEval S x hx f) := by
  let _ : UniformSpace K := ⊥
  have h := (PowerSeries.HasSubst.of_constantCoeff_zero' hf).hasEval
  exact h.map (testPowerSeriesEval_continuous S x hx)

private theorem testPowerSeriesEval_subst (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) (f : PowerSeries K) {b : PowerSeries K}
    (hb : b.constantCoeff = 0) :
    testPowerSeriesEval S x hx (f.subst b) =
      testPowerSeriesEval S (testPowerSeriesEval S x hx b)
        (testPowerSeriesEval_tnil S x hx hb) f := by
  let _ : UniformSpace K := ⊥
  let _ := S.isUniformAddGroup_plus
  let _ := S.completeSpace_plus
  let _ := S.isLinearTopology_plus
  have hC : (testPowerSeriesEval S x hx).comp PowerSeries.C = S.plusRingHom :=
    RingHom.ext (testPowerSeriesEval_C S x hx)
  have h := PowerSeries.comp_eval₂ (φ := PowerSeries.C) continuous_of_discreteTopology
    (PowerSeries.HasSubst.of_constantCoeff_zero' hb).hasEval
    (ε := testPowerSeriesEval S x hx) (testPowerSeriesEval_continuous S x hx)
  rw [hC] at h
  rw [testPowerSeriesEval_def S (testPowerSeriesEval S x hx b)]
  exact congrFun h f

private theorem testPowerSeriesEval_smul (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) (k : K) (f : PowerSeries K) :
    testPowerSeriesEval S x hx (k • f) =
      S.plusRingHom k * testPowerSeriesEval S x hx f := by
  have h : k • f = PowerSeries.C k * f := Algebra.smul_def _ _
  rw [h, map_mul, testPowerSeriesEval_C]

private theorem ofPowerSeries_hasSum (f : PowerSeries K) :
    HasSum (fun k : ℕ ↦ algebraMap K (HorizontalField K) (PowerSeries.coeff k f) *
      HorizontalField.ofPowerSeries K PowerSeries.X ^ k) (HorizontalField.ofPowerSeries K f) := by
  have h := ofPowerSeries_hasSum_subst f PowerSeries.constantCoeff_X
  rwa [PowerSeries.X_subst] at h

private theorem ofPowerSeries_X_isUnit :
    IsUnit (HorizontalField.ofPowerSeries K PowerSeries.X) := by
  rw [isUnit_iff_ne_zero, Ne, map_eq_zero_iff _ (ofPowerSeries_injective K)]
  exact PowerSeries.X_ne_zero

private theorem horizontalField_hom_ext {R : Type u} [CommRing R] [TopologicalSpace R] [T2Space R]
    (φ ψ : HorizontalField K →+* R) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hK : ∀ k : K, φ (algebraMap K _ k) = ψ (algebraMap K _ k))
    (hX : φ (HorizontalField.ofPowerSeries K PowerSeries.X) =
      ψ (HorizontalField.ofPowerSeries K PowerSeries.X)) : φ = ψ := by
  have hps (f : PowerSeries K) : φ (HorizontalField.ofPowerSeries K f) =
      ψ (HorizontalField.ofPowerSeries K f) := by
    have h1 := (ofPowerSeries_hasSum f).map φ hφ
    have h2 := (ofPowerSeries_hasSum f).map ψ hψ
    refine h1.unique ?_
    convert h2 using 1
    funext k
    simp only [Function.comp_apply, map_mul, map_pow, hK, hX]
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨⟨f, ⟨_, n, rfl⟩⟩, hf⟩ := IsLocalization.surj
    (Submonoid.powers (PowerSeries.X : PowerSeries K)) (S := LaurentSeries K) x
  have he : x * HorizontalField.ofPowerSeries K PowerSeries.X ^ n =
      HorizontalField.ofPowerSeries K f := by
    rw [← map_pow]
    exact hf
  refine ((ofPowerSeries_X_isUnit.map φ).pow n).mul_right_cancel ?_
  rw [← map_pow, ← map_mul, he, hps, map_pow, hX, ← map_pow, ← map_mul, he]

private theorem exists_genericTest_eval (S : UniformTateTest K) (x : S.plus)
    (hx : IsTopologicallyNilpotent x) (hu : IsUnit (x : S.carrier)) :
    ∃ τ : genericTest K ⟶ S, ∀ f : PowerSeries K,
      τ.toRingHom (HorizontalField.ofPowerSeries K f) = testPowerSeriesEval S x hx f := by
  let ε := S.plus.subtype.comp (testPowerSeriesEval S x hx)
  have hX : ε PowerSeries.X = (x : S.carrier) :=
    congrArg Subtype.val (testPowerSeriesEval_X S x hx)
  have hunits : ∀ y : Submonoid.powers (PowerSeries.X : PowerSeries K), IsUnit (ε y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hX]
    exact hu.pow n
  let E : HorizontalField K →+* S.carrier := IsLocalization.lift (S := LaurentSeries K) hunits
  have hE (f : PowerSeries K) : E (HorizontalField.ofPowerSeries K f) = ε f :=
    IsLocalization.lift_eq (S := LaurentSeries K) hunits f
  refine ⟨{ toRingHom := E
            continuous_toRingHom := ?_
            map_mem_plus := ?_
            commutes := ?_ }, hE⟩
  · change Continuous (E : HorizontalField K → S.carrier)
    refine continuous_of_continuousAt_zero E ?_
    intro U hU
    rw [map_zero] at hU
    have hb : Huber.IsBounded (S.plus : Set S.carrier) :=
      (Huber.IsUniform.isBounded_powerBoundedSubring (A := S.carrier)).subset S.le_powerBounded
    obtain ⟨N, hN⟩ := hb.exists_pow_mul_subset (tendsto_subtype_rng.mp hx) hU
    refine (horizontalField_mem_nhds_zero _).2 ⟨N, fun f ↦ ?_⟩
    change E (HorizontalField.ofPowerSeries K (PowerSeries.X ^ N * f)) ∈ U
    rw [hE, map_mul, map_pow, hX]
    exact hN (Set.mul_mem_mul (Set.mem_singleton _) (testPowerSeriesEval S x hx f).2)
  · intro f hf
    obtain ⟨p, rfl⟩ := (HorizontalField.mem_powerSeriesSubring_iff K f).mp hf
    exact (hE p).symm ▸ (testPowerSeriesEval S x hx p).2
  · refine RingHom.ext fun k ↦ ?_
    have h := congrArg Subtype.val (testPowerSeriesEval_C S x hx k)
    exact (hE (PowerSeries.C k)).trans h

end

section

private theorem powerSeries_map_smul {K L : Type u} [Field K] [Field L]
    (φ : K →+* L) (k : K) (p : PowerSeries K) :
    (k • p).map φ = φ k • p.map φ := by
  ext d
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul, map_mul]

end

section

private theorem idealLog_subst_scalarSeries {g : Ground F H} (c : CoherentGenerators g)
    (b : 𝓞 F) : (idealLog c).subst (scalarSeries c b) = algebraMap (𝓞 F) H b • idealLog c := by
  have hs : PowerSeries.HasSubst (algebraMap (𝓞 F) H b • idealLog c) :=
    .of_constantCoeff_zero' (by rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero])
  have hi := PowerSeries.HasSubst.substInvOfIsUnit (idealLog c) ((idealLog_linear c) ▸ isUnit_one)
  rw [scalarSeries, ← PowerSeries.subst_comp_subst_apply (R := H) hi hs,
    PowerSeries.subst_substInvOfIsUnit_right _ (idealLog_constantCoeff c), PowerSeries.subst_X hs]

private theorem testPowerSeriesEval_congr {K : Type u} [Field K] (S : UniformTateTest K)
    {x y : S.plus} (h : x = y) (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) (f : PowerSeries K) :
    testPowerSeriesEval S x hx f = testPowerSeriesEval S y hy f := by
  subst y
  rfl

private theorem testPowerSeriesEval_formalEndo {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {K : Type u} [Field K] [Algebra H K] (S : UniformTateTest K)
    (b : 𝓞 F) (p : S.plus) (hp : IsTopologicallyNilpotent p) :
    (testPowerSeriesEval S p hp ((scalarSeries c b).map (algebraMap H K)) : S.carrier) =
      (S.restrictBase (ringOfIntegersToField H K)).evalFormalEndo (M.action.act b)
        (p : S.carrier) (tendsto_subtype_rng.mp hp) := by
  have h := testPowerSeriesEval_hasSum S p hp ((scalarSeries c b).map (algebraMap H K))
  rw [← M.action_map] at h ⊢
  simp only [PowerSeries.coeff_map] at h
  exact h.unique ((S.restrictBase (ringOfIntegersToField H K)).hasSum_evalFormalEndo _ _ _)

private theorem genericTestHom_eval_subst {K : Type u} [Field K] {S : UniformTateTest K}
    (τ : genericTest K ⟶ S) (f : PowerSeries K) {b : PowerSeries K} (hb : b.constantCoeff = 0)
    (p : S.plus) (hp : IsTopologicallyNilpotent p)
    (himg : τ.toRingHom (HorizontalField.ofPowerSeries K b) = (p : S.carrier)) :
    τ.toRingHom (HorizontalField.ofPowerSeries K (f.subst b)) =
      (testPowerSeriesEval S p hp f : S.carrier) := by
  let ψ : HorizontalField K →+* S.carrier := τ.toRingHom
  have h := (ofPowerSeries_hasSum_subst f hb).map ψ τ.continuous_toRingHom
  have hK (k : K) : ψ (algebraMap K (HorizontalField K) k) = S.algebraMapB k :=
    RingHom.congr_fun τ.commutes k
  have hb' : ψ (HorizontalField.ofPowerSeries K b) = (p : S.carrier) := himg
  refine h.unique ?_
  convert testPowerSeriesEval_hasSum S p hp f using 1
  funext k
  rw [Function.comp_apply, map_mul, map_pow, hK, hb']

private theorem testPowerSeriesEval_genericCoordSeries {g : Ground F H}
    (c : CoherentGenerators g) {K : Type u} [Field K] [Algebra H K] (S : UniformTateTest K)
    (n : ℕ+) (p z : S.plus) (hp : IsTopologicallyNilpotent p) (hz : IsTopologicallyNilpotent z)
    (hlog : S.plusRingHom (n : K) *
      testPowerSeriesEval S p hp ((idealLog c).map (algebraMap H K)) = z) :
    testPowerSeriesEval S z hz ((genericCoordSeries c n).map (algebraMap H K)) = p := by
  let φ := algebraMap H K
  let L := (idealLog c).map φ
  have hL := powerSeries_map_constantCoeff_zero φ (idealLog_constantCoeff c)
  let Q := (idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)
  let t : PowerSeries K := (n : K)⁻¹ • PowerSeries.X
  have ht : t.constantCoeff = 0 := by
    change PowerSeries.constantCoeff ((n : K)⁻¹ • PowerSeries.X) = 0
    rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_X, smul_zero]
  have htest : testPowerSeriesEval S z hz t = testPowerSeriesEval S p hp L := by
    have hn : (n : K) ≠ 0 := by
      rw [← map_natCast φ]
      exact (map_ne_zero φ).2 (Nat.cast_ne_zero.2 n.ne_zero)
    change testPowerSeriesEval S z hz ((n : K)⁻¹ • PowerSeries.X) = _
    rw [testPowerSeriesEval_smul, testPowerSeriesEval_X, ← hlog, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hn, map_one, one_mul]
  have hcoord : (genericCoordSeries c n).map φ = (Q.map φ).subst t := by
    have hn0 : PowerSeries.constantCoeff ((n : H)⁻¹ • (PowerSeries.X : PowerSeries H)) = 0 := by
      rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_X, smul_zero]
    change (Q.subst ((n : H)⁻¹ • PowerSeries.X)).map φ = _
    refine (powerSeries_map_subst φ Q hn0).trans ?_
    have htmap : (((n : H)⁻¹) • (PowerSeries.X : PowerSeries H)).map φ = t := by
      rw [powerSeries_map_smul, map_inv₀, map_natCast, PowerSeries.map_X]
    exact congrArg (PowerSeries.subst · (Q.map φ)) htmap
  have hQ : (Q.map φ).subst L = PowerSeries.X := by
    change (Q.map φ).subst ((idealLog c).map φ) = _
    rw [← powerSeries_map_subst φ Q (idealLog_constantCoeff c)]
    exact congrArg (PowerSeries.map φ)
      (PowerSeries.subst_substInvOfIsUnit_left _ (idealLog_constantCoeff c) _) |>.trans
        (PowerSeries.map_X φ)
  rw [hcoord, testPowerSeriesEval_subst S z hz (Q.map φ) ht]
  calc
    _ = testPowerSeriesEval S (testPowerSeriesEval S p hp L)
          (testPowerSeriesEval_tnil S p hp hL) (Q.map φ) :=
        testPowerSeriesEval_congr S htest _ _ _
    _ = testPowerSeriesEval S p hp ((Q.map φ).subst L) :=
        (testPowerSeriesEval_subst S p hp (Q.map φ) hL).symm
    _ = p := by rw [hQ, testPowerSeriesEval_X]

private theorem genericCoordSeries_eval_of_log {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) {K : Type u} [Field K] [Algebra H K] (S : UniformTateTest K)
    (x : PuncturedTowerPoint M.action (S.restrictBase (ringOfIntegersToField H K))) :
    let p (n : ℕ+) : S.plus := ⟨x.coord n, S.mem_plus_of_isTopologicallyNilpotent
      (x.isTopologicallyNilpotent n)⟩
    let hp (n : ℕ+) : IsTopologicallyNilpotent (p n) :=
      S.isTopologicallyNilpotent_plus (x.isTopologicallyNilpotent n)
    let L := (idealLog c).map (algebraMap H K)
    let hL := powerSeries_map_constantCoeff_zero (algebraMap H K) (idealLog_constantCoeff c)
    let z := testPowerSeriesEval S (p 1) (hp 1) L
    let hz := testPowerSeriesEval_tnil S (p 1) (hp 1) hL
    ∀ n : ℕ+, testPowerSeriesEval S z hz ((genericCoordSeries c n).map (algebraMap H K)) = p n := by
  intro p hp L hL z hz n
  let φ := algebraMap H K
  let b := (scalarSeries c (n : 𝓞 F)).map φ
  have hb0 : (scalarSeries c (n : 𝓞 F)).constantCoeff = 0 := by
    apply PowerSeries.constantCoeff_subst_eq_zero
    · show PowerSeries.constantCoeff (algebraMap (𝓞 F) H (n : 𝓞 F) • idealLog c) = 0
      rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
    · exact PowerSeries.constantCoeff_substInvOfIsUnit _ _
  have hb := powerSeries_map_constantCoeff_zero φ hb0
  have hdiv : testPowerSeriesEval S (p n) (hp n) b = p 1 := by
    apply Subtype.ext
    refine (testPowerSeriesEval_formalEndo M S (n : 𝓞 F) (p n) (hp n)).trans ?_
    have h := (x.compat 1 n).symm
    simp only [one_mul] at h
    exact h
  have hlin : L.subst b = (n : K) • L := by
    change ((idealLog c).map φ).subst ((scalarSeries c (n : 𝓞 F)).map φ) =
      (n : K) • (idealLog c).map φ
    refine (powerSeries_map_subst φ _ hb0).symm.trans ?_
    rw [idealLog_subst_scalarSeries]
    show PowerSeries.map φ (algebraMap (𝓞 F) H (n : 𝓞 F) • idealLog c) =
      (n : K) • PowerSeries.map φ (idealLog c)
    rw [powerSeries_map_smul, map_natCast, map_natCast]
  have hlog : S.plusRingHom (n : K) * testPowerSeriesEval S (p n) (hp n) L = z := by
    have h := testPowerSeriesEval_subst S (p n) (hp n) L hb
    rw [hlin, testPowerSeriesEval_smul] at h
    exact h.trans (testPowerSeriesEval_congr S hdiv _ _ L)
  exact testPowerSeriesEval_genericCoordSeries c S n (p n) z (hp n) hz hlog

end

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), pp. 379–380. `T_K = Spa(K((z)), K⟦z⟧)` represents
the fibre of the punctured division tower `X` over `Spa(K, K)`: for every uniform analytic Tate
test `S` over `(K, K)`, every point of `X(S)` factors uniquely through `genericPoint M K` via a
morphism `genericTest K ⟶ S` over `(K, K)`.
Generalization: The representation is stated for any field over `H`; the manuscript uses
`H`, a finite intermediate field of `H̄/H`, or `H̄`. -/
theorem genericTest_represents_fibre {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K : Type u) [Field K] [Algebra H K]
    (S : UniformTateTest K)
    (x : PuncturedTowerPoint M.action (S.restrictBase (ringOfIntegersToField H K))) :
    ∃! τ : genericTest K ⟶ S,
      (genericPoint M K).map (UniformTateTest.Hom.restrictBase (ringOfIntegersToField H K) τ) = x := by
  let φ := algebraMap H K
  let p (n : ℕ+) : S.plus := ⟨x.coord n, S.mem_plus_of_isTopologicallyNilpotent
    (x.isTopologicallyNilpotent n)⟩
  have hp (n : ℕ+) : IsTopologicallyNilpotent (p n) :=
    S.isTopologicallyNilpotent_plus (x.isTopologicallyNilpotent n)
  let L := (idealLog c).map φ
  have hL := powerSeries_map_constantCoeff_zero φ (idealLog_constantCoeff c)
  let z := testPowerSeriesEval S (p 1) (hp 1) L
  have hz := testPowerSeriesEval_tnil S (p 1) (hp 1) hL
  have hcoord (n : ℕ+) : testPowerSeriesEval S z hz ((genericCoordSeries c n).map φ) = p n :=
    genericCoordSeries_eval_of_log M S x n
  obtain ⟨m, hm⟩ := x.exists_isUnit
  have hunit : IsUnit (z : S.carrier) := by
    have hd := PowerSeries.X_dvd_iff.2
      (powerSeries_map_constantCoeff_zero φ (genericCoordSeries_constantCoeff c m))
    obtain ⟨f, hf⟩ := hd
    have hv := hcoord m
    rw [hf, map_mul, testPowerSeriesEval_X] at hv
    have hmul : (z : S.carrier) * (testPowerSeriesEval S z hz f : S.carrier) = x.coord m :=
      congrArg Subtype.val hv
    exact isUnit_of_dvd_unit ⟨_, hmul.symm⟩ hm
  obtain ⟨τ, hτ⟩ := exists_genericTest_eval S z hz hunit
  refine ⟨τ, ?_, ?_⟩
  · apply PuncturedTowerPoint.ext
    funext n
    rw [PuncturedTowerPoint.map_coord, genericPoint_coord]
    exact (hτ _).trans (congrArg Subtype.val (hcoord n))
  · intro σ hσ
    apply UniformTateTest.Hom.ext
    have hK (k : K) :
        σ.toRingHom (algebraMap K (HorizontalField K) k) =
          τ.toRingHom (algebraMap K (HorizontalField K) k) :=
      (RingHom.congr_fun σ.commutes k).trans (RingHom.congr_fun τ.commutes k).symm
    have himage := congrArg (fun y ↦ y.coord 1) hσ
    rw [PuncturedTowerPoint.map_coord, genericPoint_coord] at himage
    have hb := genericCoordSeries_constantCoeff c 1
    have h := genericTestHom_eval_subst σ L (powerSeries_map_constantCoeff_zero φ hb)
      (p 1) (hp 1) himage
    have hX : L.subst ((genericCoordSeries c 1).map φ) = PowerSeries.X := by
      change ((idealLog c).map φ).subst ((genericCoordSeries c 1).map φ) = _
      refine (powerSeries_map_subst φ _ hb).symm.trans ?_
      rw [genericCoordSeries_log, PNat.one_coe, Nat.cast_one, inv_one, one_smul]
      exact PowerSeries.map_X φ
    rw [hX] at h
    exact horizontalField_hom_ext _ _ σ.continuous_toRingHom τ.continuous_toRingHom hK
      (h.trans ((hτ _).trans (congrArg Subtype.val (testPowerSeriesEval_X S z hz))).symm)

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), pp. 379–380. The arithmetic generic
point represents the fibre over `Spa(H, H)`. -/
theorem genericTest_represents_arithmetic_fibre {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (S : UniformTateTest H)
    (x : PuncturedTowerPoint M.action (S.restrictBase (ringOfIntegersToField H H))) :
    ∃! τ : genericTest H ⟶ S,
      (genericPoint M H).map (UniformTateTest.Hom.restrictBase (ringOfIntegersToField H H) τ) = x :=
  genericTest_represents_fibre M H S x

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), pp. 379–380. The generic point over a
finite intermediate field `H'` represents the fibre over `Spa(H', H')`. -/
theorem genericTest_represents_finite_fibre {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (S : UniformTateTest H')
    (x : PuncturedTowerPoint M.action (S.restrictBase (ringOfIntegersToField H H'))) :
    ∃! τ : genericTest H' ⟶ S,
      (genericPoint M H').map (UniformTateTest.Hom.restrictBase (ringOfIntegersToField H H') τ) = x :=
  genericTest_represents_fibre M H' S x

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), pp. 379–380. The geometric generic point
represents the fibre over `Spa(k, k)` for `k = H̄`. -/
theorem genericTest_represents_geometric_fibre {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (S : UniformTateTest (AlgebraicClosure H))
    (x : PuncturedTowerPoint M.action
      (S.restrictBase (ringOfIntegersToField H (AlgebraicClosure H)))) :
    ∃! τ : genericTest (AlgebraicClosure H) ⟶ S,
      (genericPoint M (AlgebraicClosure H)).map
        (UniformTateTest.Hom.restrictBase (ringOfIntegersToField H (AlgebraicClosure H)) τ) = x :=
  genericTest_represents_fibre M (AlgebraicClosure H) S x

section

private theorem zScaleEquiv_ofPowerSeries {K : Type u} [Field K] (a : Kˣ) (f : PowerSeries K) :
    zScaleEquiv a (HorizontalField.ofPowerSeries K f) =
      HorizontalField.ofPowerSeries K (PowerSeries.rescale (a : K) f) := by
  apply (HorizontalField.toLaurentSeries K).injective
  ext n
  rw [zScaleEquiv_coeff, HorizontalField.toLaurentSeries_ofPowerSeries,
    HorizontalField.toLaurentSeries_ofPowerSeries]
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_rescale, zpow_natCast, Units.val_pow_eq_pow_val]
  · have hneg : n < 0 := lt_of_not_ge hn
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, ite_eq_left hneg, ite_eq_left hneg, mul_zero]

private theorem rescale_genericCoordSeries {g : Ground F H} (c : CoherentGenerators g)
    (t : H) (n : ℕ+) :
    PowerSeries.rescale t (genericCoordSeries c n) =
      ((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).subst
        (((n : H)⁻¹ * t) • PowerSeries.X) := by
  have hs : PowerSeries.HasSubst ((n : H)⁻¹ • (PowerSeries.X : PowerSeries H)) :=
    PowerSeries.HasSubst.smul_X' _
  have ht : PowerSeries.HasSubst (t • (PowerSeries.X : PowerSeries H)) :=
    PowerSeries.HasSubst.smul_X' _
  rw [PowerSeries.rescale_eq_subst, genericCoordSeries, PowerSeries.subst_comp_subst_apply hs ht,
    PowerSeries.subst_smul ht, PowerSeries.subst_X ht, smul_smul]

end

/-- Paper: Complete IV.1.2.1, p. 380. The map `T_K → X` is `D`-equivariant: each `a ∈ D = Fˣ`
acts on `T_K` by `z ↦ a · z`. -/
theorem genericPoint_equivariant {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K : Type u) [Field K] [Algebra H K] [Algebra F K]
    [IsScalarTower F H K] (a : Fˣ) :
    (genericPoint M K).map
        (UniformTateTest.Hom.restrictBase (ringOfIntegersToField H K)
          (zScaleTestHom (Units.map (algebraMap F K).toMonoidHom a))) =
      a • genericPoint M K := by
  obtain ⟨n, b, hb⟩ := exists_pos_nat_mul_mem_ringOfIntegers a
  refine PuncturedTowerPoint.ext (funext fun m ↦ ?_)
  rw [PuncturedTowerPoint.map_coord, scalarAct_coord_of_mul_eq M _ _ a hb]
  refine Eq.trans ?_ (evalFormalEndo_genericCoordSeries M K b (n * m)).symm
  change zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)
      (HorizontalField.ofPowerSeries K (PowerSeries.map (algebraMap H K) (genericCoordSeries c m))) =
    HorizontalField.ofPowerSeries K
      (PowerSeries.map (algebraMap H K) ((scalarSeries c b).subst (genericCoordSeries c (n * m))))
  have ha : ((Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K) =
      algebraMap H K (algebraMap F H (a : F)) :=
    IsScalarTower.algebraMap_apply F H K (a : F)
  rw [zScaleEquiv_ofPowerSeries, ha, PowerSeries.rescale_map, rescale_genericCoordSeries,
    scalarSeries_subst_genericCoordSeries]
  have hn : ((n : ℕ) : H) ≠ 0 := Nat.cast_ne_zero.2 n.ne_zero
  have hscale : algebraMap (𝓞 F) H b * ((n * m : ℕ+) : H)⁻¹ =
      (m : H)⁻¹ * algebraMap F H (a : F) := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F H, hb, map_mul, map_natCast, PNat.mul_coe,
      Nat.cast_mul, mul_inv, mul_comm ((n : ℕ) : H), mul_assoc, ← mul_assoc ((n : ℕ) : H),
      mul_inv_cancel₀ hn, one_mul, mul_comm]
  rw [hscale]

section

private theorem horizontalField_exists_substEquiv {K : Type u} [Field K] {b b' : PowerSeries K}
    (hb : b.constantCoeff = 0) (hb' : b'.constantCoeff = 0)
    (hinv : b.subst b' = PowerSeries.X) (hinv' : b'.subst b = PowerSeries.X) :
    ∃ e : HorizontalField K ≃ₐ[K] HorizontalField K, Continuous e ∧
      ∀ f : PowerSeries K, e (HorizontalField.ofPowerSeries K f) =
        HorizontalField.ofPowerSeries K (f.subst b) := by
  have hs : PowerSeries.HasSubst b := .of_constantCoeff_zero' hb
  have hs' : PowerSeries.HasSubst b' := .of_constantCoeff_zero' hb'
  let s : PowerSeries K ≃ₐ[K] PowerSeries K :=
    AlgEquiv.ofAlgHom (PowerSeries.substAlgHom hs) (PowerSeries.substAlgHom hs')
      (AlgHom.ext fun f ↦ by
        change PowerSeries.substAlgHom hs (PowerSeries.substAlgHom hs' f) = f
        rw [PowerSeries.coe_substAlgHom, PowerSeries.coe_substAlgHom,
          PowerSeries.subst_comp_subst_apply hs' hs, hinv', PowerSeries.X_subst])
      (AlgHom.ext fun f ↦ by
        change PowerSeries.substAlgHom hs' (PowerSeries.substAlgHom hs f) = f
        rw [PowerSeries.coe_substAlgHom, PowerSeries.coe_substAlgHom,
          PowerSeries.subst_comp_subst_apply hs hs', hinv, PowerSeries.X_subst])
  have hs_apply (f : PowerSeries K) : s f = f.subst b := congrFun (PowerSeries.coe_substAlgHom hs) f
  let e : HorizontalField K ≃+* HorizontalField K :=
    IsFractionRing.ringEquivOfRingEquiv (K := LaurentSeries K) (L := LaurentSeries K) s.toRingEquiv
  have he (f : PowerSeries K) : e (HorizontalField.ofPowerSeries K f) =
      HorizontalField.ofPowerSeries K (f.subst b) := by
    rw [← hs_apply]
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (K := LaurentSeries K) (L := LaurentSeries K) s.toRingEquiv f
  refine ⟨AlgEquiv.ofCommutes e fun k ↦ ?_, ?_, he⟩
  · rw [HorizontalField.algebraMap_eq, he, PowerSeries.subst_C]
    rfl
  · change Continuous e
    refine continuous_of_continuousAt_zero e ?_
    intro U hU
    rw [map_zero] at hU
    obtain ⟨N, hN⟩ := (horizontalField_mem_nhds_zero U).1 hU
    refine (horizontalField_mem_nhds_zero _).2 ⟨N, fun f ↦ ?_⟩
    change e (HorizontalField.ofPowerSeries K (PowerSeries.X ^ N * f)) ∈ U
    obtain ⟨q, hq⟩ := powerSeries_subst_X_pow_mul hb N f
    rw [he, hq]
    exact hN q

end

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), p. 379. The change of parameter `z = ℓ(h)`
identifying `T_H = Spa(H((z)), H⟦z⟧)` with `T = Spa(H((h)), H⟦h⟧)` of (IV.1.1.4.1): there is a
unique continuous `H`-algebra isomorphism `H((z)) ≃ₐ[H] H((h))` preserving power series and
sending `z ↦ ℓ(h)`. -/
theorem existsUnique_horizontalLogEquiv {g : Ground F H} (c : CoherentGenerators g) :
    ∃! e : HorizontalField H ≃ₐ[H] HorizontalField H,
      Continuous e ∧
      (∀ f : HorizontalField H, f ∈ HorizontalField.powerSeriesSubring H →
        e f ∈ HorizontalField.powerSeriesSubring H) ∧
      e (HorizontalField.ofPowerSeries H PowerSeries.X) =
        HorizontalField.ofPowerSeries H (idealLog c) := by
  have hu : IsUnit (PowerSeries.coeff 1 (idealLog c)) := (idealLog_linear c) ▸ isUnit_one
  have hL := idealLog_constantCoeff c
  obtain ⟨e, hc, he⟩ := horizontalField_exists_substEquiv hL
    (PowerSeries.constantCoeff_substInvOfIsUnit (idealLog c) hu)
    (PowerSeries.subst_substInvOfIsUnit_right (idealLog c) hL hu)
    (PowerSeries.subst_substInvOfIsUnit_left (idealLog c) hL hu)
  have hX : e (HorizontalField.ofPowerSeries H PowerSeries.X) =
      HorizontalField.ofPowerSeries H (idealLog c) := by
    rw [he, PowerSeries.subst_X (.of_constantCoeff_zero' hL)]
  refine ⟨e, ⟨hc, ?_, hX⟩, ?_⟩
  · intro f hf
    obtain ⟨p, rfl⟩ := (HorizontalField.mem_powerSeriesSubring_iff H f).mp hf
    exact (HorizontalField.mem_powerSeriesSubring_iff H _).mpr ⟨_, (he p).symm⟩
  · rintro e' ⟨hc', -, hX'⟩
    have h := horizontalField_hom_ext e'.toRingHom e.toRingHom hc' hc
      (fun k ↦ (e'.commutes k).trans (e.commutes k).symm) (hX'.trans hX.symm)
    exact AlgEquiv.ext (RingHom.congr_fun h)

/-- Paper: Complete IV.1.2.1, p. 379. The change-of-parameter isomorphism `z ↦ ℓ(h)` from
`H((z))` to `H((h))` identifying `T_H` with `T`. -/
def horizontalLogEquiv {g : Ground F H} (c : CoherentGenerators g) :
    HorizontalField H ≃ₐ[H] HorizontalField H :=
  (existsUnique_horizontalLogEquiv c).exists.choose

/-- Characterization of `horizontalLogEquiv`: it sends `z` to `ℓ(h)` and intertwines the scalar
action `z ↦ a z` with `horizontalActionEquiv c a` and `genericPoint M H` with `horizontalPoint M`. -/
theorem horizontalLogEquiv_spec {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c) :
    horizontalLogEquiv c (HorizontalField.ofPowerSeries H PowerSeries.X) =
      HorizontalField.ofPowerSeries H (idealLog c) ∧
    (∀ (a : Fˣ) (f : HorizontalField H),
      horizontalLogEquiv c (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
        horizontalActionEquiv c a (horizontalLogEquiv c f)) ∧
    (∀ n : ℕ+,
      horizontalLogEquiv c ((genericPoint M H).coord n) = (horizontalPoint M).coord n) := by
  let e := horizontalLogEquiv c
  have hc : Continuous e := (existsUnique_horizontalLogEquiv c).exists.choose_spec.1
  have hX : e (HorizontalField.ofPowerSeries H PowerSeries.X) =
      HorizontalField.ofPowerSeries H (idealLog c) :=
    (existsUnique_horizontalLogEquiv c).exists.choose_spec.2.2
  refine ⟨hX, ?_, ?_⟩
  · intro a f
    let v := Units.map (algebraMap F H).toMonoidHom a
    let s := zScaleEquiv v
    let t := horizontalActionEquiv c a
    have h : e.toRingHom.comp s.toRingHom = t.toRingHom.comp e.toRingHom := by
      refine horizontalField_hom_ext _ _ (hc.comp (zScaleEquiv_continuous v))
        ((horizontalActionEquiv_continuous c a).comp hc) ?_ ?_
      · intro k
        change e (s (algebraMap H _ k)) = t (e (algebraMap H _ k))
        rw [s.commutes, e.commutes, t.commutes]
      · change e (s (HorizontalField.ofPowerSeries H PowerSeries.X)) =
          t (e (HorizontalField.ofPowerSeries H PowerSeries.X))
        have hsX : s (HorizontalField.ofPowerSeries H PowerSeries.X) =
            algebraMap F H (a : F) • HorizontalField.ofPowerSeries H PowerSeries.X :=
          zScaleEquiv_X v
        rw [hsX, map_smul, hX]
        exact (horizontalActionEquiv_log c a).symm
    exact RingHom.congr_fun h f
  · have he (p : PowerSeries H) : e (HorizontalField.ofPowerSeries H p) =
        HorizontalField.ofPowerSeries H (p.subst (idealLog c)) := by
      have h := (ofPowerSeries_hasSum p).map e.toRingHom hc
      refine h.unique ?_
      convert ofPowerSeries_hasSum_subst p (idealLog_constantCoeff c) using 1
      funext k
      rw [Function.comp_apply, map_mul, map_pow]
      exact congrArg₂ (fun a b : HorizontalField H ↦ a * b ^ k) (e.commutes _) hX
    intro n
    rw [genericPoint_coord, horizontalPoint_coord]
    have hmap : PowerSeries.map (algebraMap H H) (genericCoordSeries c n) =
        genericCoordSeries c n := by
      rw [Algebra.algebraMap_self, PowerSeries.map_id]
      rfl
    rw [hmap, he]
    have hn : PowerSeries.HasSubst ((n : H)⁻¹ • (PowerSeries.X : PowerSeries H)) :=
      PowerSeries.HasSubst.smul_X' _
    have hL : PowerSeries.HasSubst (idealLog c) := .of_constantCoeff_zero' (idealLog_constantCoeff c)
    rw [genericCoordSeries, PowerSeries.subst_comp_subst_apply hn hL,
      PowerSeries.subst_smul hL, PowerSeries.subst_X hL]
    rfl

end GenericPointOnTower

end GenericFieldOps

end Masullo.PartIV.Chapter1
