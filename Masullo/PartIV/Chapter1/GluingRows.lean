module

public import Masullo.PartIV.Chapter1.GluingSequence
import Masullo.PartIV.Chapter1.GluingRows_Imports

/-! Complete IV.1.5.1 (2026-12-13), distinct primes and entire row rings (p. 388). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite Filter
open scoped TensorProduct Topology

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}
variable {C : HorizontalComparison M}

section

private theorem seminorm_lt_one_of_topologicallyNilpotent {B : Type u} [CommRing B]
    {S : UniformTateTest B} {h a : S.carrier} (x : RankOneSpectrum S h ρ)
    (ha : IsTopologicallyNilpotent a) : x.seminorm a < 1 := by
  have hlim := (x.continuous_seminorm.tendsto 0).comp ha
  rw [map_zero] at hlim
  simpa only [abs_of_nonneg (apply_nonneg x.seminorm a)] using
    tendsto_pow_atTop_nhds_zero_iff.mp (hlim.congr fun k ↦ map_pow x.seminorm a k)

private theorem spectralNorm_eq_of_seminorm_eq (U : TestOverX M)
    (hne : Nontrivial U.test.carrier) (hu : IsUnit (U.pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) {a : U.test.carrier} {r : ℝ}
    (ha : ∀ x : RankOneSpectrum U.test (U.pt.coord 1) ρ, x.seminorm a = r) :
    normalizedSpectralNorm U.test (U.pt.coord 1) ρ a = r := by
  let := hne
  have hX : Nonempty (RankOneSpectrum U.test (U.pt.coord 1) ρ) := by
    by_contra! h
    have hz := (normalizedSpectralNorm_spec _ _ hu (U.pt.isTopologicallyNilpotent 1)
      ρ hρ hρ').2.2.2.2.2.2.1 (1 : U.test.carrier)
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨x⟩ := hX
  have he : Set.range (fun x : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦ x.seminorm a) =
      {r} := Set.eq_singleton_iff_unique_mem.mpr ⟨⟨x, ha x⟩, by
        rintro _ ⟨y, rfl⟩
        exact ha y⟩
  rw [normalizedSpectralNorm, he, csSup_singleton]

private theorem spectralNorm_coord_lt_one (U : TestOverX M)
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) (n : ℕ+) :
    normalizedSpectralNorm U.test (U.pt.coord 1) ρ (U.pt.coord n) < 1 := by
  let z := U.pt.coord n
  let a := hu.unit
  have ht : Tendsto (fun k : ℕ ↦ (↑a⁻¹ : U.test.carrier) * z ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (U.pt.isTopologicallyNilpotent n).const_mul (↑a⁻¹ : U.test.carrier)
  obtain ⟨k, hk, hk₀⟩ := ((ht.eventually_mem
    (U.test.isOpen_plus.mem_nhds U.test.plus.zero_mem)).and (eventually_gt_atTop 0)).exists
  have he : z ^ k = U.pt.coord 1 * ((↑a⁻¹ : U.test.carrier) * z ^ k) := by
    rw [← hu.unit_spec, ← mul_assoc, Units.mul_inv, one_mul]
  let r := ρ ^ ((k : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg hρ.le _
  refine (Real.iSup_le (fun x ↦ ?_) hr).trans_lt
    (Real.rpow_lt_one hρ.le hρ' (by positivity))
  have hx : x.seminorm z ^ k ≤ ρ := by
    rw [← map_pow, he, map_mul, x.normalized]
    exact mul_le_of_le_one_right hρ.le (x.le_one_on_plus _ hk)
  have h := Real.rpow_le_rpow (pow_nonneg (apply_nonneg x.seminorm z) k) hx
    (show 0 ≤ ((k : ℝ)⁻¹) by positivity)
  rwa [Real.pow_rpow_inv_natCast (apply_nonneg x.seminorm z) hk₀.ne'] at h

-- Strict dominance of the linear term in the series for [n].
private theorem coord_seminorm_eq (U : TestOverX M) (n : ℕ+)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
    (hn : x.seminorm (n : U.test.carrier) = 1) :
    x.seminorm (U.pt.coord n) = ρ := by
  let y := U.pt.coord n
  have hy := U.pt.isTopologicallyNilpotent n
  let a := M.action.act (n : 𝓞 F)
  let f := fun k : ℕ ↦ U.test.algebraMapB (PowerSeries.coeff k a.toPowerSeries) * y ^ k
  have hc := U.pt.compat 1 n
  simp only [one_mul] at hc
  have hs : HasSum f (U.pt.coord 1) := hc.symm ▸ U.test.hasSum_evalFormalEndo a y hy
  rcases (apply_nonneg x.seminorm y).eq_or_lt with h | h
  · have hf (k : ℕ) : x.seminorm (f k) = 0 := by
      cases k with
      | zero =>
        simp only [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, a.zero_constantCoeff,
          map_zero, zero_mul]
      | succ k => simp only [f, map_mul, map_pow, ← h, zero_pow (Nat.succ_ne_zero k), mul_zero]
    have hz (s : Finset ℕ) : x.seminorm (∑ k ∈ s, f k) = 0 := by
      apply le_antisymm _ (apply_nonneg _ _)
      simpa only [hf, Finset.sum_const_zero] using Finset.map_sum_le_sum x.seminorm s f
    exact h.symm.trans ((tendsto_nhds_unique
      ((x.continuous_seminorm.tendsto _).comp hs)
      (tendsto_const_nhds.congr fun s ↦ (hz s).symm)).symm.trans
      x.normalized)
  · have h1 : x.seminorm (f 1) = x.seminorm y := by
      simp only [f, a, M.action.coeff_one_act, map_natCast, pow_one, map_mul, hn, one_mul]
    have he : ∀ᶠ s : Finset ℕ in atTop, x.seminorm (∑ k ∈ s, f k) = x.seminorm y := by
      filter_upwards [eventually_ge_atTop ({1} : Finset ℕ)] with s hs
      have hm : 1 ∈ s := hs (Finset.mem_singleton_self _)
      refine (x.isNonarchimedean.apply_sum_eq_of_lt f (fun _ ↦ map_neg_eq_map _ _) hm ?_).trans h1
      intro j _ hj
      rw [h1]
      by_cases hj₀ : j = 0
      · subst j
        simpa only [f, PowerSeries.coeff_zero_eq_constantCoeff_apply, a.zero_constantCoeff,
          map_zero, zero_mul] using h
      simp only [f, map_mul, map_pow]
      exact (mul_le_of_le_one_left (pow_nonneg h.le _) (x.le_one_on_plus _ (U.test.map_mem_plus _))).trans_lt
        (pow_lt_self_of_lt_one₀ h (seminorm_lt_one_of_topologicallyNilpotent x hy) (by omega))
    exact (tendsto_nhds_unique (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))
      ((x.continuous_seminorm.tendsto _).comp hs)).trans x.normalized

private theorem eventually_avoids_place (v : ℕ → ChartPlace H)
    (hv : Function.Injective (fun i ↦ (v i).p)) (b : 𝓞 H) (hb : b ≠ 0) :
    ∀ᶠ i in cofinite, b ∉ (v i).w.asIdeal := by
  let n := (Algebra.norm ℤ b).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hb)
  have hd : b ∣ (n : 𝓞 H) := by
    dsimp only [n]
    rw [← Ideal.absNorm_span_singleton, ← Ideal.mem_span_singleton]
    exact Ideal.absNorm_mem _
  filter_upwards [(Set.Finite.preimage hv.injOn (Set.finite_Iic n)).eventually_cofinite_notMem]
    with i hi h
  let I := (v i).w.asIdeal
  have hp0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (v i).above
  have hn0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (I.mem_of_dvd hd h)
  rw [map_natCast] at hp0 hn0
  rw [ringChar.spec, CharP.ringChar_of_prime_eq_zero (v i).prime hp0] at hn0
  exact hi (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hn0)

private theorem unit_plus_seminorm {B : Type u} [CommRing B] {S : UniformTateTest B}
    {h : S.carrier} (x : RankOneSpectrum S h ρ) (a : S.carrierˣ)
    (ha : (a : S.carrier) ∈ S.plus) (hai : (↑a⁻¹ : S.carrier) ∈ S.plus) :
    x.seminorm (a : S.carrier) = 1 := by
  refine (x.le_one_on_plus _ ha).antisymm ?_
  calc
    1 = x.seminorm (a : S.carrier) * x.seminorm (↑a⁻¹ : S.carrier) := by
      rw [← map_mul, Units.mul_inv, map_one]
    _ ≤ _ := mul_le_of_le_one_right (apply_nonneg _ _) (x.le_one_on_plus _ hai)

private theorem integralLocal_const_unit {w : HeightOneSpectrum (𝓞 H)}
    (W : IntegralLocalTest M w) {b : 𝓞 H} (hb : b ∉ w.asIdeal) :
    ∃ a : W.test.carrierˣ, (a : W.test.carrier) = W.test.algebraMapB b ∧
      (a : W.test.carrier) ∈ W.test.plus ∧ (↑a⁻¹ : W.test.carrier) ∈ W.test.plus := by
  let h := (w.isUnit_algebraMap_adicCompletionIntegers_iff (K := H) b).mpr hb
  refine ⟨Units.map W.toV.toMonoidHom h.unit, ?_, W.map_plus _, W.map_plus _⟩
  exact (congrArg W.toV h.unit_spec).trans (RingHom.congr_fun W.commutes b)

private theorem coordinate_uniform_bound (f : ℕ → ℝ) (hf : ∀ i, f i < 1) {r : ℝ}
    (hr : r < 1) (he : ∀ᶠ i in cofinite, f i = r) : ∃ s < 1, ∀ i, f i ≤ s := by
  rw [Nat.cofinite_eq_atTop] at he
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  classical
  let s := insert r ((Finset.range N).image f)
  have hs : r ∈ s := Finset.mem_insert_self _ _
  refine ⟨s.max' ⟨r, hs⟩, (Finset.max'_lt_iff s ⟨r, hs⟩).mpr ?_, fun i ↦ ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hr
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact hf i
  · rcases le_or_gt N i with hi | hi
    · rw [hN i hi]
      exact s.le_max' _ hs
    · exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))

end

/-- Paper: Complete IV.1.5.1, p. 388. For distinct rational primes the
conditions of IV.1.3.1 are automatic on nonzero local tests with h a unit.
No comparison of radii between different tests is required. -/
theorem distinct_admissible (v : ℕ → ChartPlace H)
    (hv : Function.Injective (fun i ↦ (v i).p))
    (W : ∀ i, IntegralLocalTest M (v i).w)
    (hne : ∀ i, Nontrivial (W i).test.carrier) (hu : ∀ i, IsUnit ((W i).pt.coord 1))
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ A : AdmissibleFamily M ρ, A.member = (fun i ↦ (W i).toTestOverX) ∧
      DistinctPlaces A ∧ ∀ n : ℕ+, ∀ᶠ i in cofinite,
        A.memberNorm i ((A.member i).pt.coord n) = ρ := by
  have hcoords (n : ℕ+) : ∀ᶠ i in cofinite,
      normalizedSpectralNorm (W i).test ((W i).pt.coord 1) ρ ((W i).pt.coord n) = ρ := by
    filter_upwards [eventually_avoids_place v hv (n : 𝓞 H) (Nat.cast_ne_zero.mpr n.ne_zero)] with i hi
    obtain ⟨a, ha, hplus, hinv⟩ := integralLocal_const_unit (W i) hi
    refine spectralNorm_eq_of_seminorm_eq (W i).toTestOverX (hne i) (hu i) hρ hρ' fun x ↦
      coord_seminorm_eq (W i).toTestOverX n x ?_
    rw [map_natCast] at ha
    rw [← ha]
    exact unit_plus_seminorm x a hplus hinv
  have hconst (b : 𝓞 H) (hb : b ≠ 0) := (eventually_avoids_place v hv b hb).mono
    (fun i hi ↦ integralLocal_const_unit (W i) hi)
  refine ⟨⟨hρ, hρ', fun i ↦ (W i).toTestOverX, hu, ?_, ?_⟩, rfl, ?_, hcoords⟩
  · intro b hb
    refine ⟨(hconst b hb).mono (fun _ ⟨a, ha, _, _⟩ ↦ ha ▸ a.isUnit),
      tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [hconst b hb] with i ⟨a, ha, hplus, hinv⟩
      exact (spectralNorm_eq_of_seminorm_eq (W i).toTestOverX (hne i) (hu i) hρ hρ'
        (fun x ↦ ha ▸ unit_plus_seminorm x a hplus hinv)).symm
    · filter_upwards [hconst b hb] with i ⟨a, ha, hplus, hinv⟩
      rw [← ha, Ring.inverse_unit]
      exact (spectralNorm_eq_of_seminorm_eq (W i).toTestOverX (hne i) (hu i) hρ hρ'
        (fun x ↦ unit_plus_seminorm x a⁻¹ hinv (by rwa [inv_inv]))).symm
  · intro n
    exact coordinate_uniform_bound _
      (fun i ↦ spectralNorm_coord_lt_one (W i).toTestOverX (hu i) hρ hρ' n) hρ' (hcoords n)
  · refine ⟨fun i ↦ (v i).p, hv, fun i ↦ ⟨(v i).prime, fun x ↦ ?_⟩⟩
    have hval : Valued.v ((v i).p : (v i).w.adicCompletion H) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 H) ((v i).w.adicCompletion H))]
      exact ((v i).w.valuedAdicCompletion_eq_valuation (K := H) ((v i).p : 𝓞 H)).trans_lt
        (((v i).w.valuation_lt_one_iff_mem (K := H) _).mpr (v i).above)
    have hnil : IsTopologicallyNilpotent ((v i).p : (v i).w.adicCompletionIntegers H) :=
      tendsto_subtype_rng.mpr (Valued.tendsto_zero_pow_of_v_lt_one hval)
    exact seminorm_lt_one_of_topologicallyNilpotent x
      (by simpa only [map_natCast] using hnil.map (W i).continuous_toV)

/-- Paper: Complete IV.1.5.1, p. 388. A separate starting point and
invertible logarithm over each place. The primes act inside their own rows. -/
structure PrimeRows (M : IntegralModel c) (ρ : ℝ) (v : ℕ → ChartPlace H) where
  pos : 0 < ρ
  lt : ρ < 1
  distinct : Function.Injective (fun i ↦ (v i).p)
  y : ∀ i, InvertibleLogTest M (v i).w
  field : ∀ i, RankOneFieldTest (y i).toTestOverX

namespace PrimeRows

variable {v : ℕ → ChartPlace H} (D : PrimeRows M ρ v)

/-- Paper: Complete IV.1.5.1, p. 388. The inner family of [pᵢ]ʲ yᵢ. -/
@[expose] def row (i : ℕ) : AdmissibleFamily M ρ :=
  pIterationFamily M (v i).w (v i).p (v i).prime (v i).above (D.y i) ρ D.pos D.lt

section

private theorem familyUnit_of_bounded_inverse (A : AdmissibleFamily M ρ) (f : FamilyTestRing A)
    (a : ∀ k, (A.member k).test.carrierˣ)
    (ha : ∀ k, (a k : (A.member k).test.carrier) = BoundedProduct.eval A k f.val)
    (hb : ∃ r : ℝ, ∀ k, A.memberNorm k (↑(a k)⁻¹) ≤ r) :
    ∃ z : (FamilyTestRing A)ˣ, (z : FamilyTestRing A) = f ∧
      ∀ k, BoundedProduct.eval A k (↑z⁻¹ : FamilyTestRing A).val = ↑(a k)⁻¹ := by
  let b : BoundedProduct A := ⟨fun k ↦ ↑(a k)⁻¹, hb⟩
  have hab : f.val * b = 1 := Subtype.ext (funext fun k ↦
    (congrArg (fun y ↦ y * (↑(a k)⁻¹ : (A.member k).test.carrier)) (ha k).symm).trans
      (Units.mul_inv (a k)))
  let q := Ideal.Quotient.mk (vanishingIdeal A)
  let y : HorizontalField H := (familyTestToHorizontal A).toRingHom f
  have hy : familyBoundaryMap A y = q f.val := (familyTestToHorizontal_spec A).1 f
  have hmul : familyBoundaryMap A y * q b = 1 := by rw [hy, ← map_mul, hab, map_one]
  have hy₀ : y ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, ← map_one (familyBoundaryMap A), ← map_zero (familyBoundaryMap A)] at hmul
    exact zero_ne_one ((familyBoundaryMap_spec A).2.2.2 hmul)
  have hyi : familyBoundaryMap A y⁻¹ = q b := by
    apply (IsUnit.map (familyBoundaryMap A) (isUnit_iff_ne_zero.mpr hy₀)).mul_left_cancel
    rw [← map_mul, mul_inv_cancel₀ hy₀, map_one, hmul]
  exact ⟨Units.mkOfMulEqOne f ⟨b, ⟨y⁻¹, hyi⟩⟩ (Subtype.ext hab), rfl, fun _ ↦ rfl⟩

private theorem family_coord_one_unit (A : AdmissibleFamily M ρ) :
    IsUnit ((familyTestObj A).pt.coord 1) := by
  let a (k : ℕ) := (A.isUnit_h k).unit
  have ha (k : ℕ) : (a k : (A.member k).test.carrier) =
      BoundedProduct.eval A k ((familyTestObj A).pt.coord 1).val :=
    (A.isUnit_h k).unit_spec.trans ((congrArg (fun p ↦ p.coord 1) ((familyTestObj_spec A).1 k)).symm)
  have hb : ∃ r : ℝ, ∀ k, A.memberNorm k (↑(a k)⁻¹) ≤ r := by
    refine ⟨1 / ρ, fun k ↦ Real.iSup_le (fun x ↦ ?_) (div_nonneg zero_le_one A.hρ₀.le)⟩
    have he := congrArg x.seminorm (Units.mul_inv (a k))
    rw [map_mul, map_one, (A.isUnit_h k).unit_spec, x.normalized] at he
    exact (le_div_iff₀ A.hρ₀).mpr ((mul_comm _ _).trans he).le
  obtain ⟨z, hz, _⟩ := familyUnit_of_bounded_inverse A ((familyTestObj A).pt.coord 1) a ha hb
  exact ⟨z, hz⟩

private theorem family_nontrivial (A : AdmissibleFamily M ρ) : Nontrivial (FamilyTestRing A) :=
  have : Nontrivial (horizontalTest H).carrier := inferInstanceAs (Nontrivial (HorizontalField H))
  (familyTestToHorizontal_spec A).2.1.nontrivial

private theorem row_const_unit (i : ℕ) {b : 𝓞 H} (hb : b ∉ (v i).w.asIdeal) :
    ∃ z : (familyTest (D.row i)).carrierˣ, (z : (familyTest (D.row i)).carrier) =
      (familyTest (D.row i)).algebraMapB b ∧
      (z : (familyTest (D.row i)).carrier) ∈ (familyTest (D.row i)).plus ∧
      (↑z⁻¹ : (familyTest (D.row i)).carrier) ∈ (familyTest (D.row i)).plus := by
  obtain ⟨a, ha, hplus, hinv⟩ := integralLocal_const_unit (D.y i).toLocalTestOverX.integral hb
  let A := D.row i
  let f := (familyTest A).algebraMapB b
  let a' (k : ℕ) : (A.member k).test.carrierˣ := a
  have hbnd (k : ℕ) : A.memberNorm k (↑(a' k)⁻¹) ≤ 1 :=
    Real.iSup_le (fun x ↦ x.le_one_on_plus _ hinv) zero_le_one
  obtain ⟨z, hz, hzi⟩ := familyUnit_of_bounded_inverse A f a' (fun _ ↦ ha) ⟨1, hbnd⟩
  refine ⟨z, hz, hz.symm ▸ (familyTest A).map_mem_plus b, (mem_compatiblePlus_iff A _).mpr ⟨?_, ?_⟩⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    exact (congrArg (A.memberNorm k) (hzi k)).trans_le (hbnd k)
  · intro k
    exact (hzi k).symm ▸ (show (↑(a' k)⁻¹ : (A.member k).test.carrier) ∈ (A.member k).test.plus from hinv)

end

/-- Paper: Complete IV.1.5.1, p. 388. Each row norm is below one and is ρ away from primes dividing n. -/
theorem row_norm (n : ℕ+) :
    let norm := fun i ↦ normalizedSpectralNorm (familyTest (D.row i))
      ((familyTestObj (D.row i)).pt.coord 1) ρ ((familyTestObj (D.row i)).pt.coord n)
    (∀ i, norm i < 1) ∧ ∀ᶠ i in cofinite, norm i = ρ := by
  dsimp only
  refine ⟨fun i ↦ spectralNorm_coord_lt_one (familyTestObj (D.row i))
    (family_coord_one_unit (D.row i)) D.pos D.lt n, ?_⟩
  filter_upwards [eventually_avoids_place v D.distinct (n : 𝓞 H)
    (Nat.cast_ne_zero.mpr n.ne_zero)] with i hi
  obtain ⟨a, ha, hplus, hinv⟩ := D.row_const_unit i hi
  refine spectralNorm_eq_of_seminorm_eq (familyTestObj (D.row i)) (family_nontrivial (D.row i))
    (family_coord_one_unit (D.row i)) D.pos D.lt fun x ↦
      coord_seminorm_eq (familyTestObj (D.row i)) n x ?_
  have he := (map_natCast (familyTest (D.row i)).algebraMapB (n : ℕ))
  exact (congrArg x.seminorm (ha.trans he)).symm.trans (unit_plus_seminorm x a hplus hinv)

section

private theorem row_const_norm (b : 𝓞 H) (hb : b ≠ 0) :
    ∀ᶠ i in cofinite,
      let U := familyTestObj (D.row i)
      let a := U.test.algebraMapB b
      IsUnit a ∧
        normalizedSpectralNorm U.test (U.pt.coord 1) ρ a = 1 ∧
        normalizedSpectralNorm U.test (U.pt.coord 1) ρ (Ring.inverse a) = 1 := by
  filter_upwards [eventually_avoids_place v D.distinct b hb] with i hi
  dsimp only
  obtain ⟨a, ha, hplus, hinv⟩ := D.row_const_unit i hi
  have hn := family_nontrivial (D.row i)
  have hu := family_coord_one_unit (D.row i)
  refine ⟨ha ▸ a.isUnit, ?_, ?_⟩
  · exact spectralNorm_eq_of_seminorm_eq (familyTestObj (D.row i)) hn hu D.pos D.lt
      (fun x ↦ ha ▸ unit_plus_seminorm x a hplus hinv)
  · have he : Ring.inverse ((familyTestObj (D.row i)).test.algebraMapB b) =
        (↑a⁻¹ : (familyTest (D.row i)).carrier) :=
      (congrArg Ring.inverse ha).symm.trans (Ring.inverse_unit a)
    exact spectralNorm_eq_of_seminorm_eq (familyTestObj (D.row i)) hn hu D.pos D.lt
      (fun x ↦ he ▸ unit_plus_seminorm x a⁻¹ hinv ((inv_inv a).symm ▸ hplus))

end

/-- Paper: Complete IV.1.5.1, p. 388. The outer members are entire rings
Rᵢ with their horizontal boundaries, before any choice of jᵢ. -/
theorem admissible :
    ∃ A : AdmissibleFamily M ρ, A.member = fun i ↦ familyTestObj (D.row i) := by
  refine ⟨⟨D.pos, D.lt, fun i ↦ familyTestObj (D.row i),
    fun i ↦ family_coord_one_unit (D.row i), ?_, ?_⟩, rfl⟩
  · intro b hb
    have h := D.row_const_norm b hb
    exact ⟨h.mono (fun _ hi ↦ hi.1),
      tendsto_const_nhds.congr' (h.mono fun _ hi ↦ hi.2.1.symm),
      tendsto_const_nhds.congr' (h.mono fun _ hi ↦ hi.2.2.symm)⟩
  · intro n
    exact coordinate_uniform_bound _ (D.row_norm n).1 D.lt (D.row_norm n).2

/-- Paper: Complete IV.1.5.1, p. 388. The second application of (IV.1.3.1.2). -/
@[expose] def outer : AdmissibleFamily M ρ :=
  .realize (fun i ↦ familyTestObj (D.row i)) D.admissible

/-- Paper: Complete IV.1.5.1, p. 388. Constants eventually have norm one
in both directions. The stronger DistinctPlaces would exclude the boundaries. -/
theorem varying : IsVaryingResidueCharFamily D.outer := by
  intro b hb
  exact (D.row_const_norm b hb).mono fun _ hi ↦ hi.2

section

open ValuationSpectrum Huber Huber.PairOfDefinition _root_.TopologicalSpace
open scoped Pointwise

private theorem field_valuation_le_one_iff {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [IsTateRing K] [IsUniform K] {J : Subring K}
    (hJ : J = powerBoundedSubring K) (hinv : ∀ a : K, a ∈ J ∨ a⁻¹ ∈ J)
    (x : ↥(spa J)) (a : K) : x.val.valuation a ≤ 1 ↔ a ∈ J := by
  refine ⟨fun ha ↦ ?_, valuation_le_one_of_mem_spa x.property⟩
  obtain ⟨t, ht⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  have hx := (isContinuous_def x.val).mp ((mem_spa_iff _ _).mp x.property).1
  have htval := hx.lt_one_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent
  have hbounded : IsBounded (J : Set K) := by
    rw [hJ]
    exact IsUniform.isBounded_powerBoundedSubring
  rw [hJ, mem_powerBoundedSubring, isPowerBounded_iff]
  refine ((isBounded_singleton t⁻¹).mul hbounded).subset ?_
  rintro _ ⟨n, rfl⟩
  have hn : x.val.valuation (t * a ^ n) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le ha)).trans_lt htval
  have hm : t * a ^ n ∈ J := by
    by_cases hne : t * a ^ n = 0
    · exact hne.symm ▸ J.zero_mem
    refine (hinv _).resolve_right fun he ↦ ?_
    have hle := valuation_le_one_of_mem_spa x.property he
    rw [map_inv₀, inv_le_one₀ ((x.val.valuation).pos_iff.mpr hne)] at hle
    exact hn.not_ge hle
  refine ⟨t⁻¹, rfl, _, hm, ?_⟩
  exact (mul_assoc t⁻¹ t (a ^ n)).symm.trans (by rw [inv_mul_cancel₀ ht.isUnit.ne_zero, one_mul])

private theorem empty_completion_subsingleton {K : Type u} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [IsHuberRing K] {J : Subring K} (hJ : IsRingOfIntegralElements J)
    {Q : PairOfDefinition K} (hQ : Q.ringOfDefinition ≤ J) (i : PresentationIndex (P := Q) J ⊥) :
    Subsingleton i.pres.completionLocObj := by
  let p := i.pres
  let _ := locUniformSpace Q p.num p.den _ p.hasDenominatorPower
  have := isUniformAddGroup_locUniformSpace Q p.num p.den _ p.hasDenominatorPower
  have := isTopologicalRing_locUniformSpace Q p.num p.den _ p.hasDenominatorPower
  have := isHuberRing_completion_locTopology Q p.num p.den _ p.hasDenominatorPower
  have he : rationalSubset J p.num p.den = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact i.le_open (show (⟨x, rationalSubset_subset_spa _ _ _ hx⟩ : ↥(spa J)) ∈
      spaBasicOpen J p.num p.den from mem_spaBasicOpen.mpr hx)
  have h := isRingOfIntegralElements_completedPlusSubring Q J (fun j _ ↦ hQ j.property)
    (fun _ h ↦ mem_powerBoundedSubring.mp (hJ.le_powerBoundedSubring h))
    p.num p.den _ p.hasDenominatorPower
  have := (spa_eq_empty_iff_subsingleton _ h).mp
    (spa_completedPlusSubring_eq_empty_of_rationalSubset_eq_empty Q J p.num p.den _ p.hasDenominatorPower he)
  exact Function.Injective.subsingleton (ConcreteCategory.bijective_of_isIso
    p.completionLocObjCommRingCatIso.hom).1

private theorem unique_empty_section {K : Type u} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [IsHuberRing K] {J : Subring K} (hJ : IsRingOfIntegralElements J)
    {Q : PairOfDefinition K} (hQ : Q.ringOfDefinition ≤ J) (E : CompleteSeparatedTopCommRingCat.{u}) :
    ∃! _z : E ⟶ (presentationLimitPresheaf Q J).obj (op ⊥), True := by
  rw [presentationLimitPresheaf_obj]
  let app (i : PresentationIndex (P := Q) J ⊥) : E ⟶ i.pres.completionLocObj :=
    have := empty_completion_subsingleton hJ hQ i
    let f : E →+* i.pres.completionLocObj :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _ }
    ObjectProperty.homMk (⟨f, continuous_const⟩ : E.obj ⟶ i.pres.completionLocObj.obj)
  have hu (i : PresentationIndex (P := Q) J ⊥) (f g : E ⟶ i.pres.completionLocObj) : f = g := by
    have := empty_completion_subsingleton hJ hQ i
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  have hn : ∀ {i j : PresentationIndex (P := Q) J ⊥} (f : i ⟶ j),
      app i ≫ Presentation.restrictionHom f.le = app j := fun {_ j} _ ↦ hu j _ _
  exact ⟨eqToHom (presentationIndexCone_pt J ⊥ E app hn).symm ≫
    presentationLimitLift J ⊥ (presentationIndexCone J ⊥ E app hn), trivial,
    fun _ _ ↦ presentationLimit_hom_ext_toPresentation fun i ↦ hu i _ _⟩

private theorem field_test_sheafy (U : TestOverX M) (hU : RankOneFieldTest U) :
    IsSheafyWithIntegralElements U.test.plus := by
  let := hU.1.toField
  let J := U.test.plus
  have hinv (a : U.test.carrier) : a ∈ J ∨ a⁻¹ ∈ J := by
    simpa only [Ring.inverse_eq_inv] using hU.2.2 a
  have hspa : Subsingleton ↥(spa J) := by
    refine ⟨fun x y ↦ Subtype.ext (ValuationSpectrum.ext' fun a b ↦ ?_)⟩
    rw [← valuation_le_iff, ← valuation_le_iff]
    by_cases hb : b = 0
    · rw [hb, map_zero, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero]
      simpa only [not_ne_iff] using (not_congr (Valuation.ne_zero_iff x.val.valuation (x := a))).trans
        (not_congr (Valuation.ne_zero_iff y.val.valuation (x := a))).symm
    · have he (z : ↥(spa J)) : z.val.valuation a ≤ z.val.valuation b ↔ a / b ∈ J := by
        rw [← field_valuation_le_one_iff hU.2.1 hinv z, Valuation.map_div,
          div_le_one₀ (z.val.valuation.pos_iff.mpr hb)]
      exact (he x).trans (he y).symm
  have hJ : IsRingOfIntegralElements J :=
    ⟨U.test.isOpen_plus, Subring.isIntegrallyClosedIn_iff.mpr (fun {_} ↦ U.test.isIntegrallyClosed_plus _),
      U.test.le_powerBounded⟩
  refine ⟨hJ, ?_⟩
  intro Q hQ E W S hS
  by_cases hw : W = ⊥
  · subst W
    obtain ⟨z, _, hu⟩ := unique_empty_section hJ hQ E
    intro s _
    refine ⟨z, ?_, fun f _ ↦ hu f trivial⟩
    intro V f hf
    have hv : V = ⊥ := eq_bot_iff.mpr f.le
    subst V
    exact (hu _ trivial).trans (hu (s f hf) trivial).symm
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ W := by
      by_contra! h
      exact hw (eq_bot_iff.mpr fun x hx ↦ (h x hx).elim)
    obtain ⟨V, f, hf, hv⟩ := hS x hx
    have h : W ≤ V := fun y _ ↦ (hspa.elim x y) ▸ hv
    have ht : S = ⊤ := Sieve.id_mem_iff_eq_top.mp (by
      rw [Subsingleton.elim (𝟙 W) (homOfLE h ≫ f)]
      exact S.downward_closed hf _)
    rw [ht, Sieve.arrows_top]
    exact Presieve.isSheafFor_top _

end

/-- Paper: Complete IV.1.5.1, p. 388. The repeated family construction is a sheafy test. -/
theorem sheafy : IsSheafyWithIntegralElements (familyTest D.outer).plus := by
  have hm (i : ℕ) (k : ℕ) : ((D.row i).member k).test.plus =
      Huber.powerBoundedSubring ((D.row i).member k).test.carrier := (D.field i).2.1
  have hplus (i : ℕ) : (familyTest (D.row i)).plus =
      Huber.powerBoundedSubring (FamilyTestRing (D.row i)) := by
    refine le_antisymm (familyTest (D.row i)).le_powerBounded ?_
    intro a ha
    have hmem (k : ℕ) : BoundedProduct.eval (D.row i) k a.val ∈ ((D.row i).member k).test.plus := by
      rw [hm i k]
      exact Huber.mem_powerBoundedSubring.mpr
        (Huber.IsPowerBounded.map_of_isPseudoUniformizer
          (Huber.isPseudoUniformizer_iff.mpr ⟨family_coord_one_unit (D.row i),
            (familyTestObj (D.row i)).pt.isTopologicallyNilpotent 1⟩)
          (familyTestProj (D.row i) k).continuous_toRingHom.continuousAt
          (Huber.mem_powerBoundedSubring.mp ha))
    refine (mem_compatiblePlus_iff (D.row i) a).mpr ⟨csSup_le (Set.range_nonempty _) ?_, hmem⟩
    rintro _ ⟨k, rfl⟩
    exact Real.iSup_le (fun x ↦ x.le_one_on_plus _ (hmem k)) zero_le_one
  have he := compatiblePlus_eq_of_powerBounded D.outer hplus
  rw [show (familyTest D.outer).plus = compatiblePlus D.outer from rfl, he]
  refine familyTest_sheafy D.outer hplus (fun i ↦ ?_) (Or.inr D.varying)
  show IsSheafyWithIntegralElements (compatiblePlus (D.row i))
  rw [compatiblePlus_eq_of_powerBounded (D.row i) (hm i)]
  exact familyTest_sheafy (D.row i) (hm i)
    (fun k ↦ field_test_sheafy ((D.row i).member k) (D.field i))
    (Or.inl ⟨(v i).w, pIterationFamily_isFixedPlace M _ _ (v i).prime (v i).above (D.y i) ρ D.pos D.lt⟩)

section

private theorem memberNorm_nonneg (A : AdmissibleFamily M ρ) (k : ℕ)
    (a : (A.member k).test.carrier) : 0 ≤ A.memberNorm k a :=
  Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a

private theorem memberNorm_le_productNorm (A : AdmissibleFamily M ρ) (f : BoundedProduct A) (k : ℕ) :
    A.memberNorm k (BoundedProduct.eval A k f) ≤ BoundedProduct.norm A f := by
  obtain ⟨r, hr⟩ := f.property
  exact le_ciSup ⟨r, Set.forall_mem_range.mpr hr⟩ k

private theorem productNorm_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f :=
  (memberNorm_nonneg A 0 _).trans (memberNorm_le_productNorm A f 0)

private theorem productNorm_mul_le (A : AdmissibleFamily M ρ) (f g : BoundedProduct A) :
    BoundedProduct.norm A (f * g) ≤ BoundedProduct.norm A f * BoundedProduct.norm A g := by
  refine ciSup_le fun k ↦ ?_
  have hm := (normalizedSpectralNorm_spec _ _ (A.isUnit_h k)
    ((A.member k).pt.isTopologicallyNilpotent 1) ρ A.hρ₀ A.hρ₁).2.2.2.1
  have he := map_mul (BoundedProduct.eval A k) f g
  exact (congrArg (A.memberNorm k) he).trans_le ((hm _ _).trans
    (mul_le_mul (memberNorm_le_productNorm A f k) (memberNorm_le_productNorm A g k)
      (memberNorm_nonneg A k _) (productNorm_nonneg A f)))

private theorem contracting_member_map {U V : TestOverX M} (φ : U ⟶ V)
    (hu : IsUnit (U.pt.coord 1)) (hρ : 0 < ρ) (hρ' : ρ < 1) (a : U.test.carrier) :
    normalizedSpectralNorm V.test (V.pt.coord 1) ρ (φ.hom.toRingHom a) ≤
      normalizedSpectralNorm U.test (U.pt.coord 1) ρ a := by
  refine Real.iSup_le (fun x ↦ ?_) (Real.iSup_nonneg fun x ↦ apply_nonneg x.seminorm a)
  let f := φ.hom.toRingHom
  let p : MulRingSeminorm U.test.carrier :=
    { toFun := fun b ↦ x.seminorm (f b)
      map_zero' := by rw [map_zero, map_zero]
      map_one' := by rw [map_one, map_one]
      map_mul' b c := by rw [map_mul, map_mul]
      neg' b := by rw [map_neg, map_neg_eq_map]
      add_le' b c := by rw [map_add]; exact map_add_le_add x.seminorm _ _ }
  let y : RankOneSpectrum U.test (U.pt.coord 1) ρ :=
    ⟨p, x.continuous_seminorm.comp φ.hom.continuous_toRingHom,
      fun b hb ↦ x.le_one_on_plus _ (φ.hom.map_mem_plus _ hb),
      (congrArg x.seminorm (congrArg (fun p ↦ p.coord 1) φ.map_pt)).trans x.normalized⟩
  exact le_ciSup ((normalizedSpectralNorm_spec _ _ hu (U.pt.isTopologicallyNilpotent 1) ρ hρ hρ').1 a) y

private theorem contracting_product_map (A B : AdmissibleFamily M ρ)
    (φ : ∀ k, (A.member k).test ⟶ (B.member k).test)
    (hφ : ∀ k a, B.memberNorm k ((φ k).toRingHom a) ≤ A.memberNorm k a) :
    ∃ f : BoundedProduct A →+* BoundedProduct B,
      (∀ a k, BoundedProduct.eval B k (f a) = (φ k).toRingHom (BoundedProduct.eval A k a)) ∧
      Ideal.map f (vanishingIdeal A) ≤ vanishingIdeal B ∧
      ∀ a, BoundedProduct.norm B (f a) ≤ BoundedProduct.norm A a := by
  let f : BoundedProduct A →+* BoundedProduct B :=
    { toFun := fun a ↦ ⟨fun k ↦ (φ k).toRingHom (BoundedProduct.eval A k a),
        ⟨_, fun k ↦ (hφ k _).trans (memberNorm_le_productNorm A a k)⟩⟩
      map_one' := Subtype.ext (funext fun k ↦ ((φ k).toRingHom.comp (BoundedProduct.eval A k)).map_one)
      map_zero' := Subtype.ext (funext fun k ↦ ((φ k).toRingHom.comp (BoundedProduct.eval A k)).map_zero)
      map_add' a b := Subtype.ext (funext fun k ↦ ((φ k).toRingHom.comp (BoundedProduct.eval A k)).map_add a b)
      map_mul' a b := Subtype.ext (funext fun k ↦ ((φ k).toRingHom.comp (BoundedProduct.eval A k)).map_mul a b) }
  refine ⟨f, fun _ _ ↦ rfl, Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ ?_), fun a ↦ ?_⟩
  · exact squeeze_zero (fun k ↦ memberNorm_nonneg B k _) (fun k ↦ hφ k _) ha
  · exact ciSup_le fun k ↦ (hφ k _).trans (memberNorm_le_productNorm A a k)

private theorem quotientNorm_le_rep (B : AdmissibleFamily M ρ)
    (a : BoundedProduct B) : quotientNorm B (Ideal.Quotient.mk (vanishingIdeal B) a) ≤
      BoundedProduct.norm B a :=
  csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; exact productNorm_nonneg B b⟩ ⟨a, rfl, rfl⟩

private theorem horizontalNorm_mul_inv (A : AdmissibleFamily M ρ) {s : HorizontalField H}
    (hs : s ≠ 0) : horizontalNorm H ρ s * horizontalNorm H ρ s⁻¹ = 1 := by
  let L := HorizontalField.toLaurentSeries H
  have hL := (map_ne_zero_iff L L.injective).mpr hs
  have hLi := (map_ne_zero_iff L L.injective).mpr (inv_ne_zero hs)
  have h := HahnSeries.order_mul hL hLi
  rw [← map_mul L, mul_inv_cancel₀ hs, map_one, HahnSeries.order_one] at h
  rw [horizontalNorm, horizontalNorm, ite_eq_right hs, ite_eq_right (inv_ne_zero hs),
    ← zpow_add₀ A.hρ₀.ne', ← h, zpow_zero]

private theorem quotient_isometry_of_le (B : AdmissibleFamily M ρ)
    (φ : HorizontalField H →+* (BoundedProduct B ⧸ vanishingIdeal B))
    (hupper : ∀ s, quotientNorm B (φ s) ≤ horizontalNorm H ρ s) (s : HorizontalField H) :
    quotientNorm B (φ s) = horizontalNorm H ρ s := by
  let qB := Ideal.Quotient.mk (vanishingIdeal B)
  have h₁ : quotientNorm B (1 : BoundedProduct B ⧸ vanishingIdeal B) = 1 := by
    simpa only [map_one, horizontalNorm, ite_eq_right one_ne_zero, HahnSeries.order_one, zpow_zero]
      using (familyBoundaryMap_spec B).2.2.1 (1 : HorizontalField H)
  by_cases hs : s = 0
  · simpa only [hs, map_zero] using (familyBoundaryMap_spec B).2.2.1 (0 : HorizontalField H)
  refine (hupper s).antisymm ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ s)
  refine le_csInf ⟨_, ⟨a, ha, rfl⟩⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  have hab (b : BoundedProduct B) (hb : qB b = φ s⁻¹) :
      1 ≤ BoundedProduct.norm B a * BoundedProduct.norm B b := by
    have h : qB (a * b) = 1 := by rw [map_mul, ha, hb, ← map_mul, mul_inv_cancel₀ hs, map_one]
    exact (h₁.symm.trans_le (h ▸ quotientNorm_le_rep B (a * b))).trans (productNorm_mul_le B a b)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ s⁻¹)
  have ha₀ : 0 < BoundedProduct.norm B a :=
    pos_of_mul_pos_left (zero_lt_one.trans_le (hab b hb)) (productNorm_nonneg B b)
  have hlo : 1 / BoundedProduct.norm B a ≤ quotientNorm B (φ s⁻¹) :=
    le_csInf ⟨_, ⟨b, hb, rfl⟩⟩ (by
      rintro _ ⟨w, hw, rfl⟩
      exact (div_le_iff₀ ha₀).mpr ((hab w hw).trans_eq (mul_comm _ _)))
  have hh := horizontalNorm_mul_inv B hs
  have hpos : 0 < horizontalNorm H ρ s⁻¹ := (div_pos zero_lt_one ha₀).trans_le
    (hlo.trans (hupper s⁻¹))
  exact le_of_mul_le_mul_right (hh.trans_le
    (((div_le_iff₀ ha₀).mp (hlo.trans (hupper s⁻¹))).trans_eq (mul_comm _ _))) hpos

private theorem quotientBoundary_comm (A B : AdmissibleFamily M ρ)
    (f : BoundedProduct A →+* BoundedProduct B)
    (hf : Ideal.map f (vanishingIdeal A) ≤ vanishingIdeal B)
    (hn : ∀ a, BoundedProduct.norm B (f a) ≤ BoundedProduct.norm A a)
    (hu : f (BoundedProduct.u A) = BoundedProduct.u B)
    (hc : ∀ b, f (BoundedProduct.algebraMapB A b) = BoundedProduct.algebraMapB B b) :
    (Ideal.quotientMap (vanishingIdeal B) f (Ideal.map_le_iff_le_comap.mp hf)).comp
      (familyBoundaryMap A) = familyBoundaryMap B := by
  let qB := Ideal.Quotient.mk (vanishingIdeal B)
  let g := Ideal.quotientMap (vanishingIdeal B) f (Ideal.map_le_iff_le_comap.mp hf)
  let φ := g.comp (familyBoundaryMap A)
  have hupper (s : HorizontalField H) : quotientNorm B (φ s) ≤ horizontalNorm H ρ s := by
    rw [← (familyBoundaryMap_spec A).2.2.1]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (familyBoundaryMap A s)
    refine le_csInf ⟨_, ⟨a, ha, rfl⟩⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    have hfb : qB (f b) = φ s := by rw [RingHom.comp_apply, ← hb, Ideal.quotientMap_mk]
    rw [← hfb]
    exact (quotientNorm_le_rep B (f b)).trans (hn b)
  refine (existsUnique_familyBoundaryMap B).unique
    ⟨?_, ?_, quotient_isometry_of_le B φ hupper⟩ ⟨(familyBoundaryMap_spec B).1, (familyBoundaryMap_spec B).2.1,
      (familyBoundaryMap_spec B).2.2.1⟩
  · rw [RingHom.comp_apply, (familyBoundaryMap_spec A).1, Ideal.quotientMap_mk, hu]
  · intro b
    rw [RingHom.comp_apply, (familyBoundaryMap_spec A).2.1, Ideal.quotientMap_mk, hc]

private theorem contracting_family_map (A B : AdmissibleFamily M ρ)
    (φ : ∀ k, A.member k ⟶ B.member k) :
    ∃ Φ : FamilyHom A B, Continuous Φ.toRingHom ∧ Φ.boundaryMap = RingHom.id _ ∧
      ∀ k, Φ.memberHom k = (φ k).hom := by
  obtain ⟨f, hf, hI, hn⟩ := contracting_product_map A B (fun k ↦ (φ k).hom)
    (fun k a ↦ contracting_member_map (φ k) (A.isUnit_h k) A.hρ₀ A.hρ₁ a)
  have hu : f (BoundedProduct.u A) = BoundedProduct.u B := Subtype.ext (funext fun k ↦
    (hf _ k).trans (congrArg (fun p ↦ p.coord 1) (φ k).map_pt))
  have hc (b : 𝓞 H) : f (BoundedProduct.algebraMapB A b) = BoundedProduct.algebraMapB B b :=
    Subtype.ext (funext fun k ↦ (hf _ k).trans (RingHom.congr_fun (φ k).hom.commutes b))
  let q := Ideal.quotientMap (vanishingIdeal B) f (Ideal.map_le_iff_le_comap.mp hI)
  have hq := quotientBoundary_comm A B f hI hn hu hc
  have hqmk (a : BoundedProduct A) : q (Ideal.Quotient.mk (vanishingIdeal A) a) =
      Ideal.Quotient.mk (vanishingIdeal B) (f a) := Ideal.quotientMap_mk
  have hs (a : FamilyTestRing A) : f a.val ∈ familyTestSubring B := by
    obtain ⟨s, hs⟩ := a.property
    exact ⟨s, (RingHom.congr_fun hq s).symm.trans ((congrArg q hs).trans (hqmk _))⟩
  let Fmap := (f.comp (familyTestSubring A).subtype).codRestrict (familyTestSubring B) hs
  have hcomm (a : FamilyTestRing A) : (familyTestToHorizontal B).toRingHom (Fmap a) =
      (familyTestToHorizontal A).toRingHom a := by
    apply (familyBoundaryMap_spec B).2.2.2
    exact ((familyTestToHorizontal_spec B).1 (Fmap a)).trans
      ((hqmk _).symm.trans
        ((congrArg q ((familyTestToHorizontal_spec A).1 a).symm).trans (RingHom.congr_fun hq _)))
  refine ⟨⟨Fmap, fun k ↦ (φ k).hom, RingHom.id _, continuous_id,
    fun k a ↦ hf a.val k, RingHom.ext hcomm⟩, ?_, rfl, fun _ ↦ rfl⟩
  have hfcont : Continuous f := by
    apply (LipschitzWith.of_dist_le_mul (K := 1) (fun a b ↦ ?_)).continuous
    exact (congrArg (BoundedProduct.norm B) (map_sub f a b).symm).trans_le
      ((hn (a - b)).trans (by rw [NNReal.coe_one, one_mul]; rfl))
  exact (hfcont.comp continuous_subtypeVal).subtype_mk hs

private theorem horizontal_coord_one_unit :
    IsUnit ((horizontalTestObj M).pt.coord 1) := by
  have h : (horizontalTestObj M).pt.coord 1 = HorizontalField.ofPowerSeries H PowerSeries.X :=
    (horizontalPoint_coord M 1).trans (congrArg _ (horizontalCoordSeries_one c))
  have hz : IsUnit (HorizontalField.ofPowerSeries H PowerSeries.X) := isUnit_iff_ne_zero.mpr (by
    intro hzero
    have he := congrArg (HorizontalField.toLaurentSeries H) hzero
    rw [HorizontalField.toLaurentSeries_ofPowerSeries, map_zero, HahnSeries.ofPowerSeries_X] at he
    exact HahnSeries.single_ne_zero one_ne_zero he)
  exact h.symm ▸ hz

private theorem horizontal_const_unit (b : 𝓞 H) (hb : b ≠ 0) :
    ∃ a : (horizontalTest H).carrierˣ, (a : (horizontalTest H).carrier) =
      (horizontalTest H).algebraMapB b ∧
      (a : (horizontalTest H).carrier) ∈ (horizontalTest H).plus ∧
      (↑a⁻¹ : (horizontalTest H).carrier) ∈ (horizontalTest H).plus := by
  let r := Units.mk0 (algebraMap (𝓞 H) H b) ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 H) H)).mpr hb)
  refine ⟨Units.map (algebraMap H (HorizontalField H)).toMonoidHom r, rfl,
    (horizontalTest H).map_mem_plus b, ?_⟩
  exact (HorizontalField.mem_powerSeriesSubring_iff H _).mpr ⟨PowerSeries.C ↑r⁻¹, rfl⟩

private def constantHorizontalFamily (D : PrimeRows M ρ v) : AdmissibleFamily M ρ where
  hρ₀ := D.pos
  hρ₁ := D.lt
  member _ := horizontalTestObj M
  isUnit_h _ := horizontal_coord_one_unit
  cond_a b hb := by
    obtain ⟨a, ha, hp, hi⟩ := horizontal_const_unit b hb
    have hn : Nontrivial (horizontalTestObj M).test.carrier :=
      inferInstanceAs (Nontrivial (HorizontalField H))
    have h (z : (horizontalTest H).carrierˣ) (hz : (z : (horizontalTest H).carrier) ∈
        (horizontalTest H).plus) (hzi : (↑z⁻¹ : (horizontalTest H).carrier) ∈ (horizontalTest H).plus) :
        normalizedSpectralNorm (horizontalTest H) ((horizontalTestObj M).pt.coord 1) ρ z = 1 :=
      spectralNorm_eq_of_seminorm_eq (horizontalTestObj M) hn horizontal_coord_one_unit D.pos D.lt
        (fun x ↦ unit_plus_seminorm x z hz hzi)
    refine ⟨Eventually.of_forall (fun _ ↦ ha ▸ a.isUnit), ?_, ?_⟩
    · refine tendsto_const_nhds.congr (fun _ ↦ ?_)
      exact (ha ▸ h a hp hi).symm
    · refine tendsto_const_nhds.congr (fun _ ↦ ?_)
      have he := (congrArg Ring.inverse ha).symm.trans (Ring.inverse_unit a)
      exact (he ▸ h a⁻¹ hi ((inv_inv a).symm ▸ hp)).symm
  cond_b n := ⟨_, spectralNorm_coord_lt_one (horizontalTestObj M)
    horizontal_coord_one_unit D.pos D.lt n, fun _ ↦ le_rfl⟩

end

/-- Paper: Complete IV.1.5.1, p. 388. Projection onto the family of
boundaries has identity boundary and constant horizontal tower. -/
theorem boundaries :
    ∃ (A : AdmissibleFamily M ρ) (Φ : FamilyHom D.outer A),
      A.member = (fun _ ↦ horizontalTestObj M) ∧
      (∀ i, HEq (Φ.memberHom i) (familyTestToHorizontal (D.row i))) ∧
      Continuous Φ.toRingHom ∧ Φ.boundaryMap = RingHom.id _ := by
  obtain ⟨Φ, hc, hb, hm⟩ := contracting_family_map D.outer (constantHorizontalFamily D)
    (fun i ↦ familyTestToHorizontalHom (D.row i))
  exact ⟨_, Φ, rfl, fun i ↦ heq_of_eq (hm i), hc, hb⟩

variable {P : C.Normalization}

section

private theorem horizontal_coord_one :
    (horizontalTestObj M).pt.coord 1 = HorizontalField.ofPowerSeries H PowerSeries.X :=
  (horizontalPoint_coord M 1).trans (congrArg _ (horizontalCoordSeries_one c))

private theorem horizontal_seminorm (x : RankOneSpectrum (horizontalTest H)
    ((horizontalTestObj M).pt.coord 1) ρ) (hρ : 0 < ρ) (s : HorizontalField H) :
    x.seminorm s = horizontalNorm H ρ s := by
  by_cases hs : s = 0
  · subst s
    exact (map_zero x.seminorm).trans (by rw [horizontalNorm, ite_eq_left rfl])
  let L := HorizontalField.toLaurentSeries H
  let k := (L s).order
  let h := HorizontalField.ofPowerSeries H PowerSeries.X
  have hu : IsUnit h := by
    have he : ((horizontalTestObj M).pt.coord 1 : HorizontalField H) = h :=
      horizontal_coord_one (M := M)
    exact he ▸ (show IsUnit ((horizontalTestObj M).pt.coord 1 : HorizontalField H) from
      horizontal_coord_one_unit)
  have hh : h ≠ 0 := hu.ne_zero
  let d : HorizontalField H := s / h ^ k
  let w := (Valued.v (R := LaurentSeries H)).comap L.toRingHom
  have hwh : w h = WithZero.exp (-1 : ℤ) := by
    rw [Valuation.comap_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      HorizontalField.toLaurentSeries_ofPowerSeries]
    simpa only [pow_one, Int.natCast_one] using (LaurentSeries.valuation_X_pow (K := H) 1)
  have hw : w d = 1 := by
    have hk : w s = WithZero.exp (-k) :=
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order ((map_ne_zero_iff L L.injective).mpr hs)
    have he : (w h) ^ k = WithZero.exp (-k) := by
      rw [hwh, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]
    rw [Valuation.map_div, map_zpow₀, hk, he, div_self WithZero.exp_ne_zero]
  have hmem (a : HorizontalField H) : w a ≤ 1 → a ∈ (horizontalTest H).plus := fun ha ↦
    (HorizontalField.mem_powerSeriesSubring_iff H a).mpr (by
      obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe H (L a)).mp ha
      exact ⟨p, L.injective ((HorizontalField.toLaurentSeries_ofPowerSeries H p).trans hp)⟩)
  have hd : d ≠ 0 := div_ne_zero hs (zpow_ne_zero _ hh)
  let a := Units.mk0 d hd
  have hdn : x.seminorm d = 1 := unit_plus_seminorm x a (hmem d hw.le)
    (hmem d⁻¹ (by rw [map_inv₀, hw, inv_one]))
  have hxh : x.seminorm h = ρ :=
    (congrArg x.seminorm (horizontal_coord_one (M := M))).symm.trans x.normalized
  have he : x.seminorm d = x.seminorm s / ρ ^ k := by
    exact (map_div₀ x.seminorm s (h ^ k)).trans
      (congrArg ((x.seminorm s) / ·) ((map_zpow₀ x.seminorm h k).trans (congrArg (· ^ k) hxh)))
  rw [horizontalNorm, ite_eq_right hs]
  exact (div_eq_iff (zpow_ne_zero _ hρ.ne')).mp (he.symm.trans hdn) |>.trans
    (one_mul _)

private theorem constant_horizontal_lift (D : PrimeRows M ρ v) :
    ∃ δ : horizontalTestObj M ⟶ familyTestObj (constantHorizontalFamily D),
      δ ≫ familyTestToHorizontalHom (constantHorizontalFamily D) = 𝟙 _ ∧
      ∀ i, δ ≫ familyTestProjHom (constantHorizontalFamily D) i = 𝟙 _ := by
  let A := constantHorizontalFamily D
  let f : HorizontalField H →+* BoundedProduct A :=
    { toFun := fun s ↦ ⟨fun _ ↦ s, ⟨A.memberNorm 0 s, fun _ ↦ le_rfl⟩⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }
  have hn (s : HorizontalField H) : BoundedProduct.norm A (f s) ≤ horizontalNorm H ρ s := by
    refine ciSup_le fun i ↦ ?_
    have hr : 0 ≤ horizontalNorm H ρ s := by
      rw [horizontalNorm]
      split
      · exact le_rfl
      · exact (zpow_pos D.pos _).le
    exact Real.iSup_le (fun x ↦ (horizontal_seminorm x D.pos s).le) hr
  let q := Ideal.Quotient.mk (vanishingIdeal A)
  have hq : q.comp f = familyBoundaryMap A := by
    refine (existsUnique_familyBoundaryMap A).unique ⟨?_, fun _ ↦ rfl, ?_⟩
      ⟨(familyBoundaryMap_spec A).1, (familyBoundaryMap_spec A).2.1, (familyBoundaryMap_spec A).2.2.1⟩
    · exact congrArg (fun s ↦ q (f s)) (horizontal_coord_one (M := M)).symm
    · exact quotient_isometry_of_le A _ fun s ↦ (quotientNorm_le_rep A (f s)).trans (hn s)
  have hm (s : HorizontalField H) : f s ∈ familyTestSubring A :=
    ⟨s, (RingHom.congr_fun hq s).symm⟩
  let δ := f.codRestrict (familyTestSubring A) hm
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hspec := (normalizedSpectralNorm_spec _ _ (A.isUnit_h 0)
      ((A.member 0).pt.isTopologicallyNilpotent 1) ρ D.pos D.lt).2.2.2.2.2.2.2
    have hball : {s : HorizontalField H | A.memberNorm 0 s < ε} ∈ 𝓝 (0 : HorizontalField H) :=
      (hspec _).mpr ⟨ε, hε, Set.Subset.rfl⟩
    filter_upwards [hball] with s hs
    show BoundedProduct.norm A (f s - 0) < ε
    rw [sub_zero]
    exact (ciSup_le (fun _ ↦ le_rfl : ∀ i, A.memberNorm i (BoundedProduct.eval A i (f s)) ≤
      A.memberNorm 0 s)).trans_lt hs
  have hp (s : HorizontalField H) (hs : s ∈ (horizontalTest H).plus) : δ s ∈ compatiblePlus A :=
    (mem_compatiblePlus_iff A _).mpr ⟨ciSup_le fun _ ↦
      Real.iSup_le (fun x ↦ x.le_one_on_plus _ hs) zero_le_one, fun _ ↦ hs⟩
  let φ : (horizontalTestObj M).test ⟶ (familyTestObj A).test :=
    ⟨δ, hcont.subtype_mk hm, hp, RingHom.ext fun _ ↦ rfl⟩
  have ht : (horizontalTestObj M).pt.map φ = (familyTestObj A).pt := by
    apply PuncturedTowerPoint.ext
    funext n
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact (congrArg (fun p ↦ p.coord n) ((familyTestObj_spec A).1 i)).symm
  refine ⟨⟨φ, ht⟩, ?_, fun _ ↦ TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun _ ↦ rfl))⟩
  apply TestOverX.Hom.ext
  apply UniformTateTest.Hom.ext
  exact RingHom.ext fun s ↦ (familyBoundaryMap_spec A).2.2.2
    (((familyTestToHorizontal_spec A).1 (δ s)).trans (RingHom.congr_fun hq s))

private theorem baseChange_cover_tmul (Y : FiniteEtaleCover M) {U V : TestOverX M}
    (φ : U ⟶ V) (b : V.test.carrier) (a : (Y.alg U).obj) :
    letI := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ (Y.pullbackMap φ) (Y.pullbackMap_algebraMap φ) (b ⊗ₜ[U.test.carrier] a) =
      algebraMap V.test.carrier (Y.alg V).obj b * Y.pullbackMap φ a := by
  let := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private theorem pullback_exists {U V : TestOverX M} (φ : U ⟶ V)
    (e : letI := U.test.algebraMapB.toAlgebra
      (U.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[U.test.carrier] (C.Y.cover.alg U).obj) :
    letI := U.test.algebraMapB.toAlgebra
    letI := V.test.algebraMapB.toAlgebra
    ∃ e' : (V.test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[V.test.carrier] (C.Y.cover.alg V).obj,
      ∀ s, e' (1 ⊗ₜ[𝓞 H] s) = C.Y.cover.pullbackMap φ (e (1 ⊗ₜ[𝓞 H] s)) := by
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower (𝓞 H) U.test.carrier V.test.carrier :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (RingHom.congr_fun φ.hom.commutes b).symm
  let a := Algebra.TensorProduct.cancelBaseChange (𝓞 H) U.test.carrier V.test.carrier
    V.test.carrier P.P.V.unop.obj
  let b := Algebra.TensorProduct.congr (AlgEquiv.refl : V.test.carrier ≃ₐ[V.test.carrier] V.test.carrier) e
  let d := AlgEquiv.ofBijective (baseChangeHom M φ (C.Y.cover.pullbackMap φ)
    (C.Y.cover.pullbackMap_algebraMap φ)) (C.Y.cover.isBaseChange φ)
  refine ⟨a.symm.trans (b.trans d), fun s ↦ ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  have ha : a.symm (1 ⊗ₜ[𝓞 H] s) = 1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s) :=
    Algebra.TensorProduct.cancelBaseChange_symm_tmul (𝓞 H) U.test.carrier V.test.carrier _ _ _ _
  rw [ha]
  have hb : b (1 ⊗ₜ[U.test.carrier] (1 ⊗ₜ[𝓞 H] s)) =
      1 ⊗ₜ[U.test.carrier] (e (1 ⊗ₜ[𝓞 H] s)) :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  rw [hb]
  exact (baseChange_cover_tmul C.Y.cover φ 1 _).trans (by rw [map_one, one_mul])

private def pointRestrict {U V W : TestOverX M} (φ : U ⟶ V) (ψ : V ⟶ W)
    (x : letI := φ.hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] V.test.carrier) :
    letI := (φ ≫ ψ).hom.toRingHom.toAlgebra
    (P.J U).alg.obj →ₐ[U.test.carrier] W.test.carrier := by
  letI := φ.hom.toRingHom.toAlgebra
  letI := (φ ≫ ψ).hom.toRingHom.toAlgebra
  exact ({ ψ.hom.toRingHom with commutes' := fun _ ↦ rfl } :
    V.test.carrier →ₐ[U.test.carrier] W.test.carrier).comp x

private theorem points_natural {U V W : TestOverX M} (φ : U ⟶ V) (ψ : V ⟶ W)
    (x : letI := φ.hom.toRingHom.toAlgebra
      (P.J U).alg.obj →ₐ[U.test.carrier] V.test.carrier) (s : P.P.V.unop.obj) :
    letI := V.test.algebraMapB.toAlgebra
    letI := W.test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap ψ ((P.J U).points φ x (1 ⊗ₜ[𝓞 H] s)) =
      (P.J U).points (φ ≫ ψ) (pointRestrict (P := P) φ ψ x) (1 ⊗ₜ[𝓞 H] s) := by
  let := U.test.algebraMapB.toAlgebra
  let := V.test.algebraMapB.toAlgebra
  let := W.test.algebraMapB.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let q : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
    { ψ.hom.toRingHom with commutes' := fun _ ↦ rfl }
  have hn := (P.J U).natural q x s
  rw [(P.J U).points_spec φ x s, (P.J U).points_spec (φ ≫ ψ) _ s]
  have hq : q.comp x = pointRestrict (P := P) φ ψ x := rfl
  rw [← hq, ← hn]
  generalize (P.J U).classify V.test.carrier x _ = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul b a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseChange_cover_tmul,
      baseChange_cover_tmul, map_mul]
    exact congrArg₂ (· * ·) (RingHom.congr_fun (C.Y.cover.pullbackMap_algebraMap ψ) b)
      (RingHom.congr_fun (C.Y.cover.pullbackMap_comp φ ψ).symm a)

private theorem tail_of_iso (A : AdmissibleFamily M ρ)
    (e : letI := (familyTestObj A).test.algebraMapB.toAlgebra
      ((familyTestObj A).test.carrier ⊗[𝓞 H] P.P.V.unop.obj) ≃ₐ[(familyTestObj A).test.carrier]
        (C.Y.cover.alg (familyTestObj A)).obj)
    (he : ∀ s : P.P.V.unop.obj,
      letI := (familyTestObj A).test.algebraMapB.toAlgebra
      C.Y.cover.pullbackMap (familyTestToHorizontalHom A) (e (1 ⊗ₜ[𝓞 H] s)) =
        C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s)) :
    ∃ t : P.Tail A, ∀ i, ∃ hi : t.start ≤ i, ∀ s : P.P.V.unop.obj,
      letI := (familyTestObj A).test.algebraMapB.toAlgebra
      letI := (A.member i).test.algebraMapB.toAlgebra
      t.atIndex i hi (1 ⊗ₜ[𝓞 H] s) =
        C.Y.cover.pullbackMap (familyTestProjHom A i) (e (1 ⊗ₜ[𝓞 H] s)) := by
  let U := familyTestObj A
  let _ := U.test.algebraMapB.toAlgebra
  let idU : U ⟶ U := 𝟙 U
  let _ := idU.hom.toRingHom.toAlgebra
  let x := ((P.J U).points idU).symm e
  have hx : (P.J U).points idU x = e := Equiv.apply_symm_apply _ _
  let τ : U.test.carrier →+* FamilyTestRing (A.tail 0) := tailRingHom A 0
  let _ : Algebra U.test.carrier (FamilyTestRing (A.tail 0)) := τ.toAlgebra
  let _ := (P.J U).alg.obj.algebra
  let l : (P.J U).alg.obj →ₐ[U.test.carrier] FamilyTestRing (A.tail 0) :=
    { τ.comp x.toRingHom with commutes' := fun a ↦ congrArg τ (x.commutes a) }
  let π := familyTestToHorizontalHom A
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let xπ := pointRestrict (P := P) idU π x
  have hproj := subfamilyRingHom_spec A (fun i ↦ i + 0)
    (Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat 0)
  have hn (s : P.P.V.unop.obj) : (P.J U).points π xπ (1 ⊗ₜ[𝓞 H] s) =
      C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
    have h := points_natural (P := P) idU π x s
    rw [hx] at h
    exact h.symm.trans (he s)
  let t : P.Tail A := ⟨0, l, xπ,
    fun a ↦ (RingHom.congr_fun hproj.2 (x a)).symm, hn⟩
  refine ⟨t, fun i ↦ ⟨Nat.zero_le _, fun s ↦ ?_⟩⟩
  let φ := familyTestProjHom A i
  let := φ.hom.toRingHom.toAlgebra
  let := (A.member i).test.algebraMapB.toAlgebra
  let xi := pointRestrict (P := P) idU φ x
  have hei : ((P.J U).points φ).symm (t.atIndex i (Nat.zero_le i)) = xi := by
    apply AlgHom.ext
    intro a
    have h := t.atIndex_spec i (Nat.zero_le i) a
    have hh : (familyTestProj (A.tail 0) i).toRingHom (l a) = xi a := hproj.1 (x a) i
    have hk : i - t.start = i := Nat.sub_zero i
    let _ : Algebra (familyTestObj A).test.carrier (FamilyTestRing (A.tail t.start)) :=
      (tailRingHom A t.start).toAlgebra
    have he := congr_arg_heq (fun k ↦ (familyTestProj (A.tail t.start) k).toRingHom (t.lift a)) hk
    exact eq_of_heq ((heq_of_eq h).trans ((cast_heq _ _).trans (he.trans (heq_of_eq hh))))
  have hh := congrArg ((P.J U).points φ) hei
  rw [Equiv.apply_symm_apply] at hh
  exact (congrArg (fun e' ↦ e' (1 ⊗ₜ[𝓞 H] s)) hh).trans
    ((points_natural (P := P) idU φ x s).symm.trans (congrArg (fun e' ↦
      C.Y.cover.pullbackMap φ (e' (1 ⊗ₜ[𝓞 H] s))) hx))

end

/-- Paper: Complete IV.1.5.1, p. 388. Uniqueness on the constant family
identifies the restriction of the outer lift on almost every row boundary. -/
theorem boundary_agreement (t : P.Tail D.outer) :
    ∀ᶠ i in cofinite, ∃ hi : t.start ≤ i, ∀ s : P.P.V.unop.obj,
      letI := (D.outer.member i).test.algebraMapB.toAlgebra
      C.Y.cover.pullbackMap (familyTestToHorizontalHom (D.row i))
        (t.atIndex i hi (1 ⊗ₜ[𝓞 H] s)) =
          C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
  let A := constantHorizontalFamily D
  let φ (i : ℕ) : D.outer.member i ⟶ A.member i := familyTestToHorizontalHom (D.row i)
  obtain ⟨Φ, hΦ, hb, hm⟩ := contracting_family_map D.outer A φ
  obtain ⟨δ, hδ, hproj⟩ := constant_horizontal_lift D
  let π := familyTestToHorizontalHom A
  let := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let x := (P.boundaryPoint_exists A).exists.choose
  let e₀ := (P.J (familyTestObj A)).points π x
  have he₀ (s : P.P.V.unop.obj) :
      e₀ (1 ⊗ₜ[𝓞 H] s) = C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) :=
    (P.boundaryPoint_exists A).exists.choose_spec s
  obtain ⟨e, he⟩ := pullback_exists (P := P) δ e₀
  let := (familyTestObj (constantHorizontalFamily D)).test.algebraMapB.toAlgebra
  have ht (s : P.P.V.unop.obj) :
      C.Y.cover.pullbackMap π (e (1 ⊗ₜ[𝓞 H] s)) =
        C.e.hom.toAlgHom ((1 : HorizontalField H) ⊗ₜ[H] P.ι s) := by
    rw [he s, ← RingHom.comp_apply, ← C.Y.cover.pullbackMap_comp, hδ,
      C.Y.cover.pullbackMap_id, RingHom.id_apply]
    exact he₀ s
  obtain ⟨t', ht'⟩ := tail_of_iso A e ht
  filter_upwards [t.evaluate t' φ Φ hm hb hΦ] with i ⟨hi, hi', h⟩
  refine ⟨hi, fun s ↦ (h s).trans ?_⟩
  obtain ⟨hi'', hp⟩ := ht' i
  have hh := hp s
  rw [he s, ← RingHom.comp_apply, ← C.Y.cover.pullbackMap_comp, hproj i] at hh
  exact hh.trans ((RingHom.congr_fun (C.Y.cover.pullbackMap_id (horizontalTestObj M)) _).trans (he₀ s))

/-- Paper: Complete IV.1.5.1, p. 388. After the boundary comparison,
apply the single-row result, leaving the two cofinite filters nested. -/
theorem row_agreement (t : P.Tail D.outer) :
    ∀ᶠ i in cofinite, ∃ hi : t.start ≤ i, ∀ᶠ j in cofinite,
      ∀ s : P.P.V.unop.obj,
        letI := (D.outer.member i).test.algebraMapB.toAlgebra
        letI := ((D.row i).member j).test.algebraMapB.toAlgebra
        C.Y.cover.pullbackMap (familyTestProjHom (D.row i) j)
          (t.atIndex i hi (1 ⊗ₜ[𝓞 H] s)) =
            P.prescribed ((D.row i).member j) (D.field i) (1 ⊗ₜ[𝓞 H] s) := by
  filter_upwards [D.boundary_agreement t] with i ⟨hi, hb⟩
  obtain ⟨t', hproj⟩ := tail_of_iso (D.row i) (t.atIndex i hi) hb
  refine ⟨hi, ?_⟩
  have hrow : ∀ᶠ j in cofinite, t'.Agrees j := t'.row (v i) (D.y i) (D.field i) D.pos D.lt
  filter_upwards [hrow] with j ⟨hj, _, ha⟩
  let := ((D.row i).member j).test.algebraMapB.toAlgebra
  obtain ⟨_, hp⟩ := hproj j
  exact fun s ↦ (hp s).symm.trans (congrArg (fun e ↦ e (1 ⊗ₜ[𝓞 H] s)) ha)

variable (j : ℕ → ℕ)

/-- Paper: Complete IV.1.5.1, p. 388. Any diagonal is admissible. -/
theorem diagonal_admissible :
    ∃ A : AdmissibleFamily M ρ, A.member = fun i ↦ (D.row i).member (j i) := by
  let W (i : ℕ) : IntegralLocalTest M (v i).w :=
    (D.y i).toLocalTestOverX.integral.scalarAct (pUnit F (v i).p (v i).prime ^ j i)
  have hn (i : ℕ) : Nontrivial (W i).test.carrier := (D.y i).nontrivial
  have hu (i : ℕ) : IsUnit ((W i).pt.coord 1) := (D.row i).isUnit_h (j i)
  obtain ⟨A, he, _, _⟩ := distinct_admissible v D.distinct W hn hu D.pos D.lt
  exact ⟨A, he⟩

/-- Paper: Complete IV.1.5.1, p. 388. The selected family yᵢ'. -/
@[expose] def diagonal : AdmissibleFamily M ρ :=
  .realize _ (D.diagonal_admissible j)

/-- Paper: Complete IV.1.5.1, p. 388. The projections are contractions
for the normalized spectral norms. -/
theorem evaluation_bound (i : ℕ) (a : (D.outer.member i).test.carrier) :
    (D.diagonal j).memberNorm i ((familyTestProj (D.row i) (j i)).toRingHom a) ≤
      D.outer.memberNorm i a := by
  exact contracting_member_map (familyTestProjHom (D.row i) (j i))
    (D.outer.isUnit_h i) D.pos D.lt a

/-- Paper: Complete IV.1.5.1, p. 388. Diagonal evaluation on bounded
products preserves the vanishing ideals, before restriction to R. -/
theorem evaluation_null :
    ∃ f : BoundedProduct D.outer →+* BoundedProduct (D.diagonal j),
      (∀ a i, BoundedProduct.eval (D.diagonal j) i (f a) =
        (familyTestProj (D.row i) (j i)).toRingHom (BoundedProduct.eval D.outer i a)) ∧
      Ideal.map f (vanishingIdeal D.outer) ≤ vanishingIdeal (D.diagonal j) := by
  obtain ⟨f, hproj, hI, _⟩ := contracting_product_map D.outer (D.diagonal j)
    (fun i ↦ familyTestProj (D.row i) (j i)) (D.evaluation_bound j)
  exact ⟨f, hproj, hI⟩

/-- Paper: Complete IV.1.5.1, p. 388. Evaluation descends to the family
rings with identity on the horizontal field. -/
theorem evaluation :
    ∃ Φ : FamilyHom D.outer (D.diagonal j), Continuous Φ.toRingHom ∧
      Φ.boundaryMap = RingHom.id _ ∧
      ∀ i, Φ.memberHom i = familyTestProj (D.row i) (j i) := by
  exact contracting_family_map D.outer (D.diagonal j) (fun i ↦ familyTestProjHom (D.row i) (j i))

/-- Paper: Complete IV.1.5.1, p. 388. Choose a diagonal only after
lifting on whole rows and comparing on their boundaries. -/
theorem select (t : P.Tail D.outer) :
    ∃ j : ℕ → ℕ, ∀ s : P.Tail (D.diagonal j), ∀ᶠ i in cofinite,
      t.start ≤ i ∧ s.Agrees i := by
  let Good (i k : ℕ) := ∃ hi : t.start ≤ i, ∀ s : P.P.V.unop.obj,
    letI := (D.outer.member i).test.algebraMapB.toAlgebra
    letI := ((D.row i).member k).test.algebraMapB.toAlgebra
    C.Y.cover.pullbackMap (familyTestProjHom (D.row i) k)
      (t.atIndex i hi (1 ⊗ₜ[𝓞 H] s)) =
        P.prescribed ((D.row i).member k) (D.field i) (1 ⊗ₜ[𝓞 H] s)
  have hrow : ∀ᶠ i in cofinite, ∃ k, Good i k := by
    filter_upwards [D.row_agreement t] with i ⟨hi, h⟩
    obtain ⟨k, hk⟩ := h.exists
    exact ⟨k, hi, hk⟩
  classical
  let j (i : ℕ) := if h : ∃ k, Good i k then h.choose else 0
  have hj : ∀ᶠ i in cofinite, Good i (j i) := hrow.mono fun i h ↦ by
    dsimp only [j]
    rw [dite_eq_left h]
    exact h.choose_spec
  obtain ⟨Φ, hc, hb, hm⟩ := D.evaluation j
  refine ⟨j, fun t' ↦ ?_⟩
  filter_upwards [t.evaluate t' (fun i ↦ familyTestProjHom (D.row i) (j i)) Φ hm hb hc, hj]
    with i ⟨hi, hi', h⟩ ⟨_, hp⟩
  let := ((D.diagonal j).member i).test.algebraMapB.toAlgebra
  have hfield : RankOneFieldTest ((D.diagonal j).member i) := D.field i
  refine ⟨hi, hi', hfield, AlgEquiv.ext fun a ↦ ?_⟩
  have hgen (s : P.P.V.unop.obj) : t'.atIndex i hi' (1 ⊗ₜ[𝓞 H] s) =
      P.prescribed ((D.diagonal j).member i) hfield (1 ⊗ₜ[𝓞 H] s) := (h s).symm.trans (hp s)
  induction a using TensorProduct.inductionOn with
  | add b c hb hc => rw [map_add, map_add, hb, hc]
  | tmul b s => rw [TensorProduct.tmul_eq_smul_one_tmul b s, map_smul, map_smul, hgen]

end PrimeRows

end Masullo.PartIV.Chapter1
