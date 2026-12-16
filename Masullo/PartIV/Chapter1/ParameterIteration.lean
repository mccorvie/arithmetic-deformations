module

public import Masullo.PartIV.Chapter1.FamilyTest
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Masullo.PartIV.Chapter1.ParameterIteration_Imports

/-! Complete IV.1.3.2, pp. 384–385. Local tests, the formal logarithm and the iteration family. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.3.2 (part 1): Local tests over `K = H_w` and convergent formal logarithm (p. 384) -/

section LocalTestsAndLogarithm

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- The prime `p` viewed as a unit in `D = Fˣ` (using `CharZero F`). -/
@[expose] def pUnit (F : Type u) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) : Fˣ :=
  Units.mk0 (p : F) (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- Paper: Complete IV.1.3.2, pp. 384–385. A uniform complete Tate test (uniform affinoid or
complete valued field alike) over the local field `K = H_w` (`V = 𝓞_K = w.adicCompletionIntegers H`)
equipped with a point of the punctured division tower `X`. -/
structure LocalTestOverX {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H)) : Type (u + 1)
    extends TestOverX M where
  toK : w.adicCompletion H →+* test.carrier
  continuous_toK : Continuous toK
  toK_map_plus : ∀ v ∈ w.adicCompletionIntegers H, toK v ∈ test.plus
  toK_comp_algebraMapB :
    toK.comp (algebraMap (𝓞 H) (w.adicCompletion H)) = test.algebraMapB

namespace LocalTestOverX

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {w : HeightOneSpectrum (𝓞 H)}

/-- The structural ring homomorphism `H →+* W.test.carrier` factoring through `K = H_w`. -/
@[expose] def toH (W : LocalTestOverX M w) : H →+* W.test.carrier :=
  W.toK.comp (algebraMap H (w.adicCompletion H))

/-- The `H`-algebra structure on `W.test.carrier` induced by `W.toH`. -/
@[instance_reducible, expose] def instAlgebraH (W : LocalTestOverX M w) :
    Algebra H W.test.carrier :=
  W.toH.toAlgebra

/-- `W.toH` extends `W.test.algebraMapB : 𝓞 H →+* W.test.carrier`. -/
theorem toH_comp_algebraMapB (W : LocalTestOverX M w) :
    W.toH.comp (algebraMap (𝓞 H) H) = W.test.algebraMapB := by
  ext b
  change W.toK (algebraMap H (w.adicCompletion H) (algebraMap (𝓞 H) H b)) =
    W.test.algebraMapB b
  rw [← IsScalarTower.algebraMap_apply (𝓞 H) H (w.adicCompletion H) b]
  exact RingHom.congr_fun W.toK_comp_algebraMapB b

/-- A morphism of local tests over `K = H_w` mapping to `X` (in the ring direction). -/
@[ext]
structure Hom (W₁ W₂ : LocalTestOverX M w) extends TestOverX.Hom W₁.toTestOverX W₂.toTestOverX where
  comm_toK : hom.toRingHom.comp W₁.toK = W₂.toK

/-- Category structure on `LocalTestOverX M w`. -/
instance instCategoryLocalTestOverX : Category (LocalTestOverX M w) where
  Hom := Hom
  id W := ⟨⟨𝟙 W.test, rfl⟩, RingHom.id_comp _⟩
  comp f g :=
    ⟨⟨f.hom ≫ g.hom, by rw [PuncturedTowerPoint.map_comp, f.map_pt, g.map_pt]⟩, by
      change (g.hom.toRingHom.comp f.hom.toRingHom).comp _ = _
      rw [RingHom.comp_assoc, f.comm_toK, g.comm_toK]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Action of `a ∈ D = Fˣ` on a local test over `K`: keeps the same `K`-test and replaces the
tower point `x` by `a • x`. -/
@[expose] def scalarAct (a : Fˣ) (W : LocalTestOverX M w) : LocalTestOverX M w where
  test := W.test
  pt := a • W.pt
  toK := W.toK
  continuous_toK := W.continuous_toK
  toK_map_plus := W.toK_map_plus
  toK_comp_algebraMapB := W.toK_comp_algebraMapB

end LocalTestOverX

section LogarithmBounds

private theorem eventually_linear_le_of_pow_le {q : ℕ} (hq : 1 < q) (d t : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, q ^ m ≤ n → d * (m + t) ≤ n := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (d : ℝ) * ((m : ℝ) / (q : ℝ) ^ m +
      (t : ℝ) / (q : ℝ) ^ m)) Filter.atTop (nhds 0) := by
    simpa only [pow_one, pow_zero, zero_add, mul_zero, div_eq_mul_inv, one_mul] using
      (((tendsto_pow_const_div_const_pow_of_one_lt 1 hqR).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 0 hqR).const_mul (t : ℝ))).const_mul (d : ℝ))
  have hgrow : ∀ᶠ m : ℕ in Filter.atTop, d * (m + t) ≤ q ^ m := by
    filter_upwards [hlim.eventually_le_const (show (0 : ℝ) < 1 from zero_lt_one)] with m hm
    have hpos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (zero_lt_one.trans hqR) _
    have hle : (d : ℝ) * (m + t) ≤ (q : ℝ) ^ m := by
      rw [← add_div, ← mul_div_assoc, div_le_one hpos] at hm
      exact hm
    exact_mod_cast hle
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hgrow
  filter_upwards [Filter.eventually_ge_atTop (d * (k + t))] with n hn m hmn
  rcases le_total k m with hm | hm
  · exact (hk _ hm).trans hmn
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _)).trans hn

private theorem powers_mem_scaled_plus {B : Type u} [CommRing B] (S : UniformTateTest B)
    (π : S.carrierˣ) {y : S.carrier} (hy : IsTopologicallyNilpotent y) :
    ∃ d : ℕ, 0 < d ∧ ∃ z ∈ S.plus, y ^ d = (π : S.carrier) * z := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (↑π⁻¹ : S.carrier) * y ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hy.const_mul (↑π⁻¹ : S.carrier)
  obtain ⟨d, hd, hpos⟩ := ((hlim.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨d, hpos, (↑π⁻¹ : S.carrier) * y ^ d, hd, ?_⟩
  rw [← mul_assoc, Units.mul_inv, one_mul]

private theorem exists_idealLog_denominator {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) :
    ∃ (π : W.test.carrierˣ) (q : ℕ) (m : ℕ+ → ℕ),
      IsTopologicallyNilpotent (π : W.test.carrier) ∧ 1 < q ∧
      ∀ k : ℕ+, q ^ m k ≤ (k : ℕ) ∧
        (π : W.test.carrier) ^ m k * W.toH (PowerSeries.coeff k (idealLog c)) ∈ W.test.plus := by
  let v := w.under (𝓞 F)
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let P := algebraMap (𝓞 H) (w.adicCompletion H) (c.pi v)
  have hval : Valued.v P = WithZero.exp (-1 : ℤ) :=
    w.valued_algebraMap_eq_exp_neg_one_of_irreducible (primeGenerator_uniformizer c hw)
  have hP : P ≠ 0 := fun h ↦ WithZero.exp_ne_zero (by rwa [h, map_zero, eq_comm] at hval)
  let π := Units.map W.toK.toMonoidHom (Units.mk0 P hP)
  have hPnil : IsTopologicallyNilpotent P := Valued.tendsto_zero_pow_of_le_exp_neg_one hval.le
  have hπ : IsTopologicallyNilpotent (π : W.test.carrier) :=
    hPnil.map W.continuous_toK
  have hq : 1 < v.asIdeal.absNorm :=
    lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
      (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  refine ⟨π, v.asIdeal.absNorm, normMultiplicity v, hπ, hq, fun k ↦
    ⟨Nat.le_of_dvd k.pos (pow_multiplicity_dvd _ _), ?_⟩⟩
  have h := W.toK_map_plus _ (idealLog_conjugate_bound c hw (1 : Gal(H/F)) k)
  rw [map_mul, map_pow, AlgEquiv.one_apply] at h
  exact h

private theorem idealLog_eventually_terms_mem {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) (y : W.test.carrier) (hy : IsTopologicallyNilpotent y)
    (r : ℕ) {U : Set W.test.carrier} (hU : U ∈ nhds 0) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k ≤ n + r, ∀ b ∈ W.test.plus,
      W.toH (PowerSeries.coeff k (idealLog c)) * y ^ n * b ∈ U := by
  obtain ⟨π, q, m, hπ, hq, hcoef⟩ := exists_idealLog_denominator W
  obtain ⟨d, hd, z, hz, hyz⟩ := powers_mem_scaled_plus W.test π hy
  have hbdd : Huber.IsBounded (W.test.plus : Set W.test.carrier) :=
    Huber.IsUniform.isBounded_powerBoundedSubring.subset W.test.le_powerBounded
  obtain ⟨t, ht⟩ := hbdd.exists_pow_mul_subset hπ hU
  filter_upwards [(Filter.tendsto_add_atTop_nat r).eventually
    (eventually_linear_le_of_pow_le hq d (t + r))] with n hn k hk b hb
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff,
      map_zero, zero_mul] using mem_of_mem_nhds hU
  let k' : ℕ+ := ⟨k, hk₀⟩
  let e := m k'
  obtain ⟨he, hcoeff⟩ := hcoef k'
  have hcoeff' : (π : W.test.carrier) ^ e * W.toH (PowerSeries.coeff k (idealLog c)) ∈ W.test.plus :=
    hcoeff
  have hmn : d * (e + t) ≤ n := by
    have h := hn e (he.trans hk)
    rw [← add_assoc, Nat.mul_add] at h
    have hr : r ≤ d * r := by
      calc
        r = 1 * r := (one_mul _).symm
        _ ≤ d * r := Nat.mul_le_mul_right r hd
    omega
  have hsplit : y ^ n = ((π : W.test.carrier) * z) ^ (e + t) * y ^ (n - d * (e + t)) := by
    rw [← hyz, ← pow_mul, ← pow_add, Nat.add_sub_of_le hmn]
  apply ht
  rw [Set.mem_mul]
  refine ⟨_, Set.mem_singleton _, _, W.test.plus.mul_mem (W.test.plus.mul_mem
    (W.test.plus.mul_mem hcoeff' (W.test.plus.pow_mem hz (e + t)))
    (W.test.plus.pow_mem (W.test.mem_plus_of_isTopologicallyNilpotent hy) (n - d * (e + t)))) hb, ?_⟩
  rw [hsplit, mul_pow, pow_add (↑π : W.test.carrier) e t]
  ring

end LogarithmBounds

/-- Paper: Complete IV.1.3.2, p. 384 ("The logarithm itself converges on the open unit disc,
as is seen by integrating the invariant differential"). On any local test `W` over `K = H_w`,
the formal logarithm `ℓ = idealLog c` converges at every topologically nilpotent element `y`. -/
theorem idealLog_summable_on_localTest {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) (y : W.test.carrier) (hy : IsTopologicallyNilpotent y) :
    Summable (fun k : ℕ ↦ W.toH (PowerSeries.coeff k (idealLog c)) * y ^ k) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  intro U hU
  apply Filter.mem_map.mpr
  filter_upwards [idealLog_eventually_terms_mem W y hy 0 hU] with n hn
  rw [Set.mem_preimage]
  simpa only [mul_one] using hn n (Nat.le_add_right n 0) 1 W.test.plus.one_mem

/-- Paper: Complete IV.1.3.2, p. 384. Evaluation of the formal logarithm `ℓ(y) = ∑_k c_k y^k`
on the open unit disc of a local test `W` over `K = H_w`. -/
@[expose] def evalIdealLog {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) (y : W.test.carrier) : W.test.carrier :=
  ∑' k : ℕ, W.toH (PowerSeries.coeff k (idealLog c)) * y ^ k

/-- On topologically nilpotent elements, `evalIdealLog W y` is the genuine sum of the power
series `ℓ(y)`. -/
theorem evalIdealLog_hasSum {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) (y : W.test.carrier) (hy : IsTopologicallyNilpotent y) :
    HasSum (fun k : ℕ ↦ W.toH (PowerSeries.coeff k (idealLog c)) * y ^ k) (evalIdealLog W y) := by
  exact (idealLog_summable_on_localTest W y hy).hasSum

/-- Evaluation of `ℓ` is functorial along morphisms of local tests over `K = H_w`. -/
theorem evalIdealLog_map {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    {W₁ W₂ : LocalTestOverX M w} (φ : LocalTestOverX.Hom W₁ W₂)
    (y : W₁.test.carrier) (hy : IsTopologicallyNilpotent y) :
    φ.hom.toRingHom (evalIdealLog W₁ y) = evalIdealLog W₂ (φ.hom.toRingHom y) := by
  have h := (evalIdealLog_hasSum W₁ y hy).map φ.hom.toRingHom φ.hom.continuous_toRingHom
  have hH : φ.hom.toRingHom.comp W₁.toH = W₂.toH := by
    rw [LocalTestOverX.toH, LocalTestOverX.toH, ← RingHom.comp_assoc, φ.comm_toK]
  refine h.unique ?_
  convert evalIdealLog_hasSum W₂ _ (hy.map φ.hom.continuous_toRingHom) using 2 with k
  rw [Function.comp_apply, map_mul, map_pow]
  exact congrArg (· * _) (RingHom.congr_fun hH _)

section EvaluateSubstitution

private theorem exists_integralSeriesEval {B : Type u} [CommRing B] (S : UniformTateTest B)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ E : PowerSeries B →+* S.carrier, E PowerSeries.X = y ∧
      ∀ P, HasSum (fun n : ℕ ↦ S.algebraMapB (PowerSeries.coeff n P) * y ^ n) (E P) := by
  let _ : UniformSpace B := ⊥
  have : DiscreteUniformity B := ⟨rfl⟩
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let z : S.plus := ⟨y, S.mem_plus_of_isTopologicallyNilpotent hy⟩
  have hz : PowerSeries.HasEval z := S.isTopologicallyNilpotent_plus hy
  have hφ : Continuous S.plusRingHom := continuous_of_discreteTopology
  let E := PowerSeries.eval₂Hom hφ hz
  refine ⟨S.plus.subtype.comp E, ?_, fun P ↦ ?_⟩
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hφ hz) _).trans
      (PowerSeries.eval₂_X _ _))
  · have h := (PowerSeries.hasSum_eval₂ hφ hz P).map S.plus.subtype continuous_subtypeVal
    rw [← congrFun (PowerSeries.coe_eval₂Hom hφ hz) P] at h
    exact h

private theorem summable_idealLog_subst_terms {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (y : W.test.carrier) (hy : IsTopologicallyNilpotent y) (P : PowerSeries (𝓞 H))
    (hP : P.constantCoeff = 0) :
    Summable (fun kn : ℕ × ℕ ↦ W.toH (PowerSeries.coeff kn.1 (idealLog c)) *
      (W.test.algebraMapB (PowerSeries.coeff kn.2 (P ^ kn.1)) * y ^ kn.2)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  intro U hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (idealLog_eventually_terms_mem W y hy 0 hU)
  apply Filter.mem_map.mpr
  filter_upwards [((Finset.range N).product (Finset.range N)).eventually_cofinite_notMem]
    with ⟨k, n⟩ hkN
  rw [Set.mem_preimage]
  dsimp only
  by_cases hkn : k ≤ n
  · have hn : N ≤ n := by
      by_contra! h
      exact hkN (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hkn.trans_lt h), Finset.mem_range.mpr h⟩)
    have h := hN n hn k (by simpa only [Nat.add_zero] using hkn) _
      (W.test.map_mem_plus (PowerSeries.coeff n (P ^ k)))
    rwa [mul_assoc, mul_comm (y ^ n)] at h
  · rw [PowerSeries.coeff_pow_eq_zero_of_lt hP (Nat.lt_of_not_ge hkn), map_zero, zero_mul, mul_zero]
    exact mem_of_mem_nhds hU

private theorem evalIdealLog_eval_integralScalar {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (b : 𝓞 F) (y : W.test.carrier) (hy : IsTopologicallyNilpotent y) :
    evalIdealLog W (W.test.evalFormalEndo (M.action.act b) y hy) =
      W.toH (algebraMap (𝓞 F) H b) * evalIdealLog W y := by
  let P := (M.action.act b).toPowerSeries
  let L := idealLog c
  let z := W.test.evalFormalEndo (M.action.act b) y hy
  have hP : P.constantCoeff = 0 := (M.action.act b).zero_constantCoeff
  obtain ⟨E, -, hE⟩ := exists_integralSeriesEval W.test y hy
  have hEz : E P = z := (hE P).unique (W.test.hasSum_evalFormalEndo (M.action.act b) y hy)
  let f (kn : ℕ × ℕ) := W.toH (PowerSeries.coeff kn.1 L) *
    (W.test.algebraMapB (PowerSeries.coeff kn.2 (P ^ kn.1)) * y ^ kn.2)
  have hs : Summable f := summable_idealLog_subst_terms W y hy P hP
  have hrow (k : ℕ) : HasSum (fun n ↦ f (k, n)) (W.toH (PowerSeries.coeff k L) * z ^ k) := by
    simpa only [map_pow, hEz] using (hE (P ^ k)).mul_left (W.toH (PowerSeries.coeff k L))
  let Q := P.map (algebraMap (𝓞 H) H)
  have hQ : Q.constantCoeff = 0 := by simp only [Q, PowerSeries.constantCoeff_map, hP, map_zero]
  have hcol (n : ℕ) : HasSum (fun k ↦ f (k, n))
      (W.toH (PowerSeries.coeff n (L.subst Q)) * y ^ n) := by
    rw [PowerSeries.coeff_subst_eq_sum_range L hQ, map_sum, Finset.sum_mul]
    have hfin : HasSum (fun k ↦ f (k, n)) (∑ k ∈ Finset.range (n + 1), f (k, n)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      have hnk : n < k := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
      simp only [f, PowerSeries.coeff_pow_eq_zero_of_lt hP hnk, map_zero, zero_mul, mul_zero]
    convert hfin using 2
    rename_i k
    simp only [Q, smul_eq_mul, ← map_pow, PowerSeries.coeff_map, map_mul, f, mul_assoc]
    rw [← RingHom.comp_apply, W.toH_comp_algebraMapB]
  have hl : L.subst Q = algebraMap (𝓞 F) H b • L := by
    have hsub : PowerSeries.HasSubst (algebraMap (𝓞 F) H b • L) :=
      .of_constantCoeff_zero' (by simp only [L, PowerSeries.constantCoeff_smul,
        idealLog_constantCoeff, smul_zero])
    have hQeq : Q = scalarSeries c b := M.action_map b
    rw [hQeq, scalarSeries, ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.substInvOfIsUnit _ _) hsub,
      PowerSeries.subst_substInvOfIsUnit_right _ (idealLog_constantCoeff c), PowerSeries.subst_X hsub]
  have hsumRow := hs.hasSum.prod_fiberwise hrow
  have hsumCol := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise hcol
  rw [hl] at hsumCol
  calc
    evalIdealLog W z = ∑' kn, f kn :=
      (evalIdealLog_hasSum W z (W.test.evalFormalEndo_isTopologicallyNilpotent _ _ hy)).unique hsumRow
    _ = W.toH (algebraMap (𝓞 F) H b) * evalIdealLog W y := by
      refine hsumCol.unique ?_
      simpa only [PowerSeries.coeff_smul, smul_eq_mul, map_mul, mul_assoc] using
        (evalIdealLog_hasSum W y hy).mul_left (W.toH (algebraMap (𝓞 F) H b))

private theorem evalIdealLog_coord_div_aux {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w) (n : ℕ+) :
    (n : W.test.carrier) * evalIdealLog W (W.pt.coord n) = evalIdealLog W (W.pt.coord 1) := by
  have hc := W.pt.compat 1 n
  simp only [one_mul] at hc
  rw [hc, evalIdealLog_eval_integralScalar, map_natCast, map_natCast]

end EvaluateSubstitution

/-- Paper: Complete IV.1.3.2, p. 385 ("replacing `x` by `[a]x` multiplies the logarithm by `a`").
For every `a ∈ D = Fˣ`, `ℓ(h([a]x)) = a · ℓ(h(x))`. -/
theorem evalIdealLog_coord_scalar {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) (a : Fˣ) :
    evalIdealLog W ((a • W.pt).coord 1) =
      W.toH (algebraMap F H (a : F)) * evalIdealLog W (W.pt.coord 1) := by
  obtain ⟨n, b, hb⟩ := exists_pos_nat_mul_mem_ringOfIntegers a
  rw [scalarAct_coord_of_mul_eq M W.test W.pt a hb, mul_one, evalIdealLog_eval_integralScalar]
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F H, hb, map_mul, map_natCast, map_mul, map_natCast]
  rw [mul_comm (n : W.test.carrier), mul_assoc, evalIdealLog_coord_div_aux]

/-- Paper: Complete IV.1.3.2, p. 384 ("`n ℓ(h_n) = ℓ(h)`"). For every `n : ℕ+`, the division
coordinate `h_n` satisfies `n · ℓ(h_n(x)) = ℓ(h(x))` on `W`. -/
theorem evalIdealLog_coord_div {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) (n : ℕ+) :
    (n : W.test.carrier) * evalIdealLog W (W.pt.coord n) =
      evalIdealLog W (W.pt.coord 1) :=
  evalIdealLog_coord_div_aux W n

/-- Paper: Complete IV.1.3.2, p. 384. A uniform complete Tate test (uniform affinoid or complete
valued field alike) over `K = H_w` in the locus where `ℓ(h)` is invertible. -/
structure InvertibleLogTest {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H)) : Type (u + 1)
    extends LocalTestOverX M w where
  nontrivial : Nontrivial test.carrier
  isUnit_log_h : IsUnit (evalIdealLog toLocalTestOverX (pt.coord 1))

/-- If `ℓ(h(x))` is invertible on `W`, then `ℓ(h([a]x)) = a · ℓ(h(x))` is also invertible on
`W.scalarAct a` for every `a ∈ D = Fˣ`. -/
theorem invertibleLogTest_scalarAct_isUnit {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : InvertibleLogTest M w) (a : Fˣ) :
    IsUnit (evalIdealLog (W.toLocalTestOverX.scalarAct a) ((a • W.pt).coord 1)) := by
  have h := evalIdealLog_coord_scalar W.toLocalTestOverX a
  have hunit : IsUnit (W.toH (algebraMap F H (a : F))) :=
    (Units.isUnit a).map (W.toH.comp (algebraMap F H))
  exact h ▸ hunit.mul W.isUnit_log_h

/-- Action of `a ∈ D = Fˣ` on tests in the invertible-log locus over `K = H_w`. -/
@[expose] def InvertibleLogTest.scalarAct {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (a : Fˣ) (W : InvertibleLogTest M w) : InvertibleLogTest M w where
  toLocalTestOverX := W.toLocalTestOverX.scalarAct a
  nontrivial := W.nontrivial
  isUnit_log_h := invertibleLogTest_scalarAct_isUnit W a

end LocalTestsAndLogarithm

/-! ### IV.1.3.2 (part 2): Uniform asymptotics (IV.1.3.2.1) and `[p]^j`-iteration family (pp. 384–385) -/

section PIterationFamily

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

section LogarithmFactor

open scoped Pointwise

private def evalIdealLogFactor {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (y : W.test.carrier) : W.test.carrier :=
  ∑' k : ℕ, W.toH (PowerSeries.coeff (k + 1) (idealLog c)) * y ^ k

private theorem evalIdealLogFactor_hasSum {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (y : W.test.carrier) (hy : IsTopologicallyNilpotent y) :
    HasSum (fun k : ℕ ↦ W.toH (PowerSeries.coeff (k + 1) (idealLog c)) * y ^ k)
      (evalIdealLogFactor W y) := by
  apply Summable.hasSum
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  intro U hU
  apply Filter.mem_map.mpr
  filter_upwards [idealLog_eventually_terms_mem W y hy 1 hU] with n hn
  rw [Set.mem_preimage]
  simpa only [mul_one] using hn (n + 1) le_rfl 1 W.test.plus.one_mem

private theorem evalIdealLog_eq_mul_factor {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (y : W.test.carrier) (hy : IsTopologicallyNilpotent y) :
    evalIdealLog W y = y * evalIdealLogFactor W y := by
  have h : HasSum (fun k : ℕ ↦ W.toH (PowerSeries.coeff (k + 1) (idealLog c)) * y ^ (k + 1))
      (y * evalIdealLogFactor W y) := by
    simpa only [pow_succ', mul_left_comm] using (evalIdealLogFactor_hasSum W y hy).mul_left y
  have h' := HasSum.zero_add
    (f := fun k : ℕ ↦ W.toH (PowerSeries.coeff k (idealLog c)) * y ^ k) h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff, map_zero,
    zero_mul, zero_add] at h'
  exact (evalIdealLog_hasSum W y hy).unique h'

private theorem evalIdealLogFactor_sub_one_mem {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (π : W.test.carrierˣ) (hπ : (π : W.test.carrier) ∈ W.test.plus)
    (hcoef : ∀ k : ℕ, (π : W.test.carrier) ^ (k + 1) *
      W.toH (PowerSeries.coeff (k + 2) (idealLog c)) ∈ W.test.plus)
    {y : W.test.carrier} (hy : IsTopologicallyNilpotent y) (t : ℕ)
    (z : W.test.carrier) (hz : z ∈ W.test.plus) (hyz : y = (π : W.test.carrier) ^ (t + 1) * z) :
    evalIdealLogFactor W y - 1 ∈
      ({(π : W.test.carrier) ^ t} : Set W.test.carrier) * (W.test.plus : Set W.test.carrier) := by
  let f (k : ℕ) := W.toH (PowerSeries.coeff (k + 1) (idealLog c)) * y ^ k
  have hs : Summable (fun k : ℕ ↦ f (k + 1)) :=
    (summable_nat_add_iff 1).mpr (evalIdealLogFactor_hasSum W y hy).summable
  have hsum : evalIdealLogFactor W y - 1 = ∑' k, f (k + 1) := by
    have h := HasSum.zero_add (f := f) hs.hasSum
    have h0 : f 0 = 1 := by simp only [f, zero_add, idealLog_linear, map_one, pow_zero, mul_one]
    rw [h0] at h
    rw [(evalIdealLogFactor_hasSum W y hy).unique h, add_comm, add_sub_cancel_right]
  let u := π ^ t
  have hterm (k : ℕ) : (↑u⁻¹ : W.test.carrier) * f (k + 1) ∈ W.test.plus := by
    let A := (π : W.test.carrier) ^ (k + 1) * W.toH (PowerSeries.coeff (k + 2) (idealLog c))
    have hpow : ((π : W.test.carrier) ^ (t + 1)) ^ (k + 1) =
        (u : W.test.carrier) * ((π : W.test.carrier) ^ (k + 1) * (u : W.test.carrier) ^ k) := by
      simp only [u, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add]
      congr 1
      ring
    have h : f (k + 1) = (u : W.test.carrier) * (A * ((u : W.test.carrier) ^ k * z ^ (k + 1))) := by
      dsimp only [f, A]
      rw [hyz, mul_pow, hpow]
      ring
    rw [h, ← mul_assoc, Units.inv_mul, one_mul]
    exact W.test.plus.mul_mem (hcoef k)
      (W.test.plus.mul_mem (W.test.plus.pow_mem (W.test.plus.pow_mem hπ t) k)
        (W.test.plus.pow_mem hz _))
  rw [hsum, Set.mem_mul]
  refine ⟨(u : W.test.carrier), Set.mem_singleton _, (↑u⁻¹ : W.test.carrier) * ∑' k, f (k + 1), ?_, ?_⟩
  · exact (W.test.plus.toAddSubgroup.isClosed_of_isOpen W.test.isOpen_plus).mem_of_tendsto
      (hs.hasSum.mul_left (↑u⁻¹ : W.test.carrier)) (Filter.Eventually.of_forall fun s ↦
        W.test.plus.sum_mem fun k _ ↦ hterm k)
  · rw [← mul_assoc, Units.mul_inv, one_mul]

private theorem evalIdealLogFactor_tendsto_one {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (y : ℕ → W.test.carrier) (hy : ∀ j, IsTopologicallyNilpotent (y j))
    (hlim : Filter.Tendsto y Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ evalIdealLogFactor W (y j)) Filter.atTop (nhds 1) := by
  obtain ⟨π, q, m, hπ, hq, hcoeff⟩ := exists_idealLog_denominator W
  have hπplus := W.test.mem_plus_of_isTopologicallyNilpotent hπ
  have hc (k : ℕ) : (π : W.test.carrier) ^ (k + 1) *
      W.toH (PowerSeries.coeff (k + 2) (idealLog c)) ∈ W.test.plus := by
    let k' : ℕ+ := ⟨k + 2, by omega⟩
    obtain ⟨hpow, h⟩ := hcoeff k'
    have hm : m k' ≤ k + 1 := by
      have ht := (Nat.lt_pow_self hq (n := m k')).trans_le hpow
      exact Nat.le_of_lt_succ ht
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc]
    exact W.test.plus.mul_mem (W.test.plus.pow_mem hπplus _) h
  have hbdd : Huber.IsBounded (W.test.plus : Set W.test.carrier) :=
    Huber.IsUniform.isBounded_powerBoundedSubring.subset W.test.le_powerBounded
  suffices h : Filter.Tendsto (fun j ↦ evalIdealLogFactor W (y j) - 1) Filter.atTop (nhds 0) by
    simpa only [sub_add_cancel, zero_add] using h.add_const (1 : W.test.carrier)
  intro U hU
  obtain ⟨t, ht⟩ := hbdd.exists_pow_mul_subset hπ hU
  let u := π ^ (t + 1)
  have hz : Filter.Tendsto (fun j ↦ (↑u⁻¹ : W.test.carrier) * y j) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hlim.const_mul (↑u⁻¹ : W.test.carrier)
  apply Filter.mem_map.mpr
  filter_upwards [hz.eventually_mem (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)] with j hj
  apply ht
  refine evalIdealLogFactor_sub_one_mem W π hπplus hc (hy j) t _ hj ?_
  rw [← Units.val_pow_eq_pow_val, ← mul_assoc, Units.mul_inv, one_mul]

end LogarithmFactor

/-- Paper: Complete IV.1.3.2, p. 384. On the invertible-log locus `W`, `h(x_j)` for `x_j = [p]^j x`
is a unit in `W.test.carrier` for every `j ≥ 0` (since `h(x_j)` divides the unit
`ℓ(h(x_j)) = p^j ℓ(h(x))`). -/
theorem pIteration_h_isUnit {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (j : ℕ) :
    IsUnit (((pUnit F p hp ^ j) • W.pt).coord 1) := by
  let a := pUnit F p hp ^ j
  have h := invertibleLogTest_scalarAct_isUnit W a
  have hu : IsUnit (evalIdealLog W.toLocalTestOverX ((a • W.pt).coord 1)) := h
  rw [evalIdealLog_eq_mul_factor W.toLocalTestOverX _ ((a • W.pt).isTopologicallyNilpotent 1)] at hu
  exact isUnit_of_mul_isUnit_left hu

section IterationConvergence

private theorem pUnit_val (p : ℕ) (hp : p.Prime) : (pUnit F p hp : F) = (p : F) := rfl

private theorem natCast_topologicallyNilpotent {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (p : ℕ) (hp_w : (p : 𝓞 H) ∈ w.asIdeal) : IsTopologicallyNilpotent (p : W.test.carrier) := by
  have hv : Valued.v (algebraMap (𝓞 H) (w.adicCompletion H) p) < 1 := by
    exact (w.valuedAdicCompletion_eq_valuation (K := H) (p : 𝓞 H)).trans_lt
      ((w.valuation_lt_one_iff_mem (K := H) _).mpr hp_w)
  have h : IsTopologicallyNilpotent (algebraMap (𝓞 H) (w.adicCompletion H) p) :=
    Valued.tendsto_zero_pow_of_v_lt_one hv
  simpa only [map_natCast] using h.map W.continuous_toK

private theorem evalNatEndo_eq_quadratic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} (S : UniformTateTest (𝓞 H)) (p : ℕ)
    (y : S.carrier) (hy : IsTopologicallyNilpotent y) :
    ∃ b ∈ S.plus, S.evalFormalEndo (M.action.act (p : 𝓞 F)) y hy = y * (p + y * b) := by
  let P := (M.action.act (p : 𝓞 F)).toPowerSeries
  have hP₀ : P.constantCoeff = 0 := (M.action.act (p : 𝓞 F)).zero_constantCoeff
  have hP₁ : PowerSeries.coeff 1 P = (p : 𝓞 H) := by
    rw [M.action.coeff_one_act, map_natCast]
  let Q := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 2) P)
  have hPQ : P = PowerSeries.C (p : 𝓞 H) * PowerSeries.X + Q * PowerSeries.X ^ 2 := by
    have h₁ := PowerSeries.eq_shift_mul_X_add_const P
    rw [hP₀, map_zero, add_zero] at h₁
    have h₂ := PowerSeries.eq_shift_mul_X_add_const (PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) P))
    rw [PowerSeries.constantCoeff_mk, zero_add, hP₁] at h₂
    have hQ : PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1)
        (PowerSeries.mk (fun i ↦ PowerSeries.coeff (i + 1) P))) = Q := by
      ext n
      simp only [Q, PowerSeries.coeff_mk, Nat.add_assoc, one_add_one_eq_two]
    rw [h₁, h₂, hQ]
    ring
  obtain ⟨E, hX, hE⟩ := exists_integralSeriesEval S y hy
  have hEval := (S.hasSum_evalFormalEndo (M.action.act (p : 𝓞 F)) y hy).unique (hE P)
  have hC : E (PowerSeries.C (p : 𝓞 H)) = (p : S.carrier) := by rw [map_natCast, map_natCast]
  refine ⟨E Q, ?_, ?_⟩
  · have hclosed := S.plus.toAddSubgroup.isClosed_of_isOpen S.isOpen_plus
    refine hclosed.mem_of_tendsto (hE Q) (Filter.Eventually.of_forall fun s ↦ ?_)
    exact S.plus.sum_mem fun n _ ↦ S.plus.mul_mem (S.map_mem_plus _)
      (S.plus.pow_mem (S.mem_plus_of_isTopologicallyNilpotent hy) _)
  · rw [hEval, hPQ, map_add, map_mul, map_mul, map_pow, hC, hX]
    ring

private theorem tendsto_zero_of_quadratic_iteration {B : Type u} [CommRing B] (S : UniformTateTest B)
    (a : S.plus) (ha : IsTopologicallyNilpotent a) (y : ℕ → S.plus)
    (hy₀ : IsTopologicallyNilpotent (y 0))
    (hstep : ∀ j, ∃ b : S.plus, y (j + 1) = y j * (a + y j * b)) :
    Filter.Tendsto y Filter.atTop (nhds 0) := by
  let I : Ideal S.plus := Ideal.span {a} ⊔ Ideal.span {y 0}
  have haI : a ∈ I := (show Ideal.span {a} ≤ I from le_sup_left) (Ideal.subset_span (Set.mem_singleton a))
  have hyI : ∀ j, y j ∈ I ^ (j + 1) := by
    intro j
    induction j with
    | zero => simpa only [zero_add, pow_one] using
        (show Ideal.span {y 0} ≤ I from le_sup_right) (Ideal.subset_span (Set.mem_singleton (y 0)))
    | succ j ih =>
        obtain ⟨b, hb⟩ := hstep j
        rw [hb, pow_succ]
        exact Ideal.mul_mem_mul ih (I.add_mem haI (I.mul_mem_right b (Ideal.pow_le_self (by omega) ih)))
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  refine (IsLinearTopology.hasBasis_ideal (R := S.plus)).tendsto_right_iff.mpr fun J hJ ↦ ?_
  obtain ⟨m, hm⟩ := (ha.eventually_mem hJ).exists
  obtain ⟨n, hn⟩ := (hy₀.eventually_mem hJ).exists
  have hIJ : I ^ (m + n) ≤ J := Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le
    (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem])
    (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]))
  filter_upwards [Filter.eventually_ge_atTop (m + n)] with j hj
  exact hIJ (Ideal.pow_le_pow_right (show m + n ≤ j + 1 by omega) (hyI j))

private theorem pIteration_coord_tendsto {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (p : ℕ) (hp : p.Prime)
    (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : LocalTestOverX M w) (n : ℕ+) :
    Filter.Tendsto (fun j : ℕ ↦ ((pUnit F p hp ^ j) • W.pt).coord n) Filter.atTop (nhds 0) := by
  let x (j : ℕ) := (pUnit F p hp ^ j) • W.pt
  let y (j : ℕ) : W.test.plus := ⟨(x j).coord n,
    W.test.mem_plus_of_isTopologicallyNilpotent ((x j).isTopologicallyNilpotent n)⟩
  have hstep (j : ℕ) : (x (j + 1)).coord n =
      W.test.evalFormalEndo (M.action.act (p : 𝓞 F)) ((x j).coord n)
        ((x j).isTopologicallyNilpotent n) := by
    have h : algebraMap (𝓞 F) F (p : 𝓞 F) = (1 : ℕ+) * (pUnit F p hp : F) := by
      simp only [map_natCast, PNat.val_ofNat, Nat.cast_one, one_mul, pUnit_val]
    have hx : x (j + 1) = pUnit F p hp • x j := by
      dsimp only [x]
      rw [pow_succ', mul_smul]
    rw [hx]
    simpa only [one_mul] using scalarAct_coord_of_mul_eq M W.test (x j) (pUnit F p hp) h n
  let a : W.test.plus := (p : W.test.plus)
  have ha : IsTopologicallyNilpotent a :=
    tendsto_subtype_rng.mpr (natCast_topologicallyNilpotent W p hp_w)
  have hy₀ : IsTopologicallyNilpotent (y 0) :=
    W.test.isTopologicallyNilpotent_plus ((x 0).isTopologicallyNilpotent n)
  exact (continuous_subtypeVal.tendsto _).comp (tendsto_zero_of_quadratic_iteration W.test a ha y hy₀
    fun j ↦ by
      obtain ⟨b, hb, h⟩ := evalNatEndo_eq_quadratic (M := M) W.test p
        ((x j).coord n) ((x j).isTopologicallyNilpotent n)
      exact ⟨⟨b, hb⟩, Subtype.ext ((hstep j).trans h)⟩)

private theorem tendsto_reciprocal_of_tendsto_one {B : Type u} [CommRing B] (S : UniformTateTest B)
    (f r : ℕ → S.carrier) (hf : Filter.Tendsto f Filter.atTop (nhds 1))
    (hr : ∀ j, r j * f j = 1) : Filter.Tendsto r Filter.atTop (nhds 1) := by
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
  let v := hπ.isUnit.unit
  have hδ : Filter.Tendsto (fun j ↦ f j - 1) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hf.sub_const (1 : S.carrier)
  have hz : Filter.Tendsto (fun j ↦ (↑v⁻¹ : S.carrier) * (f j - 1)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hδ.const_mul (↑v⁻¹ : S.carrier)
  have hmem : ∀ᶠ j in Filter.atTop, r j ∈ S.plus := by
    filter_upwards [hz.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with j hj
    let z := (↑v⁻¹ : S.carrier) * (f j - 1)
    have heq : z * π = f j - 1 := by
      have hv : (v : S.carrier) = π := hπ.isUnit.unit_spec
      rw [← hv]
      calc
        z * (v : S.carrier) = (↑v⁻¹ * (v : S.carrier)) * (f j - 1) := by dsimp only [z]; ring
        _ = f j - 1 := by rw [Units.inv_mul, one_mul]
    have hnil : IsTopologicallyNilpotent (f j - 1) := heq ▸
      (Huber.mem_powerBoundedSubring.mp (S.le_powerBounded hj)).isTopologicallyNilpotent_mul
        hπ.isTopologicallyNilpotent
    let δ : S.plus := ⟨f j - 1, S.mem_plus_of_isTopologicallyNilpotent hnil⟩
    have hnil' : IsTopologicallyNilpotent δ := S.isTopologicallyNilpotent_plus hnil
    have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
    have : CompleteSpace S.plus := S.completeSpace_plus
    obtain ⟨u, hu⟩ := hnil'.isUnit_one_add
    have hv : (u : S.plus).val = f j := by
      rw [hu, Subring.coe_add, Subring.coe_one, add_comm]
      exact sub_add_cancel _ _
    have hi : (↑(u⁻¹ : S.plusˣ) : S.plus).val * f j = 1 := by
      rw [← hv, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
    have hunit : IsUnit (f j) := ⟨Units.map S.plus.subtype.toMonoidHom u, hv⟩
    rw [hunit.mul_left_injective ((hr j).trans hi.symm)]
    exact (↑(u⁻¹ : S.plusˣ) : S.plus).property
  have hbdd : Huber.IsBounded (S.plus : Set S.carrier) :=
    Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded
  have hprod := hbdd.tendsto_mul hδ hmem
  have hprod' : Filter.Tendsto (fun j ↦ 1 - (f j - 1) * r j) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using hprod.const_sub (1 : S.carrier)
  refine hprod'.congr fun j ↦ ?_
  rw [sub_mul, one_mul, mul_comm (f j), hr j, sub_sub_cancel]

private theorem pIteration_scaled_coord_tendsto {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (p : ℕ) (hp : p.Prime)
    (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (n : ℕ+)
    (U : ℕ → W.test.carrierˣ)
    (hU : ∀ j, (U j : W.test.carrier) = (p : W.test.carrier) ^ j *
      evalIdealLog W.toLocalTestOverX (W.pt.coord 1)) :
    Filter.Tendsto (fun j : ℕ ↦ ((pUnit F p hp ^ j) • W.pt).coord n *
      (n : W.test.carrier) * (↑(U j)⁻¹ : W.test.carrier)) Filter.atTop (nhds 1) := by
  let W₀ := W.toLocalTestOverX
  let x (j : ℕ) := (pUnit F p hp ^ j) • W.pt
  have hnil (j : ℕ) := (x j).isTopologicallyNilpotent n
  refine tendsto_reciprocal_of_tendsto_one W.test (fun j ↦ evalIdealLogFactor W₀ ((x j).coord n)) _
    (evalIdealLogFactor_tendsto_one W₀ _ hnil (pIteration_coord_tendsto p hp hp_w W₀ n)) fun j ↦ ?_
  have hlog : evalIdealLog W₀ ((x j).coord 1) = (U j : W.test.carrier) := by
    rw [hU]
    simpa only [x, pUnit_val, Units.val_pow_eq_pow_val, map_pow, map_natCast] using
      evalIdealLog_coord_scalar W₀ (pUnit F p hp ^ j)
  have hdiv : (n : W.test.carrier) * evalIdealLog W₀ ((x j).coord n) =
      evalIdealLog W₀ ((x j).coord 1) := evalIdealLog_coord_div (W₀.scalarAct (pUnit F p hp ^ j)) n
  have hfac := evalIdealLog_eq_mul_factor W₀ ((x j).coord n) (hnil j)
  calc
    _ = ((n : W.test.carrier) * evalIdealLog W₀ ((x j).coord n)) * (↑(U j)⁻¹ : W.test.carrier) := by
      rw [hfac]
      ring
    _ = 1 := by rw [hdiv, hlog, Units.mul_inv]

private theorem pIteration_units_apply {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (p : ℕ) (hp : p.Prime)
    (W : InvertibleLogTest M w) (j : ℕ) :
    (↑((Units.map W.toH.toMonoidHom (Units.mk0 (p : H) (Nat.cast_ne_zero.mpr hp.ne_zero))) ^ j *
      W.isUnit_log_h.unit) : W.test.carrier) =
      (p : W.test.carrier) ^ j * evalIdealLog W.toLocalTestOverX (W.pt.coord 1) := by
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, Units.val_mk0, IsUnit.unit_spec]
  rw [show W.toH.toMonoidHom (p : H) = (p : W.test.carrier) from map_natCast W.toH p]

end IterationConvergence

/-- Paper: Complete IV.1.3.2, eq. (IV.1.3.2.1) (`iv:log`), part 1, p. 384. Uniformly on `W`
for large `j`, `h(x_j) = p^j ℓ(h(x)) (1 + o(1))` where `x_j = [p]^j x` (`w ∣ p`). -/
theorem pIteration_h_asymptotic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) :
    let pW : (W.test.carrier)ˣ :=
      Units.map W.toH.toMonoidHom (Units.mk0 (p : H) (Nat.cast_ne_zero.mpr hp.ne_zero))
    let uLog : (W.test.carrier)ˣ := W.isUnit_log_h.unit
    Filter.Tendsto
      (fun j : ℕ ↦
        (((pUnit F p hp ^ j) • W.pt).coord 1) * (((pW ^ j * uLog)⁻¹ : (W.test.carrier)ˣ) : W.test.carrier))
      Filter.atTop (nhds 1) := by
  simpa only [PNat.val_ofNat, Nat.cast_one, mul_one] using
    pIteration_scaled_coord_tendsto p hp hp_w W 1 _ (pIteration_units_apply p hp W)

/-- Paper: Complete IV.1.3.2, eq. (IV.1.3.2.1) (`iv:log`), part 2, p. 384. Uniformly on `W`
for large `j`, for each fixed `n : ℕ+`, `h_n(x_j) = p^j ℓ(h(x)) n⁻¹ (1 + o(1))`. -/
theorem pIteration_hn_asymptotic {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (n : ℕ+) :
    let pW : (W.test.carrier)ˣ :=
      Units.map W.toH.toMonoidHom (Units.mk0 (p : H) (Nat.cast_ne_zero.mpr hp.ne_zero))
    let uLog : (W.test.carrier)ˣ := W.isUnit_log_h.unit
    Filter.Tendsto
      (fun j : ℕ ↦
        (((pUnit F p hp ^ j) • W.pt).coord n) * (n : W.test.carrier) *
          (((pW ^ j * uLog)⁻¹ : (W.test.carrier)ˣ) : W.test.carrier))
      Filter.atTop (nhds 1) :=
  pIteration_scaled_coord_tendsto p hp hp_w W n _ (pIteration_units_apply p hp W)

section NormalizationBounds

private theorem normalizedSpectrum_nonempty {B : Type u} [CommRing B] (S : UniformTateTest B)
    (hn : Nontrivial S.carrier) (u : S.carrier) (hu : IsUnit u) (hu₀ : IsTopologicallyNilpotent u)
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) : Nonempty (RankOneSpectrum S u ρ) := by
  let _ := hn
  by_contra! h
  have : IsEmpty (RankOneSpectrum S u ρ) := h
  have hz := (normalizedSpectralNorm_spec S u hu hu₀ ρ hρ₀ hρ₁).2.2.2.2.2.2.1 1
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

private theorem normalizedSpectralNorm_tendsto_const {B : Type u} [CommRing B]
    (S : UniformTateTest B) (hn : Nontrivial S.carrier) (u : ℕ → S.carrier)
    (hu : ∀ j, IsUnit (u j)) (hnil : ∀ j, IsTopologicallyNilpotent (u j))
    (hlim : Filter.Tendsto u Filter.atTop (nhds 0))
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : S.carrierˣ) :
    Filter.Tendsto (fun j ↦ normalizedSpectralNorm S (u j) ρ (a : S.carrier)) Filter.atTop (nhds 1) := by
  have hbounds (k : ℕ) (hk : 0 < k) : ∀ᶠ j in Filter.atTop,
      ρ ^ ((k : ℝ)⁻¹) ≤ normalizedSpectralNorm S (u j) ρ (a : S.carrier) ∧
      normalizedSpectralNorm S (u j) ρ (a : S.carrier) ≤ (ρ⁻¹) ^ ((k : ℝ)⁻¹) := by
    have hp : (S.plus : Set S.carrier) ∈ nhds 0 := S.isOpen_plus.mem_nhds S.plus.zero_mem
    have h (b : S.carrier) : ∀ᶠ j in Filter.atTop, u j * b ∈ S.plus := by
      have ht : Filter.Tendsto (fun j ↦ u j * b) Filter.atTop (nhds 0) := by
        simpa only [zero_mul] using hlim.mul_const b
      exact ht.eventually_mem hp
    filter_upwards [h ((a : S.carrier) ^ k), h ((↑a⁻¹ : S.carrier) ^ k)] with j hj hj'
    have := normalizedSpectrum_nonempty S hn (u j) (hu j) (hnil j) ρ hρ₀ hρ₁
    have hb := (normalizedSpectralNorm_spec S (u j) (hu j) (hnil j) ρ hρ₀ hρ₁).1 (a : S.carrier)
    have hpow (x : RankOneSpectrum S (u j) ρ) : ρ ≤ x.seminorm a ^ k ∧ x.seminorm a ^ k ≤ ρ⁻¹ := by
      have h₁ := x.le_one_on_plus _ hj
      have h₂ := x.le_one_on_plus _ hj'
      rw [map_mul, x.normalized, map_pow] at h₁ h₂
      have hh : x.seminorm a * x.seminorm (↑a⁻¹ : S.carrier) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      constructor
      · calc
          ρ = (ρ * x.seminorm (↑a⁻¹ : S.carrier) ^ k) * x.seminorm a ^ k := by
            rw [mul_assoc, ← mul_pow, mul_comm (x.seminorm (↑a⁻¹ : S.carrier)), hh, one_pow, mul_one]
          _ ≤ x.seminorm a ^ k := mul_le_of_le_one_left (pow_nonneg (apply_nonneg x.seminorm _) _) h₂
      · rw [← one_div, le_div_iff₀ hρ₀, mul_comm]
        exact h₁
    constructor
    · let x : RankOneSpectrum S (u j) ρ := Classical.choice inferInstance
      refine (Real.rpow_le_rpow hρ₀.le (hpow x).1 (by positivity)).trans ?_
      rw [Real.pow_rpow_inv_natCast (apply_nonneg x.seminorm _) hk.ne']
      exact le_csSup hb ⟨x, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have hx := Real.rpow_le_rpow (pow_nonneg (apply_nonneg x.seminorm _) _) (hpow x).2
        (show 0 ≤ ((k : ℝ)⁻¹) by positivity)
      rwa [Real.pow_rpow_inv_natCast (apply_nonneg x.seminorm _) hk.ne'] at hx
  have hroot (b : ℝ) (hb : 0 < b) : Filter.Tendsto (fun k : ℕ ↦ b ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds 1) := by
    have hr : Filter.Tendsto (fun x : ℝ ↦ b ^ x) (nhds 0) (nhds 1) := by
      simpa only [Real.rpow_zero] using (Real.continuous_const_rpow hb.ne').tendsto 0
    exact hr.comp (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k, hk, hpos⟩ := (((tendsto_order.mp (hroot ρ hρ₀)).1 b hb).and
        (Filter.eventually_gt_atTop 0)).exists
    filter_upwards [hbounds k hpos] with j h using hk.trans_le h.1
  · obtain ⟨k, hk, hpos⟩ := (((tendsto_order.mp (hroot ρ⁻¹ (inv_pos.mpr hρ₀))).2 b hb).and
        (Filter.eventually_gt_atTop 0)).exists
    filter_upwards [hbounds k hpos] with j h using h.2.trans_lt hk

private theorem pIteration_normalized_unit_tendsto {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (p : ℕ) (hp : p.Prime)
    (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (ρ : ℝ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : W.test.carrierˣ) :
    Filter.Tendsto (fun j : ℕ ↦ normalizedSpectralNorm W.test (((pUnit F p hp ^ j) • W.pt).coord 1) ρ
      (a : W.test.carrier)) Filter.atTop (nhds 1) :=
  normalizedSpectralNorm_tendsto_const W.test W.nontrivial _ (pIteration_h_isUnit p hp hp_w W)
    (fun j ↦ ((pUnit F p hp ^ j) • W.pt).isTopologicallyNilpotent 1)
    (pIteration_coord_tendsto p hp hp_w W.toLocalTestOverX 1) ρ hρ₀ hρ₁ a

end NormalizationBounds

/-- Paper: Complete IV.1.3.2, p. 384. Equations (IV.1.3.2.1) verify condition (a) of §IV.1.3.1
for the family `(W, [p]^j x)_{j ≥ 0}` after normalization by `h(x_j)`. -/
theorem pIteration_cond_a {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (b : 𝓞 H) (hb : b ≠ 0) :
    (∀ᶠ j : ℕ in Filter.cofinite, IsUnit (W.test.algebraMapB b)) ∧
    Filter.Tendsto
      (fun j : ℕ ↦ normalizedSpectralNorm W.test (((pUnit F p hp ^ j) • W.pt).coord 1) ρ
        (W.test.algebraMapB b)) Filter.cofinite (nhds 1) ∧
    Filter.Tendsto
      (fun j : ℕ ↦ normalizedSpectralNorm W.test (((pUnit F p hp ^ j) • W.pt).coord 1) ρ
        (Ring.inverse (W.test.algebraMapB b))) Filter.cofinite (nhds 1) := by
  have ha : IsUnit (W.test.algebraMapB b) := by
    rw [← W.toLocalTestOverX.toH_comp_algebraMapB, RingHom.comp_apply]
    exact (isUnit_iff_ne_zero.mpr ((FaithfulSMul.algebraMap_eq_zero_iff (R := 𝓞 H) (A := H)).not.mpr hb)).map W.toH
  rw [Nat.cofinite_eq_atTop]
  have h := pIteration_normalized_unit_tendsto p hp hp_w W ρ hρ₀ hρ₁
  refine ⟨Filter.Eventually.of_forall (fun _ ↦ ha), ?_, ?_⟩
  · simpa only [IsUnit.unit_spec] using h ha.unit
  · rw [← ha.unit_spec, Ring.inverse_unit]
    exact h ha.unit⁻¹

section DivisionNormalization

private theorem normalizedNorm_topNil_lt_one {B : Type u} [CommRing B] (S : UniformTateTest B)
    (hn : Nontrivial S.carrier) (u : S.carrierˣ) (hu : IsTopologicallyNilpotent (u : S.carrier))
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {y : S.carrier} (hy : IsTopologicallyNilpotent y) :
    normalizedSpectralNorm S (u : S.carrier) ρ y < 1 := by
  have := normalizedSpectrum_nonempty S hn _ u.isUnit hu ρ hρ₀ hρ₁
  obtain ⟨k, hk, b, hb, he⟩ := powers_mem_scaled_plus S u hy
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_)
    (Real.rpow_lt_one hρ₀.le hρ₁ (show 0 < ((k : ℝ)⁻¹) by positivity))
  rintro _ ⟨x, rfl⟩
  have hpow : x.seminorm y ^ k = ρ * x.seminorm b := by
    rw [← map_pow, he, map_mul, x.normalized]
  have h := Real.rpow_le_rpow (pow_nonneg (apply_nonneg x.seminorm _) _)
    (hpow.trans_le (mul_le_of_le_one_right hρ₀.le (x.le_one_on_plus _ hb)))
    (show 0 ≤ ((k : ℝ)⁻¹) by positivity)
  rwa [Real.pow_rpow_inv_natCast (apply_nonneg x.seminorm _) hk.ne'] at h

private theorem normalizedNorm_mul_plus_le {B : Type u} [CommRing B] (S : UniformTateTest B)
    (hn : Nontrivial S.carrier) (u : S.carrier) (hu : IsUnit u) (hu₀ : IsTopologicallyNilpotent u)
    (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : S.carrier) {b : S.carrier} (hb : b ∈ S.plus) :
    normalizedSpectralNorm S u ρ (u * a * b) ≤ ρ * normalizedSpectralNorm S u ρ a := by
  have := normalizedSpectrum_nonempty S hn u hu hu₀ ρ hρ₀ hρ₁
  have hbd := (normalizedSpectralNorm_spec S u hu hu₀ ρ hρ₀ hρ₁).1 a
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [map_mul, map_mul, x.normalized]
  exact (mul_le_of_le_one_right (mul_nonneg hρ₀.le (apply_nonneg x.seminorm a))
    (x.le_one_on_plus _ hb)).trans (mul_le_mul_of_nonneg_left (le_csSup hbd ⟨x, rfl⟩) hρ₀.le)

private theorem pIteration_division_ratio {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (p : ℕ) (hp : p.Prime)
    (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (n : ℕ+)
    (nW : W.test.carrierˣ) (hnW : (nW : W.test.carrier) = (n : W.test.carrier)) :
    ∀ᶠ j : ℕ in Filter.atTop, ∃ b ∈ W.test.plus,
      ((pUnit F p hp ^ j) • W.pt).coord n =
        ((pUnit F p hp ^ j) • W.pt).coord 1 * (↑nW⁻¹ : W.test.carrier) * b := by
  let W₀ := W.toLocalTestOverX
  let x (j : ℕ) := (pUnit F p hp ^ j) • W.pt
  let f (k : ℕ+) (j : ℕ) := evalIdealLogFactor W₀ ((x j).coord k)
  have hf (k : ℕ+) : Filter.Tendsto (f k) Filter.atTop (nhds 1) :=
    evalIdealLogFactor_tendsto_one W₀ _ (fun j ↦ (x j).isTopologicallyNilpotent k)
      (pIteration_coord_tendsto p hp hp_w W₀ k)
  have hfactor (j : ℕ) (k : ℕ+) : evalIdealLog W₀ ((x j).coord k) = (x j).coord k * f k j :=
    evalIdealLog_eq_mul_factor W₀ _ ((x j).isTopologicallyNilpotent k)
  have hdiv (j : ℕ) : (nW : W.test.carrier) * ((x j).coord n * f n j) = (x j).coord 1 * f 1 j := by
    rw [hnW, ← hfactor j n, ← hfactor j 1]
    exact evalIdealLog_coord_div (W₀.scalarAct (pUnit F p hp ^ j)) n
  have hunit (j : ℕ) : IsUnit (f n j) := by
    have hl : IsUnit (evalIdealLog W₀ ((x j).coord 1)) := invertibleLogTest_scalarAct_isUnit W _
    have hu := (hfactor j 1 ▸ hl : IsUnit ((x j).coord 1 * f 1 j))
    rw [← hdiv] at hu
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)
  let v (j : ℕ) := (hunit j).unit⁻¹
  have hv : Filter.Tendsto (fun j ↦ (v j : W.test.carrier)) Filter.atTop (nhds 1) :=
    tendsto_reciprocal_of_tendsto_one W.test (f n) _ (hf n) fun j ↦ by
      rw [← (hunit j).unit_spec, Units.inv_mul]
  have hb : Filter.Tendsto (fun j ↦ f 1 j * (v j : W.test.carrier)) Filter.atTop (nhds 1) := by
    simpa only [one_mul] using (hf 1).mul hv
  filter_upwards [hb.eventually_mem (W.test.isOpen_plus.mem_nhds W.test.plus.one_mem)] with j hj
  refine ⟨_, hj, ?_⟩
  have hfinv : f n j * (v j : W.test.carrier) = 1 := by
    rw [← (hunit j).unit_spec, Units.mul_inv]
  calc
    (x j).coord n = ((nW : W.test.carrier) * ((x j).coord n * f n j)) *
        ((↑nW⁻¹ : W.test.carrier) * (v j : W.test.carrier)) := by
      symm
      calc
        _ = ((nW : W.test.carrier) * (↑nW⁻¹ : W.test.carrier)) *
            ((x j).coord n * (f n j * (v j : W.test.carrier))) := by ring
        _ = _ := by rw [Units.mul_inv, hfinv, one_mul, mul_one]
    _ = _ := by rw [hdiv]; ring

private theorem uniformly_lt_one_of_eventually_le (f : ℕ → ℝ) (hf : ∀ j, f j < 1)
    {r : ℝ} (hr : r < 1) (h : ∀ᶠ j in Filter.atTop, f j ≤ r) : ∃ s < 1, ∀ j, f j ≤ s := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  let s := insert r ((Finset.range N).image f)
  have hs : r ∈ s := Finset.mem_insert_self _ _
  refine ⟨s.max' ⟨r, hs⟩, (Finset.max'_lt_iff s ⟨r, hs⟩).mpr ?_, fun j ↦ ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hr
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact hf j
  · rcases le_or_gt N j with hNJ | hjN
    · exact (hN j hNJ).trans (s.le_max' r hs)
    · exact s.le_max' (f j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjN)))

end DivisionNormalization

/-- Paper: Complete IV.1.3.2, p. 384. Equations (IV.1.3.2.1) verify condition (b) of §IV.1.3.1
for the family `(W, [p]^j x)_{j ≥ 0}` after normalization by `h(x_j)`. -/
theorem pIteration_cond_b {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (n : ℕ+) :
    ∃ r < (1 : ℝ), ∀ j : ℕ,
      normalizedSpectralNorm W.test (((pUnit F p hp ^ j) • W.pt).coord 1) ρ
        (((pUnit F p hp ^ j) • W.pt).coord n) ≤ r := by
  let x (j : ℕ) := (pUnit F p hp ^ j) • W.pt
  let nW := Units.map W.toH.toMonoidHom (Units.mk0 (n : H) (Nat.cast_ne_zero.mpr n.ne_zero))
  have hnW : (nW : W.test.carrier) = (n : W.test.carrier) := map_natCast W.toH (n : ℕ)
  have hUnit := pIteration_h_isUnit p hp hp_w W
  obtain ⟨r, hr₀, hr₁⟩ := exists_between hρ₁
  refine uniformly_lt_one_of_eventually_le _ (fun j ↦ ?_) hr₁ ?_
  · exact normalizedNorm_topNil_lt_one W.test W.nontrivial (hUnit j).unit
      ((hUnit j).unit_spec.symm ▸ (x j).isTopologicallyNilpotent 1) ρ hρ₀ hρ₁
      ((x j).isTopologicallyNilpotent n)
  · have hl := (pIteration_normalized_unit_tendsto p hp hp_w W ρ hρ₀ hρ₁ nW⁻¹).const_mul ρ
    rw [mul_one] at hl
    filter_upwards [pIteration_division_ratio p hp hp_w W n nW hnW, hl.eventually_le_const hr₀]
      with j ⟨b, hb, he⟩ hj
    rw [he]
    exact (normalizedNorm_mul_plus_le W.test W.nontrivial _ (hUnit j) ((x j).isTopologicallyNilpotent 1)
      ρ hρ₀ hρ₁ _ hb).trans hj

/-- Paper: Complete IV.1.3.2, p. 384. The admissible family consisting of copies of `W` with
tower points `x_j = [p]^j x` (`j ≥ 0`). -/
@[expose] def pIterationFamily {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    AdmissibleFamily M ρ where
  hρ₀ := hρ₀
  hρ₁ := hρ₁
  member j := ⟨W.test, (pUnit F p hp ^ j) • W.pt⟩
  isUnit_h j := pIteration_h_isUnit p hp hp_w W j
  cond_a b hb := pIteration_cond_a p hp hp_w W ρ hρ₀ hρ₁ b hb
  cond_b n := pIteration_cond_b p hp hp_w W ρ hρ₀ hρ₁ n

section FixedPlace

private theorem localTest_seminorm_eq_one_of_valuation_eq_one
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) {u : W.test.carrier} {ρ : ℝ} (x : RankOneSpectrum W.test u ρ)
    {b : w.adicCompletion H} (hb : Valued.v b = 1) : x.seminorm (W.toK b) = 1 := by
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb
    exact zero_ne_one hb
  have hbi : Valued.v b⁻¹ = 1 := by rw [map_inv₀, hb, inv_one]
  have h₁ := x.le_one_on_plus _ (W.toK_map_plus b
    ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 H) H w).mpr hb.le))
  have h₂ := x.le_one_on_plus _ (W.toK_map_plus b⁻¹
    ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 H) H w).mpr hbi.le))
  have he : x.seminorm (W.toK b) * x.seminorm (W.toK b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb₀, map_one, map_one]
  exact h₁.antisymm (he ▸ mul_le_of_le_one_right (apply_nonneg x.seminorm (W.toK b)) h₂)

private theorem localTest_seminorm_eq_valuation_power
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)}
    (W : LocalTestOverX M w) {u : W.test.carrier} {ρ : ℝ} (x : RankOneSpectrum W.test u ρ) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ (b : 𝓞 H) (hb : b ≠ 0),
      x.seminorm (W.test.algebraMapB b) = d ^ (-(WithZero.unzero (w.intValuation_ne_zero b hb) : ℤ)) := by
  obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
  let e := algebraMap (𝓞 H) (w.adicCompletion H)
  have hval (b : 𝓞 H) : Valued.v (e b) = w.intValuation b :=
    (w.valuedAdicCompletion_eq_valuation (K := H) b).trans (w.valuation_of_algebraMap (K := H) b)
  let P := e π
  have hP : Valued.v P = WithZero.exp (-1 : ℤ) := (hval π).trans hπ
  have hP₀ : P ≠ 0 := fun h ↦ WithZero.exp_ne_zero (by rwa [h, map_zero, eq_comm] at hP)
  let d := x.seminorm (W.toK P)
  have hd₀ : 0 < d := lt_of_le_of_ne (apply_nonneg x.seminorm _) (by
    have hunit := ((isUnit_iff_ne_zero.mpr hP₀).map W.toK).map x.seminorm
    exact (isUnit_iff_ne_zero.mp hunit).symm)
  have hPnil : IsTopologicallyNilpotent P := Valued.tendsto_zero_pow_of_le_exp_neg_one hP.le
  have hdnil : Filter.Tendsto (fun n : ℕ ↦ d ^ n) Filter.atTop (nhds 0) := by
    have h := (x.continuous_seminorm.tendsto (0 : W.test.carrier)).comp (hPnil.map W.continuous_toK)
    rw [map_zero] at h
    exact h.congr fun n ↦ map_pow x.seminorm (W.toK P) n
  refine ⟨d, hd₀, ?_, fun b hb ↦ ?_⟩
  · simpa only [abs_of_pos hd₀] using tendsto_pow_atTop_nhds_zero_iff.mp hdnil
  let m := multiplicity w.asIdeal (Ideal.span {b})
  let a := (P ^ m)⁻¹ * e b
  have hpows : Valued.v (P ^ m) = w.intValuation b := by
    rw [map_pow, hP, w.intValuation_eq_exp_neg_multiplicity hb, ← WithZero.exp_nsmul]
    congr 1
    simp only [m, nsmul_eq_mul, mul_neg_one]
  have ha : Valued.v a = 1 := by
    dsimp only [a]
    rw [map_mul, map_inv₀, hpows, hval, inv_mul_cancel₀ (w.intValuation_ne_zero b hb)]
  have hsplit : e b = P ^ m * a := by
    rw [show a = (P ^ m)⁻¹ * e b from rfl, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hP₀), one_mul]
  have hexp : (WithZero.unzero (w.intValuation_ne_zero b hb) : ℤ) = -(m : ℤ) :=
    (WithZero.toAdd_unzero_eq_iff _ _).2 (w.intValuation_eq_exp_neg_multiplicity hb)
  rw [← W.toK_comp_algebraMapB, RingHom.comp_apply]
  have heval : x.seminorm (W.toK (e b)) = d ^ m := by
    rw [hsplit, map_mul, map_pow, map_mul, map_pow, localTest_seminorm_eq_one_of_valuation_eq_one W x ha,
      mul_one]
  simpa only [hexp, neg_neg, zpow_natCast] using heval

end FixedPlace

/-- The `[p]^j`-iteration family lies in the fixed-place case of §IV.1.3.1 at `w`. -/
theorem pIterationFamily_isFixedPlace {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    IsFixedPlaceFamily (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁) w :=
  fun _ x ↦ localTest_seminorm_eq_valuation_power W.toLocalTestOverX x

section ConstantBounds

/-- The normalized norms of a constant are bounded over the iteration family. -/
private theorem pIteration_constH_bound {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {w : HeightOneSpectrum (𝓞 H)} (p : ℕ) (hp : p.Prime)
    (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (ρ : ℝ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : H) :
    ∃ C : ℝ, ∀ j : ℕ, (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁).memberNorm j (W.toH a) ≤ C := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact (boundedProduct_subring_axioms _).2.1
  · let aW := Units.map W.toH.toMonoidHom (Units.mk0 a ha)
    have h := Metric.isBounded_range_of_tendsto _ (pIteration_normalized_unit_tendsto p hp hp_w W ρ hρ₀ hρ₁ aW)
    obtain ⟨C, hC⟩ := (isBounded_iff_bddBelow_bddAbove.mp h).2
    exact ⟨C, fun j ↦ hC (Set.mem_range_self j)⟩

end ConstantBounds

/-- Paper: Complete IV.1.3.2, p. 384 ("Indeed `H` maps into `R`, since each nonzero constant is
invertible on every member with bounded inverse in the family"). Every constant `a ∈ H` defines a
norm-bounded tuple in `P` lying in the family test ring `R`. -/
theorem pIteration_constH_mem {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : H) :
    ∃ hbd : (∃ C : ℝ, ∀ j : ℕ,
        (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁).memberNorm j (W.toH a) ≤ C),
      (⟨fun _ ↦ W.toH a, hbd⟩ : BoundedProduct (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁)) ∈
        familyTestSubring (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁) := by
  let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
  let hbd := pIteration_constH_bound p hp hp_w W ρ hρ₀ hρ₁ a
  let f : BoundedProduct Fam := ⟨fun _ ↦ W.toH a, hbd⟩
  let Q := Ideal.Quotient.mk (vanishingIdeal Fam)
  let ι := familyBoundaryMap Fam
  let e := algebraMap H (HorizontalField H)
  let i := algebraMap (𝓞 H) H
  refine ⟨hbd, ?_⟩
  change Q f ∈ ι.range
  refine ⟨e a, ?_⟩
  obtain ⟨b, s, hs, hfrac⟩ := IsFractionRing.div_surjective (𝓞 H) a
  have hs₀ : i s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have hmul : a * i s = i b := (eq_div_iff hs₀).mp hfrac.symm
  have hu : IsUnit (ι (e (i s))) := ((isUnit_iff_ne_zero.mpr hs₀).map e).map ι
  have hconst (d : 𝓞 H) : ι (e (i d)) = Q (BoundedProduct.algebraMapB Fam d) :=
    (familyBoundaryMap_spec Fam).2.1 d
  have hf : BoundedProduct.algebraMapB Fam b = f * BoundedProduct.algebraMapB Fam s := by
    apply Subtype.ext
    funext j
    have hd (d : 𝓞 H) : W.test.algebraMapB d = W.toH (i d) :=
      (RingHom.congr_fun W.toLocalTestOverX.toH_comp_algebraMapB d).symm
    change W.test.algebraMapB b = W.toH a * W.test.algebraMapB s
    rw [hd, hd, ← map_mul, hmul]
  apply hu.mul_left_injective
  calc
    ι (e a) * ι (e (i s)) = ι (e (i b)) := by rw [← map_mul, ← map_mul, hmul]
    _ = Q (BoundedProduct.algebraMapB Fam b) := hconst b
    _ = Q f * ι (e (i s)) := by rw [hf, map_mul, hconst]

/-- Paper: Complete IV.1.3.2, p. 384. The canonical ring homomorphism `H →+* R` sending each
constant `a ∈ H` to the constant sequence `(W.toH a)_{j ≥ 0}` in `FamilyTestRing`. -/
@[expose] def pIterationFromH {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    H →+* FamilyTestRing (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁) where
  toFun a :=
    ⟨⟨fun _ ↦ W.toH a, (pIteration_constH_mem M w p hp hp_w W ρ hρ₀ hρ₁ a).1⟩,
      (pIteration_constH_mem M w p hp hp_w W ρ hρ₀ hρ₁ a).2⟩
  map_one' := Subtype.ext (Subtype.ext (funext fun _ ↦ map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (funext fun _ ↦ map_mul _ _ _))
  map_zero' := Subtype.ext (Subtype.ext (funext fun _ ↦ map_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (funext fun _ ↦ map_add _ _ _))

/-- The boundary map `R → H((h))` sends `pIterationFromH a` to the constant Laurent series `a`. -/
theorem pIterationFromH_boundary {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : H) :
    (familyTestToHorizontal (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁)).toRingHom
        (pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁ a) =
      algebraMap H (HorizontalField H) a := by
  let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
  let π := familyTestToHorizontal Fam
  let πr : FamilyTestRing Fam →+* HorizontalField H := π.toRingHom
  let i := pIterationFromH M w p hp hp_w W ρ hρ₀ hρ₁
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := 𝓞 H) (f1 := πr.comp i)
    (f2 := algebraMap H (HorizontalField H)) fun b ↦ ?_) a
  have h : i (algebraMap (𝓞 H) H b) = (familyTest Fam).algebraMapB b := by
    apply Subtype.ext
    apply Subtype.ext
    exact funext fun _ ↦ RingHom.congr_fun W.toLocalTestOverX.toH_comp_algebraMapB b
  rw [RingHom.comp_apply, h]
  exact RingHom.congr_fun π.commutes b

section ScalarComparison

open Filter

variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {ρ : ℝ}

/-- A positive real power of a nonarchimedean seminorm can normalize a different parameter. -/
private theorem rescale_rankOne {B : Type u} [CommRing B] {S : UniformTateTest B}
    {u v : S.carrier} (x : RankOneSpectrum S v ρ) {t : ℝ} (ht : 0 < t)
    (hu : x.seminorm u ^ t = ρ) :
    ∃ y : RankOneSpectrum S u ρ, ∀ b, y.seminorm b = x.seminorm b ^ t := by
  have hn (b : S.carrier) := apply_nonneg x.seminorm b
  let f : MulRingSeminorm S.carrier :=
    { toFun b := x.seminorm b ^ t
      map_zero' := by rw [map_zero, Real.zero_rpow ht.ne']
      map_one' := by rw [map_one, Real.one_rpow]
      map_mul' b d := by rw [map_mul, Real.mul_rpow (hn b) (hn d)]
      neg' b := by rw [map_neg_eq_map]
      add_le' b d := by
        refine (Real.rpow_le_rpow (hn _) (x.isNonarchimedean b d) ht.le).trans ?_
        rcases le_total (x.seminorm b) (x.seminorm d) with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (hn _) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (hn _) _) }
  exact ⟨⟨f, x.continuous_seminorm.rpow_const (fun _ ↦ Or.inr ht.le),
    fun b hb ↦ Real.rpow_le_one (hn b) (x.le_one_on_plus b hb) ht.le, hu⟩, fun _ ↦ rfl⟩

/-- The filter on pairs of an index and a normalized point makes the limit uniform in the point. -/
private theorem uniform_seminorm_unit {B : Type u} [CommRing B] (S : UniformTateTest B)
    (v : ℕ → S.carrier) (hv : ∀ j, IsUnit (v j)) (hnil : ∀ j, IsTopologicallyNilpotent (v j))
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (a : S.carrierˣ)
    (ha : ∀ b : S.carrierˣ,
      Tendsto (fun j ↦ normalizedSpectralNorm S (v j) ρ b) atTop (nhds 1)) :
    Tendsto (fun z : Σ j, RankOneSpectrum S (v j) ρ ↦ z.2.seminorm a)
      (comap Sigma.fst atTop) (nhds 1) := by
  let Z := Σ j, RankOneSpectrum S (v j) ρ
  have hj : Tendsto (fun z : Z ↦ z.1) (comap Sigma.fst atTop) atTop := tendsto_comap
  have hle (z : Z) (b : S.carrierˣ) :
      z.2.seminorm b ≤ normalizedSpectralNorm S (v z.1) ρ b :=
    le_csSup ((normalizedSpectralNorm_spec S _ (hv z.1) (hnil z.1) ρ hρ₀ hρ₁).1 b) ⟨z.2, rfl⟩
  have hi := ((ha a⁻¹).comp hj).inv₀ one_ne_zero
  rw [inv_one] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hi ((ha a).comp hj) (fun z ↦ ?_)
    (fun z ↦ hle z a)
  have he : z.2.seminorm a * z.2.seminorm (↑a⁻¹ : S.carrier) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hpos : 0 < z.2.seminorm (↑a⁻¹ : S.carrier) :=
    lt_of_le_of_ne' (apply_nonneg _ _) (right_ne_zero_of_mul_eq_one he)
  calc
    _ = 1 / normalizedSpectralNorm S (v z.1) ρ (↑a⁻¹ : S.carrier) := (one_div _).symm
    _ ≤ 1 / z.2.seminorm (↑a⁻¹ : S.carrier) := one_div_le_one_div_of_le hpos (hle z a⁻¹)
    _ = z.2.seminorm a := div_eq_of_eq_mul hpos.ne' he.symm

/-- At points normalized by `v`, suppose the value of `u` tends uniformly to `ρ`.
The exponent `log ρ / log |u|` tends to one, so raising `D` to this power eventually
gives a bound above `C` at every point. -/
private theorem normalized_compare {B : Type u} [CommRing B] (S : UniformTateTest B)
    (u v : ℕ → S.carrier) (hu : ∀ j, IsUnit (u j)) (hnil : ∀ j, IsTopologicallyNilpotent (u j))
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlim : Tendsto (fun z : Σ j, RankOneSpectrum S (v j) ρ ↦ z.2.seminorm (u z.1))
      (comap Sigma.fst atTop) (nhds ρ))
    (C D : ℝ) (hC : 0 < C) (hD : C < D) :
    ∀ᶠ j in atTop, ∀ b, normalizedSpectralNorm S (u j) ρ b ≤ C →
      normalizedSpectralNorm S (v j) ρ b ≤ D := by
  let Z := Σ j, RankOneSpectrum S (v j) ρ
  let L : Filter Z := comap Sigma.fst atTop
  let r (z : Z) := z.2.seminorm (u z.1)
  let t (z : Z) := Real.log ρ / Real.log (r z)
  have ht : Tendsto t L (nhds 1) := by
    have h := (Real.log_neg hρ₀ hρ₁).ne
    simpa only [div_self h, Pi.div_def, t, r] using
      (tendsto_const_nhds (x := Real.log ρ)).div (hlim.log hρ₀.ne') h
  have hd := hC.trans hD
  have hpow : Tendsto (fun z ↦ D ^ t z) L (nhds D) := by
    simpa only [Real.rpow_one, Function.comp_def] using
      ((Real.continuous_const_rpow hd.ne').tendsto 1).comp ht
  have hall : ∀ᶠ z in L, 0 < t z ∧ C < D ^ t z ∧ 0 < r z ∧ Real.log (r z) < 0 :=
    (ht.eventually_const_lt zero_lt_one).and ((hpow.eventually_const_lt hD).and
      ((hlim.eventually_const_lt hρ₀).and
        ((hlim.log hρ₀.ne').eventually_lt_const (Real.log_neg hρ₀ hρ₁))))
  filter_upwards [eventually_comap.mp hall] with j hj b hb
  refine Real.sSup_le ?_ hd.le
  rintro _ ⟨x, rfl⟩
  let z : Z := ⟨j, x⟩
  obtain ⟨htz, hz, hr, hlog⟩ := hj z rfl
  have he : x.seminorm (u j) ^ t z = ρ := by
    change r z ^ (Real.log ρ / Real.log (r z)) = ρ
    rw [Real.rpow_def_of_pos hr, mul_div_cancel₀ _ hlog.ne, Real.exp_log hρ₀]
  obtain ⟨y, hy⟩ := rescale_rankOne x htz he
  apply (Real.rpow_le_rpow_iff (apply_nonneg x.seminorm b) hd.le htz).mp
  rw [← hy]
  exact (le_csSup ((normalizedSpectralNorm_spec S _ (hu j) (hnil j) ρ hρ₀ hρ₁).1 b)
    ⟨y, rfl⟩).trans (hb.trans hz.le)

/-- Every positive bound for the first sequence transfers to the second on a tail,
with arbitrarily small slack. -/
private def TransfersBounds (f g : ℕ → ℝ) : Prop :=
  ∀ C D : ℝ, 0 < C → C < D → ∀ᶠ j in atTop, f j ≤ C → g j ≤ D

private theorem TransfersBounds.bounded {f g : ℕ → ℝ} (h : TransfersBounds f g)
    (hf : ∃ C, ∀ j, f j ≤ C) : ∃ D, ∀ j, g j ≤ D := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := exists_gt (max C 1)
  have he : ∀ᶠ j in atTop, g j ≤ D :=
    (h _ _ (zero_lt_one.trans_le (le_max_right _ _)) hD).mono fun j hj ↦
      hj ((hC j).trans (le_max_left _ _))
  obtain ⟨E, hE⟩ := (isBoundedUnder_of_eventually_le he).bddAbove_range
  exact ⟨E, fun j ↦ hE ⟨j, rfl⟩⟩

private theorem TransfersBounds.vanishes {f g : ℕ → ℝ} (h : TransfersBounds f g)
    (hf : Tendsto f cofinite (nhds 0)) (hg : ∀ j, 0 ≤ g j) : Tendsto g cofinite (nhds 0) := by
  rw [Nat.cofinite_eq_atTop] at hf ⊢
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun j ↦ hb.trans_le (hg j), ?_⟩
  intro ε hε
  obtain ⟨D, hD, hDε⟩ := exists_between hε
  obtain ⟨C, hC, hCD⟩ := exists_between hD
  filter_upwards [hf.eventually_lt_const hC, h C D hC hCD] with j hj h'
  exact (h' hj.le).trans_lt hDε

private theorem scalar_member_nonneg (A : AdmissibleFamily M ρ) (j : ℕ)
    (b : (A.member j).test.carrier) : 0 ≤ A.memberNorm j b :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact apply_nonneg x.seminorm _)

private theorem scalar_member_zero (A : AdmissibleFamily M ρ) (j : ℕ) : A.memberNorm j 0 = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact (map_zero x.seminorm).le) le_rfl)
    (scalar_member_nonneg A j 0)

private theorem scalar_product_nonneg (A : AdmissibleFamily M ρ) (f : BoundedProduct A) :
    0 ≤ BoundedProduct.norm A f :=
  Real.sSup_nonneg (by rintro _ ⟨j, rfl⟩; exact scalar_member_nonneg A j _)

/-- Discarding a finite prefix does not affect the class of a bounded tuple. -/
private theorem scalar_quotient_le (A : AdmissibleFamily M ρ) (f : BoundedProduct A)
    {D : ℝ} (hD : 0 ≤ D) (hf : ∀ᶠ j in atTop, A.memberNorm j (f.val j) ≤ D) :
    quotientNorm A (Ideal.Quotient.mk (vanishingIdeal A) f) ≤ D := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp hf
  let v : ∀ j : ℕ, (A.member j).test.carrier := fun j ↦ if k ≤ j then f.val j else 0
  have hv (j : ℕ) : A.memberNorm j (v j) ≤ D := by
    dsimp only [v]
    split
    · exact hk j (by assumption)
    · rwa [scalar_member_zero]
  let g : BoundedProduct A := ⟨v, ⟨D, hv⟩⟩
  have hg : Ideal.Quotient.mk (vanishingIdeal A) g = Ideal.Quotient.mk (vanishingIdeal A) f := by
    apply Ideal.Quotient.eq.mpr
    have he : ∀ᶠ j in cofinite, A.memberNorm j ((g - f).val j) = 0 := by
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop k] with j hj
      change A.memberNorm j ((if k ≤ j then f.val j else 0) - f.val j) = 0
      rw [ite_eq_left hj, sub_self, scalar_member_zero]
    exact tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm)
  rw [quotientNorm]
  refine le_trans (b := BoundedProduct.norm A g) (csInf_le ?_ ⟨g, hg, rfl⟩) ?_
  · exact ⟨0, by rintro _ ⟨x, _, rfl⟩; exact scalar_product_nonneg A x⟩
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hv j)

/-- Apply the bound transfer to each representative, then take the infimum. -/
private theorem scalar_quotient_contracts {A B : AdmissibleFamily M ρ}
    (e : BoundedProduct A ≃+* BoundedProduct B)
    (E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B))
    (hE : ∀ v, E (Ideal.Quotient.mk (vanishingIdeal A) v) = Ideal.Quotient.mk (vanishingIdeal B) (e v))
    (he : ∀ v : BoundedProduct A, TransfersBounds (fun j ↦ A.memberNorm j (v.val j))
      (fun j ↦ B.memberNorm j ((e v).val j))) (x : BoundedProduct A ⧸ vanishingIdeal A) :
    quotientNorm B (E x) ≤ quotientNorm A x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
  conv_rhs => rw [quotientNorm]
  refine le_csInf ⟨_, f, hf, rfl⟩ ?_
  rintro _ ⟨v, rfl, rfl⟩
  rw [hE]
  apply le_of_forall_gt_imp_ge_of_dense
  intro D hD
  obtain ⟨C, hC, hCD⟩ := exists_between hD
  have hc := (scalar_product_nonneg A v).trans_lt hC
  apply scalar_quotient_le B (e v) (hc.trans hCD).le
  obtain ⟨r, hr⟩ := v.property
  filter_upwards [he v C D hc hCD] with j hj
  apply hj
  refine le_trans ?_ hC.le
  exact le_csSup ⟨r, by rintro _ ⟨i, rfl⟩; exact hr i⟩ ⟨j, rfl⟩

private theorem scalar_quotient_equiv {A B : AdmissibleFamily M ρ}
    (e : BoundedProduct A ≃+* BoundedProduct B)
    (he : ∀ v : BoundedProduct A, TransfersBounds (fun j ↦ A.memberNorm j (v.val j))
      (fun j ↦ B.memberNorm j ((e v).val j)))
    (hi : ∀ v : BoundedProduct B, TransfersBounds (fun j ↦ B.memberNorm j (v.val j))
      (fun j ↦ A.memberNorm j ((e.symm v).val j))) :
    ∃ E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B),
      (∀ v, E (Ideal.Quotient.mk (vanishingIdeal A) v) = Ideal.Quotient.mk (vanishingIdeal B) (e v)) ∧
      ∀ x, quotientNorm B (E x) = quotientNorm A x := by
  have hI : vanishingIdeal B = (vanishingIdeal A).map (e : BoundedProduct A →+* BoundedProduct B) := by
    rw [Ideal.map_comap_of_equiv]
    ext v
    change v ∈ vanishingIdeal B ↔ e.symm v ∈ vanishingIdeal A
    refine ⟨fun h ↦ (hi v).vanishes h (fun j ↦ scalar_member_nonneg A j _), fun h ↦ ?_⟩
    have h' := he (e.symm v)
    rw [RingEquiv.apply_symm_apply] at h'
    exact h'.vanishes h (fun j ↦ scalar_member_nonneg B j _)
  let E := Ideal.quotientEquiv _ _ e hI
  refine ⟨E, Ideal.quotientEquiv_mk _ _ e hI, fun x ↦ le_antisymm
    (scalar_quotient_contracts e E (Ideal.quotientEquiv_mk _ _ e hI) he x) ?_⟩
  have h := scalar_quotient_contracts e.symm E.symm (Ideal.quotientEquiv_symm_mk _ _ e hI) hi (E x)
  rwa [RingEquiv.symm_apply_apply] at h

private theorem eventually_seminorm_eq_one {B : Type u} [CommRing B]
    (S : UniformTateTest B) (f : ℕ → S.carrier) (hf : Filter.Tendsto f Filter.atTop (nhds 1)) :
    ∀ᶠ j in Filter.atTop, ∀ (u : S.carrier) (r : ℝ) (x : RankOneSpectrum S u r), x.seminorm (f j) = 1 := by
  obtain ⟨π, hπ⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := S.carrier)
  let v := hπ.isUnit.unit
  have hv : (v : S.carrier) = π := hπ.isUnit.unit_spec
  have hlim : Filter.Tendsto (fun j ↦ (↑v⁻¹ : S.carrier) * (f j - 1)) Filter.atTop (nhds 0) := by
    simpa only [sub_self, mul_zero] using (hf.sub_const (1 : S.carrier)).const_mul (↑v⁻¹ : S.carrier)
  filter_upwards [hlim.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with j hj u r x
  let z := (↑v⁻¹ : S.carrier) * (f j - 1)
  have hz : z * π = f j - 1 := by
    dsimp only [z]
    rw [← hv, mul_right_comm, Units.inv_mul, one_mul]
  have hnil : IsTopologicallyNilpotent (f j - 1) := hz ▸
    (Huber.mem_powerBoundedSubring.mp (S.le_powerBounded hj)).isTopologicallyNilpotent_mul
      hπ.isTopologicallyNilpotent
  have ht := (x.continuous_seminorm.tendsto (0 : S.carrier)).comp hnil
  rw [map_zero] at ht
  have hlt : x.seminorm (f j - 1) < 1 := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ x.seminorm (f j - 1) ^ n) Filter.atTop (nhds 0) :=
      ht.congr fun n ↦ map_pow x.seminorm (f j - 1) n
    simpa only [abs_of_nonneg (apply_nonneg x.seminorm _)] using tendsto_pow_atTop_nhds_zero_iff.mp hpow
  have hs : x.seminorm (f j - 1) ≠ x.seminorm 1 := by rw [map_one]; exact hlt.ne
  have he := x.isNonarchimedean.add_eq_max_of_ne (map_neg_eq_map x.seminorm) hs
  rwa [sub_add_cancel, map_one, max_eq_right hlt.le] at he

/-- On a tail, the factor `1 + o(1)` in (IV.1.3.2.1) has seminorm one at every point. -/
private theorem iterated_coord_seminorm {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) :
    ∀ᶠ j in atTop, ∀ (u : W.test.carrier) (r : ℝ) (x : RankOneSpectrum W.test u r),
      x.seminorm (((pUnit F p hp ^ j) • W.pt).coord 1) =
        x.seminorm ((p : W.test.carrier) ^ j * evalIdealLog W.toLocalTestOverX (W.pt.coord 1)) := by
  let pW := Units.map W.toH.toMonoidHom (Units.mk0 (p : H) (Nat.cast_ne_zero.mpr hp.ne_zero))
  let U (j : ℕ) := pW ^ j * W.isUnit_log_h.unit
  let b (j : ℕ) := ((pUnit F p hp ^ j) • W.pt).coord 1
  let f (j : ℕ) := b j * (↑(U j)⁻¹ : W.test.carrier)
  have hf : Tendsto f atTop (nhds 1) := pIteration_h_asymptotic p hp hp_w W
  filter_upwards [eventually_seminorm_eq_one W.test f hf] with j hj u r x
  have he : b j = f j * (U j : W.test.carrier) := by
    simp only [f, mul_assoc, Units.inv_mul, mul_one]
  exact (congrArg x.seminorm he).trans (by
    rw [map_mul, hj _ _ x, one_mul]
    exact congrArg x.seminorm (pIteration_units_apply p hp W j))

private theorem scalar_iterated_coord_seminorm {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (a : Fˣ) :
    ∀ᶠ j in atTop, ∀ (u : W.test.carrier) (r : ℝ) (x : RankOneSpectrum W.test u r),
      x.seminorm (((pUnit F p hp ^ j) • (a • W.pt)).coord 1) =
        x.seminorm (W.toH (algebraMap F H (a : F))) *
          x.seminorm (((pUnit F p hp ^ j) • W.pt).coord 1) := by
  filter_upwards [iterated_coord_seminorm p hp hp_w W,
    iterated_coord_seminorm p hp hp_w (W.scalarAct a)] with j hj hjA u r x
  refine (hjA u r x).trans ?_
  rw [hj, ← map_mul]
  apply congrArg x.seminorm
  change (p : W.test.carrier) ^ j * evalIdealLog W.toLocalTestOverX ((a • W.pt).coord 1) = _
  rw [evalIdealLog_coord_scalar, mul_left_comm]

private theorem scalar_transfers_bounds {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (a : Fˣ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (f : ℕ → W.test.carrier) :
    TransfersBounds
      (fun j ↦ normalizedSpectralNorm W.test (((pUnit F p hp ^ j) • (a • W.pt)).coord 1) ρ (f j))
      (fun j ↦ normalizedSpectralNorm W.test (((pUnit F p hp ^ j) • W.pt).coord 1) ρ (f j)) := by
  let v (j : ℕ) := ((pUnit F p hp ^ j) • W.pt).coord 1
  let u (j : ℕ) := ((pUnit F p hp ^ j) • (a • W.pt)).coord 1
  have ha := (a.isUnit.map (algebraMap F H)).map W.toH
  have ht := uniform_seminorm_unit W.test v (pIteration_h_isUnit p hp hp_w W)
    (fun j ↦ ((pUnit F p hp ^ j) • W.pt).isTopologicallyNilpotent 1) hρ₀ hρ₁ ha.unit
    (pIteration_normalized_unit_tendsto p hp hp_w W ρ hρ₀ hρ₁)
  have hlim : Tendsto (fun z : Σ j, RankOneSpectrum W.test (v j) ρ ↦ z.2.seminorm (u z.1))
      (comap Sigma.fst atTop) (nhds ρ) := by
    have h := ht.mul_const ρ
    rw [one_mul] at h
    refine h.congr' (eventually_comap.mpr ?_)
    filter_upwards [scalar_iterated_coord_seminorm p hp hp_w W a] with j hj z hz
    subst j
    rw [IsUnit.unit_spec]
    exact ((hj _ _ z.2).trans (congrArg (_ * ·) z.2.normalized)).symm
  intro C D hC hD
  filter_upwards [normalized_compare W.test u v (pIteration_h_isUnit p hp hp_w (W.scalarAct a))
    (fun j ↦ ((pUnit F p hp ^ j) • (a • W.pt)).isTopologicallyNilpotent 1)
    hρ₀ hρ₁ hlim C D hC hD] with j hj using hj (f j)

/-- The logarithm has order one and the scalar action multiplies it by a nonzero
constant. Comparing with its integer powers reduces order preservation to preservation
of the power series subring. -/
private theorem horizontalAction_valuation_le (c : CoherentGenerators g) (a : Fˣ)
    (f : HorizontalField H) :
    Valued.v (HorizontalField.toLaurentSeries H (horizontalActionEquiv c a f)) ≤
      Valued.v (HorizontalField.toLaurentSeries H f) := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  let v := (Valued.v (R := LaurentSeries H)).comap (HorizontalField.toLaurentSeries H).toRingHom
  let t := HorizontalField.ofPowerSeries H (idealLog c)
  let k := (HorizontalField.toLaurentSeries H f).order
  have ht : v t = WithZero.exp (-1) := by
    have hlin : PowerSeries.coeff 1 (idealLog c) ≠ 0 := by rw [idealLog_linear]; exact one_ne_zero
    have hn : idealLog c ≠ 0 := fun h ↦ hlin (by rw [h, map_zero])
    change Valued.v (HorizontalField.toLaurentSeries H (HorizontalField.ofPowerSeries H _)) = _
    rw [HorizontalField.toLaurentSeries_ofPowerSeries, TauCeti.LaurentSeries.valuation_coe hn,
      PowerSeries.order_eq_one_iff.mpr ⟨hlin, idealLog_constantCoeff c⟩, ENat.toNat_one, Nat.cast_one]
  have ha : v (horizontalActionEquiv c a t) = v t := by
    have hu : IsUnit (PowerSeries.C (algebraMap F H (a : F))) :=
      (a.isUnit.map (algebraMap F H)).map PowerSeries.C
    have hc : v (algebraMap H (HorizontalField H) (algebraMap F H (a : F))) = 1 := by
      rw [HorizontalField.algebraMap_eq]
      exact TauCeti.LaurentSeries.valuation_coe_of_isUnit hu
    dsimp only [t]
    rw [horizontalActionEquiv_log, Algebra.smul_def, map_mul, hc, one_mul]
  have hv : v (t ^ k) = v f := by
    have h := TauCeti.LaurentSeries.valuation_eq_exp_neg_order
      ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr hf)
    rw [map_zpow₀, ht, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]
    exact h.symm
  have hmem (y : HorizontalField H) : y ∈ (horizontalTest H).plus ↔ v y ≤ 1 :=
    (HorizontalField.mem_powerSeriesSubring_iff H y).trans
      (LaurentSeries.val_le_one_iff_eq_coe H _).symm
  have hpos := v.pos_iff.mpr hf
  have h : v (horizontalActionEquiv c a (f / t ^ k)) ≤ 1 := by
    apply (hmem _).mp
    apply horizontalActionEquiv_mem_plus c a
    rw [hmem, Valuation.map_div, hv, div_le_one₀ hpos]
  rw [map_div₀, map_zpow₀, Valuation.map_div, map_zpow₀, ha, ← map_zpow₀, hv, div_le_one₀ hpos] at h
  exact h

private theorem horizontalNorm_scalar (c : CoherentGenerators g) (a : Fˣ) (f : HorizontalField H) :
    horizontalNorm H ρ (horizontalActionEquiv c a f) = horizontalNorm H ρ f := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  have ha := (map_ne_zero_iff _ (horizontalActionEquiv c a).injective).mpr hf
  have hi := horizontalAction_valuation_le c a⁻¹ (horizontalActionEquiv c a f)
  rw [← AlgEquiv.trans_apply, ← horizontalActionEquiv_mul, mul_inv_cancel, horizontalActionEquiv_one] at hi
  have h := le_antisymm (horizontalAction_valuation_le c a f) hi
  rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order
        ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr ha),
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order
        ((map_ne_zero_iff _ (HorizontalField.toLaurentSeries H).injective).mpr hf),
      WithZero.exp_inj, neg_inj] at h
  rw [horizontalNorm, horizontalNorm, ite_eq_right ha, ite_eq_right hf, h]

/-- Act on the family point before projecting, so the translated coordinates
and their horizontal boundary come from the same element of the family ring. -/
private theorem scalar_boundary_generator (Fam : AdmissibleFamily M ρ) (a : Fˣ) :
    ∃ f : BoundedProduct Fam,
      (∀ j, f.val j = (a • (Fam.member j).pt).coord 1) ∧
      familyBoundaryMap Fam (horizontalActionEquiv c a (HorizontalField.ofPowerSeries H PowerSeries.X)) =
        Ideal.Quotient.mk (vanishingIdeal Fam) f := by
  let x : PuncturedTowerPoint M.action (familyTest Fam) := (familyTestObj Fam).pt
  let y : PuncturedTowerPoint M.action (familyTest Fam) := a • x
  let z : FamilyTestRing Fam := y.coord 1
  have hp (j : ℕ) : y.map (familyTestProj Fam j) = a • (Fam.member j).pt := by
    exact (scalarAct_map M (familyTestProj Fam j) a x).trans
      (congrArg (a • ·) ((familyTestObj_spec Fam).1 j))
  have hb : y.map (familyTestToHorizontal Fam) = (horizontalPoint M).map (horizontalActionHom c a) := by
    exact (scalarAct_map M (familyTestToHorizontal Fam) a x).trans
      ((congrArg (a • ·) (familyTestObj_spec Fam).2).trans (horizontalPoint_equivariant M a).symm)
  refine ⟨z.val, fun j ↦ ?_, ?_⟩
  · exact congrArg (fun t ↦ t.coord 1) (hp j)
  · have he := congrArg (fun t ↦ t.coord 1) hb
    rw [PuncturedTowerPoint.map_coord, PuncturedTowerPoint.map_coord, horizontalPoint_coord,
      horizontalCoordSeries_one, horizontalActionHom_toRingHom] at he
    exact (congrArg (familyBoundaryMap Fam) he.symm).trans ((familyTestToHorizontal_spec Fam).1 z)

/-- Transport the boundary embedding across the quotient isometry and invoke its
uniqueness on the parameter and integral constants. -/
private theorem scalar_boundary_compat {A B : AdmissibleFamily M ρ} (a : Fˣ)
    (E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B))
    (hn : ∀ x, quotientNorm B (E x) = quotientNorm A x)
    (hu : E (Ideal.Quotient.mk (vanishingIdeal A) (BoundedProduct.u A)) =
      familyBoundaryMap B (horizontalActionEquiv c a (HorizontalField.ofPowerSeries H PowerSeries.X)))
    (hb : ∀ b : 𝓞 H, E (Ideal.Quotient.mk (vanishingIdeal A) (BoundedProduct.algebraMapB A b)) =
      Ideal.Quotient.mk (vanishingIdeal B) (BoundedProduct.algebraMapB B b)) (f : HorizontalField H) :
    E (familyBoundaryMap A f) = familyBoundaryMap B (horizontalActionEquiv c a f) := by
  let α := horizontalActionEquiv c a
  let φ := E.symm.toRingHom.comp ((familyBoundaryMap B).comp α.toRingHom)
  have hφ (z : HorizontalField H) : E (φ z) = familyBoundaryMap B (α z) :=
    E.apply_symm_apply _
  have he : familyBoundaryMap A = φ := by
    obtain ⟨huA, hbA, hnA, _⟩ := familyBoundaryMap_spec A
    refine (existsUnique_familyBoundaryMap A).unique ⟨huA, hbA, hnA⟩ ?_
    refine ⟨E.injective ((hφ _).trans hu.symm), fun b ↦ E.injective ?_, fun z ↦ ?_⟩
    · rw [hφ, α.commutes, (familyBoundaryMap_spec B).2.1, hb]
    · rw [← hn, hφ, (familyBoundaryMap_spec B).2.2.1, horizontalNorm_scalar]
  rw [he]
  exact hφ f

private theorem familyHom_unique_of_member_eq {A B : AdmissibleFamily M ρ} (Φ Ψ : FamilyHom A B)
    (hm : Φ.memberHom = Ψ.memberHom) (hb : Φ.boundaryMap = Ψ.boundaryMap) : Φ = Ψ := by
  have hr : Φ.toRingHom = Ψ.toRingHom := by
    ext z
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact (Φ.proj_comm j z).trans ((congrArg (fun h ↦ (h j).toRingHom
      ((familyTestProj A j).toRingHom z)) hm).trans (Ψ.proj_comm j z).symm)
  cases Φ
  cases Ψ
  cases hm
  cases hb
  cases hr
  rfl

/-- Restrict the product equivalence to the inverse images of the two boundary fields. -/
private theorem scalar_familyHom_of_quotient_comparison {w : HeightOneSpectrum (𝓞 H)}
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal) (W : InvertibleLogTest M w) (a : Fˣ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    let A := pIterationFamily M w p hp hp_w (W.scalarAct a) ρ hρ₀ hρ₁
    let B := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
    ∀ (e : BoundedProduct A ≃+* BoundedProduct B)
      (E : (BoundedProduct A ⧸ vanishingIdeal A) ≃+* (BoundedProduct B ⧸ vanishingIdeal B)),
      (∀ v, E (Ideal.Quotient.mk (vanishingIdeal A) v) = Ideal.Quotient.mk (vanishingIdeal B) (e v)) →
      (∀ z, E (familyBoundaryMap A z) = familyBoundaryMap B (horizontalActionEquiv c a z)) →
      (∀ v j, (e v).val j = v.val j) →
      ∃! Φ : FamilyHom A B, (∀ j : ℕ, Φ.memberHom j = 𝟙 W.test) ∧
        Φ.boundaryMap = (horizontalActionEquiv c a).toRingHom ∧ Function.Bijective Φ.toRingHom := by
  intro A B e E hE hbd he
  let iA := familyBoundaryMap A
  let iB := familyBoundaryMap B
  let qA := Ideal.Quotient.mk (vanishingIdeal A)
  let qB := Ideal.Quotient.mk (vanishingIdeal B)
  let α := horizontalActionEquiv c a
  have hmem (v : BoundedProduct A) : e v ∈ familyTestSubring B ↔ v ∈ familyTestSubring A := by
    change qB (e v) ∈ iB.range ↔ qA v ∈ iA.range
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨α.symm z, E.injective ?_⟩
      rw [hbd, AlgEquiv.apply_symm_apply, hz, hE]
    · rintro ⟨z, hz⟩
      exact ⟨α z, (hbd z).symm.trans ((congrArg E hz).trans (hE v))⟩
  let φ : FamilyTestRing A →+* FamilyTestRing B :=
    { toFun := fun v ↦ ⟨e v.val, (hmem v.val).mpr v.property⟩
      map_one' := Subtype.ext (map_one e)
      map_zero' := Subtype.ext (map_zero e)
      map_add' v w := Subtype.ext (map_add e v.val w.val)
      map_mul' v w := Subtype.ext (map_mul e v.val w.val) }
  let Φ : FamilyHom A B :=
    { toRingHom := φ
      memberHom := fun _ ↦ 𝟙 W.test
      boundaryMap := α.toRingHom
      continuous_boundaryMap := horizontalActionEquiv_continuous c a
      proj_comm := fun j v ↦ he v.val j
      boundary_comm := RingHom.ext fun v ↦ (familyBoundaryMap_spec B).2.2.2 (by
        calc
          iB ((familyTestToHorizontal B).toRingHom (φ v)) = qB (e v.val) :=
            (familyTestToHorizontal_spec B).1 _
          _ = E (qA v.val) := (hE _).symm
          _ = E (iA ((familyTestToHorizontal A).toRingHom v)) :=
            congrArg E ((familyTestToHorizontal_spec A).1 _).symm
          _ = iB (α ((familyTestToHorizontal A).toRingHom v)) := hbd _) }
  refine ⟨Φ, ⟨fun _ ↦ rfl, rfl, ?_⟩, fun Ψ hΨ ↦ ?_⟩
  · constructor
    · intro v w h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro w
      let v := e.symm w.val
      have hv : v ∈ familyTestSubring A := (hmem v).mp (by
        rw [show e v = w.val from e.apply_symm_apply _]
        exact w.property)
      exact ⟨⟨v, hv⟩, Subtype.ext (e.apply_symm_apply _)⟩
  · exact familyHom_unique_of_member_eq Ψ Φ (funext hΨ.1) hΨ.2.1

end ScalarComparison

/-- Paper: Complete IV.1.3.2, p. 385 ("The two normalizations in (IV.1.3.2.1) have ratios tending
uniformly to one and give the same ring (IV.1.3.1.2), with the coordinates related by `[a]` on the
boundary"). For every `a ∈ D = Fˣ`, the `[p]^j`-iteration families for `W.scalarAct a` and `W`
have the same underlying bounded product and ideal `I`, yielding a unique bijective `FamilyHom`
equal to the identity on each member `W` and inducing `h ↦ [a]_G(h)` on `R / I = H((h))`. -/
theorem existsUnique_pIteration_scalarFamilyHom {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (a : Fˣ) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
    let FamA := pIterationFamily M w p hp hp_w (W.scalarAct a) ρ hρ₀ hρ₁
    ∃! Φ : FamilyHom FamA Fam,
      (∀ j : ℕ, Φ.memberHom j = 𝟙 W.test) ∧
      Φ.boundaryMap = (horizontalActionEquiv c a).toRingHom ∧
      Function.Bijective Φ.toRingHom := by
  intro B A
  have hAB (f : ℕ → W.test.carrier) :
      TransfersBounds (fun j ↦ A.memberNorm j (f j)) (fun j ↦ B.memberNorm j (f j)) :=
    scalar_transfers_bounds p hp hp_w W a hρ₀ hρ₁ f
  have hBA (f : ℕ → W.test.carrier) :
      TransfersBounds (fun j ↦ B.memberNorm j (f j)) (fun j ↦ A.memberNorm j (f j)) := by
    have h := scalar_transfers_bounds p hp hp_w (W.scalarAct a) a⁻¹ hρ₀ hρ₁ f
    have hinv : a⁻¹ • (W.scalarAct a).pt = W.pt := inv_smul_smul a W.pt
    rw [hinv] at h
    exact h
  let e : BoundedProduct A ≃+* BoundedProduct B :=
    { toFun v := ⟨v.val, (hAB v.val).bounded v.property⟩
      invFun v := ⟨v.val, (hBA v.val).bounded v.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  obtain ⟨E, hE, hn⟩ := scalar_quotient_equiv e (fun v ↦ hAB v.val) (fun v ↦ hBA v.val)
  refine scalar_familyHom_of_quotient_comparison p hp hp_w W a hρ₀ hρ₁ e E hE
    (scalar_boundary_compat a E hn ?_ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨f, hf, hb⟩ := scalar_boundary_generator B a
    rw [hb, hE]
    apply congrArg (Ideal.Quotient.mk (vanishingIdeal B))
    apply Subtype.ext
    funext j
    rw [hf]
    exact congrArg (fun t : PuncturedTowerPoint M.action W.test ↦ t.coord 1)
      (smul_comm (pUnit F p hp ^ j) a W.pt)
  · intro b
    rw [hE]
    rfl

/-- The canonical family isomorphism `Fam(a • W) → Fam(W)` induced by the two equivalent
normalizations in (IV.1.3.2.1). -/
def pIterationScalarFamilyHom {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (a : Fˣ) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    FamilyHom
      (pIterationFamily M w p hp hp_w (W.scalarAct a) ρ hρ₀ hρ₁)
      (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁) :=
  (existsUnique_pIteration_scalarFamilyHom M w p hp hp_w W a ρ hρ₀ hρ₁).exists.choose

/-- Characterization of `pIterationScalarFamilyHom`: identity on each member `W`,
`horizontalActionEquiv c a` on the boundary `H((h))`, and bijective on `FamilyTestRing`. -/
theorem pIterationScalarFamilyHom_spec {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (a : Fˣ) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (∀ j : ℕ, (pIterationScalarFamilyHom M w p hp hp_w W a ρ hρ₀ hρ₁).memberHom j = 𝟙 W.test) ∧
    (pIterationScalarFamilyHom M w p hp hp_w W a ρ hρ₀ hρ₁).boundaryMap =
      (horizontalActionEquiv c a).toRingHom ∧
    Function.Bijective (pIterationScalarFamilyHom M w p hp hp_w W a ρ hρ₀ hρ₁).toRingHom :=
  (existsUnique_pIteration_scalarFamilyHom M w p hp hp_w W a ρ hρ₀ hρ₁).exists.choose_spec

section ShiftIdentification

private theorem admissibleFamily_eq_of_member_eq {g : Ground F H} {c : CoherentGenerators g}
    {M : IntegralModel c} {ρ : ℝ} {A B : AdmissibleFamily M ρ} (h : A.member = B.member) : A = B := by
  cases A
  cases B
  cases h
  rfl

end ShiftIdentification

/-- Paper: Complete IV.1.3.2, p. 385 ("By (IV.1.3.2.1) the shift `j ↦ j + 1` preserves the
bounded product and the ideal of sequences tending to zero. It induces `h ↦ [p]_G(h)` on the field
`R / I = H((h))`"). The shift family isomorphism `Fam.tail 1 → Fam` equal to the identity on each
member copy of `W` and inducing `horizontalActionEquiv c (pUnit F p hp)` on `H((h))`. -/
theorem existsUnique_pIteration_shiftFamilyHom {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
    ∃! Φ : FamilyHom (Fam.tail 1) Fam,
      (∀ j : ℕ, Φ.memberHom j = 𝟙 W.test) ∧
      Φ.boundaryMap = (horizontalActionEquiv c (pUnit F p hp)).toRingHom ∧
      Function.Bijective Φ.toRingHom := by
  let a := pUnit F p hp
  let Fam := pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁
  let FamA := pIterationFamily M w p hp hp_w (W.scalarAct a) ρ hρ₀ hρ₁
  let f := (horizontalActionEquiv c a).toRingHom
  have hEq : Fam.tail 1 = FamA := by
    apply admissibleFamily_eq_of_member_eq
    funext j
    have hpt : a ^ (j + 1) • W.pt = a ^ j • (a • W.pt) := by rw [pow_succ, mul_smul]
    exact congrArg (TestOverX.mk W.test) hpt
  have hA : ∃! Φ : FamilyHom FamA Fam,
      (∀ j : ℕ, Φ.memberHom j = 𝟙 W.test) ∧ Φ.boundaryMap = f ∧ Function.Bijective Φ.toRingHom :=
    existsUnique_pIteration_scalarFamilyHom M w p hp hp_w W a ρ hρ₀ hρ₁
  have hTransport : ∃! Φ : FamilyHom (Fam.tail 1) Fam,
      (∀ j : ℕ, HEq (Φ.memberHom j) (𝟙 W.test)) ∧ Φ.boundaryMap = f ∧ Function.Bijective Φ.toRingHom := by
    rw [hEq]
    obtain ⟨Φ, hΦ, hUniq⟩ := hA
    exact ⟨Φ, ⟨fun j ↦ heq_of_eq (hΦ.1 j), hΦ.2⟩,
      fun Ψ hΨ ↦ hUniq Ψ ⟨fun j ↦ eq_of_heq (hΨ.1 j), hΨ.2⟩⟩
  obtain ⟨Φ, hΦ, hUniq⟩ := hTransport
  exact ⟨Φ, ⟨fun j ↦ eq_of_heq (hΦ.1 j), hΦ.2⟩,
    fun Ψ hΨ ↦ hUniq Ψ ⟨fun j ↦ heq_of_eq (hΨ.1 j), hΨ.2⟩⟩

/-- The canonical shift map `Fam.tail 1 → Fam` corresponding to `j ↦ j + 1`. -/
def pIterationShiftFamilyHom {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    FamilyHom
      ((pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁).tail 1)
      (pIterationFamily M w p hp hp_w W ρ hρ₀ hρ₁) :=
  (existsUnique_pIteration_shiftFamilyHom M w p hp hp_w W ρ hρ₀ hρ₁).exists.choose

/-- Characterization of `pIterationShiftFamilyHom`: identity on each copy of `W`,
`h ↦ [p]_G(h)` on `R / I = H((h))`, and bijective on `FamilyTestRing`. -/
theorem pIterationShiftFamilyHom_spec {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (w : HeightOneSpectrum (𝓞 H))
    (p : ℕ) (hp : p.Prime) (hp_w : (p : 𝓞 H) ∈ w.asIdeal)
    (W : InvertibleLogTest M w) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    (∀ j : ℕ, (pIterationShiftFamilyHom M w p hp hp_w W ρ hρ₀ hρ₁).memberHom j = 𝟙 W.test) ∧
    (pIterationShiftFamilyHom M w p hp hp_w W ρ hρ₀ hρ₁).boundaryMap =
      (horizontalActionEquiv c (pUnit F p hp)).toRingHom ∧
    Function.Bijective (pIterationShiftFamilyHom M w p hp hp_w W ρ hρ₀ hρ₁).toRingHom :=
  (existsUnique_pIteration_shiftFamilyHom M w p hp hp_w W ρ hρ₀ hρ₁).exists.choose_spec

end PIterationFamily

end Masullo.PartIV.Chapter1
