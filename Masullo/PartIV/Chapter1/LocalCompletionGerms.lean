module

public import Masullo.PartIV.Chapter1.LocalCompletionGeometry
public import Mathlib.Topology.ContinuousMap.Algebra
import Masullo.PartIV.Chapter1.LocalCompletionGerms_Imports

/-! Complete IV.1.6 (2026-12-13), descent of finite diagrams to the bands (pp. 392–393). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

/-- Paper: Complete IV.1.6.3, pp. 392–393. The neighbourhoods U_{i+2}
with their actual maps to the division tower. The characteristic p puncture
is specified by the universal property on tests over V. -/
structure Bands (T : TowerParameter D.w M) where
  U : ∀ i : ℕ, SplittingCharts T (LocalChart.baseField D.w) (i + 2)
  S : IntegralLocalTest M D.w.w
  zero : S.toV D.w.π = 0
  universal : ∀ W : IntegralLocalTest M D.w.w, W.toV D.w.π = 0 →
    ∃! _ : IntegralLocalTest.Hom S W, True
  transition : ∀ {i j}, i ≤ j →
    IntegralLocalTest.Hom (U i).point.testOverV (U j).point.testOverV
  toClosed : ∀ i, IntegralLocalTest.Hom (U i).point.testOverV S
  compatible : ∀ {i j} (h : i ≤ j),
    (transition h).hom ≫ (toClosed j).hom = (toClosed i).hom
  comp : ∀ {i j r} (h : i ≤ j) (l : j ≤ r),
    (transition h).hom ≫ (transition l).hom = (transition (h.trans l)).hom
  id : ∀ i, (transition (le_refl i)).hom = 𝟙 (U i).point.testOverV.test

namespace Bands

-- The construction in IntermediateQuotientAnnuli imports this file. We give the
-- integral chart and quotient arguments here for arbitrary universes.
section LaurentMonomials

open LocalChart

-- Adapt the private integral-chart uniqueness argument from LocalChartIntegral
-- to arbitrary integral endpoints, so it applies to the transition maps too.
variable {v : ChartPlace H} {D : CoeffField v} {B : LocalChart.Band}
  {A : LaurentChart D B}

private theorem exists_monomial (Z : LaurentChart D B) (j : exponents v.p) (b : D.L)
    (hb : ∀ N hN, B = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D a B := by
    cases B with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (m : exponents v.p) (hk : m ≠ j) : A.coeff f m * A.coeff g (i - m) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j m : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = m then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + m then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm m j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

private theorem clearIndex (j : exponents v.p) :
    ∃ d m l : ℕ, j + m • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

end LaurentMonomials

section LaurentUniqueness

open LocalChart

variable {T : TowerParameter D.w M} {N : ℕ} {hN : 1 < N}
  {Z : LaurentChart (baseField D.w) (.integral N hN)}
  (x : ChartPoint T Z) {W : IntegralLocalTest M D.w.w}

private theorem agree_mono (f g : IntegralLocalTest.Hom x.testOverV W)
    (j : exponents D.w.p) (b : D.w.w.adicCompletionIntegers H) (y : Z.test.carrier)
    (hy : ∀ i, Z.coeff y i = if i = j then b.val else 0) :
    f.hom.toRingHom y = g.hom.toRingHom y := by
  obtain ⟨d,m,l,he⟩ := clearIndex j
  let t : Z.test.carrier := T.root x.testOverV d
  have ht (i) : Z.coeff t i = if i = rootIndex D.w.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d i
  have hb (i) : Z.coeff (x.toV b) i = if i = 0 then b.val else 0 := by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [hi] using! x.constants b i
  have h : y * t ^ m = x.toV b * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul hy (monomial_pow ht m), monomial_mul hb (monomial_pow ht l),
      he, zero_add, one_pow, one_pow]
  have hu : IsUnit (T.root W d) := by
    clear h ht t he
    induction d with
    | zero => exact (T.punctured W).isUnit
    | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff D.w.prime.ne_zero).mp ih
  have hf (u : IntegralLocalTest.Hom x.testOverV W) :
      u.hom.toRingHom y * T.root W d ^ m = W.toV b * T.root W d ^ l := by
    let φ : Z.test.carrier →+* W.test.carrier := u.hom.toRingHom
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_pow, map_pow, show φ t = _ from root_natural (D := D) T u d,
      show φ (x.toV b) = W.toV b from RingHom.congr_fun u.comm_toV b] at hh
    exact hh
  exact (hu.pow m).mul_left_inj.mp ((hf f).trans (hf g).symm)

private theorem chart_unique (f g : IntegralLocalTest.Hom x.testOverV W) :
    f.hom.toRingHom = g.hom.toRingHom := by
  classical
  apply RingHom.ext
  intro a
  refine Set.EqOn.closure ?_ f.hom.continuous_toRingHom g.hom.continuous_toRingHom (Z.dense a)
  intro y hy
  have hfin : (Function.support (Z.coeff y)).Finite := hy
  choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ _ ↦ (Z.expands y).1 i)
  let s := hfin.toFinset
  have he : y = ∑ i ∈ s, z i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  let φ : Z.test.carrier →+* W.test.carrier := f.hom.toRingHom
  let ψ : Z.test.carrier →+* W.test.carrier := g.hom.toRingHom
  rw [he]
  refine (map_sum φ z s).trans (Eq.trans ?_ (map_sum ψ z s).symm)
  exact Finset.sum_congr rfl fun i _ ↦ agree_mono x f g i ⟨_,(Z.expands y).1 i⟩ _ (hz i)

end LaurentUniqueness

section SpecialFibreLifts

open LocalChart TauCeti.Huber

variable {v : ChartPlace H} {N : ℕ} {hN : 1 < N}
  {A₀ : LaurentChart (baseField v) (.integral N hN)}

/-- Invert a principal unit inside the complete plus ring. -/
private theorem principal_inverse (S : UniformTateTest (𝓞 H)) (x : S.carrier)
    (h : IsTopologicallyNilpotent (x - 1)) : ∃ y ∈ S.plus, y * x = 1 := by
  have := S.isUniformAddGroup_plus
  have := S.completeSpace_plus
  have := S.isLinearTopology_plus
  have := IsLinearTopology.nonarchimedeanAddGroup S.plus (M := S.plus)
  obtain ⟨y, hy⟩ := (S.isTopologicallyNilpotent_plus h).isUnit_one_add.exists_left_inv
  have he : y.val * (1 + (x - 1)) = 1 := congrArg Subtype.val hy
  rw [add_comm 1, sub_add_cancel] at he
  exact ⟨_, y.property, he⟩

-- The coefficient arguments refine the unit lift of LocalChart.specialFibre.
private theorem residue_zero_iff_value_lt (b : v.w.adicCompletionIntegers H) :
    IsLocalRing.residue _ b = 0 ↔ Valued.v b.val < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨lt_of_le_of_ne b.property, ne_of_lt⟩

private theorem integral_chart_nilpotent_of_positive_support (f : A₀.test.carrier)
    (hf : ∀ i, A₀.coeff f i ≠ 0 → 0 < i.val) : IsTopologicallyNilpotent f := by
  have hw (i : exponents v.p) (hi : A₀.coeff f i ≠ 0) :
      0 < weight (baseField v) N i (A₀.coeff f i) :=
    add_pos_of_pos_of_nonneg (hf i hi) (mul_nonneg (Nat.cast_nonneg N)
      ((integral_iff _ _ hi).mp ((A₀.expands f).1 i)))
  have hmin : ∃ δ : ℚ, 0 < δ ∧ ∀ i, A₀.coeff f i ≠ 0 →
      δ ≤ weight (baseField v) N i (A₀.coeff f i) := by
    let w (i : exponents v.p) := weight (baseField v) N i (A₀.coeff f i)
    let S := {i | A₀.coeff f i ≠ 0 ∧ w i ≤ 1}
    by_cases hs : S.Nonempty
    · obtain ⟨j, hj, hmin⟩ := S.exists_min_image w ((A₀.expands f).2 1) hs
      refine ⟨_, hw j hj.1, fun i hi ↦ ?_⟩
      by_cases h : weight (baseField v) N i (A₀.coeff f i) ≤ 1
      · exact hmin i ⟨hi, h⟩
      · exact hj.2.trans (le_of_not_ge h)
    · exact ⟨1, zero_lt_one, fun i hi ↦ le_of_not_ge
        (fun h ↦ hs ⟨i, hi, h⟩)⟩
  obtain ⟨δ, hδ, hweights⟩ := hmin
  obtain ⟨q, _, hq⟩ := A₀.gauss N rfl
  have hp : 1 < (v.p : ℝ) := by exact_mod_cast v.prime.one_lt
  have hbound : BoundedAt (baseField v) N (-δ) (A₀.coeff f) := by
    rw [BoundedAt, neg_neg]
    exact hweights
  have hqf : q f < 1 := ((hq f (-δ)).mpr hbound).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg hp (by exact_mod_cast neg_neg_of_pos hδ))
  intro U hU
  obtain ⟨c, hc⟩ := (A₀.topology U).mp hU
  have hp' : 0 < (v.p : ℝ) ^ (c : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hp) _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg q _) hqf
  apply Filter.mem_map.mpr
  filter_upwards [hlim.eventually_le_const hp'] with n hn
  exact hc _ ((hq _ c).mp (by rwa [map_pow]))

private theorem negative_lead_inverse (f : A₀.test.carrier) (j : exponents v.p)
    (hj : j.val < 0) (hv : Valued.v (A₀.coeff f j) = 1)
    (hmin : ∀ i : exponents v.p, i.val < j.val → A₀.coeff f i = 0) :
    ∃ y, IsTopologicallyNilpotent y ∧ y * f = 1 := by
  let d := A₀.coeff f j
  have hd : d ≠ 0 := Valued.v.ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  obtain ⟨g, hg⟩ := exists_monomial A₀ (-j) d⁻¹ (fun _ _ _ ↦ by
    dsimp only [d]
    rw [map_inv₀, hv, inv_one])
  have hg' : IsTopologicallyNilpotent g := by
    apply integral_chart_nilpotent_of_positive_support
    intro i hi
    have he : i = -j := Classical.byContradiction fun h ↦ hi ((hg i).trans (ite_eq_right h))
    rw [he, AddSubgroup.coe_neg]
    exact neg_pos.mpr hj
  have hmul (i) : A₀.coeff (g * f) i = d⁻¹ * A₀.coeff f (i + j) := by
    rw [monomial_mul_coeff hg, sub_neg_eq_add]
  have hnil : IsTopologicallyNilpotent (g * f - 1) := by
    apply integral_chart_nilpotent_of_positive_support
    intro i hi
    apply lt_of_not_ge
    intro h
    apply hi
    rw [map_sub, Pi.sub_apply, hmul, A₀.one]
    rcases eq_or_lt_of_le h with he | hlt
    · have hi₀ : i = 0 := Subtype.ext he
      rw [ite_eq_left he, hi₀, zero_add, ← show d = A₀.coeff f j from rfl,
        inv_mul_cancel₀ hd, sub_self]
    · have hij : (i + j).val < j.val := by
        simpa only [AddSubgroup.coe_add, zero_add] using add_lt_add_left hlt j.val
      rw [hmin _ hij, mul_zero, ite_eq_right hlt.ne, sub_zero]
  obtain ⟨u, hu, he⟩ := principal_inverse A₀.test _ hnil
  exact ⟨u * g, (mem_powerBoundedSubring.mp (A₀.test.le_powerBounded hu)).isTopologicallyNilpotent_mul
    hg', (mul_assoc _ _ _).trans he⟩

private theorem closed_lift_cases {T : TowerParameter v M} (x : ChartPoint T A₀)
    (q : A₀.test.carrier ⧸ Ideal.span {x.toV v.π}) :
    let π := Ideal.Quotient.mk (Ideal.span {x.toV v.π})
    (∃ f ∈ A₀.test.plus, π f = q) ∨ ∃ y, IsTopologicallyNilpotent y ∧ π y * q = 1 := by
  obtain ⟨_, coeff, hinj, hrange, hcoeff⟩ := specialFibre x
  let a := coeff q
  have ha := (hrange a).mp ⟨q, rfl⟩
  have hl (i : exponents v.p) : ∃ b : v.w.adicCompletionIntegers H,
      IsLocalRing.residue _ b = a i ∧ (b.val = 0 ↔ a i = 0) := by
    by_cases hi : a i = 0
    · exact ⟨0, (map_zero _).trans hi.symm, iff_of_true rfl hi⟩
    · obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (a i)
      refine ⟨b, hb, ⟨fun h ↦ ?_, fun h ↦ (hi h).elim⟩⟩
      exact hb.symm.trans (by rw [show b = 0 from Subtype.ext h, map_zero])
  choose b hb hz using hl
  let d (i : exponents v.p) : (baseField v).L := (b i).val
  have hc : Converges (baseField v) N d := fun c ↦ (ha c).subset fun i hi ↦ by
    have ho := (integral_iff (baseField v) _ hi.1).mp (b i).property
    exact ⟨mt (hz i).mpr hi.1, (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg N) ho)).trans hi.2⟩
  obtain ⟨f, hf, _⟩ := A₀.existsUnique_of_expands d ⟨fun i ↦ (b i).property, hc⟩

  have he : Ideal.Quotient.mk (Ideal.span {x.toV v.π}) f = q :=
    hinj (funext fun i ↦ (hcoeff f i (b i) (congrFun hf i)).trans (hb i))
  by_cases h : ∃ i, a i ≠ 0 ∧ i.val < 0
  · obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ (fun m : exponents v.p ↦ m.val)
      (ha i.val) ⟨i, hi, le_rfl⟩
    have hv : Valued.v (b j).val = 1 := (b j).property.antisymm (le_of_not_gt fun hlt ↦
      hj.1 ((hb j).symm.trans ((residue_zero_iff_value_lt _).mpr hlt)))
    obtain ⟨y, hy, hyf⟩ := negative_lead_inverse (A₀ := A₀) f j (hj.2.trans_lt hi')
      (by rw [congrFun hf]; exact hv) fun m hk ↦ (congrFun hf m).trans
        ((hz m).mpr (Classical.byContradiction fun hn ↦ hk.not_ge (hmin _ ⟨hn, hk.le.trans hj.2⟩)))
    right
    exact ⟨y, hy, by rw [← he, ← map_mul, hyf, map_one]⟩
  · have hn : IsTopologicallyNilpotent (f - x.toV (b 0)) := by
      apply integral_chart_nilpotent_of_positive_support
      intro i hi
      apply lt_of_not_ge
      intro hle
      apply hi
      rw [map_sub, Pi.sub_apply, x.constants, congrFun hf, sub_eq_zero]
      rcases hle.eq_or_lt with heq | hlt
      · rw [ite_eq_left heq, show i = 0 from Subtype.ext heq]
        rfl
      · rw [ite_eq_right hlt.ne]
        exact (hz i).mpr (Classical.byContradiction fun hn ↦ h ⟨i, hn, hlt⟩)
    exact Or.inl ⟨f, sub_add_cancel f (x.toV (b 0)) ▸ A₀.test.plus.add_mem
      (A₀.test.mem_plus_of_isTopologicallyNilpotent hn) (x.plus _), he⟩

/-- If a reduced coefficient is nonzero, its unreduced coefficient has order zero. -/
private theorem exponent_bound (f : A₀.test.carrier) {c : ℚ}
    (hf : BoundedAt (baseField v) N c (A₀.coeff f)) (i : exponents v.p)
    (b : v.w.adicCompletionIntegers H) (hb : A₀.coeff f i = b.val)
    (h : IsLocalRing.residue _ b ≠ 0) : -c ≤ i.val := by
  have hv : Valued.v (A₀.coeff f i) = 1 := hb.symm ▸
    b.property.antisymm (le_of_not_gt (mt (residue_zero_iff_value_lt b).mpr h))
  have hi := hf i (Valued.v.ne_zero_iff.mp (hv.trans_ne one_ne_zero))
  rwa [weight, ord, hv, WithZero.log_one, Int.cast_zero, neg_zero, zero_div,
    mul_zero, add_zero] at hi

/-- Lifting each residue coefficient by a fixed representative is continuous.
Differences in a Gauss neighbourhood have equal residues below its cutoff. -/
private theorem reduction_section {T : TowerParameter v M} (x : ChartPoint T A₀) :
    let I := Ideal.span {x.toV v.π}
    ∃ s : (A₀.test.carrier ⧸ I) → A₀.test.carrier, Continuous s ∧
      Function.RightInverse s (Ideal.Quotient.mk I) := by
  obtain ⟨_, coeff, hinj, hrange, hcoeff⟩ := specialFibre x
  let I := Ideal.span {x.toV v.π}
  let π := Ideal.Quotient.mk I
  let L := IsLocalRing.ResidueField (v.w.adicCompletionIntegers H)
  have hl (z : L) : ∃ b : v.w.adicCompletionIntegers H,
      IsLocalRing.residue _ b = z ∧ (z = 0 → b.val = 0) := by
    by_cases h : z = 0
    · exact ⟨0, (map_zero _).trans h.symm, fun _ ↦ rfl⟩
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective z
    exact ⟨b, hb, fun e ↦ (h e).elim⟩
  choose b hb hz using hl
  let d (q : A₀.test.carrier ⧸ I) (i : exponents v.p) : (baseField v).L := (b (coeff q i)).val
  have hc (q) : Converges (baseField v) N (d q) := fun c ↦
    ((hrange _).mp ⟨q, rfl⟩ c).subset fun i hi ↦
      ⟨mt (hz _) hi.1, (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N)
        ((integral_iff _ _ hi.1).mp (b _).property))).trans hi.2⟩
  choose s hs using fun q ↦ (A₀.existsUnique_of_expands (d q) ⟨fun i ↦ (b _).property, hc q⟩).exists
  refine ⟨s, ?_, fun q ↦ hinj (funext fun i ↦
    (hcoeff _ i (b (coeff q i)) (congrFun (hs q) i)).trans (hb _))⟩
  apply (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr
  refine continuous_iff_continuousAt.mpr fun f ↦ tendsto_sub_nhds_zero_iff.mp ?_
  intro U hU
  obtain ⟨c, hc⟩ := (A₀.topology U).mp hU
  have hV : {z | BoundedAt (baseField v) N c (A₀.coeff z)} ∈ nhds (0 : A₀.test.carrier) :=
    (A₀.topology _).mpr ⟨c, fun _ h ↦ h⟩
  apply Filter.mem_map.mpr
  apply Filter.mem_of_superset (Filter.mem_map.mp ((tendsto_sub_nhds_zero_iff.mpr (Filter.tendsto_id
    (α := A₀.test.carrier) (x := nhds f))) hV))
  intro g hg
  let y := s (π g) - s (π f)
  apply hc y
  intro i hi
  have hn : coeff (π (g - f)) i ≠ 0 := by
    rw [map_sub, map_sub, Pi.sub_apply, sub_ne_zero]
    intro he
    apply hi
    dsimp only [y]
    rw [map_sub, Pi.sub_apply, hs, hs]
    exact sub_eq_zero.mpr (congrArg (fun z ↦ (b z).val) he)
  let a : v.w.adicCompletionIntegers H := ⟨_, (A₀.expands (g - f)).1 i⟩
  exact (exponent_bound (A₀ := A₀) (g - f) hg i a rfl
    ((hcoeff (g - f) i a rfl).symm.trans_ne hn)).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg N) ((integral_iff _ _ hi).mp ((A₀.expands y).1 i))))

end SpecialFibreLifts

section ClosedQuotient

open TauCeti TauCeti.Huber Topology

private theorem inverse_not_bounded {R : Type u} [CommRing R] [TopologicalSpace R]
    [T2Space R] [Nontrivial R] {x y : R} (hy : IsTopologicallyNilpotent y)
    (he : y * x = 1) (hx : IsPowerBounded x) : False := by
  have h := hx.isTopologicallyNilpotent_mul hy
  rw [mul_comm, he] at h
  have h' : Filter.Tendsto (fun _ : ℕ ↦ (1 : R)) Filter.atTop (𝓝 0) := by
    simpa only [IsTopologicallyNilpotent, one_pow] using h
  exact zero_ne_one (tendsto_nhds_unique h' tendsto_const_nhds)

/-- For the Laurent quotient the plus ring is exactly the image of the chart plus ring. -/
private theorem quotient_plus (R : UniformTateTest (𝓞 H)) (I : Ideal R.carrier)
    [T2Space (R.carrier ⧸ I)] [Nontrivial (R.carrier ⧸ I)]
    (hl : ∀ q : R.carrier ⧸ I, (∃ f ∈ R.plus, Ideal.Quotient.mk I f = q) ∨
      ∃ y, IsTopologicallyNilpotent y ∧ Ideal.Quotient.mk I y * q = 1) :
    R.plus.map (Ideal.Quotient.mk I) = powerBoundedSubring (R.carrier ⧸ I) ∧
      IsUniform (R.carrier ⧸ I) := by
  have hq := QuotientRing.isOpenQuotientMap_mk I
  have he : R.plus.map (Ideal.Quotient.mk I) = powerBoundedSubring (R.carrier ⧸ I) := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp (R.le_powerBounded hf)).quotientMk I)
    · intro x hx
      rcases hl x with h | ⟨y, hy, he⟩
      · exact h
      · exact (inverse_not_bounded (hy.map hq.continuous) he
          (mem_powerBoundedSubring.mp hx)).elim
  refine ⟨he, isUniform_iff_isBounded_powerBoundedSubring.mpr ?_⟩
  rw [← he]
  exact IsBounded.image_of_isOpenMap hq.continuous.continuousAt hq.isOpenMap
    (IsUniform.isBounded_powerBoundedSubring.subset R.le_powerBounded)

/-- A field quotient with the lift property represents closed maps of tests. -/
private theorem quotient_test (R : UniformTateTest (𝓞 H)) (I : Ideal R.carrier)
    (hs : ∃ s : (R.carrier ⧸ I) → R.carrier, Continuous s ∧
      Function.RightInverse s (Ideal.Quotient.mk I))
    (hf : IsField (R.carrier ⧸ I))
    (hl : ∀ q : R.carrier ⧸ I, (∃ x ∈ R.plus, Ideal.Quotient.mk I x = q) ∨
      ∃ y, IsTopologicallyNilpotent y ∧ Ideal.Quotient.mk I y * q = 1) :
    ∃ (Q : UniformTateTest (𝓞 H)) (p : R ⟶ Q),
      Nontrivial Q.carrier ∧ (∃ s : Q.carrier → R.carrier, Continuous s ∧
        Function.RightInverse s p.toRingHom) ∧ I ≤ RingHom.ker p.toRingHom ∧
      ∀ (S : UniformTateTest (𝓞 H)) (f : R ⟶ S), I ≤ RingHom.ker f.toRingHom →
        ∃ j : Q ⟶ S, p ≫ j = f := by
  let π := Ideal.Quotient.mk I
  have hπ := QuotientRing.isOpenQuotientMap_mk I
  have := Ideal.Quotient.maximal_of_isField I hf
  have : IsClosed (I.toAddSubgroup : Set R.carrier) :=
    Ideal.isClosed_of_isMaximal_of_isOpen_isUnit (chart_unit_open R) I
  have : T2Space (R.carrier ⧸ I) := inferInstanceAs (T2Space (R.carrier ⧸ I.toAddSubgroup))
  have : Nontrivial (R.carrier ⧸ I) := hf.nontrivial
  obtain ⟨hp, hu⟩ := quotient_plus R I hl
  let _ := IsTopologicalAddGroup.rightUniformSpace (R.carrier ⧸ I)
  have := isUniformAddGroup_of_addCommGroup (G := R.carrier ⧸ I)
  have := hπ.completeSpace
  let Q : UniformTateTest (𝓞 H) :=
    { carrier := R.carrier ⧸ I
      plus := powerBoundedSubring _
      isOpen_plus := isOpen_powerBoundedSubring _
      le_powerBounded := le_rfl
      isIntegrallyClosed_plus := fun _ hx ↦ mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral hx)
      algebraMapB := π.comp R.algebraMapB
      map_mem_plus := fun b ↦ mem_powerBoundedSubring.mpr
        ((mem_powerBoundedSubring.mp (R.le_powerBounded (R.map_mem_plus b))).quotientMk I) }
  let p : R ⟶ Q := ⟨π, hπ.continuous, fun _ hx ↦
    mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp (R.le_powerBounded hx)).quotientMk I), rfl⟩
  refine ⟨Q, p, ‹Nontrivial (R.carrier ⧸ I)›, hs,
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx, ?_⟩
  intro S f hI
  let e := Ideal.Quotient.lift I f.toRingHom (fun _ h ↦ hI h)
  have he (x) : e (π x) = f.toRingHom x := rfl
  have hc : Continuous e := hπ.isQuotientMap.continuous_iff.mpr f.continuous_toRingHom
  have hmem (x : R.carrier ⧸ I) (hx : x ∈ powerBoundedSubring _) : e x ∈ S.plus := by
    rw [← hp] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact f.map_mem_plus y hy
  let j : Q ⟶ S := ⟨e, hc, hmem, RingHom.ext fun b ↦
    (he _).trans (RingHom.congr_fun f.commutes b)⟩
  exact ⟨j, UniformTateTest.Hom.ext (RingHom.ext he)⟩

end ClosedQuotient

section SpecialTests

variable {T : TowerParameter D.w M}

private def testComp {U W Z : IntegralLocalTest M D.w.w}
    (f : IntegralLocalTest.Hom U W) (g : IntegralLocalTest.Hom W Z) :
    IntegralLocalTest.Hom U Z :=
  ⟨⟨f.hom ≫ g.hom, by rw [PuncturedTowerPoint.map_comp, f.map_pt, g.map_pt]⟩,
    (RingHom.comp_assoc _ _ _).trans ((congrArg g.hom.toRingHom.comp f.comm_toV).trans g.comm_toV)⟩

private theorem closed_map {N : ℕ} (U : SplittingCharts T (LocalChart.baseField D.w) N)
    (S : IntegralLocalTest M D.w.w) (hz : S.toV D.w.π = 0) :
    Nonempty (IntegralLocalTest.Hom U.point.testOverV S) :=
  (U.point.factor_iff S).mp ⟨0, S.test.plus.zero_mem, hz.trans (mul_zero _).symm⟩

private theorem integral_transition {i j : ℕ} (U : SplittingCharts T (LocalChart.baseField D.w) i)
    (W : SplittingCharts T (LocalChart.baseField D.w) j) (h : i ≤ j) :
    Nonempty (IntegralLocalTest.Hom U.point.testOverV W.point.testOverV) := by
  obtain ⟨p, hp, _⟩ := U.charts.integral.restriction W.charts.integral fun _ ha ↦
    ⟨ha.1, ha.2.of_integral ha.1 (Nat.cast_le.mpr h)⟩
  obtain ⟨hpt, hV⟩ := U.point.restrict W.point p hp
  exact ⟨⟨⟨p, hpt⟩, hV⟩⟩

private theorem closed_initial {N : ℕ} (U : SplittingCharts T (LocalChart.baseField D.w) N) :
    ∃ (S : IntegralLocalTest M D.w.w) (p : IntegralLocalTest.Hom U.point.testOverV S),
      Nontrivial S.test.carrier ∧ (∃ s : S.test.carrier → U.point.testOverV.test.carrier,
        Continuous s ∧ Function.RightInverse s p.hom.toRingHom) ∧ S.toV D.w.π = 0 ∧
      ∀ W : IntegralLocalTest M D.w.w, W.toV D.w.π = 0 →
        ∃! _ : IntegralLocalTest.Hom S W, True := by
  let R := U.point.testOverV
  let I := Ideal.span {R.toV D.w.π}
  obtain ⟨Q, q, hQ, hq, hI, hlift⟩ := quotient_test R.test I
    (reduction_section U.point) (LocalChart.specialFibre U.point).1
    (closed_lift_cases U.point)
  let S : IntegralLocalTest M D.w.w :=
    ⟨⟨Q, R.pt.map q⟩, q.toRingHom.comp R.toV,
      q.continuous_toRingHom.comp R.continuous_toV,
      fun b ↦ q.map_mem_plus _ (R.map_plus b),
      (RingHom.comp_assoc _ _ _).symm.trans ((congrArg q.toRingHom.comp R.commutes).trans q.commutes)⟩
  let p : IntegralLocalTest.Hom R S := ⟨⟨q, rfl⟩, rfl⟩
  refine ⟨S, p, hQ, hq, hI (Ideal.mem_span_singleton_self _), ?_⟩
  intro W hW
  obtain ⟨f⟩ := closed_map U W hW
  have hker : I ≤ RingHom.ker f.hom.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact (RingHom.congr_fun f.comm_toV D.w.π).trans hW
  obtain ⟨j, hj⟩ := hlift W.test f.hom hker
  have hφ : j.toRingHom.comp q.toRingHom = f.hom.toRingHom :=
    congrArg (fun m : R.test ⟶ W.test ↦ m.toRingHom) hj
  have hV : j.toRingHom.comp S.toV = W.toV :=
    (RingHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun m ↦ RingHom.comp m R.toV) hφ).trans f.comm_toV)
  have hpt : S.pt.map j = W.pt :=
    (PuncturedTowerPoint.map_comp q j R.pt).symm.trans
      ((congrArg (fun m : R.test ⟶ W.test ↦ R.pt.map m) hj).trans f.map_pt)
  let z : IntegralLocalTest.Hom S W := ⟨⟨j, hpt⟩, hV⟩
  refine ⟨z, trivial, fun w _ ↦ IntegralLocalTest.Hom.ext (UniformTateTest.Hom.ext
    (RingHom.ext fun y ↦ ?_))⟩
  obtain ⟨x, rfl⟩ := hq.choose_spec.2.surjective y
  exact RingHom.congr_fun (chart_unique U.point (testComp (D := D) p w) (testComp (D := D) p z)) x

/-- Construct the band system directly, using uniqueness on each integral chart. -/
private theorem closed_bands (T : TowerParameter D.w M) :
    ∃ P : Bands (D := D) T, Nontrivial P.S.test.carrier := by
  let U (i : ℕ) := (splittingCharts_nonempty T (LocalChart.baseField D.w) (i + 2) (by omega)).some
  obtain ⟨S, -, hS, -, hz, hu⟩ := closed_initial (D := D) (U 0)
  let r {i j : ℕ} (h : i ≤ j) := (integral_transition (D := D) (U i) (U j)
    (Nat.add_le_add_right h 2)).some
  let s (i : ℕ) := (closed_map (D := D) (U i) S hz).some
  refine ⟨⟨U, S, hz, hu, r, s, ?_, ?_, ?_⟩, hS⟩
  · intro i j h
    exact UniformTateTest.Hom.ext (chart_unique (U i).point (testComp (D := D) (r h) (s j)) (s i))
  · intro i j m h l
    exact UniformTateTest.Hom.ext (chart_unique (U i).point (testComp (D := D) (r h) (r l))
      (r (h.trans l)))
  · intro i
    exact UniformTateTest.Hom.ext (chart_unique (U i).point (r (le_refl i))
      ⟨⟨𝟙 _, PuncturedTowerPoint.map_id _⟩, RingHom.id_comp _⟩)

end SpecialTests

variable {T : TowerParameter D.w M} (B : Bands T)
local notation "S" => B.S.test.carrier
local notation "P" n => (Fin n → D.units)

/-- Paper: Complete IV.1.6.3, p. 393. Restriction of functions along the
closed immersion, also after product with a power of Γ. -/
@[expose] def closed (n i : ℕ) : C(P n, (B.U i).point.testOverV.test.carrier) →+* C(P n, S) :=
  RingHom.compLeftContinuous _ (B.toClosed i).hom.toRingHom
    (B.toClosed i).hom.continuous_toRingHom

/-- Restriction to a smaller neighbourhood, leaving the profinite factor fixed. -/
@[expose] def shrink (n : ℕ) {i j : ℕ} (h : i ≤ j) : C(P n, (B.U i).point.testOverV.test.carrier) →+* C(P n, (B.U j).point.testOverV.test.carrier) :=
  RingHom.compLeftContinuous _ (B.transition h).hom.toRingHom
    (B.transition h).hom.continuous_toRingHom

/-- A given homomorphism of finite étale algebras realizes the indicated
restriction. This specifies the transition on individual sections. -/
@[expose] def Pull {A A' : Type u} [CommRing A] [CommRing A'] (r : A →+* A')
    (Y : CommAlgCat.FiniteEtale.{u} A) (Z : CommAlgCat.FiniteEtale.{u} A')
    (f : Y.obj →+* Z.obj) : Prop :=
  letI := r.toAlgebra
  ∃ e : (A' ⊗[A] Y.obj) ≃ₐ[A'] Z.obj, ∀ y, e (1 ⊗ₜ[A] y) = f y

section ObjectLifts

/-- The restriction to any closed test satisfying the universal property has
a continuous section on underlying spaces. -/
private theorem closed_section (i : ℕ) :
    ∃ s : S → (B.U i).point.testOverV.test.carrier, Continuous s ∧
      Function.RightInverse s (B.toClosed i).hom.toRingHom := by
  obtain ⟨Q, p, _, ⟨s, hs, he⟩, hQ, hu⟩ := closed_initial (D := D) (B.U i)
  obtain ⟨a, -, -⟩ := B.universal Q hQ
  obtain ⟨b, -, -⟩ := hu B.S B.zero
  obtain ⟨z, -, hz⟩ := B.universal B.S B.zero
  let e : IntegralLocalTest.Hom B.S B.S := ⟨⟨𝟙 _, PuncturedTowerPoint.map_id _⟩, RingHom.id_comp _⟩
  have hid := (hz (testComp (D := D) a b) trivial).trans (hz e trivial).symm
  have hb := chart_unique (B.U i).point (B.toClosed i) (testComp (D := D) p b)
  refine ⟨s ∘ a.hom.toRingHom, hs.comp a.hom.continuous_toRingHom, fun y ↦ ?_⟩
  exact (RingHom.congr_fun hb _).trans ((congrArg b.hom.toRingHom (he _)).trans
    (congrArg (fun f : IntegralLocalTest.Hom B.S B.S ↦ f.hom.toRingHom y) hid))

private theorem closed_surjective (n i : ℕ) : Function.Surjective (B.closed n i) := by
  obtain ⟨s, hs, he⟩ := B.closed_section i
  intro f
  exact ⟨⟨s ∘ f, hs.comp f.continuous⟩, ContinuousMap.ext fun p ↦ he (f p)⟩

/-- The closed algebra always admits an étale lift at the given stage.
Finiteness of a model after shrinking is a separate requirement. -/
private theorem etale_model (n i : ℕ) (Y : CommAlgCat.FiniteEtale.{u} C(P n, S)) :
    let R := C(P n, (B.U i).point.testOverV.test.carrier)
    let R' := C(P n, S)
    letI := (B.closed n i).toAlgebra
    letI := ((algebraMap R' Y.obj).comp (B.closed n i)).toAlgebra
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra R L), Algebra.Etale R L ∧
      ∃ ψ : L →ₐ[R] Y.obj, Function.Surjective ψ ∧
        RingHom.ker ψ.toRingHom = (RingHom.ker (B.closed n i)).map (algebraMap R L) := by
  let R := C(P n, (B.U i).point.testOverV.test.carrier)
  let R' := C(P n, S)
  let := (B.closed n i).toAlgebra
  let := ((algebraMap R' Y.obj).comp (B.closed n i)).toAlgebra
  have : IsScalarTower R R' Y.obj := .of_algebraMap_eq fun _ ↦ rfl
  exact etale_lift_along_surjection R R' Y.obj (B.closed_surjective n i)

end ObjectLifts

section Shrinking

private theorem closed_dvd (i : ℕ) (x : (B.U i).point.testOverV.test.carrier)
    (hx : (B.toClosed i).hom.toRingHom x = 0) :
    (B.U i).point.testOverV.toV D.w.π ∣ x := by
  let R := (B.U i).point.testOverV
  let I := Ideal.span {R.toV D.w.π}
  let f := (B.toClosed i).hom.toRingHom
  have hI : I ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr
    ((RingHom.congr_fun (B.toClosed i).comm_toV D.w.π).trans B.zero)
  have hfield : IsField (R.test.carrier ⧸ I) := (LocalChart.specialFibre (B.U i).point).1
  let := hfield.toField
  obtain ⟨Q, -, hQ, -, hz, -⟩ := closed_initial (D := D) (B.U i)
  obtain ⟨a, -, -⟩ := B.universal Q hz
  let : Nontrivial S := a.hom.toRingHom.domain_nontrivial
  let e := Ideal.Quotient.lift I f (fun _ h ↦ hI h)
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (e.injective (hx.trans (map_zero e).symm) : Ideal.Quotient.mk I x = 0))

/-- A function vanishing on the puncture becomes integral after restriction,
since the transition to stage j makes π divisible by t^(j+2) in the plus ring. -/
private theorem eventually_plus (i : ℕ) (x : (B.U i).point.testOverV.test.carrier)
    (hx : (B.toClosed i).hom.toRingHom x = 0) :
    ∃ j : ℕ, ∃ h : i ≤ j, (B.transition h).hom.toRingHom x ∈ (B.U j).point.testOverV.test.plus := by
  obtain ⟨y, rfl⟩ := B.closed_dvd i x hx
  let W := (B.U i).point.testOverV
  have ht : Filter.Tendsto (fun j : ℕ ↦ T.root W 0 ^ (j + 2) * y) Filter.atTop (nhds 0) := by
    simpa only [zero_mul, Function.comp_apply] using Filter.Tendsto.mul_const y
      ((T.punctured W).isTopologicallyNilpotent.comp (Filter.tendsto_add_atTop_nat 2))
  obtain ⟨j, hj, h⟩ := ((ht.eventually_mem (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)).and
    (Filter.eventually_ge_atTop i)).exists
  let Z := (B.U j).point.testOverV
  let r := B.transition h
  have hz := ((B.U j).point.factor_iff Z).mpr
    ⟨⟨⟨𝟙 _, PuncturedTowerPoint.map_id _⟩, RingHom.id_comp _⟩⟩
  obtain ⟨b, hb, he⟩ : ∃ b ∈ Z.test.plus, Z.toV D.w.π = T.root Z 0 ^ (j + 2) * b := hz
  refine ⟨j, h, ?_⟩
  have hy := r.hom.map_mem_plus _ hj
  rw [map_mul, map_pow, root_natural (D := D) T r] at hy
  have hπ : (B.transition h).hom.toRingHom ((B.U i).point.testOverV.toV D.w.π) =
      T.root Z 0 ^ (j + 2) * b := (RingHom.congr_fun r.comm_toV D.w.π).trans he
  rw [map_mul, hπ, mul_right_comm]
  exact Z.test.plus.mul_mem hy hb

/-- The same bound holds uniformly for compact families. -/
private theorem compact_eventually_plus (i : ℕ) (X : Set (B.U i).point.testOverV.test.carrier)
    (hX : IsCompact X) (hz : ∀ x ∈ X, (B.toClosed i).hom.toRingHom x = 0) :
    ∃ j : ℕ, ∃ h : i ≤ j, ∀ x ∈ X,
      (B.transition h).hom.toRingHom x ∈ (B.U j).point.testOverV.test.plus := by
  let U (j : Set.Ici i) := (B.transition j.property).hom.toRingHom ⁻¹'
    ((B.U j.val).point.testOverV.test.plus : Set _)
  have hm : Monotone U := by
    intro j l h x hx
    have he := congrArg (fun f : (B.U i).point.testOverV.test ⟶ (B.U l.val).point.testOverV.test ↦
      f.toRingHom x) (B.comp j.property (show j.val ≤ l.val from h))
    exact (congrArg (fun z ↦ z ∈ (B.U l.val).point.testOverV.test.plus) he).mp
      ((B.transition (show j.val ≤ l.val from h)).hom.map_mem_plus _ hx)
  have hc : X ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, h, hj⟩ := B.eventually_plus i x (hz x hx)
    exact Set.mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩
  obtain ⟨j, hj⟩ := hX.elim_directed_cover U (fun j ↦ (B.U j.val).point.testOverV.test.isOpen_plus.preimage
    (B.transition j.property).hom.continuous_toRingHom) hc hm.directed_le
  exact ⟨j.val, j.property, fun _ hx ↦ hj hx⟩

/-- Any finite list of errors in the kernel can be made uniformly divisible
by an arbitrary power of the parameter, with integral quotients. -/
private theorem shrink_errors (n i d : ℕ) {ι : Type*} [Finite ι]
    (x : ι → C(P n, (B.U i).point.testOverV.test.carrier))
    (hz : ∀ a, B.closed n i (x a) = 0) :
    ∃ j : ℕ, ∃ h : i ≤ j, ∀ a, ∃ y : C(P n, (B.U j).point.testOverV.test.carrier),
      (∀ p, y p ∈ (B.U j).point.testOverV.test.plus) ∧
      ∀ p, B.shrink n h (x a) p = T.root (B.U j).point.testOverV 0 ^ d * y p := by
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  obtain ⟨u, hu⟩ := ((T.punctured (B.U i).point.testOverV).isUnit.pow d)
  let z (a : ι) := ContinuousMap.const (P n) (↑u⁻¹ : (B.U i).point.testOverV.test.carrier) * x a
  let X := ⋃ a, Set.range (z a)
  have hX : IsCompact X := isCompact_iUnion fun a ↦ isCompact_range (z a).continuous
  have hf : ∀ y ∈ X, (B.toClosed i).hom.toRingHom y = 0 := by
    intro y hy
    obtain ⟨a, p, rfl⟩ := Set.mem_iUnion.mp hy
    exact DFunLike.congr_fun ((map_mul (B.closed n i) _ (x a)).trans
      (by rw [hz, mul_zero]) : B.closed n i (z a) = 0) p
  obtain ⟨j, h, hj⟩ := B.compact_eventually_plus i X hX hf
  refine ⟨j, h, fun a ↦ ⟨B.shrink n h (z a), fun p ↦ hj _ (Set.mem_iUnion.mpr ⟨a, p, rfl⟩), ?_⟩⟩
  intro p
  have he : x a p = T.root (B.U i).point.testOverV 0 ^ d * z a p := by
    dsimp only [z]
    rw [← hu, mul_apply, ContinuousMap.const_apply, ← mul_assoc, Units.mul_inv, one_mul]
  have hh := congrArg (B.transition h).hom.toRingHom he
  rw [map_mul, map_pow, root_natural (D := D) T (B.transition h)] at hh
  exact hh

end Shrinking

/- We prove the limit assertion for these rings directly. A germ is represented
by a family of functions compatible from some stage onwards. Requiring a common
closed restriction at every stage lets us evaluate representatives at any stage
without changing the prescribed special fibre.

The two quotients serve different purposes. The kernel of restriction from
germs to the puncture is henselian by shrinking finite tuples into a complete
integral ring. The kernel from representatives to germs consists of eventually
zero families, so finitely many relations over germs hold at a common stage. -/

section CompleteFamilies

open Polynomial

private theorem gabber_monic {R : Type u} [CommRing R] (n : ℕ) (a : Fin (n + 1) → R) :
    (Polynomial.X ^ n * (Polynomial.X - 1) + ∑ i, C (a i) * Polynomial.X ^ (i : ℕ) : R[X]).Monic := by
  nontriviality R
  rw [← C_1]
  apply ((monic_X_pow n).mul (monic_X_sub_C 1)).add_of_left
  apply degree_lt_degree
  rw [(monic_X_pow n).natDegree_mul (monic_X_sub_C 1), natDegree_X_pow, natDegree_X_sub_C]
  exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt)))

/-- Gabber's criterion only needs each finite tuple of errors to come from
an ideal of definition of some complete ring. -/
private theorem hensel_of_small {A : Type u} [CommRing A] (I : Ideal A)
    (small : ∀ (n : ℕ) (x : Fin (n + 1) → I),
      ∃ (R : Type u) (_ : CommRing R) (J : Ideal R) (_ : IsAdicComplete J R)
        (f : R →+* A) (y : Fin (n + 1) → J), ∀ i, f (y i) = x i) :
    HenselianPair A I := by
  apply ((henselianPair_tfae_exists.{u, u} A I).out 5 1).mp
  constructor
  · apply le_trans _ Ideal.jacobson_bot.symm.le
    intro x hx
    apply Ring.mem_jacobson_iff.mpr
    intro b
    obtain ⟨R, _, J, _, f, y, hy⟩ := small 0 (fun _ ↦ ⟨x * b, I.mul_mem_right b hx⟩)
    have hu := (Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J (y 0).property) 1).map f
    rw [mul_one, map_add, map_one, hy] at hu
    exact hu
  rintro g _ n hn x rfl
  obtain ⟨R, _, J, _, f, y, hy⟩ := small n x
  have := IsAdicComplete.henselianRing R J
  have hh := ((henselianPair_tfae_exists.{u, u} R J).out 1 5).mp
    (henselianPair_of_henselianRing R J)
  obtain ⟨z, hz, hr⟩ := hh.2 _ (gabber_monic n (fun i ↦ (y i : R))) n hn y rfl
  have hu := Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson J hz) 1
  rw [mul_one, sub_add_cancel] at hu
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
    eval_finsetSum, eval_C] at hr ⊢
  have he := congrArg f hr
  simp only [map_add, map_mul, map_sub, map_one, map_pow, map_sum, hy, map_zero] at he
  refine ⟨f z, ?_, he⟩
  have hm := congrArg (Ideal.Quotient.mk I) he
  have hx (i) := Ideal.Quotient.eq_zero_iff_mem.mpr (x i).property
  simp only [map_add, map_mul, map_sum, hx,
    zero_mul, Finset.sum_const_zero, add_zero, map_zero] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.mp (((hu.map f).pow n |>.map
    (Ideal.Quotient.mk I)).mul_right_eq_zero.mp hm)

end CompleteFamilies

section ContinuousFamilies

/-- The compact-open topology is adic for the constant parameter. Pointwise
division by its powers is continuous because it is a unit in the Tate ring. -/
private theorem complete_plus_functions (W : UniformTateTest (𝓞 H))
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [LocallyCompactSpace X] (t : W.plus)
    (ht : Huber.IsPseudoUniformizer (t : W.carrier)) :
    IsAdicComplete (Ideal.span {ContinuousMap.const X t}) C(X, W.plus) := by
  have : IsUniformAddGroup W.plus := W.isUniformAddGroup_plus
  have : CompleteSpace W.plus := W.completeSpace_plus
  have ha : IsAdic (Ideal.span {t}) := W.plus.isAdic_span_singleton_of_isOpen_of_isBounded
    W.isOpen_plus (Huber.IsUniform.isBounded_powerBoundedSubring.subset W.le_powerBounded)
    ht t.property
  let J := Ideal.span {ContinuousMap.const X t}
  have hm (n : ℕ) (f : C(X, W.plus)) :
      f ∈ J ^ n ↔ ∀ x, f x ∈ (Ideal.span {t} : Ideal W.plus) ^ n := by
    simp only [J, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨g, rfl⟩ x
      exact ⟨g x, by rw [mul_apply, pow_apply, ContinuousMap.const_apply]⟩
    · intro h
      choose g hg using h
      obtain ⟨u, hu⟩ := ht.isUnit.pow n
      have he : (fun x ↦ (g x : W.carrier)) = fun x ↦ (↑u⁻¹ : W.carrier) * f x := by
        funext x
        rw [hg, Subring.coe_mul, Subring.coe_pow, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      have hc : Continuous g := continuous_induced_rng.mpr (by
        rw [Function.comp_def, he]
        exact continuous_const.mul (continuous_subtypeVal.comp f.continuous))
      refine ⟨⟨g, hc⟩, ContinuousMap.ext fun x ↦ ?_⟩
      rw [mul_apply, pow_apply, ContinuousMap.const_apply]
      exact hg x
  have hj : IsAdic J := by
    rw [isAdic_iff]
    constructor
    · intro n
      have he : (↑(J ^ n) : Set C(X, W.plus)) =
          {f : C(X, W.plus) | Set.MapsTo f Set.univ (↑((Ideal.span {t} : Ideal W.plus) ^ n) : Set W.plus)} :=
        Set.ext fun f ↦ (hm n f).trans ⟨fun h x _ ↦ h x, fun h x ↦ h (Set.mem_univ x)⟩
      rw [he]
      exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ((isAdic_iff.mp ha).1 n)
    · intro U hU
      obtain ⟨⟨_, n⟩, -, h⟩ := ha.hasBasis_nhds_zero.nhds_continuousMapConst
        (X := X) |>.mem_iff.mp hU
      exact ⟨n, fun f hf ↦ h (fun x _ ↦ (hm n f).mp hf x)⟩
  -- As in TauCeti.Topology.ContinuousMap.CompactConvergence.Group, induce
  -- the uniform group structure along the embedding into uniform convergence.
  have : IsUniformAddGroup C(X, W.plus) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isUniformInducing.isUniformAddGroup
      (AddMonoidHom.mk' (ContinuousMap.toUniformOnFunIsCompact : C(X, W.plus) → _) fun _ _ ↦ rfl)
  exact hj.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

end ContinuousFamilies

section GermPresentation

open Filter

variable {ι : Type} [LinearOrder ι] [OrderBot ι]
    {A : ι → Type u} [∀ j, CommRing (A j)] {C₀ : Type u} [CommRing C₀]
    (r : ∀ {i j : ι}, i ≤ j → A i →+* A j) (s : ∀ j, A j →+* C₀)

/-- Representatives of germs with fixed reduction even at the initial stages. -/
private def representatives : Subring (∀ j, A j) where
  carrier := {x | (∀ j, s j (x j) = s ⊥ (x ⊥)) ∧
    ∀ᶠ j in atTop, ∀ m (h : j ≤ m), r h (x j) = x m}
  zero_mem' := ⟨fun j ↦ (map_zero _).trans (map_zero _).symm,
    Eventually.of_forall fun _ _ _ ↦ map_zero _⟩
  one_mem' := ⟨fun j ↦ (map_one _).trans (map_one _).symm,
    Eventually.of_forall fun _ _ _ ↦ map_one _⟩
  neg_mem' := by
    rintro x ⟨hx, h⟩
    exact ⟨fun j ↦ by simp only [Pi.neg_apply, map_neg, hx j],
      h.mono fun j hj m hk ↦ by simp only [Pi.neg_apply, map_neg, hj m hk]⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, g⟩
    exact ⟨fun j ↦ by simp only [Pi.add_apply, map_add, hx j, hy j],
      (h.and g).mono fun j hj m hk ↦ by
        simp only [Pi.add_apply, map_add, hj.1 m hk, hj.2 m hk]⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, g⟩
    exact ⟨fun j ↦ by simp only [Pi.mul_apply, map_mul, hx j, hy j],
      (h.and g).mono fun j hj m hk ↦ by
        simp only [Pi.mul_apply, map_mul, hj.1 m hk, hj.2 m hk]⟩

private def eventualKernel {R : Type u} [CommRing R] {L : ι → Type u} [∀ j, CommRing (L j)]
    (v : ∀ j, R →+* L j) : Ideal R where
  carrier := {x | ∀ᶠ j in atTop, v j x = 0}
  zero_mem' := Eventually.of_forall fun _ ↦ map_zero _
  add_mem' := fun {x y} hx hy ↦ (Eventually.and hx hy).mono fun j h ↦ by
    rw [map_add, h.1, h.2, add_zero]
  smul_mem' := fun c _ h ↦ Eventually.mono h fun j hj ↦ by rw [smul_eq_mul, map_mul, hj, mul_zero]

private theorem eventually_equal_lift {R G : Type u} [CommRing R] [CommRing G]
    (q : R →+* G) (v : ∀ j, R →+* A j) (hq : RingHom.ker q = eventualKernel v)
    {x y : R} (h : ∀ᶠ j in atTop, v j x = v j y) : q x = q y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hq]
  exact h.mono fun j hj ↦ by rw [map_sub, hj, sub_self]

/-- A stage maps to the quotient even though extending a representative
to the finitely many earlier stages requires arbitrary choices. -/
private theorem stage_hom (hs : ∀ j, Function.Surjective (s j))
    (hc : ∀ i j (h : i ≤ j), (s j).comp (r h) = s i)
    (ht : ∀ i j m (h : i ≤ j) (l : j ≤ m), (r l).comp (r h) = r (h.trans l))
    (v : ∀ j, representatives @r s →+* A j) (hv : ∀ j x, v j x = x.val j)
    (i : ι) :
    ∃ f : A i →+* (representatives @r s ⧸ eventualKernel v),
      ∀ x (y : representatives @r s), (∀ᶠ j in atTop, ∀ h : i ≤ j, r h x = v j y) →
        f x = Ideal.Quotient.mk _ y := by
  classical
  let q := Ideal.Quotient.mk (eventualKernel v)
  have he (x : A i) : ∃ y : representatives @r s, ∀ j (h : i ≤ j), v j y = r h x := by
    let z (j : ι) := if h : i ≤ j then r h x else (hs j (s i x)).choose
    have hz (j) : s j (z j) = s i x := by
      dsimp only [z]
      split
      · exact RingHom.congr_fun (hc _ _ _) x
      · exact (hs j (s i x)).choose_spec
    refine ⟨⟨z, fun j ↦ (hz j).trans (hz ⊥).symm, ?_⟩, fun j h ↦ (hv _ _).trans (dite_eq_left h)⟩
    filter_upwards [eventually_ge_atTop i] with j hj m hk
    simp only [z, dite_eq_left hj, dite_eq_left (hj.trans hk)]
    exact RingHom.congr_fun (ht i j m hj hk) x
  choose y hy using he
  have eq := fun {a b} ↦ eventually_equal_lift q v Ideal.mk_ker (x := a) (y := b)
  refine ⟨{ toFun := fun x ↦ q (y x)
            map_one' := ?_
            map_zero' := ?_
            map_add' := ?_
            map_mul' := ?_ }, fun x z h ↦ eq ?_⟩
  · rw [← map_one q]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_one, map_one])
  · intro x z
    rw [← map_mul]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_mul, map_mul, hy _ j h, hy _ j h])
  · rw [← map_zero q]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_zero, map_zero])
  · intro x z
    rw [← map_add]
    exact eq ((eventually_ge_atTop i).mono fun j h ↦ by rw [hy _ j h, map_add, map_add, hy _ j h, hy _ j h])
  · exact (h.and (eventually_ge_atTop i)).mono fun j hj ↦ (hy x j hj.2).trans (hj.1 hj.2)

/-- Present the germ ring as a quotient with evaluation maps on representatives.
For each finite family choose a common stage of compatibility before shrinking. -/
private theorem germ_presentation
    (hs : ∀ j, Function.Surjective (s j))
    (hc : ∀ i j (h : i ≤ j), (s j).comp (r h) = s i)
    (ht : ∀ i j m (h : i ≤ j) (l : j ≤ m), (r l).comp (r h) = r (h.trans l))
    (small : ∀ (i : ι) (n : ℕ) (x : Fin (n + 1) → A i), (∀ a, s i (x a) = 0) →
      ∃ (j : ι) (h : i ≤ j) (L : Type u) (_ : CommRing L) (J : Ideal L)
        (_ : IsAdicComplete J L) (f : L →+* A j) (y : Fin (n + 1) → J),
        ∀ a, f (y a) = r h (x a)) :
    ∃ (R : Type u) (_ : CommRing R) (v : ∀ j, R →+* A j) (w : A ⊥ →+* R)
      (p : (R ⧸ eventualKernel v) →+* C₀), Function.Surjective p ∧
      HenselianPair _ (RingHom.ker p) ∧
      ∀ j, (v j).comp w = r bot_le ∧ (s j).comp (v j) = p.comp (Ideal.Quotient.mk _) := by
  let R := representatives @r s
  let v (j) : R →+* A j := (Pi.evalRingHom A j).comp R.subtype
  let w : A ⊥ →+* R := (RingHom.pi fun j ↦ r (bot_le : ⊥ ≤ j)).codRestrict R fun x ↦
    ⟨fun j ↦ (RingHom.congr_fun (hc ⊥ j bot_le) x).trans
      (RingHom.congr_fun (hc ⊥ ⊥ bot_le) x).symm,
      Eventually.of_forall fun j m h ↦ RingHom.congr_fun (ht ⊥ j m bot_le h) x⟩
  let q := Ideal.Quotient.mk (eventualKernel v)
  let p := Ideal.Quotient.lift (eventualKernel v) ((s ⊥).comp (v ⊥)) (by
    intro x hx
    obtain ⟨j, hj⟩ := (show ∀ᶠ j in atTop, v j x = 0 from hx).exists
    exact (x.property.1 j).symm.trans ((congrArg (s j) hj).trans (map_zero _)))
  refine ⟨R, inferInstance, v, w, p, ?_, hensel_of_small _ ?_,
    fun j ↦ ⟨rfl, RingHom.ext fun x ↦ x.property.1 j⟩⟩
  · intro z
    obtain ⟨x, rfl⟩ := hs ⊥ z
    exact ⟨q (w x), RingHom.congr_fun (hc ⊥ ⊥ bot_le) x⟩
  intro n x
  choose z hz using fun a ↦ Ideal.Quotient.mk_surjective (x a).val
  obtain ⟨i, hi⟩ := (eventually_all.mpr fun a ↦ (z a).property.2).exists
  have hzero (a) : s i (v i (z a)) = 0 := ((z a).property.1 i).trans
    ((congrArg p (hz a)).trans (x a).property)
  obtain ⟨j, h, L, _, J, hJ, f, y, hy⟩ := small i n _ hzero
  obtain ⟨g, hg⟩ := stage_hom @r s hs hc ht v (fun _ _ ↦ rfl) j
  refine ⟨L, inferInstance, J, hJ, g.comp f, y, fun a ↦ Eq.trans ?_ (hz a)⟩
  rw [RingHom.comp_apply, hy]
  apply hg
  exact Eventually.of_forall fun m hk ↦ (RingHom.congr_fun (ht i j m h hk) _).trans
    (hi a m (h.trans hk))

end GermPresentation

section GermBands

private theorem band_presentation (n i : ℕ) :
    let A (j : ℕ) := C(P n, (B.U (i + j)).point.testOverV.test.carrier)
    ∃ (R : Type u) (_ : CommRing R) (v : ∀ j, R →+* A j) (w : A ⊥ →+* R)
      (p : (R ⧸ eventualKernel v) →+* C(P n, S)), Function.Surjective p ∧
      HenselianPair _ (RingHom.ker p) ∧
      ∀ j, (v j).comp w = B.shrink n (Nat.le_add_right i j) ∧
        (B.closed n (i + j)).comp (v j) = p.comp (Ideal.Quotient.mk _) := by
  let A (j : ℕ) := C(P n, (B.U (i + j)).point.testOverV.test.carrier)
  have : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  refine germ_presentation (A := A) (fun {j l₁} h ↦ B.shrink n (Nat.add_le_add_left h i))
    (fun j ↦ B.closed n (i + j)) (fun j ↦ B.closed_surjective n (i + j)) ?_ ?_ ?_
  · intro j l₁ h
    ext x p
    exact congrArg (fun f : (B.U (i + j)).point.testOverV.test ⟶ B.S.test ↦ f.toRingHom (x p))
      (B.compatible (Nat.add_le_add_left h i))
  · intro j l₁ l h g
    ext x p
    exact congrArg (fun f : (B.U (i + j)).point.testOverV.test ⟶ (B.U (i + l)).point.testOverV.test ↦
      f.toRingHom (x p)) (B.comp (Nat.add_le_add_left h i) (Nat.add_le_add_left g i))
  intro j d x hx
  obtain ⟨l₂, h, hy⟩ := B.shrink_errors n (i + j) 1 x hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right i j).trans h)
  choose y hm he using hy
  let W := (B.U (i + m)).point.testOverV
  let t : W.test.plus := ⟨T.root W 0, W.test.mem_plus_of_isTopologicallyNilpotent
    (T.punctured W).isTopologicallyNilpotent⟩
  let z (a) : C(P n, W.test.plus) := ⟨fun p ↦ ⟨y a p, hm a p⟩,
    (y a).continuous.subtype_mk _⟩
  let f := RingHom.compLeftContinuous (P n) W.test.plus.subtype continuous_subtypeVal
  refine ⟨m, Nat.le_of_add_le_add_left h, _, _, _, complete_plus_functions W.test (P n) t
    (T.punctured W), f, fun a ↦ ⟨ContinuousMap.const _ t * z a,
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)⟩, fun a ↦ ContinuousMap.ext fun p ↦ ?_⟩
  exact ((congrArg (· * y a p) (pow_one (T.root W 0))).symm.trans (he a p).symm)

end GermBands

section SpreadObjects

open Algebra.TensorProduct Filter

variable {R C₀ G L : Type u} [CommRing R] [CommRing C₀] [CommRing G] [CommRing L]

/-- Transport the equivalence for a henselian quotient across the identification
of that quotient with the ring of the puncture. -/
private theorem germ_object (p : G →+* C₀) (hp : Function.Surjective p)
    (hh : HenselianPair _ (RingHom.ker p)) (Y : CommAlgCat.FiniteEtale.{u} C₀) :
    letI := p.toAlgebra
    ∃ Z : CommAlgCat.FiniteEtale.{u} G, Nonempty ((C₀ ⊗[G] Z.obj) ≃ₐ[C₀] Y.obj) := by
  let := p.toAlgebra
  let Q := G ⧸ RingHom.ker p
  let e := RingHom.quotientKerEquivOfSurjective hp
  let : Algebra Q C₀ := e.toRingHom.toAlgebra
  let : Algebra Q Y.obj := ((algebraMap C₀ Y.obj).comp e.toRingHom).toAlgebra
  have : IsScalarTower G Q C₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Q C₀ Y.obj := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale Q C₀ := RingHom.etale_algebraMap.mp (.of_bijective e.bijective)
  have : Algebra.Etale Q Y.obj := Algebra.Etale.comp Q C₀ _
  have : Module.Finite Q C₀ := Module.Finite.of_surjective (Algebra.ofId Q C₀).toLinearMap e.surjective
  have : Module.Finite Q Y.obj := Module.Finite.trans C₀ _
  let F₀ := CommAlgCat.FiniteEtale.baseChange.{u, u, u} G Q
  have : F₀.IsEquivalence := isEquivalence_baseChange_quotient G _ hh
  let W := CommAlgCat.FiniteEtale.of Q Y.obj
  let Z := F₀.objPreimage W
  let a : (Q ⊗[G] Z.obj) ≃ₐ[Q] Y.obj := CommAlgCat.algEquivOfIso
    ((CommAlgCat.finiteEtale Q).ι.mapIso (F₀.objObjPreimageIso W))
  let b : (C₀ ⊗[Q] Y.obj) ≃ₐ[C₀] Y.obj := AlgEquiv.extendScalarsOfSurjective
    (R := Q) e.surjective (AlgEquiv.ofBijective includeRight
      (includeRight_bijective (R := Q) (A := C₀) e.bijective)).symm
  exact ⟨Z, ⟨(cancelBaseChange G Q C₀ C₀ Z.obj).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl a).trans b)⟩⟩

variable {A : ℕ → Type u} [∀ j, CommRing (A j)] [Algebra R L]

/-- A relation in the quotient of representatives holds at all sufficiently late stages. -/
private theorem relation_eventually (v : ∀ j, R →+* A j) (x : L)
    (hx : x ∈ (eventualKernel v).map (algebraMap R L)) :
    ∀ᶠ j in atTop,
      letI := (v j).toAlgebra
      (1 ⊗ₜ[R] x : A j ⊗[R] L) = 0 := by
  let alg (j : ℕ) : Algebra R (A j) := (v j).toAlgebra
  let w (j) := (includeRight : L →ₐ[R] A j ⊗[R] L).toRingHom
  suffices (eventualKernel v).map (algebraMap R L) ≤ eventualKernel w from this hx
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  apply (show ∀ᶠ j in atTop, v j a = 0 from ha).mono
  intro j hj
  have he : algebraMap R (A j) a = 0 := hj
  exact (includeRight.commutes a).trans (by
    rw [IsScalarTower.algebraMap_apply R (A j) (A j ⊗[R] L), he, map_zero])

/-- The monic equations for a finite set of algebra generators over the germ
ring hold simultaneously at a sufficiently late stage. -/
private theorem finite_eventually (v : ∀ j, R →+* A j) [Algebra.FiniteType R L]
    [Module.Finite R ((R ⧸ eventualKernel v) ⊗[R] L)] :
    ∀ᶠ j in atTop,
      letI := (v j).toAlgebra
      Module.Finite (A j) (A j ⊗[R] L) := by
  let I := eventualKernel v
  let alg (j : ℕ) : Algebra R (A j) := (v j).toAlgebra
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := L)
  have hi (x : L) : ∀ᶠ j in atTop, IsIntegral (A j) (1 ⊗ₜ[R] x : A j ⊗[R] L) := by
    let g : L →ₐ[R] (R ⧸ I) ⊗[R] L := includeRight
    obtain ⟨p, hp, he⟩ := Algebra.IsIntegral.isIntegral (R := R) (g x)
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply] at he
    have hz := (quotIdealMapEquivQuotTensor L I).injective
      ((quotIdealMapEquivQuotTensor_mk L I _).trans (he.trans (map_zero _).symm))
    filter_upwards [relation_eventually v _ (Ideal.Quotient.eq_zero_iff_mem.mp hz)] with j hj
    exact IsIntegral.tower_top (R := R) ⟨p, hp,
      (Polynomial.aeval_algHom_apply (includeRight : L →ₐ[R] A j ⊗[R] L) x p).trans hj⟩
  filter_upwards [(eventually_all_finite s.finite_toSet).mpr fun x _ ↦ hi x] with j hj
  have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (R := A j)
    (s.finite_toSet.image (fun x ↦ (1 : A j) ⊗ₜ[R] x)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hj x hx)
  rw [adjoin_one_tmul_image_eq_top _ hs] at hfin
  exact Module.Finite.of_surjective (Subalgebra.val (⊤ : Subalgebra (A j) (A j ⊗[R] L))).toLinearMap
    (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩)

/-- Lift an étale algebra along the quotient by eventually zero families.
At this point the algebra over representatives need only be étale. -/
private theorem etale_representatives (I : Ideal R)
    (Z : CommAlgCat.FiniteEtale.{u} (R ⧸ I)) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra R L), Algebra.Etale R L ∧
      Nonempty (((R ⧸ I) ⊗[R] L) ≃ₐ[R ⧸ I] Z.obj) := by
  let Q := R ⧸ I
  let : Algebra R Z.obj := ((algebraMap Q Z.obj).comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R Q Z.obj := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨L, _, _, he, ψ, hψ, hk⟩ := etale_lift_along_surjection R Q Z.obj
    Ideal.Quotient.mk_surjective
  have hker : RingHom.ker ψ.toRingHom = I.map (algebraMap R L) :=
    hk.trans (congrArg (Ideal.map (algebraMap R L)) Ideal.mk_ker)
  have a : (L ⧸ I.map (algebraMap R L)) ≃ₐ[R] Z.obj :=
    hker ▸ Ideal.quotientKerAlgEquivOfSurjective hψ
  exact ⟨L, inferInstance, inferInstance, he,
    ⟨(quotIdealMapEquivQuotTensor L I).symm.trans
      (AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective a)⟩⟩

private theorem spread_object (v : ∀ j, R →+* A j) (s : ∀ j, A j →+* C₀)
    (p : (R ⧸ eventualKernel v) →+* C₀) (hp : Function.Surjective p)
    (hh : HenselianPair _ (RingHom.ker p))
    (hs : ∀ j, (s j).comp (v j) = p.comp (Ideal.Quotient.mk _))
    (Y : CommAlgCat.FiniteEtale.{u} C₀) :
    ∃ (j : ℕ) (Z : CommAlgCat.FiniteEtale.{u} (A j)) (f : Z.obj →+* Y.obj),
      Pull (s j) Z Y f := by
  let I := eventualKernel v
  let Q := R ⧸ I
  let := p.toAlgebra
  let := (p.comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R Q C₀ := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Z, ⟨e⟩⟩ := germ_object p hp hh Y
  obtain ⟨L, _, _, hL, ⟨a⟩⟩ := etale_representatives I Z
  have : Module.Finite R Q := Module.Finite.of_surjective (Algebra.linearMap R Q)
    Ideal.Quotient.mk_surjective
  let : Algebra R Z.obj := ((algebraMap Q Z.obj).comp (Ideal.Quotient.mk I)).toAlgebra
  have : IsScalarTower R Q Z.obj := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite R Z.obj := Module.Finite.trans Q _
  have : Module.Finite R (Q ⊗[R] L) :=
    Module.Finite.of_surjective (a.symm.toLinearEquiv.toLinearMap.restrictScalars R) a.symm.surjective
  obtain ⟨j, hj⟩ := (finite_eventually (L := L) v).exists
  let := (v j).toAlgebra
  let := (s j).toAlgebra
  have : IsScalarTower R (A j) C₀ := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun (hs j) x).symm
  let W := CommAlgCat.FiniteEtale.of (A j) (A j ⊗[R] L)
  let b : (C₀ ⊗[A j] W.obj) ≃ₐ[C₀] Y.obj := (cancelBaseChange R (A j) C₀ C₀ L).trans
    ((cancelBaseChange R Q C₀ C₀ L).symm.trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl a).trans e))
  exact ⟨j, W, b.toRingHom.comp includeRight.toRingHom, b, fun _ ↦ rfl⟩

end SpreadObjects

/-- Paper: Complete IV.1.6.3, p. 393. Object descent input for iv:germs,
using [Dia, Proposition 11.23(i) and Lemma 15.6]. The powers 0, 1 and 2
serve respectively for the cover, action and cocycle. -/
theorem descend_object (n : ℕ) (hn : n ≤ 2) (Y : CommAlgCat.FiniteEtale.{u} C(P n, S)) :
    ∃ (i : ℕ) (Y' : CommAlgCat.FiniteEtale.{u} C(P n, (B.U i).point.testOverV.test.carrier)) (f : Y'.obj →+* Y.obj),
      Pull (B.closed n i) Y' Y f := by
  obtain ⟨R, _, v, _, p, hp, hh, hv⟩ := B.band_presentation n 0
  obtain ⟨j, Z, f, hf⟩ := spread_object v (fun j ↦ B.closed n (0 + j)) p hp hh
    (fun j ↦ (hv j).2) Y
  exact ⟨0 + j, Z, f, hf⟩

section SpreadMaps

open Algebra.TensorProduct Filter

variable {A R G C₀ Y Z : Type u} [CommRing A] [CommRing R] [CommRing G] [CommRing C₀]
    [CommRing Y] [CommRing Z] [Algebra A R] [Algebra A G] [Algebra A C₀] [Algebra A Y]
    [Algebra A Z]

private theorem tensor_kernel (q : R →ₐ[A] G) (hq : Function.Surjective q) (Z : Type u)
    [CommRing Z] [Algebra A Z] :
    RingHom.ker (Algebra.TensorProduct.map q (AlgHom.id A Z)).toRingHom =
      (RingHom.ker q.toRingHom).map (algebraMap R (R ⊗[A] Z)) := by
  let f := Algebra.TensorProduct.map q (AlgHom.id A Z)
  let I := (RingHom.ker q.toRingHom).map (algebraMap R (R ⊗[A] Z))
  let g := Ideal.Quotient.mkₐ A I
  have h : RingHom.ker q.toRingHom ≤ RingHom.ker (g.comp includeLeft).toRingHom :=
    fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let d := AlgHom.liftOfSurjective q hq (g.comp includeLeft) h
  let u := Algebra.TensorProduct.lift d (g.comp includeRight) (fun _ _ ↦ Commute.all _ _)
  have he : u.comp f = g := by
    apply Algebra.TensorProduct.ext'
    intro a z
    simp only [u, f, d, AlgHom.comp_apply, map_tmul, AlgHom.id_apply, lift_tmul,
      AlgHom.liftOfSurjective_apply, ← map_mul, includeLeft_apply, includeRight_apply,
      tmul_mul_tmul, mul_one, one_mul]
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (Ideal.map_le_iff_le_comap.mpr ?_)
  · exact (AlgHom.congr_fun he x).symm.trans ((congrArg u hx).trans (map_zero u))
  · intro x hx
    have hz : q x = 0 := hx
    exact (map_tmul q (AlgHom.id A Z) x 1).trans (by rw [hz, TensorProduct.zero_tmul])

private theorem lift_etale_map [Algebra.Etale A Y] (q : R →ₐ[A] G)
    (hq : Function.Surjective q) (hh : HenselianPair R (RingHom.ker q.toRingHom))
    (f : Y →ₐ[A] G) : ∃ g : Y →ₐ[A] R, q.comp g = f := by
  let I := RingHom.ker q.toRingHom
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  let a := e.symm.toAlgHom.comp f
  let b := AlgHom.liftEquiv A R Y (R ⧸ I) a
  have hl := ((henselianPair_tfae_exists.{u, u} R I).out 1 2).mp hh
  obtain ⟨t, ht⟩ := hl (R ⊗[A] Y) b
  let g := (t.restrictScalars A).comp includeRight
  refine ⟨g, AlgHom.ext fun y ↦ ?_⟩
  have he : Ideal.Quotient.mk I (g y) = a y :=
    (AlgHom.congr_fun ht (1 ⊗ₜ[A] y)).trans
      (AlgHom.congr_fun ((AlgHom.liftEquiv A R Y (R ⧸ I)).symm_apply_apply a) y)
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hq _).symm.trans
    ((congrArg e he).trans (e.apply_symm_apply (f y)))

/-- Lift the images of polynomial generators to representatives, then choose
one stage where all generators of the relation ideal vanish. -/
private theorem spread_relations {L : ℕ → Type u} [∀ j, CommRing (L j)] [∀ j, Algebra A (L j)]
    [Algebra.FinitePresentation A Y] (q : R →ₐ[A] G) (hq : Function.Surjective q)
    (v : ∀ j, R →ₐ[A] L j) (s : ∀ j, L j →ₐ[A] C₀) (p : G →ₐ[A] C₀)
    (hv : ∀ x, q x = 0 → ∀ᶠ j in atTop, v j x = 0)
    (hs : ∀ j, (s j).comp (v j) = p.comp q)
    (f : Y →ₐ[A] G) : ∃ j, ∃ g : Y →ₐ[A] L j, (s j).comp g = p.comp f := by
  obtain ⟨n, a, ha, t, ht⟩ := Algebra.FinitePresentation.out (R := A) (A := Y)
  choose z hz using fun i ↦ hq (f (a (MvPolynomial.X i)))
  let b : MvPolynomial (Fin n) A →ₐ[A] R := MvPolynomial.aeval z
  have he : q.comp b = f.comp a := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hz i
  have hzero (x) (hx : x ∈ (t : Set _)) : q (b x) = 0 := by
    have hax : x ∈ RingHom.ker a.toRingHom := ht ▸ (Ideal.subset_span hx : x ∈ Ideal.span (t : Set _))
    exact (AlgHom.congr_fun he x).trans ((congrArg f (show a x = 0 from hax)).trans (map_zero _))
  obtain ⟨j, hj⟩ := ((eventually_all_finite t.finite_toSet).mpr
    fun x hx ↦ hv (b x) (hzero x hx)).exists
  have hk : RingHom.ker a.toRingHom ≤ RingHom.ker ((v j).comp b).toRingHom := by
    rw [← ht]
    exact Ideal.span_le.mpr fun x hx ↦ hj x hx
  refine ⟨j, AlgHom.liftOfSurjective a ha _ hk, AlgHom.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ha y
  rw [AlgHom.comp_apply, AlgHom.liftOfSurjective_apply]
  exact (AlgHom.congr_fun (hs j) (b x)).trans (congrArg p (AlgHom.congr_fun he x))

/-- Tensoring with the finite target algebra preserves the henselian pair.
Lift the map over the germs and use finite presentation of its source. -/
private theorem spread_tensor_map {L : ℕ → Type u} [∀ j, CommRing (L j)] [∀ j, Algebra A (L j)]
    [Algebra.Etale A Y] [Module.Finite A Z]
    (q : R →ₐ[A] G) (hq : Function.Surjective q)
    (v : ∀ j, R →ₐ[A] L j) (s : ∀ j, L j →ₐ[A] C₀) (p : G →ₐ[A] C₀)
    (hp : Function.Surjective p) (hh : HenselianPair G (RingHom.ker p.toRingHom))
    (hv : ∀ x, q x = 0 → ∀ᶠ j in atTop, v j x = 0)
    (hs : ∀ j, (s j).comp (v j) = p.comp q)
    (f : Y →ₐ[A] C₀ ⊗[A] Z) :
    ∃ j, ∃ g : Y →ₐ[A] L j ⊗[A] Z,
      (Algebra.TensorProduct.map (s j) (AlgHom.id A Z)).comp g = f := by
  let t := AlgHom.id A Z
  let w (j) := Algebra.TensorProduct.map (v j) t
  have h₁ : HenselianPair (G ⊗[A] Z) (RingHom.ker (Algebra.TensorProduct.map p t).toRingHom) := by
    rw [tensor_kernel p hp Z]
    exact henselianPair_map_of_isIntegral _ hh
  obtain ⟨g, hg⟩ := lift_etale_map _ (map_surjective p t hp Function.surjective_id) h₁ f
  have h₂ : RingHom.ker (Algebra.TensorProduct.map q t).toRingHom ≤
      eventualKernel (fun j ↦ (w j).toRingHom) := by
    rw [tensor_kernel q hq Z, Ideal.map_le_iff_le_comap]
    intro x hx
    exact (hv x hx).mono fun j hj ↦ (map_tmul (v j) t x 1).trans
      (by rw [hj, TensorProduct.zero_tmul])
  have h₃ (j) : (Algebra.TensorProduct.map (s j) t).comp (w j) =
      (Algebra.TensorProduct.map p t).comp (Algebra.TensorProduct.map q t) := by
    dsimp only [w]
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, hs]
  rw [← hg]
  exact spread_relations _ (map_surjective q t hq Function.surjective_id) w _ _
    (fun _ hx ↦ h₂ hx) h₃ g

end SpreadMaps

section CompatibleModels

open Algebra.TensorProduct

variable {A L C₀ : Type u} [CommRing A] [CommRing L] [CommRing C₀] [Algebra A C₀]

private theorem restrict_model [Algebra A L] (s : L →ₐ[A] C₀) (Y : CommAlgCat.FiniteEtale.{u} A)
    (Y₀ : CommAlgCat.FiniteEtale.{u} C₀) (e : C₀ ⊗[A] Y.obj ≃ₐ[C₀] Y₀.obj) :
    Pull s.toRingHom (CommAlgCat.FiniteEtale.of L (L ⊗[A] Y.obj)) Y₀
      (e.toRingHom.comp (Algebra.TensorProduct.map s (AlgHom.id A Y.obj)).toRingHom) := by
  let := s.toRingHom.toAlgebra
  have : IsScalarTower A L C₀ := .of_algebraMap_eq fun x ↦ (s.commutes x).symm
  refine ⟨(cancelBaseChange A L C₀ C₀ Y.obj).trans e, fun z ↦ ?_⟩
  suffices cancelBaseChange A L C₀ C₀ Y.obj (1 ⊗ₜ[L] z) =
      Algebra.TensorProduct.map s (AlgHom.id A Y.obj) z from congrArg e this
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul x y =>
    rw [cancelBaseChange_tmul, map_tmul, Algebra.smul_def, mul_one]
    rfl

private theorem pull_canonical (t : A →+* L)
    (Y : CommAlgCat.FiniteEtale.{u} A) :
    letI := t.toAlgebra
    Pull t Y (CommAlgCat.FiniteEtale.of L (L ⊗[A] Y.obj))
      (includeRight : Y.obj →ₐ[A] L ⊗[A] Y.obj).toRingHom := by
  let := t.toAlgebra
  exact ⟨AlgEquiv.refl, fun _ ↦ rfl⟩

/-- Extend a stage map by scalars and identify the two restrictions with the
specified models. Compatibility on pure tensors gives the full square. -/
private theorem compatible_map (t : A →+* L) :
    letI := t.toAlgebra
    ∀ (s : L →ₐ[A] C₀)
    (Y Z : CommAlgCat.FiniteEtale.{u} A) (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C₀)
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (e : C₀ ⊗[A] Y.obj ≃ₐ[C₀] Y₀.obj) (d : C₀ ⊗[A] Z.obj ≃ₐ[C₀] Z₀.obj)
    (_he : ∀ y, e (1 ⊗ₜ[A] y) = a y) (_hd : ∀ z, d (1 ⊗ₜ[A] z) = b z)
    (f : Y₀.obj →ₐ[C₀] Z₀.obj) (g : Y.obj →ₐ[A] L ⊗[A] Z.obj)
    (_hg : ∀ y, d (Algebra.TensorProduct.map s (AlgHom.id A Z.obj) (g y)) = f (a y)),
    ∃ (Y' Z' : CommAlgCat.FiniteEtale.{u} L)
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj) (f' : Y'.obj →ₐ[L] Z'.obj),
      Pull (algebraMap A L) Y Y' a' ∧ Pull (algebraMap A L) Z Z' b' ∧
      Pull s.toRingHom Y' Y₀ α ∧ Pull s.toRingHom Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α := by
  let := t.toAlgebra
  intro s Y Z Y₀ Z₀ a b e d he hd f g hg
  let g' := AlgHom.liftEquiv A L Y.obj (L ⊗[A] Z.obj) g
  refine ⟨CommAlgCat.FiniteEtale.of L (L ⊗[A] Y.obj), CommAlgCat.FiniteEtale.of L (L ⊗[A] Z.obj),
    includeRight.toRingHom, includeRight.toRingHom, _, _, g',
    pull_canonical t Y, pull_canonical t Z,
    restrict_model s Y Y₀ e, restrict_model s Z Z₀ d,
    RingHom.ext fun y ↦ ?_, RingHom.ext fun z ↦ ?_, RingHom.ext fun x ↦ ?_⟩
  · exact (congrArg e ((map_tmul s (AlgHom.id A Y.obj) 1 y).trans
      (congrArg (fun l ↦ l ⊗ₜ[A] y) (map_one s)))).trans (he y)
  · exact (congrArg d ((map_tmul s (AlgHom.id A Z.obj) 1 z).trans
      (congrArg (fun l ↦ l ⊗ₜ[A] z) (map_one s)))).trans (hd z)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul l y =>
    suffices d (Algebra.TensorProduct.map s (AlgHom.id A Z.obj) (g' (l ⊗ₜ[A] y))) =
        f (e (Algebra.TensorProduct.map s (AlgHom.id A Y.obj) (l ⊗ₜ[A] y))) from this
    have hm : algebraMap L (L ⊗[A] Z.obj) l = l ⊗ₜ[A] 1 := rfl
    have ht : s l ⊗ₜ[A] y = algebraMap C₀ (C₀ ⊗[A] Y.obj) (s l) * (1 ⊗ₜ[A] y) := by
      rw [show algebraMap C₀ (C₀ ⊗[A] Y.obj) (s l) = s l ⊗ₜ[A] 1 from rfl,
        tmul_mul_tmul, mul_one, one_mul]
    have h₁ : s l ⊗ₜ[A] (1 : Z.obj) = algebraMap C₀ (C₀ ⊗[A] Z.obj) (s l) := rfl
    dsimp only [g']
    rw [AlgHom.liftEquiv_tmul, Algebra.smul_def, map_mul, hm, map_tmul, map_tmul,
      AlgHom.id_apply, AlgHom.id_apply, h₁, map_mul, d.commutes, hg, ht, map_mul,
      e.commutes, he, map_mul, f.commutes]

end CompatibleModels

section StageMap

open Algebra.TensorProduct

private theorem stage_map {A C₀ R : Type u} [CommRing A] [CommRing C₀] [CommRing R]
    {L : ℕ → Type u} [∀ j, CommRing (L j)] (r : A →+* C₀) (t : ∀ j, A →+* L j)
    (s : ∀ j, L j →+* C₀) (ht : ∀ j, (s j).comp (t j) = r)
    (v : ∀ j, R →+* L j) (w : A →+* R) (p : (R ⧸ eventualKernel v) →+* C₀)
    (hp : Function.Surjective p) (hh : HenselianPair _ (RingHom.ker p))
    (hv : ∀ j, (v j).comp w = t j ∧ (s j).comp (v j) = p.comp (Ideal.Quotient.mk _))
    (Y Z : CommAlgCat.FiniteEtale.{u} A) (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C₀)
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (ha : Pull r Y Y₀ a) (hb : Pull r Z Z₀ b) (f : Y₀.obj →ₐ[C₀] Z₀.obj) :
    ∃ (j : ℕ) (Y' Z' : CommAlgCat.FiniteEtale.{u} (L j))
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj) (f' : Y'.obj →ₐ[L j] Z'.obj),
      Pull (t j) Y Y' a' ∧ Pull (t j) Z Z' b' ∧
      Pull (s j) Y' Y₀ α ∧ Pull (s j) Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α := by
  let := r.toAlgebra
  let := w.toAlgebra
  let alg (j) := (t j).toAlgebra
  let I := eventualKernel v
  let q := Ideal.Quotient.mkₐ A I
  let s' (j) : L j →ₐ[A] C₀ := { s j with commutes' := RingHom.congr_fun (ht j) }
  let v' (j) : R →ₐ[A] L j := { v j with commutes' := RingHom.congr_fun (hv j).1 }
  have hw : (p.comp (Ideal.Quotient.mk I)).comp w = r := by
    rw [← (hv 0).2, RingHom.comp_assoc, (hv 0).1, ht]
  let p' : (R ⧸ I) →ₐ[A] C₀ := { p with commutes' := RingHom.congr_fun hw }
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let u := ((d.symm.toAlgHom.comp (f.comp e.toAlgHom)).restrictScalars A).comp includeRight
  obtain ⟨j, g, hg⟩ := spread_tensor_map q (Ideal.Quotient.mkₐ_surjective A I) v' s' p' hp hh
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp hx)
    (fun j ↦ AlgHom.ext (RingHom.congr_fun (hv j).2)) u
  refine ⟨j, compatible_map (t j) (s' j) Y Z Y₀ Z₀ a b e d he hd f g (fun y ↦ ?_)⟩
  exact (congrArg d (AlgHom.congr_fun hg y)).trans
    ((d.apply_symm_apply (f (e (1 ⊗ₜ[A] y)))).trans (congrArg f (he y)))

end StageMap

/-- Paper: Complete IV.1.6.3, p. 393. A morphism of restrictions descends
after shrinking, compatibly with the prescribed models, by the same limit input. -/
theorem descend_map (n : ℕ) (hn : n ≤ 2) (i : ℕ)
    (Y Z : CommAlgCat.FiniteEtale.{u} C(P n, (B.U i).point.testOverV.test.carrier))
    (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} C(P n, S))
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (ha : Pull (B.closed n i) Y Y₀ a) (hb : Pull (B.closed n i) Z Z₀ b)
    (f : Y₀.obj →ₐ[C(P n, S)] Z₀.obj) :
    ∃ (j : ℕ) (h : i ≤ j) (Y' Z' : CommAlgCat.FiniteEtale.{u} C(P n, (B.U j).point.testOverV.test.carrier))
      (a' : Y.obj →+* Y'.obj) (b' : Z.obj →+* Z'.obj)
      (α : Y'.obj →+* Y₀.obj) (β : Z'.obj →+* Z₀.obj)
      (f' : Y'.obj →ₐ[C(P n, (B.U j).point.testOverV.test.carrier)] Z'.obj),
      Pull (B.shrink n h) Y Y' a' ∧ Pull (B.shrink n h) Z Z' b' ∧
      Pull (B.closed n j) Y' Y₀ α ∧ Pull (B.closed n j) Z' Z₀ β ∧
      α.comp a' = a ∧ β.comp b' = b ∧ β.comp f'.toRingHom = f.toRingHom.comp α := by
  obtain ⟨R, _, v, w, p, hp, hh, hv⟩ := B.band_presentation n i
  have ht (j : ℕ) : (B.closed n (i + j)).comp (B.shrink n (Nat.le_add_right i j)) =
      B.closed n i := by
    ext x z
    exact congrArg (fun u : (B.U i).point.testOverV.test ⟶ B.S.test ↦ u.toRingHom (x z))
      (B.compatible (Nat.le_add_right i j))
  obtain ⟨j, hj⟩ := stage_map (B.closed n i) (fun j ↦ B.shrink n (Nat.le_add_right i j))
    (fun j ↦ B.closed n (i + j)) ht v w p hp hh hv Y Z Y₀ Z₀ a b ha hb f
  exact ⟨i + j, Nat.le_add_right i j, hj⟩

section EqualityDescent

/-- A finite projective module is supported on a clopen set. A base change
that detects idempotents therefore detects its vanishing. -/
private theorem subsingleton_of_baseChange {R R' L : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [AddCommGroup L] [Module R L] [Module.FinitePresentation R L]
    [Module.Flat R L] (hr : ∀ x : R, IsIdempotentElem x → algebraMap R R' x = 0 → x = 0)
    [Subsingleton (R' ⊗[R] L)] : Subsingleton L := by
  have hc := (Module.isLocallyConstant_rankAtStalk (R := R) (M := L)).isClopen_fiber 0
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc.compl
  have hzero : algebraMap R R' e = 0 := by
    apply (he.map (algebraMap R R')).eq_zero_of_isNilpotent
    rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
    intro q
    have hq := congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := R')
      (M := R' ⊗[R] L)) q
    rw [Module.rankAtStalk_baseChange, Pi.zero_apply] at hq
    have hn : q.comap (algebraMap R R') ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := by
      rw [← hU]
      exact fun h ↦ h hq
    exact Classical.not_not.mp hn
  have he' := hr e he hzero
  apply (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := L)).mp
  funext q
  have hn : q ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) :=
    fun h ↦ h (he'.symm ▸ q.asIdeal.zero_mem)
  rw [← hU] at hn
  exact Classical.not_not.mp hn

/-- The quotient in which an idempotent is one is finite étale over the
base. If it vanishes after base change, the idempotent is zero. -/
private theorem eq_zero_of_baseChange_idempotent {R R' L : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [CommRing L] [Algebra R L] [Algebra.Etale R L] [Module.Finite R L]
    (hr : ∀ x : R, IsIdempotentElem x → algebraMap R R' x = 0 → x = 0)
    {e : L} (he : IsIdempotentElem e) (hz : (1 ⊗ₜ[R] e : R' ⊗[R] L) = 0) : e = 0 := by
  let I : Ideal L := Ideal.span {1 - e}
  let Q := L ⧸ I
  have : IsLocalization.Away e Q := IsLocalization.away_of_isIdempotentElem he
    Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale L Q := Algebra.Etale.of_isLocalizationAway e
  have : Algebra.Etale R Q := Algebra.Etale.comp R L Q
  let q : L →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  have : Module.Finite R Q := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective R I)
  have : Module.FinitePresentation R Q := Module.FinitePresentation.of_finite_of_finitePresentation R Q
  have hq : q e = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 - e))
    exact (sub_eq_zero.mp ((map_sub q 1 e).symm.trans h)).symm.trans (map_one q)
  have h1 := congrArg (Algebra.TensorProduct.map (AlgHom.id R R') q) hz
  rw [Algebra.TensorProduct.map_tmul, map_one, hq, ← Algebra.TensorProduct.one_def, map_zero] at h1
  have : Subsingleton (R' ⊗[R] Q) := subsingleton_of_zero_eq_one h1.symm
  have : Subsingleton Q := subsingleton_of_baseChange hr
  have hh : 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _ : q 1 = 0)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hh
  have hm := congrArg (e * ·) ha
  rw [mul_one, ← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul] at hm
  exact hm

private theorem exists_nontrivial_closed_test (B : Bands T) (i : ℕ) :
    ∃ W : IntegralLocalTest M D.w.w, W.toV D.w.π = 0 ∧ Nontrivial W.test.carrier := by
  let x := (B.U i).point
  obtain ⟨z, hz, _⟩ := LocalChart.unique_special_point x
  let : NormedField z.CompletedResidueField := RankOneSpectrum.instNormedFieldCompletedResidueField z
  have hp : (1 : ℝ) < D.w.p := by exact_mod_cast D.w.prime.one_lt
  have hρ₀ := inv_pos.mpr (zero_lt_one.trans hp)
  have hρ₁ := inv_lt_one_of_one_lt₀ hp
  let q := z.residueFieldTestHom hρ₀ hρ₁
  let W : IntegralLocalTest M D.w.w :=
    ⟨⟨_, x.pt.map q⟩, q.toRingHom.comp x.toV,
      q.continuous_toRingHom.comp x.continuous,
      fun b ↦ q.map_mem_plus _ (x.plus b),
      (RingHom.comp_assoc _ _ _).symm.trans ((congrArg q.toRingHom.comp x.commutes).trans q.commutes)⟩
  refine ⟨W, ?_, ?_⟩
  · have hq := RingHom.congr_fun (z.residueFieldTestHom_toRingHom hρ₀ hρ₁) (x.toV D.w.π)
    exact hq.trans (norm_eq_zero.mp ((z.norm_residueMap _).trans hz))
  · show Nontrivial z.CompletedResidueField
    infer_instance

/-- Pointwise evaluation reduces idempotents on a profinite product to
idempotents in the Laurent chart domain. -/
private theorem closed_idempotent_eq_zero (n i : ℕ)
    (x : C(P n, (B.U i).point.testOverV.test.carrier)) (hx : IsIdempotentElem x)
    (h : B.closed n i x = 0) : x = 0 := by
  obtain ⟨W, hπ, hW⟩ := B.exists_nontrivial_closed_test i
  obtain ⟨w, -, -⟩ := B.universal W hπ
  let : Nontrivial S := w.hom.toRingHom.domain_nontrivial
  let : IsDomain (B.U i).point.testOverV.test.carrier := (B.U i).charts.integral.domain
  apply ContinuousMap.ext
  intro p
  have hp : IsIdempotentElem (x p) := DFunLike.congr_fun hx.eq p
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hp with h0 | h1
  · exact h0
  · have he : (B.toClosed i).hom.toRingHom (x p) = 0 := DFunLike.congr_fun h p
    rw [show x p = 1 from h1, map_one] at he
    exact (one_ne_zero he).elim

private theorem pull_identity (n i : ℕ)
    (Y : CommAlgCat.FiniteEtale.{u} C(P n, (B.U i).point.testOverV.test.carrier)) :
    Pull (B.shrink n (le_refl i)) Y Y (RingHom.id _) := by
  have h : B.shrink n (le_refl i) = RingHom.id _ := by
    ext x p
    change (B.transition (le_refl i)).hom.toRingHom (x p) = x p
    rw [B.id]
    rfl
  rw [h]
  exact ⟨Algebra.TensorProduct.lid _ _, fun y ↦
    (Algebra.TensorProduct.lid_tmul _ _).trans (one_smul _ _)⟩

end EqualityDescent

/-- Paper: Complete IV.1.6.3, p. 393. Equalities on the limit hold at
one stage. This is used for the cocycle and compatibility with [π]⁻¹. -/
theorem descend_equality (n : ℕ) (hn : n ≤ 2) (i : ℕ)
    (Y Z : CommAlgCat.FiniteEtale.{u} C(P n, (B.U i).point.testOverV.test.carrier))
    (Z₀ : CommAlgCat.FiniteEtale.{u} C(P n, S))
    (b : Z.obj →+* Z₀.obj) (hb : Pull (B.closed n i) Z Z₀ b)
    (f h : Y.obj →ₐ[C(P n, (B.U i).point.testOverV.test.carrier)] Z.obj) (he : b.comp f.toRingHom = b.comp h.toRingHom) :
    ∃ (j : ℕ) (hij : i ≤ j) (Z' : CommAlgCat.FiniteEtale.{u} C(P n, (B.U j).point.testOverV.test.carrier)) (b' : Z.obj →+* Z'.obj),
      Pull (B.shrink n hij) Z Z' b' ∧ b'.comp f.toRingHom = b'.comp h.toRingHom := by
  let R := C(P n, (B.U i).point.testOverV.test.carrier)
  let R' := C(P n, S)
  let : Algebra R R' := (B.closed n i).toAlgebra
  obtain ⟨e, he'⟩ := hb
  let bₐ : Z.obj →ₐ[R] R' ⊗[R] Z.obj := Algebra.TensorProduct.includeRight
  have heq : bₐ.comp f = bₐ.comp h := AlgHom.ext fun y ↦ by
    apply e.injective
    exact (he' (f y)).trans ((RingHom.congr_fun he y).trans (he' (h y)).symm)
  let d := Algebra.FormallyUnramified.equalizerIdempotent f h
  have hd : IsIdempotentElem (1 - d) :=
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent f h).one_sub
  have hbd : bₐ d = 1 := by
    rw [show d = Algebra.FormallyUnramified.equalizerIdempotent f h from rfl,
      Algebra.FormallyUnramified.map_equalizerIdempotent, heq,
      Algebra.FormallyUnramified.equalizerIdempotent_self]
  have hz : (1 ⊗ₜ[R] (1 - d) : R' ⊗[R] Z.obj) = 0 :=
    show bₐ (1 - d) = 0 by rw [map_sub, map_one, hbd, sub_self]
  have hf : f = h := Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff.mp
    (sub_eq_zero.mp (eq_zero_of_baseChange_idempotent (B.closed_idempotent_eq_zero n i) hd hz)).symm
  exact ⟨i, le_rfl, Z, RingHom.id _, B.pull_identity n i Z, congrArg AlgHom.toRingHom hf⟩

section GraphDescent

open Algebra.FormallyUnramified
open Algebra.TensorProduct

variable {A A' L : Type u} [CommRing A] [CommRing A'] [Algebra A A']
  [CommRing L] [Algebra A L]

/-- The rank-one locus is clopen, so detection of idempotents suffices
to recognize a rank-one algebra after scalar extension. -/
private theorem rank_one_descent [Module.FinitePresentation A L] [Module.Flat A L]
    (hr : ∀ x : A, IsIdempotentElem x → algebraMap A A' x = 0 → x = 0)
    (hb : Function.Bijective (algebraMap A' (A' ⊗[A] L))) :
    Function.Bijective (algebraMap A L) := by
  have hc := (Module.isLocallyConstant_rankAtStalk (R := A) (M := L)).isClopen_fiber 1
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc.compl
  have hzero : algebraMap A A' e = 0 := by
    apply (he.map (algebraMap A A')).eq_zero_of_isNilpotent
    rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
    intro q
    have hq := congrFun (Module.algebraMap_bijective_iff_rankAtStalk.mpr hb) q
    rw [Module.rankAtStalk_baseChange, Pi.one_apply] at hq
    have hn : q.comap (algebraMap A A') ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := by
      rw [← hU]
      exact fun h ↦ h hq
    exact Classical.not_not.mp hn
  have he' := hr e he hzero
  apply Module.algebraMap_bijective_iff_rankAtStalk.mp
  funext q
  have hn : q ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
    fun h ↦ h (he'.symm ▸ q.asIdeal.zero_mem)
  rw [← hU] at hn
  exact Classical.not_not.mp hn

variable [Algebra.Etale A L] [Module.Finite A L]

/-- An idempotent lifting the graph of a section cuts out a rank-one
quotient on the closed fibre. -/
private theorem graph_quotient (φ : L →ₐ[A] A') (d : L)
    (hd : (1 ⊗ₜ[A] d : A' ⊗[A] L) =
      equalizerIdempotent includeRight (includeLeft.comp φ)) :
    let Q := L ⧸ Ideal.span {1 - d}
    φ d = 1 ∧ Function.Bijective (algebraMap A' (A' ⊗[A] Q)) := by
  let I := Ideal.span {1 - d}
  let Q := L ⧸ I
  let q : L →ₐ[A] Q := Ideal.Quotient.mkₐ A I
  have hφ : φ d = 1 := by
    let e := AlgHom.liftEquiv A A' L A' φ
    let p := e.restrictScalars A
    have h := congrArg p hd
    have hi : p.comp (includeLeft.comp φ) = φ := AlgHom.ext fun x ↦ e.commutes (φ x)
    have hj : p.comp includeRight = φ := (AlgHom.liftEquiv A A' L A').symm_apply_apply φ
    rw [map_equalizerIdempotent, hi, hj, equalizerIdempotent_self] at h
    exact (AlgHom.congr_fun hj d).symm.trans h
  have hker : I ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_sub, map_one, hφ, sub_self]
  let ψ : Q →ₐ[A] A' := Ideal.Quotient.liftₐ I φ (fun _ h ↦ hker h)
  let p := AlgHom.liftEquiv A A' Q A' ψ
  refine ⟨hφ, Function.LeftInverse.injective (g := p) (fun x ↦ p.commutes x), ?_⟩
  let w := Algebra.TensorProduct.map (AlgHom.id A A') q
  have hw : w (1 ⊗ₜ[A] d) = 1 := by
    have hq : q d = 1 := by
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 - d))
      exact (sub_eq_zero.mp ((map_sub q 1 d).symm.trans h)).symm.trans (map_one q)
    rw [map_tmul, map_one, hq, ← one_def]
  rw [hd, map_equalizerIdempotent, equalizerIdempotent_eq_one_iff] at hw
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | tmul a y =>
    obtain ⟨l, rfl⟩ := Ideal.Quotient.mkₐ_surjective A I y
    have hl : (1 ⊗ₜ[A] q l : A' ⊗[A] Q) = φ l ⊗ₜ[A] 1 := by
      simpa only [AlgHom.comp_apply, includeRight_apply, includeLeft_apply, w, map_tmul,
        AlgHom.id_apply, map_one] using AlgHom.congr_fun hw l
    have hmap (b : A') : algebraMap A' (A' ⊗[A] Q) b = b ⊗ₜ[A] 1 := rfl
    exact ⟨a * φ l, by rw [map_mul, hmap, hmap, ← hl, tmul_mul_tmul, mul_one, one_mul]⟩

/-- A lifted graph idempotent recovers a section with the prescribed reduction. -/
private theorem section_of_graph (hr : ∀ x : A, IsIdempotentElem x → algebraMap A A' x = 0 → x = 0)
    (φ : L →ₐ[A] A') (d : L) (he : IsIdempotentElem d)
    (hd : (1 ⊗ₜ[A] d : A' ⊗[A] L) =
      equalizerIdempotent includeRight (includeLeft.comp φ)) :
    ∃ ψ : L →ₐ[A] A, ∀ l, algebraMap A A' (ψ l) = φ l := by
  let I := Ideal.span {1 - d}
  let Q := L ⧸ I
  let q : L →ₐ[A] Q := Ideal.Quotient.mkₐ A I
  have : IsLocalization.Away d Q := IsLocalization.away_of_isIdempotentElem he
    Ideal.mk_ker Ideal.Quotient.mk_surjective
  have : Algebra.Etale L Q := Algebra.Etale.of_isLocalizationAway d
  have : Algebra.Etale A Q := Algebra.Etale.comp A L Q
  have : Module.Finite A Q := Module.Finite.of_surjective q.toLinearMap
    (Ideal.Quotient.mkₐ_surjective A I)
  have : Module.FinitePresentation A Q := Module.FinitePresentation.of_finite_of_finitePresentation A Q
  obtain ⟨hφ, hb⟩ := graph_quotient φ d hd
  let e := AlgEquiv.ofBijective (Algebra.ofId A Q) (rank_one_descent (L := Q) hr hb)
  have hker : I ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_sub, map_one, hφ, sub_self]
  let p : Q →ₐ[A] A' := Ideal.Quotient.liftₐ I φ (fun _ h ↦ hker h)
  refine ⟨e.symm.toAlgHom.comp q, fun l ↦ ?_⟩
  exact (p.commutes (e.symm (q l))).symm.trans (congrArg p (e.apply_symm_apply (q l)))

end GraphDescent

section MapLifts

private theorem closed_shrink (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    (B.closed n j).comp (B.shrink n h) = B.closed n i := by
  ext x p
  exact congrArg (fun f : (B.U i).point.testOverV.test ⟶ B.S.test ↦ f.toRingHom (x p))
    (B.compatible h)

open Algebra.FormallyUnramified
open Algebra.TensorProduct

variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']

/-- Factor the specified restriction through an actual model over the intermediate ring. -/
private theorem pull_through (r : R →+* R') (s : R' →+* R'') (w : R →+* R'')
    (hw : s.comp r = w) (Y : CommAlgCat.FiniteEtale.{u} R)
    (Y₀ : CommAlgCat.FiniteEtale.{u} R'') (a : Y.obj →+* Y₀.obj) (ha : Pull w Y Y₀ a) :
    ∃ (Y' : CommAlgCat.FiniteEtale.{u} R') (a' : Y.obj →+* Y'.obj) (α : Y'.obj →+* Y₀.obj),
      Pull r Y Y' a' ∧ Pull s Y' Y₀ α ∧ α.comp a' = a := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := w.toAlgebra
  have : IsScalarTower R R' R'' := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun hw x).symm
  obtain ⟨e, he⟩ := ha
  let Y' := CommAlgCat.FiniteEtale.of R' (R' ⊗[R] Y.obj)
  let a' : Y.obj →ₐ[R] Y'.obj := includeRight
  let e' : (R'' ⊗[R'] Y'.obj) ≃ₐ[R''] Y₀.obj :=
    (cancelBaseChange R R' R'' R'' Y.obj).trans e
  let α : Y'.obj →+* Y₀.obj :=
    e'.toRingHom.comp (includeRight : Y'.obj →ₐ[R'] R'' ⊗[R'] Y'.obj).toRingHom
  refine ⟨Y', a'.toRingHom, α, ⟨AlgEquiv.refl, fun _ ↦ rfl⟩,
    ⟨e', fun _ ↦ rfl⟩, RingHom.ext fun y ↦ ?_⟩
  exact (congrArg e ((cancelBaseChange_tmul R R' R'' R'' Y.obj (1 : R'') (1 : R') y).trans
    (congrArg (fun x : R'' ↦ x ⊗ₜ[R] y) (one_smul _ _)))).trans (he y)

private theorem pull_commutes (r : R →+* R') (Y : CommAlgCat.FiniteEtale.{u} R)
    (Y₀ : CommAlgCat.FiniteEtale.{u} R') (a : Y.obj →+* Y₀.obj) (ha : Pull r Y Y₀ a)
    (x : R) : a (algebraMap R Y.obj x) = algebraMap R' Y₀.obj (r x) := by
  let := r.toAlgebra
  obtain ⟨e, he⟩ := ha
  rw [← he, ← algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  exact e.commutes (r x)

/-- At a given stage the only remaining condition for the map is lifting its
graph idempotent. The target algebra detects idempotents by finite étaleness. -/
private theorem map_from_graph (r : R →+* R')
    (hr : ∀ x, IsIdempotentElem x → r x = 0 → x = 0)
    (Y Z : CommAlgCat.FiniteEtale.{u} R) (Y₀ Z₀ : CommAlgCat.FiniteEtale.{u} R')
    (a : Y.obj →+* Y₀.obj) (b : Z.obj →+* Z₀.obj)
    (ha : Pull r Y Y₀ a) (hb : Pull r Z Z₀ b) (f : Y₀.obj →ₐ[R'] Z₀.obj) :
    letI := b.toAlgebra
    let L := Z.obj ⊗[R] Y.obj
    ∃ φ : L →ₐ[Z.obj] Z₀.obj, (∀ y : Y.obj, φ (1 ⊗ₜ[R] y) = f (a y)) ∧
      ∀ d : L, IsIdempotentElem d →
        (1 ⊗ₜ[Z.obj] d : Z₀.obj ⊗[Z.obj] L) =
          equalizerIdempotent includeRight (includeLeft.comp φ) →
        ∃ f' : Y.obj →ₐ[R] Z.obj, b.comp f'.toRingHom = f.toRingHom.comp a := by
  let := r.toAlgebra
  let := b.toAlgebra
  let := ((algebraMap R' Z₀.obj).comp r).toAlgebra
  have : IsScalarTower R Z.obj Z₀.obj := .of_algebraMap_eq fun x ↦
    (pull_commutes r Z Z₀ b hb x).symm
  let u : Y.obj →ₐ[R] Z₀.obj :=
    { f.toRingHom.comp a with
      commutes' := fun x ↦ (congrArg f (pull_commutes r Y Y₀ a ha x)).trans (f.commutes _) }
  let L := Z.obj ⊗[R] Y.obj
  let φ : L →ₐ[Z.obj] Z₀.obj := AlgHom.liftEquiv R Z.obj Y.obj Z₀.obj u
  have hφ (y : Y.obj) : φ (1 ⊗ₜ[R] y) = f (a y) :=
    (AlgHom.liftEquiv_tmul u 1 y).trans (one_smul _ _)
  refine ⟨φ, hφ, fun d he hd ↦ ?_⟩
  have hdet (z : Z.obj) (hz : IsIdempotentElem z) (h : b z = 0) : z = 0 := by
    obtain ⟨e, he⟩ := hb
    exact eq_zero_of_baseChange_idempotent (R' := R') hr hz
      (e.injective ((he z).trans (h.trans (map_zero e).symm)))
  obtain ⟨ψ, hψ⟩ := section_of_graph (A' := Z₀.obj) hdet φ d he hd
  let f' := (AlgHom.liftEquiv R Z.obj Y.obj Z.obj).symm ψ
  refine ⟨f', RingHom.ext fun y ↦ ?_⟩
  exact (hψ (1 ⊗ₜ[R] y)).trans (hφ y)

end MapLifts

section TrivialCover

private theorem pull_self {R R' : Type u} [CommRing R] [CommRing R'] (r : R →+* R') :
    Pull r (CommAlgCat.FiniteEtale.of R R) (CommAlgCat.FiniteEtale.of R' R') r := by
  let := r.toAlgebra
  refine ⟨Algebra.TensorProduct.rid R R' R', fun (x : R) ↦ ?_⟩
  exact (Algebra.TensorProduct.rid_tmul R' x (1 : R')).trans
    ((Algebra.smul_def x (1 : R')).trans (mul_one _))

end TrivialCover

/-- All three powers admit nonzero algebras and compatible restriction
maps at once on the same system of punctured neighbourhoods. -/
theorem joint (T : TowerParameter D.w M) :
    ∃ B : Bands (D := D) T, Nontrivial B.S.test.carrier ∧
      ∀ n : ℕ, n ≤ 2 →
        ∃ (Y : CommAlgCat.FiniteEtale.{u} C(Fin n → D.units, (B.U 0).point.testOverV.test.carrier))
          (Z : CommAlgCat.FiniteEtale.{u} C(Fin n → D.units, B.S.test.carrier))
          (a : Y.obj →+* Z.obj),
          Nontrivial Z.obj ∧ Pull (B.closed n 0) Y Z a ∧
            Pull (B.shrink n (le_refl 0)) Y Y (RingHom.id _) := by
  obtain ⟨B, hS⟩ := closed_bands (D := D) T
  refine ⟨B, hS, fun n _ ↦ ?_⟩
  let R := C(Fin n → D.units, (B.U 0).point.testOverV.test.carrier)
  let R' := C(Fin n → D.units, B.S.test.carrier)
  let Y := CommAlgCat.FiniteEtale.of R R
  exact ⟨Y, CommAlgCat.FiniteEtale.of R' R', B.closed n 0, inferInstanceAs (Nontrivial R'),
    pull_self _, B.pull_identity n 0 Y⟩

end Bands

end Masullo.PartIV.Chapter1.LocalCompletion
