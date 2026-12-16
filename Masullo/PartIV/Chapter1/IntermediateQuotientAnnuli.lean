module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry
public import Masullo.PartIV.Chapter1.LocalCompletionGerms
import Masullo.PartIV.Chapter1.IntermediateQuotientAnnuli_Imports

/-! Complete §IV.1.8 (2026-12-13), the characteristic-p point and descent on annuli, pp. 397–398. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

open TauCeti.ValuationSpectrum

variable {B : Base D} (a : Generator D) (T : TowerParameter D.w M)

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
  have hs (k : exponents v.p) (hk : k ≠ j) : A.coeff f k * A.coeff g (i - k) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j k : exponents v.p} {b c : D.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = k then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + k then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm k j, mul_ite, mul_zero]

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
    ∃ d k l : ℕ, j + k • rootIndex v.p d = l • rootIndex v.p d := by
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
  obtain ⟨d,k,l,he⟩ := clearIndex j
  let t : Z.test.carrier := T.root x.testOverV d
  have ht (i) : Z.coeff t i = if i = rootIndex D.w.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d i
  have hb (i) : Z.coeff (x.toV b) i = if i = 0 then b.val else 0 := by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [hi] using! x.constants b i
  have h : y * t ^ k = x.toV b * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul hy (monomial_pow ht k), monomial_mul hb (monomial_pow ht l),
      he, zero_add, one_pow, one_pow]
  have hu : IsUnit (T.root W d) := by
    clear h ht t he
    induction d with
    | zero => exact (T.punctured W).isUnit
    | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff D.w.prime.ne_zero).mp ih
  have hf (u : IntegralLocalTest.Hom x.testOverV W) :
      u.hom.toRingHom y * T.root W d ^ k = W.toV b * T.root W d ^ l := by
    let φ : Z.test.carrier →+* W.test.carrier := u.hom.toRingHom
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_pow, map_pow, show φ t = _ from root_natural (D := D) T u d,
      show φ (x.toV b) = W.toV b from RingHom.congr_fun u.comm_toV b] at hh
    exact hh
  exact (hu.pow k).mul_left_inj.mp ((hf f).trans (hf g).symm)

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
    obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ (fun k : exponents v.p ↦ k.val)
      (ha i.val) ⟨i, hi, le_rfl⟩
    have hv : Valued.v (b j).val = 1 := (b j).property.antisymm (le_of_not_gt fun hlt ↦
      hj.1 ((hb j).symm.trans ((residue_zero_iff_value_lt _).mpr hlt)))
    obtain ⟨y, hy, hyf⟩ := negative_lead_inverse (A₀ := A₀) f j (hj.2.trans_lt hi')
      (by rw [congrFun hf]; exact hv) fun k hk ↦ (congrFun hf k).trans
        ((hz k).mpr (Classical.byContradiction fun hn ↦ hk.not_ge (hmin _ ⟨hn, hk.le.trans hj.2⟩)))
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

end SpecialFibreLifts

section ClosedQuotient

open TauCeti TauCeti.Huber Topology

private theorem inverse_not_bounded {R : Type} [CommRing R] [TopologicalSpace R]
    [T2Space R] [Nontrivial R] {x y : R} (hy : IsTopologicallyNilpotent y)
    (he : y * x = 1) (hx : IsPowerBounded x) : False := by
  have h := hx.isTopologicallyNilpotent_mul hy
  rw [mul_comm, he] at h
  have h' : Filter.Tendsto (fun _ : ℕ ↦ (1 : R)) Filter.atTop (𝓝 0) := by
    simpa only [IsTopologicallyNilpotent, one_pow] using h
  exact zero_ne_one (tendsto_nhds_unique h' tendsto_const_nhds)

private theorem field_test_spa (S : UniformTateTest (𝓞 H)) (hfield : IsField S.carrier)
    (h : ∀ x : S.carrier, x ∈ S.plus ∨ ∃ y, IsTopologicallyNilpotent y ∧ y * x = 1) :
    S.plus = powerBoundedSubring S.carrier ∧ Nonempty (spa S.plus) ∧
      Subsingleton (spa S.plus) := by
  let := hfield.toField
  have he : S.plus = powerBoundedSubring S.carrier := by
    refine le_antisymm S.le_powerBounded fun x hx ↦ ?_
    rcases h x with h' | ⟨y, hy, hyx⟩
    · exact h'
    · exact (inverse_not_bounded hy hyx (mem_powerBoundedSubring.mp hx)).elim
  have hp : IsRingOfIntegralElements S.plus := he.symm ▸ isRingOfIntegralElements_powerBoundedSubring _
  have hn : (spa S.plus).Nonempty := Set.ne_empty_iff_nonempty.mp fun hz ↦
    one_ne_zero ((spa_eq_empty_iff_subsingleton _ hp).mp hz |>.elim _ _)
  have hv (z : spa S.plus) (x : S.carrier) : z.val.valuation x ≤ 1 ↔ x ∈ S.plus := by
    refine ⟨fun hx ↦ ?_, valuation_le_one_of_mem_spa z.property⟩
    rcases h x with h' | ⟨y, hy, hyx⟩
    · exact h'
    · have hc := (TauCeti.ValuationSpectrum.isContinuous_def z.val).mp
        ((mem_spa_iff S.plus z.val).mp z.property).1
      have hlt : z.val.valuation y * z.val.valuation x < 1 :=
        (mul_le_of_le_one_right zero_le hx).trans_lt (hc.lt_one_of_isTopologicallyNilpotent hy)
      rw [← map_mul, hyx, map_one] at hlt
      exact (lt_irrefl _ hlt).elim
  refine ⟨he, hn.to_subtype, ⟨fun x y ↦ Subtype.ext (ValuationSpectrum.ext' fun a b ↦ ?_)⟩⟩
  rw [← valuation_le_iff, ← valuation_le_iff]
  by_cases hb : b = 0
  · rw [hb, map_zero, map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero]
    simpa only [not_ne_iff] using (not_congr (Valuation.ne_zero_iff x.val.valuation (x := a))).trans
      (not_congr (Valuation.ne_zero_iff y.val.valuation (x := a))).symm
  · have hc (z : spa S.plus) : z.val.valuation a ≤ z.val.valuation b ↔ a / b ∈ S.plus := by
      rw [← hv, Valuation.map_div, div_le_one₀ (z.val.valuation.pos_iff.mpr hb)]
    exact (hc x).trans (hc y).symm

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
    (hf : IsField (R.carrier ⧸ I))
    (hl : ∀ q : R.carrier ⧸ I, (∃ x ∈ R.plus, Ideal.Quotient.mk I x = q) ∨
      ∃ y, IsTopologicallyNilpotent y ∧ Ideal.Quotient.mk I y * q = 1) :
    ∃ (Q : UniformTateTest (𝓞 H)) (p : R ⟶ Q),
      Nontrivial Q.carrier ∧ Function.Surjective p.toRingHom ∧ I ≤ RingHom.ker p.toRingHom ∧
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
  refine ⟨Q, p, ‹Nontrivial (R.carrier ⧸ I)›, hπ.surjective,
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

private theorem special_quotient_injection (P : Bands T) (n : ℕ)
    (hS : Nontrivial P.S.test.carrier) :
    let R := (P.U n).point.testOverV.test.carrier
    let I : Ideal R := Ideal.span {(P.U n).point.testOverV.toV D.w.π}
    ∃ e : (R ⧸ I) →+* P.S.test.carrier, Function.Injective e ∧
      ∀ x : R, e (Ideal.Quotient.mk I x) = (P.toClosed n).hom.toRingHom x := by
  let A := (P.U n).point
  let R := A.testOverV.test.carrier
  let I : Ideal R := Ideal.span {A.testOverV.toV D.w.π}
  let f := (P.toClosed n).hom.toRingHom
  have hzero : f (A.testOverV.toV D.w.π) = 0 :=
    (RingHom.congr_fun (P.toClosed n).comm_toV D.w.π).trans P.zero
  have hI : I ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hzero
  have hfield : IsField (R ⧸ I) := (LocalChart.specialFibre A).1
  let := hfield.toField
  let e := Ideal.Quotient.lift I f (fun _ h ↦ hI h)
  exact ⟨e, e.injective, fun _ ↦ rfl⟩

private theorem special_quotient_equiv_of_surjective_zero (P : Bands T)
    (hS : Nontrivial P.S.test.carrier)
    (h₀ : Function.Surjective (P.toClosed 0).hom.toRingHom) (n : ℕ) :
    let R := (P.U n).point.testOverV.test.carrier
    let I : Ideal R := Ideal.span {(P.U n).point.testOverV.toV D.w.π}
    ∃ e : (R ⧸ I) ≃+* P.S.test.carrier,
      ∀ x : R, e (Ideal.Quotient.mk I x) = (P.toClosed n).hom.toRingHom x := by
  obtain ⟨e, he, hfact⟩ := special_quotient_injection P n hS
  have hsurj : Function.Surjective (P.toClosed n).hom.toRingHom := by
    intro s
    obtain ⟨x, hx⟩ := h₀ s
    refine ⟨(P.transition (Nat.zero_le n)).hom.toRingHom x, ?_⟩
    have h := congrArg (fun f : (P.U 0).point.testOverV.test ⟶ P.S.test ↦ f.toRingHom x)
      (P.compatible (Nat.zero_le n))
    exact h.trans hx
  have hE : Function.Surjective e := fun y ↦
    let ⟨x, hx⟩ := hsurj y
    ⟨Ideal.Quotient.mk _ x, (hfact x).trans hx⟩
  exact ⟨RingEquiv.ofBijective e ⟨he, hE⟩, hfact⟩

private theorem special_arrow_initial (P : Bands T) (U : X M (special D))
    (hU : U.toIntegralLocalTest = P.S) (Z : X M (special D)) :
    ∃! _ : LocalCompletion.Arrow ⟨special D, ⊥⟩ U Z, True := by
  have hzero := (special_iff Z.toIntegralLocalTest).mp ⟨Z, rfl⟩
  obtain ⟨f, _, hf⟩ := P.universal Z.toIntegralLocalTest hzero
  let f' : IntegralLocalTest.Hom U.toIntegralLocalTest Z.toIntegralLocalTest := hU.symm ▸ f
  have ht : (translate D 1 Z.toIntegralLocalTest).pt = Z.pt := by
    have hh := translate_global D (1 : Fˣ) Z.toIntegralLocalTest
    rw [map_one] at hh
    have hpoint {W W' : IntegralLocalTest M D.w.w} (he : W = W') : HEq W.pt W'.pt :=
      he ▸ HEq.rfl
    have he : (translate D 1 Z.toIntegralLocalTest).pt = (1 : Fˣ) • Z.pt :=
      eq_of_heq (hpoint hh)
    exact he.trans (one_smul Fˣ Z.pt)
  have hcoeff : f'.hom.toRingHom.comp U.coeff = Z.coeff := by
    apply RingHom.ext
    intro x
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    exact (congrArg f'.hom.toRingHom (RingHom.congr_fun U.comm b)).trans
      ((RingHom.congr_fun f'.comm_toV b).trans (RingHom.congr_fun Z.comm b).symm)
  let j : LocalCompletion.Arrow ⟨special D, ⊥⟩ U Z :=
    ⟨1, Subgroup.one_mem _, f'.hom, hcoeff, by
      rw [ht]
      exact f'.map_pt⟩
  refine ⟨j, trivial, fun i _ ↦ ?_⟩
  have hi : i.a = 1 := Subgroup.mem_bot.mp i.allowed
  let i' : IntegralLocalTest.Hom U.toIntegralLocalTest Z.toIntegralLocalTest :=
    ⟨⟨i.φ, by
      have h := i.point
      rw [hi, ht] at h
      exact h⟩, by rw [← U.comm, ← RingHom.comp_assoc, i.coeff, Z.comm]⟩
  have he : hU ▸ i' = f := hf _ trivial
  have inv {W W' : IntegralLocalTest M D.w.w} (h : W = W')
      (p : IntegralLocalTest.Hom W Z.toIntegralLocalTest)
      (q : IntegralLocalTest.Hom W' Z.toIntegralLocalTest)
      (hp : (h ▸ p : IntegralLocalTest.Hom W' Z.toIntegralLocalTest) = q) :
      p = (h.symm ▸ q : IntegralLocalTest.Hom W Z.toIntegralLocalTest) := by
    cases h
    exact hp
  have he' : i' = f' := inv hU i' f he
  have hφ : i.φ = j.φ := congrArg (fun k : IntegralLocalTest.Hom
    U.toIntegralLocalTest Z.toIntegralLocalTest ↦ k.hom) he'
  cases i
  cases hi
  cases hφ
  rfl

private theorem special_point_of_closed_test (P : Bands T)
    (hsurj : Function.Surjective (P.toClosed 0).hom.toRingHom)
    (hplus : P.S.test.plus = TauCeti.Huber.powerBoundedSubring P.S.test.carrier)
    (hspa : Nonempty (spa P.S.test.plus)) (huniq : Subsingleton (spa P.S.test.plus)) :
    ∃ U : X M (special D),
      U.toIntegralLocalTest = P.S ∧ IsField U.test.carrier ∧
      U.test.plus = TauCeti.Huber.powerBoundedSubring U.test.carrier ∧
      Nonempty (spa U.test.plus) ∧ Subsingleton (spa U.test.plus) ∧
      (∀ Z : X M (special D), ∃! _ : LocalCompletion.Arrow ⟨special D, ⊥⟩ U Z, True) ∧
      ∀ n, let R := (P.U n).point.testOverV.test.carrier
        let I : Ideal R := Ideal.span {(P.U n).point.testOverV.toV D.w.π}
        ∃ e : (R ⧸ I) ≃+* P.S.test.carrier,
          ∀ x : R, e (Ideal.Quotient.mk I x) = (P.toClosed n).hom.toRingHom x := by
  obtain ⟨U, hU⟩ := (special_iff P.S).mpr P.zero
  have hS : Nontrivial P.S.test.carrier := by
    obtain ⟨x⟩ := hspa
    exact ⟨0, 1, fun h ↦ zero_ne_one
      ((map_zero x.val.valuation).symm.trans ((congrArg x.val.valuation h).trans (map_one _)))⟩
  have hquot := special_quotient_equiv_of_surjective_zero P hS hsurj
  obtain ⟨e, _⟩ := hquot 0
  have hf := e.symm.toMulEquiv.isField (LocalChart.specialFibre (P.U 0).point).1
  refine ⟨U, hU, ?_, ?_, ?_, ?_, special_arrow_initial P U hU, hquot⟩
  · exact hU ▸ hf
  · exact hU ▸ hplus
  · exact hU ▸ hspa
  · exact hU ▸ huniq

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

private theorem closed_initial (U : SplittingCharts T (LocalChart.baseField D.w) 2) :
    ∃ (S : IntegralLocalTest M D.w.w) (p : IntegralLocalTest.Hom U.point.testOverV S),
      Nontrivial S.test.carrier ∧ Function.Surjective p.hom.toRingHom ∧ S.toV D.w.π = 0 ∧
      ∀ W : IntegralLocalTest M D.w.w, W.toV D.w.π = 0 →
        ∃! _ : IntegralLocalTest.Hom S W, True := by
  let R := U.point.testOverV
  let I := Ideal.span {R.toV D.w.π}
  obtain ⟨Q, q, hQ, hq, hI, hlift⟩ := quotient_test R.test I (LocalChart.specialFibre U.point).1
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
    congrArg (fun k : R.test ⟶ W.test ↦ k.toRingHom) hj
  have hV : j.toRingHom.comp S.toV = W.toV :=
    (RingHom.comp_assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ RingHom.comp k R.toV) hφ).trans f.comm_toV)
  have hpt : S.pt.map j = W.pt :=
    (PuncturedTowerPoint.map_comp q j R.pt).symm.trans
      ((congrArg (fun k : R.test ⟶ W.test ↦ R.pt.map k) hj).trans f.map_pt)
  let z : IntegralLocalTest.Hom S W := ⟨⟨j, hpt⟩, hV⟩
  refine ⟨z, trivial, fun w _ ↦ IntegralLocalTest.Hom.ext (UniformTateTest.Hom.ext
    (RingHom.ext fun y ↦ ?_))⟩
  obtain ⟨x, rfl⟩ := hq y
  exact RingHom.congr_fun (chart_unique U.point (testComp (D := D) p w) (testComp (D := D) p z)) x

/-- Construct the band system directly, using uniqueness on each integral chart. -/
private theorem closed_bands (T : TowerParameter D.w M) :
    ∃ P : Bands (D := D) T, Nontrivial P.S.test.carrier ∧
      Function.Surjective (P.toClosed 0).hom.toRingHom := by
  let U (i : ℕ) := (splittingCharts_nonempty T (LocalChart.baseField D.w) (i + 2) (by omega)).some
  obtain ⟨S, p, hS, hp, hz, hu⟩ := closed_initial (D := D) (U 0)
  let r {i j : ℕ} (h : i ≤ j) := (integral_transition (D := D) (U i) (U j)
    (Nat.add_le_add_right h 2)).some
  let s (i : ℕ) := (closed_map (D := D) (U i) S hz).some
  have he : (s 0).hom.toRingHom = p.hom.toRingHom := chart_unique (U 0).point (s 0) p
  refine ⟨⟨U, S, hz, hu, r, s, ?_, ?_, ?_⟩, hS, he.symm ▸ hp⟩
  · intro i j h
    exact UniformTateTest.Hom.ext (chart_unique (U i).point (testComp (D := D) (r h) (s j)) (s i))
  · intro i j k h l
    exact UniformTateTest.Hom.ext (chart_unique (U i).point (testComp (D := D) (r h) (r l))
      (r (h.trans l)))
  · intro i
    exact UniformTateTest.Hom.ext (chart_unique (U i).point (r (le_refl i))
      ⟨⟨𝟙 _, PuncturedTowerPoint.map_id _⟩, RingHom.id_comp _⟩)

private theorem closed_spa (P : Bands T) (hS : Nontrivial P.S.test.carrier)
    (hs : Function.Surjective (P.toClosed 0).hom.toRingHom) :
    P.S.test.plus = TauCeti.Huber.powerBoundedSubring P.S.test.carrier ∧
    Nonempty (spa P.S.test.plus) ∧ Subsingleton (spa P.S.test.plus) := by
  obtain ⟨e, he⟩ := special_quotient_equiv_of_surjective_zero P hS hs 0
  apply field_test_spa _ (e.symm.toMulEquiv.isField (LocalChart.specialFibre (P.U 0).point).1)
  intro s
  obtain ⟨q, rfl⟩ := e.surjective s
  let R := (P.U 0).point.testOverV
  let π := Ideal.Quotient.mk (Ideal.span {R.toV D.w.π})
  have hl : (∃ f ∈ R.test.plus, π f = q) ∨ ∃ y, IsTopologicallyNilpotent y ∧ π y * q = 1 :=
    closed_lift_cases (P.U 0).point q
  rcases hl with ⟨f, hf, rfl⟩ | ⟨y, hy, hyq⟩
  · exact Or.inl ((he f).symm ▸ (P.toClosed 0).hom.map_mem_plus f hf)
  · refine Or.inr ⟨_, hy.map (P.toClosed 0).hom.continuous_toRingHom, ?_⟩
    exact (congrArg (· * e q) (he y).symm).trans
      ((map_mul e (π y) q).symm.trans ((congrArg e hyq).trans (map_one e)))

end SpecialTests

/-- Paper: Complete IV.1.8.1, p. 397. S is represented by the closed
test of the bands in §IV.1.6. Its ring is the special-fibre quotient
of the Laurent chart of §IV.1.4, with the completed perfection expansion
of LocalChart.specialFibre. Its plus ring consists of the power-bounded elements. -/
theorem special_point (T : TowerParameter D.w M) :
    ∃ (P : Bands (D := D) T) (U : X M (special D)),
      U.toIntegralLocalTest = P.S ∧ IsField U.test.carrier ∧
      U.test.plus = TauCeti.Huber.powerBoundedSubring U.test.carrier ∧
      Nonempty (spa U.test.plus) ∧ Subsingleton (spa U.test.plus) ∧
      (∀ Z' : X M (special D), ∃! _ : LocalCompletion.Arrow ⟨special D, ⊥⟩ U Z', True) ∧
      ∀ n, let R := (P.U n).point.testOverV.test.carrier
        let I : Ideal R := Ideal.span {(P.U n).point.testOverV.toV D.w.π}
        ∃ e : (R ⧸ I) ≃+* P.S.test.carrier,
          ∀ x : R, e (Ideal.Quotient.mk I x) = (P.toClosed n).hom.toRingHom x := by
  obtain ⟨P, hS, hs⟩ := closed_bands (D := D) T
  obtain ⟨hp, hn, hu⟩ := closed_spa P hS hs
  exact ⟨P, special_point_of_closed_test P hs hp hn hu⟩

/-- Paper: Complete IV.1.8.2, p. 398. Translates of [c,qc] cover rank
one in the positive radius coordinate. -/
theorem rank_one_intervals (D : Place g) (c₀ : ℚ) (hc : 0 < c₀) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℤ, (c₀ : ℝ) ≤ (D.q : ℝ) ^ n * r ∧ (D.q : ℝ) ^ n * r ≤ D.q * (c₀ : ℝ) := by
  have hq : (1 : ℝ) < D.q := by exact_mod_cast D.q_spec.1
  have hc' : (0 : ℝ) < c₀ := by exact_mod_cast hc
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ioc_zpow (div_pos hc' hr) hq
  refine ⟨n + 1, (div_le_iff₀ hr).mp hn', ?_⟩
  rw [zpow_add_one₀ (ne_of_gt (zero_lt_one.trans hq)), mul_right_comm, mul_comm (D.q : ℝ) (c₀ : ℝ)]
  exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ hr).mp hn).le (zero_lt_one.trans hq).le

/-- Paper: Complete IV.1.8.2, p. 398. Only finitely many translates
of one compact positive interval meet another. -/
theorem finite_overlaps (D : Place g) (l r l' r' : ℝ) (hl : 0 < l) (hl' : 0 < l') :
    Set.Finite {n : ℤ | ∃ x ∈ Set.Icc l r, (D.q : ℝ) ^ n * x ∈ Set.Icc l' r'} := by
  have hq : (1 : ℝ) < D.q := by exact_mod_cast D.q_spec.1
  have hq₀ := zero_lt_one.trans hq
  have bound (a b : ℝ) (ha : 0 < a) :
      ∃ m : ℤ, ∀ n : ℤ, (D.q : ℝ) ^ n * a ≤ b → n < m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / a) hq
    refine ⟨m, fun n hn ↦ (zpow_lt_zpow_iff_right₀ hq).mp ?_⟩
    rw [zpow_natCast]
    exact ((le_div_iff₀ ha).mpr hn).trans_lt hm
  obtain ⟨hi, hhi⟩ := bound l r' hl
  obtain ⟨lo, hlo⟩ := bound l' r hl'
  refine (Set.finite_Icc (-lo) hi).subset ?_
  rintro n ⟨x, hx, hy⟩
  have hmul : (D.q : ℝ) ^ (-n) * ((D.q : ℝ) ^ n * x) = x := by
    rw [← mul_assoc, ← zpow_add₀ hq₀.ne', neg_add_cancel, zpow_zero, one_mul]
  have hn := hhi n ((mul_le_mul_of_nonneg_left hx.1 (zpow_pos hq₀ _).le).trans hy.2)
  have hn' := hlo (-n) ((mul_le_mul_of_nonneg_left hy.1 (zpow_pos hq₀ _).le).trans
    (hmul.symm ▸ hx.2))
  exact ⟨(neg_lt_neg hn').le.trans_eq (neg_neg n), hn.le⟩

section AdicIntervalHelpers

/-- The formal tower evaluates in the chosen plus ring of a test. -/
private theorem towerEvaluation_mem_plus (W : IntegralLocalTest M D.w.w)
    (z : CompletedTower D.w.π (divisionStep D.w M)) :
    (existsUnique_towerEvaluation D.w W).exists.choose z ∈ W.test.plus := by
  let f := divisionStep D.w M
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have hφ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  obtain ⟨N, hN⟩ := hφ.continuous _ (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)
  obtain ⟨i, P, hP⟩ := chart_stage_approx D.w.π f z N
  have hconst (b : D.w.w.adicCompletionIntegers H) (j : ℕ) :
      towerStage D.w.π f j (PowerSeries.C b) = towerStage D.w.π f 0 (PowerSeries.C b) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hb : (PowerSeries.C b).subst f = PowerSeries.C b := PowerSeries.subst_C b
      exact (congrArg (towerStage D.w.π f (j + 1)) hb).symm.trans
        ((towerStage_succ D.w.π f j (PowerSeries.C b)).trans ih)
  let E := φ.comp (towerStage D.w.π f i)
  have hC (b : D.w.w.adicCompletionIntegers H) : (E.comp PowerSeries.C) b ∈ W.test.plus := by
    rw [RingHom.comp_apply, show E (PowerSeries.C b) = φ (towerStage D.w.π f i
      (PowerSeries.C b)) from rfl, hconst, hφ.constants]
    exact W.map_plus b
  have hX : E PowerSeries.X ∈ W.test.plus := by
    rw [show E PowerSeries.X = φ (towerStage D.w.π f i PowerSeries.X) from rfl, hφ.coord]
    exact W.test.mem_plus_of_isTopologicallyNilpotent (W.pt.isTopologicallyNilpotent _)
  obtain ⟨m, hm⟩ := chart_stage_radical D.w M i
  have htail := hN _ (show towerStage D.w.π f i
      (PowerSeries.X ^ (m * N) * PowerSeries.mk (fun j ↦ P.coeff (j + m * N))) ∈
        towerIdeal D.w.π f ^ N by
    rw [map_mul, map_pow, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm N))
  have htrunc : E (↑(P.trunc (m * N)) : PowerSeries _) ∈ W.test.plus := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, Polynomial.eval₂_eq_sum_range]
    exact W.test.plus.sum_mem fun j _ ↦ W.test.plus.mul_mem (hC _) (W.test.plus.pow_mem hX j)
  have hstage : E P ∈ W.test.plus := by
    rw [PowerSeries.eq_X_pow_mul_shift_add_trunc (m * N) P, map_add]
    exact W.test.plus.add_mem htail htrunc
  have hdiff := hN _ hP
  rw [map_sub] at hdiff
  exact sub_add_cancel (φ z) (E P) ▸ W.test.plus.add_mem hdiff hstage

private theorem adic_radius_step (U : IntegralLocalTest M D.w.w) (x : spa U.test.plus) :
    x.val.valuation (T.root (translate D a.localScalar U) 0) =
      x.val.valuation (T.root U 0) ^ D.q := by
  obtain ⟨f, ε, hε⟩ := uniformizer_parameter a T
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  have he : x.val.valuation (φ ε) = 1 :=
    valuation_units_eq_one_of_mem_spa x.property (ε.map φ.toMonoidHom)
      (towerEvaluation_mem_plus U ε) (towerEvaluation_mem_plus U ↑ε⁻¹)
  rw [formalPull_eval T f U, hε, map_mul, map_pow, map_mul, map_pow, he, mul_one]
  rfl

/-- A decreasing orbit of powers crosses the required interval if powers of
the two starting values are cofinal with respect to one another. -/
private theorem pow_orbit_crosses {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {q L d R e : ℕ} (hq : 1 < q) (hL : L ≠ 0) (hd : 0 < d) (he : 0 < e)
    (hr : L * q * e ≤ R * d) {s : Γ} (hs : 0 < s) (hs' : s < 1)
    (f : ℤ → Γ) (hf : ∀ n, 0 < f n ∧ f n < 1)
    (hstep : ∀ n, f (n + 1) = f n ^ q)
    (hlo : ∃ m : ℕ, (s ^ L) ^ m < f 0 ^ d)
    (hhi : ∃ m : ℕ, (f 0 ^ d) ^ m < s ^ L) :
    ∃ n : ℤ, f n ^ d ≤ s ^ L ∧ s ^ R ≤ f n ^ e := by
  have hfiter (n : ℤ) (m : ℕ) : f (n + m) = f n ^ (q ^ m) := by
    induction m with
    | zero => rw [Nat.cast_zero, add_zero, pow_zero, pow_one]
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, hstep, ih, ← pow_mul, pow_succ]
  have hanti : Antitone fun n : ℤ ↦ f n ^ d := by
    apply antitone_int_of_succ_le
    intro n
    rw [hstep]
    have hn : f n ^ q ≤ f n := by
      simpa only [pow_one] using (pow_right_strictAnti₀ (hf n).1 (hf n).2).antitone hq.le
    exact pow_le_pow_left₀ (pow_pos (hf n).1 _).le hn _
  have hcompare (y : Γ) (hy : 0 < y) (hy' : y < 1) (m : ℕ) : y ^ (q ^ m) ≤ y ^ m :=
    (pow_right_strictAnti₀ hy hy').antitone (Nat.lt_pow_self hq).le
  obtain ⟨hi, hhi⟩ := hhi
  have hupper : f hi ^ d ≤ s ^ L := by
    rw [← zero_add (hi : ℤ), hfiter, ← pow_mul, Nat.mul_comm, pow_mul]
    exact (hcompare _ (pow_pos (hf 0).1 _) (pow_lt_one₀ (hf 0).1.le (hf 0).2 hd.ne') hi).trans
      hhi.le
  obtain ⟨lo, hlo⟩ := hlo
  have hlower : s ^ L < f (-(lo : ℤ)) ^ d := by
    have h0 := hfiter (-(lo : ℤ)) lo
    rw [neg_add_cancel] at h0
    have h := (hcompare _ (pow_pos hs _) (pow_lt_one₀ hs.le hs' hL) lo).trans_lt hlo
    rw [h0, ← pow_mul (f _), Nat.mul_comm (q ^ lo) d, pow_mul] at h
    exact (pow_lt_pow_iff_left₀ (pow_pos hs _).le (pow_pos (hf _).1 _).le
      (pow_ne_zero _ (Nat.zero_lt_of_lt hq).ne')).mp h
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd
    ⟨-(lo : ℤ), fun k hk ↦ le_of_not_gt fun h ↦ hlower.not_ge ((hanti h.le).trans hk)⟩
    ⟨hi, hupper⟩
  have hprev : s ^ L < f (n - 1) ^ d :=
    lt_of_not_ge fun h ↦ (show n - 1 < n by omega).not_ge (hmin _ h)
  have hnext : s ^ (L * q) < f n ^ d := by
    have h := pow_lt_pow_left₀ hprev (pow_pos hs _).le (Nat.zero_lt_of_lt hq).ne'
    rw [← pow_mul s, ← pow_mul (f _), Nat.mul_comm d q, pow_mul (f _), ← hstep, sub_add_cancel] at h
    exact h
  refine ⟨n, hn, (pow_le_pow_iff_left₀ (pow_pos hs _).le (pow_pos (hf n).1 _).le hd.ne').mp ?_⟩
  rw [← pow_mul s, ← pow_mul (f n), Nat.mul_comm e d]
  exact ((pow_right_strictAnti₀ hs hs').antitone hr).trans
    (by simpa only [← pow_mul] using (pow_lt_pow_left₀ hnext (pow_pos hs _).le he.ne').le)

private theorem generic_uniformizer_isUnit (U : X M B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    IsUnit (U.toV D.w.π) := by
  rcases hB with rfl | ⟨A, rfl⟩
  · exact (generic_iff U.toIntegralLocalTest).mp ⟨U, rfl⟩
  · have hπ : (D.w.π : D.w.w.adicCompletion H) ≠ 0 :=
      Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
    rw [← RingHom.congr_fun U.comm D.w.π]
    exact (hπ.isUnit.map A.inc).map U.coeff

end AdicIntervalHelpers

/-- Paper: Complete IV.1.8.2, p. 398. After enlarging the radius
interval the translates cover all adic points, using rational bounds
on t and π without passing to real values. -/
theorem adic_intervals (U : X M B) (x : spa U.test.plus)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    (l r : ℚ) (hl : 0 < l) (hr : D.q * l < r) :
    ∃ n : ℤ, let y := T.root (translate D (a.localScalar ^ n) U.toIntegralLocalTest) 0
      let π := U.toV D.w.π
      x.val.toValuativeRel.vle (y ^ l.den) (π ^ l.num.toNat) ∧
        x.val.toValuativeRel.vle (π ^ r.num.toNat) (y ^ r.den) := by
  let W := U.toIntegralLocalTest
  let π := U.toV D.w.π
  let v := x.val.valuation
  let y (n : ℤ) : U.test.carrier := T.root (translate D (a.localScalar ^ n) W) 0
  have hv := (TauCeti.ValuationSpectrum.isContinuous_def x.val).mp
    ((mem_spa_iff U.test.plus x.val).mp x.property).1
  have hπ : IsTopologicallyNilpotent π := by
    have h : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
      (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
    exact h.map U.continuous_toV
  have hπ₀ : 0 < v π := pos_iff_ne_zero.mpr ((generic_uniformizer_isUnit U hB).map v).ne_zero
  have hy (n : ℤ) := T.punctured (translate D (a.localScalar ^ n) W)
  have hy₀ (n : ℤ) : 0 < v (y n) := pos_iff_ne_zero.mpr (((hy n).isUnit.map v).ne_zero)
  have hstep (n : ℤ) : v (y (n + 1)) = v (y n) ^ D.q := by
    have htrans : translate D (a.localScalar ^ (n + 1)) W =
        translate D a.localScalar (translate D (a.localScalar ^ n) W) := by
      rw [← translate_mul, mul_comm, zpow_add_one]
    have hroot {Z Z' : IntegralLocalTest M D.w.w} (h : Z = Z') :
        HEq (T.root Z 0) (T.root Z' 0) := h ▸ HEq.rfl
    have hy' : y (n + 1) =
        (T.root (translate D a.localScalar (translate D (a.localScalar ^ n) W)) 0 : U.test.carrier) :=
      eq_of_heq (hroot htrans)
    let xn : spa (translate D (a.localScalar ^ n) W).test.plus := x
    rw [hy']
    exact adic_radius_step a T (translate D (a.localScalar ^ n) W) xn
  have hq := D.q_spec.1
  have hr₀ : 0 < r := (mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt hq)) hl).trans hr
  have hrat (b : ℚ) (hb : 0 ≤ b) : (b.num.toNat : ℚ) / b.den = b := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hb), Rat.num_div_den]
  have hexp : l.num.toNat * D.q * r.den ≤ r.num.toNat * l.den := by
    have hl' : (0 : ℚ) < l.den := by exact_mod_cast l.pos
    have hr' : (0 : ℚ) < r.den := by exact_mod_cast r.pos
    rw [← hrat l hl.le, ← hrat r hr₀.le, ← mul_div_assoc, div_lt_div_iff₀ hl' hr',
      mul_comm (D.q : ℚ)] at hr
    exact_mod_cast hr.le
  have small_powers {b c : U.test.carrier} (hb : IsTopologicallyNilpotent b) (hc : 0 < v c) :
      ∃ m : ℕ, v b ^ m < v c := by
    have hopen : IsOpen {d | v d < v c} := Valuation.isContinuous_def.mp hv c
    refine Valuation.exists_pow_lt_of_isTopologicallyNilpotent (hopen.mem_nhds ?_) hb
    show v 0 < v c
    rw [map_zero]
    exact hc
  have hnum := Rat.num_pos.mpr hl
  have hL : l.num.toNat ≠ 0 := by omega
  have hlo := small_powers (hπ.pow hL)
    (show 0 < v (y 0 ^ l.den) by rw [map_pow]; exact pow_pos (hy₀ 0) _)
  have hnilY : IsTopologicallyNilpotent (y 0) := (hy 0).isTopologicallyNilpotent
  have hhi := small_powers (hnilY.pow l.den_ne_zero)
    (show 0 < v (π ^ l.num.toNat) by rw [map_pow]; exact pow_pos hπ₀ _)
  simp only [map_pow] at hlo hhi
  obtain ⟨n, hn, hn'⟩ := pow_orbit_crosses hq hL l.pos r.pos hexp hπ₀
    (hv.lt_one_of_isTopologicallyNilpotent hπ) (fun n ↦ v (y n))
    (fun n ↦ ⟨hy₀ n, hv.lt_one_of_isTopologicallyNilpotent (hy n).isTopologicallyNilpotent⟩)
    hstep hlo hhi
  refine ⟨n, (valuation_le_iff _ _ _).mp ?_, (valuation_le_iff _ _ _).mp ?_⟩
  · change v (y n ^ l.den) ≤ v (π ^ l.num.toNat)
    simpa only [map_pow] using hn
  · change v (π ^ r.num.toNat) ≤ v (y n ^ r.den)
    simpa only [map_pow] using hn'

/-- Paper: Complete IV.1.8.2, p. 398. A test lying in a quotient chart.
The lift into the annulus may use any translate. -/
structure Patch (a : Generator D) (T : TowerParameter D.w M) (B : Base D) where
  test : X M B
  small : ∃ C : Annulus T B, Nonempty (LocalCompletion.Arrow (cyclic a B) C.chart test)

/-- Paper: Complete IV.1.8.2, p. 398. Finite étale descent on the
annular atlas. Pullbacks between chart tests include the transition maps
on overlaps related by nontrivial powers of the generator. -/
structure AnnularCover (a : Generator D) (T : TowerParameter D.w M) (B : Base D) where
  alg : ∀ U : Patch a T B, CommAlgCat.FiniteEtale.{0} U.test.test.carrier
  pull : ∀ {U Z' : Patch a T B}, LocalCompletion.Arrow (cyclic a B) U.test Z'.test →
    (alg U).obj →+* (alg Z').obj
  cartesian : ∀ {U Z' : Patch a T B} (f : LocalCompletion.Arrow (cyclic a B) U.test Z'.test),
    Cartesian (R := alg U) (S := alg Z') f (pull f)
  identity : ∀ {U : Patch a T B} (f : LocalCompletion.Arrow (cyclic a B) U.test U.test),
    f.a = 1 → f.φ = 𝟙 U.test.test → pull f = RingHom.id _
  composition : ∀ {U Z' R : Patch a T B} (f : LocalCompletion.Arrow (cyclic a B) U.test Z'.test)
    (h : LocalCompletion.Arrow (cyclic a B) Z'.test R.test)
    (j : LocalCompletion.Arrow (cyclic a B) U.test R.test),
    j.a = f.a * h.a → j.φ = f.φ ≫ h.φ → pull j = (pull h).comp (pull f)

variable {a T}

/-- Paper: Complete IV.1.8.2, p. 398. Maps on the annular atlas. -/
@[ext] structure AnnularCover.Hom (Y Z' : AnnularCover a T B) where
  app : ∀ U : Patch a T B, (Z'.alg U).obj →ₐ[U.test.test.carrier] (Y.alg U).obj
  natural : ∀ {U R : Patch a T B} (f : LocalCompletion.Arrow (cyclic a B) U.test R.test)
    (x : (Z'.alg U).obj), app R (Z'.pull f x) = Y.pull f (app U x)

/-- Paper: Complete IV.1.8.2, p. 398. Composite maps agree on chart overlaps. -/
theorem AnnularCover.Hom.comp_natural {Y Z' S : AnnularCover a T B} (f : Y.Hom Z') (h : Z'.Hom S)
    {U R : Patch a T B} (j : LocalCompletion.Arrow (cyclic a B) U.test R.test) (x : (S.alg U).obj) :
    f.app R (h.app R (S.pull j x)) = Y.pull j (f.app U (h.app U x)) := by
  rw [h.natural j x, f.natural j (h.app U x)]

instance instCategoryAnnularCover : Category (AnnularCover a T B) where
  Hom := AnnularCover.Hom
  id Y := ⟨fun U ↦ AlgHom.id _ (Y.alg U).obj, fun _ _ ↦ rfl⟩
  comp f h := ⟨fun U ↦ (f.app U).comp (h.app U), AnnularCover.Hom.comp_natural f h⟩
  id_comp _ := AnnularCover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  comp_id _ := AnnularCover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  assoc _ _ _ := AnnularCover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)

variable (a T)

/-- Paper: Complete IV.1.8.2, p. 398. Restriction of cyclic descent to the quotient atlas. -/
@[expose] def onAnnuli (B : Base D) : Cover M (cyclic a B) ⥤ AnnularCover a T B where
  obj Y :=
    { alg := fun U ↦ Y.alg U.test
      pull := fun f ↦ Y.pull f
      cartesian := fun f ↦ Y.descent.cartesian f
      identity := fun f ↦ Y.descent.identity f
      composition := fun f h j ↦ Y.descent.composition f h j }
  map f := ⟨fun U ↦ f.app U.test, fun h x ↦ f.natural h x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete IV.1.8.2, p. 398. Cyclic descent presents the finite étale covers of M. -/
theorem annular_descent (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    (onAnnuli a T B).IsEquivalence := by sorry

section TwoSheetCover

private def twoSheetFamily (a : Generator D) (B : Base D) : Family M (cyclic a B) where
  alg U := CommAlgCat.FiniteEtale.of U.test.carrier (Bool → U.test.carrier)
  pull {U _W} f :=
    RingHom.pi fun i ↦ f.φ.toRingHom.comp (Pi.evalRingHom (fun _ : Bool ↦ U.test.carrier) i)

private theorem twoSheetFamily_descent (a : Generator D) (B : Base D) :
    (twoSheetFamily (M := M) a B).Descent where
  cartesian := by
    intro U W f
    let := f.φ.toRingHom.toAlgebra
    refine ⟨Algebra.TensorProduct.piScalarRight U.test.carrier W.test.carrier W.test.carrier Bool, ?_⟩
    intro x
    funext i
    let s : Bool → U.test.carrier := x
    exact (Algebra.TensorProduct.piScalarRight_tmul_apply U.test.carrier W.test.carrier
      W.test.carrier 1 s i).trans ((Algebra.smul_def (s i) (1 : W.test.carrier)).trans (mul_one _))
  identity := by
    intro U f _ hf
    apply RingHom.ext
    intro x
    funext i
    exact congrArg (fun h : U.test ⟶ U.test ↦ h.toRingHom (x i)) hf
  composition := by
    intro U W R f h j _ hj
    apply RingHom.ext
    intro x
    funext i
    exact congrArg (fun k : U.test ⟶ R.test ↦ k.toRingHom (x i)) hj
  continuous := by
    intro U S x
    let : DiscreteTopology (cyclic a B).scalars := cyclic_discrete a
    let : TopologicalSpace (twoSheetFamily a B |>.alg U).obj :=
      moduleTopology U.test.carrier _
    exact continuous_of_discreteTopology

private def twoSheetCover (a : Generator D) (B : Base D) : Cover M (cyclic a B) :=
  ⟨twoSheetFamily a B, twoSheetFamily_descent a B⟩

private def swapSheets (a : Generator D) (B : Base D) : Aut (twoSheetCover (M := M) a B) := by
  let Y := twoSheetCover (M := M) a B
  let swap : Y ⟶ Y :=
    ⟨fun U ↦ AlgHom.pi (fun i ↦ Pi.evalAlgHom _ (fun _ : Bool ↦ U.test.carrier) (!i)),
      fun _ _ ↦ rfl⟩
  have hs : swap ≫ swap = 𝟙 Y := by
    apply Cover.Hom.ext
    funext U
    apply AlgHom.ext
    intro x
    funext i
    exact congrArg x (Bool.not_not i)
  exact .of ⟨swap, swap, hs, hs⟩

end TwoSheetCover

/-- Both kinds of generic chart carry covers with nontrivial maps already visible on the atlas. -/
theorem annular_cover_example (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    ∃ (U : Patch a T B) (Y : Cover M (cyclic a B)) (f : Aut Y)
      (x : (((onAnnuli a T B).obj Y).alg U).obj),
      ((onAnnuli a T B).map f.asIso.hom).app U x ≠ x := by
  obtain ⟨Q⟩ := orbitAtlas_nonempty a T hB
  let := orbit_connected a T Q hB
  obtain ⟨C, z, _⟩ := Q.cover (Classical.choice (inferInstance : Nonempty Q.space))
  obtain ⟨j, _, _⟩ := (arrow_laws (Q := cyclic a B) C.chart).1
  let U : Patch a T B := ⟨C.chart, C, ⟨j⟩⟩
  let x : Bool → C.chart.test.carrier := fun b ↦ if b then 1 else 0
  refine ⟨U, twoSheetCover a B, swapSheets a B, x, fun h ↦ ?_⟩
  have h01 : (1 : C.chart.test.carrier) = 0 :=
    congrArg (fun s : Bool → C.chart.test.carrier ↦ s false) h
  exact zero_ne_one ((map_zero z.val.valuation).symm.trans
    ((congrArg z.val.valuation h01.symm).trans (map_one _)))

end Masullo.PartIV.Chapter1.IntermediateQuotient
