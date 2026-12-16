module

public import Masullo.PartIV.Chapter1.LocalCharts
import Masullo.PartIV.Chapter1.LocalCompletionScalars_Imports

/-! Complete IV.1.6 (2026-12-13), local formal modules and the scalar action (pp. 390–391). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

/-- Paper: Complete IV.1.6.1, p. 390. A place w above v, with the *same* local
uniformizer in both valuation rings. The chart records p and the normalized valuation. -/
structure Place (g : Ground F H) where
  v : HeightOneSpectrum (𝓞 F)
  w : ChartPlace H
  loc : LocalGround g v w.w
  π : v.adicCompletionIntegers F
  prime : Irreducible π
  common : loc.intMap π = w.π

section

private theorem residueChar_dvd_iff (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    residueChar v ∣ n ↔ (n : 𝓞 F) ∈ v.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact (CharP.cast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) n).symm

private theorem natCast_mem_of_liesOver (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (h : w.asIdeal.LiesOver v.asIdeal) (n : ℕ) :
    (n : 𝓞 H) ∈ w.asIdeal ↔ (n : 𝓞 F) ∈ v.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 F) (𝓞 H)), ← Ideal.mem_comap]
  exact Iff.of_eq (congrArg (fun I : Ideal (𝓞 F) ↦ (n : 𝓞 F) ∈ I) h.over.symm)

end

/-- Paper: Complete IV.1.6.1, p. 390. Unramifiedness allows every choice downstairs. -/
theorem place_exists (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (h : w.asIdeal.LiesOver v.asIdeal)
    (π : v.adicCompletionIntegers F) (hπ : Irreducible π) :
    ∃ D : Place g, D.v = v ∧ D.w.w = w ∧ D.w.p = residueChar v ∧ HEq D.π π := by
  obtain ⟨loc⟩ := localGround_nonempty g h
  have hp := (natCast_mem_of_liesOver v w h _).mpr ((residueChar_dvd_iff v _).mp (dvd_refl _))
  let chart : ChartPlace H :=
    ⟨w, residueChar v, residueChar_prime v, hp, loc.intMap π, localUniformizer_valuation loc π hπ⟩
  exact ⟨⟨v, chart, loc, π, hπ, rfl⟩, rfl, rfl, rfl, HEq.rfl⟩

variable (D : Place g)

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

/-- Paper: Complete IV.1.6.1, p. 390. The order of the residue field downstairs. -/
@[expose] def Place.q : ℕ := D.v.asIdeal.absNorm

/-- The downstairs order exceeds one, and both places have the same residue characteristic. -/
theorem Place.q_spec : 1 < D.q ∧ D.q = Nat.card (IsLocalRing.ResidueField O) ∧
    D.w.p = residueChar D.v := by
  have hpos : 0 < D.v.asIdeal.absNorm :=
    Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal D.v)
  have hne : D.v.asIdeal.absNorm ≠ 1 := fun h ↦
    D.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hp : residueChar D.v ∣ D.w.p :=
    (residueChar_dvd_iff D.v _).mpr
      ((natCast_mem_of_liesOver D.v D.w.w D.loc.liesOver _).mp D.w.above)
  refine ⟨by show 1 < D.v.asIdeal.absNorm; omega, ?_, ?_⟩
  · rw [Place.q, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (D.v.residueFieldEquivAdicCompletionIntegers («K» := F)).toEquiv
  · exact ((Nat.dvd_prime D.w.prime).mp hp).resolve_left (residueChar_prime D.v).ne_one |>.symm

/-- Paper: Complete IV.1.6.2, p. 391. The dense scalars, with the topology induced
from Eˣ. No discrete topology on Fˣ enters this definition. -/
@[expose] def Place.denseScalars : Subgroup Eˣ :=
  (Units.map (algebraMap F E).toMonoidHom).range

/-- Paper: Complete IV.1.6.2, p. 391. The compact open units Γ in Eˣ. -/
@[expose] def Place.units : Subgroup Eˣ :=
  (Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom).range

section

private theorem mem_placeUnits_iff (a : Eˣ) :
    a ∈ D.units ↔ Valued.v (a : E) = 1 := by
  change (∃ b : Oˣ, Units.map (D.v.adicCompletionIntegers F).subtype.toMonoidHom b = a) ↔ _
  constructor
  · rintro ⟨b, rfl⟩
    exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp b.isUnit
  · intro ha
    let b : O := ⟨a, ha.le⟩
    have hb : IsUnit b := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr ha
    exact ⟨hb.unit, Units.ext (congrArg Subtype.val hb.unit_spec)⟩

end

/-- Paper: Complete IV.1.6.2, p. 391. Global scalars are dense, and their intersection with the
compact open units is dense there. -/
theorem Place.density : Dense (D.denseScalars : Set Eˣ) ∧
    IsCompact (D.units : Set Eˣ) ∧ IsOpen (D.units : Set Eˣ) ∧
    closure ((D.denseScalars ⊓ D.units : Subgroup Eˣ) : Set Eˣ) = D.units := by
  have hpre : (D.denseScalars : Set Eˣ) = Units.val ⁻¹' Set.range (algebraMap F E) := by
    ext a
    change (∃ b : Fˣ, Units.map (algebraMap F E).toMonoidHom b = a) ↔
      ∃ b : F, algebraMap F E b = (a : E)
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨b, hb⟩
      have hb₀ : b ≠ 0 := by
        rintro rfl
        rw [map_zero] at hb
        exact a.ne_zero hb.symm
      exact ⟨Units.mk0 b hb₀, Units.ext hb⟩
  have hd : Dense (D.denseScalars : Set Eˣ) := by
    rw [hpre]
    exact (D.v.denseRange_algebraMap F).preimage IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap
  have : Finite (𝓞 F ⧸ D.v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient D.v.ne_bot
  have hu : D.units = unitFiltration E 0 := by
    ext a
    exact (mem_placeUnits_iff D a).trans D.v.mem_unitFiltration_zero_adicCompletion_iff.symm
  have hc : IsCompact (D.units : Set Eˣ) := hu ▸ isCompact_unitFiltration («K» := E) 0
  have ho : IsOpen (D.units : Set Eˣ) := hu ▸ isOpen_unitFiltration («K» := E) 0
  exact ⟨hd, hc, ho, (closure_minimal Set.inter_subset_right hc.isClosed).antisymm
    (by rw [Set.inter_comm]; exact hd.open_subset_closure_inter ho)⟩

/-- Paper: Complete IV.1.6.2, p. 391. One can take the valuation-one generator
in the dense subgroup. -/
theorem Place.generator :
    ∃ a ∈ D.denseScalars, Valued.v (a : E) = WithZero.exp (-1 : ℤ) ∧
      Function.Bijective (fun z : ℤ × D.units ↦ a ^ z.1 * z.2.val) := by
  obtain ⟨t, ht⟩ := D.v.intValuation_exists_uniformizer
  let x := algebraMap (𝓞 F) F t
  have hx : Valued.v (algebraMap F E x) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact ht
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  let a := Units.map (algebraMap F E).toMonoidHom (Units.mk0 x hx₀)
  have ha : Valued.v (a : E) = WithZero.exp (-1 : ℤ) := hx
  have haPow (n : ℤ) : Valued.v ((a ^ n : Eˣ) : E) = WithZero.exp (-n) := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ha, ← WithZero.exp_zsmul]
    simp only [zsmul_eq_mul, Int.cast_id, mul_neg, mul_one]
  have hval (z : ℤ × D.units) :
      Valued.v ((a ^ z.1 * z.2.val : Eˣ) : E) = WithZero.exp (-z.1) := by
    rw [Units.val_mul, map_mul, haPow, (mem_placeUnits_iff D z.2.val).mp z.2.property, mul_one]
  refine ⟨a, ⟨_, rfl⟩, ha, ?_, ?_⟩
  · rintro ⟨n, b⟩ ⟨m, d⟩ h
    have hv := congrArg (fun w : Eˣ ↦ Valued.v (w : E)) h
    have hnm : n = m := by
      rw [hval (n, b), hval (m, d), WithZero.exp_inj, neg_inj] at hv
      exact hv
    subst m
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  · intro y
    let n := -WithZero.log (Valued.v (y : E))
    have hy₀ : Valued.v (y : E) ≠ 0 :=
      (map_ne_zero (Valued.v : Valuation E (WithZero (Multiplicative ℤ)))).mpr y.ne_zero
    have hy : Valued.v (y : E) = WithZero.exp (-n) := by
      rw [show -n = WithZero.log (Valued.v (y : E)) from neg_neg _, WithZero.exp_log hy₀]
    let b := (a ^ n)⁻¹ * y
    have hb : b ∈ D.units := (mem_placeUnits_iff D b).mpr (by
      dsimp only [b]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, haPow, hy,
        inv_mul_cancel₀ WithZero.exp_ne_zero])
    exact ⟨(n, ⟨b, hb⟩), mul_inv_cancel_left _ _⟩

variable (M : IntegralModel c)

section Formal
local instance instLocalCompletionAlgebra : Algebra O V := D.loc.intMap.toAlgebra

local notation "G" => M.law.map (algebraMap (𝓞 H) V)

/-- Paper: Complete IV.1.6.2, p. 391. The formal action agrees on global integers.
Continuity is coefficientwise for the valuation topology, equivalently (π,h)-adic. -/
@[expose] def Extends (ρ : FormalModule O G) : Prop :=
  (∀ b : 𝓞 F, (ρ.act (algebraMap (𝓞 F) O b)).toPowerSeries =
    localDiscMap D.w.w (M.action.act b).toPowerSeries) ∧
  ∀ i, Continuous (fun b ↦ PowerSeries.coeff i (ρ.act b).toPowerSeries)

section

open scoped PowerSeries.WithPiTopology

private theorem continuous_completed_coeff (ρ : FormalModule O G) (i : ℕ) :
    Continuous (fun b ↦ PowerSeries.coeff i (ρ.act b).toPowerSeries) := by
  let incl := (D.w.w.adicCompletionIntegers H).subtype
  let law := FormalGroup.map G incl
  have hcoeff (a : O) :
      ((PowerSeries.coeff i (ρ.act a).toPowerSeries : V) : K) =
        PowerSeries.coeff i (law.exp.subst ((D.loc.intMap a : K) • law.log)) := by
    have h := congrArg (PowerSeries.coeff i) ((ρ.act a).map incl).toPowerSeries_eq_subst_exp
    simpa only [FormalGroupHom.map_toPowerSeries, PowerSeries.coeff_map, ρ.coeff_one_act,
      instLocalCompletionAlgebra, RingHom.algebraMap_toAlgebra, law, incl,
      ValuationSubring.subtype_apply] using h
  have ha : Continuous (fun a : O ↦ (D.loc.intMap a : K)) :=
    continuous_subtypeVal.comp D.loc.intMap_continuous
  have hlog : Continuous (fun a : O ↦ (D.loc.intMap a : K) • law.log) :=
    ha.smul continuous_const
  have hs := (continuous_const (y := law.exp)).powerSeries_subst hlog
    (fun a ↦ by rw [PowerSeries.constantCoeff_smul, law.constantCoeff_log, smul_zero])
  refine continuous_induced_rng.mpr ?_
  rw [show Subtype.val ∘ (fun b ↦ PowerSeries.coeff i (ρ.act b).toPowerSeries) =
    (fun b ↦ PowerSeries.coeff i (law.exp.subst ((D.loc.intMap b : K) • law.log))) from
      funext hcoeff]
  exact (PowerSeries.WithPiTopology.continuous_coeff K i).comp hs

end

/-- Paper: Complete IV.1.6.2, p. 391. Existence and uniqueness of the completed action. -/
theorem existsUnique_extension : ∃! ρ, Extends D M ρ := by
  obtain ⟨ρ, hρ, _⟩ := M.localFormalModule D.loc
  have hc := continuous_completed_coeff D M ρ
  refine ⟨ρ, ⟨hρ, hc⟩, ?_⟩
  intro τ hτ
  apply FormalModule.ext
  intro a
  apply PowerSeries.ext
  intro i
  have hd := D.v.denseRange_algebraMap_adicCompletionIntegers («K» := F)
  exact congrFun (hd.equalizer (hτ.2 i) (hc i) (funext fun b ↦ by
    simp only [Function.comp_apply, hτ.1 b, hρ b, localDiscMap])) a

/-- Paper: Complete IV.1.6.2, p. 391. The local action on the given formal law. -/
def completedAction : FormalModule O G :=
  (existsUnique_extension D M).exists.choose

/-- The chosen action is continuous and extends the given action on integers. -/
theorem completedAction_spec : Extends D M (completedAction D M) :=
  (existsUnique_extension D M).exists.choose_spec

/-- Paper: Complete IV.1.6.2, p. 391. Local scalar series in the original parameter. -/
@[expose] def series (a : O) : PowerSeries V := ((completedAction D M).act a).toPowerSeries

section

private theorem local_division_reduction (j : ℕ) :
    (M.localDivisionFactor D.v D.w.w (j + 1)).map (IsLocalRing.residue V) =
      PowerSeries.X ^ (D.q ^ j * (D.q - 1)) := by
  have h := M.localDivisionFactor_mod_uniformizer D.loc D.π D.prime j
  rw [localUniformizer_span_eq_maximalIdeal D.loc D.π D.prime] at h
  exact h

end

/-- Paper: Complete IV.1.6.2, p. 391. The first relative division factor of
(III.4.1.1.2) has the indicated reduction. -/
theorem division_reduction :
    (M.localDivisionFactor D.v D.w.w 1).map (IsLocalRing.residue V) =
      PowerSeries.X ^ (D.q - 1) := by
  simpa only [pow_zero, one_mul] using local_division_reduction D M 0

section

private theorem residue_prime_valuation :
    Valued.v (D.w.p : E) = WithZero.exp (-(D.v.asIdeal.ramificationIdx ℤ : ℤ)) := by
  rw [D.q_spec.2.2, ← map_natCast (algebraMap (𝓞 F) E)]
  have hp : (residueChar D.v : 𝓞 F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (residueChar_prime D.v).ne_zero
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F E,
    HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap,
    D.v.intValuation_eq_exp_neg_multiplicity hp, ← ramificationIdx_eq_multiplicity_residueChar D.v]

private theorem residue_prime_factorization :
    0 < D.v.asIdeal.ramificationIdx ℤ ∧
      ∃ u : Oˣ, (D.w.p : O) = u.val * D.π ^ D.v.asIdeal.ramificationIdx ℤ := by
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (Nat.cast_ne_zero.mpr D.w.prime.ne_zero : (D.w.p : O) ≠ 0) D.prime
  let incl := (D.v.adicCompletionIntegers F).subtype
  have hv := congrArg (fun x : O ↦ Valued.v (incl x)) hu
  have hval := D.v.valued_algebraMap_eq_exp_neg_one_of_irreducible D.prime
  have huv : Valued.v (incl u.val) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
  rw [map_natCast, map_mul, map_mul, map_pow, map_pow, huv, one_mul,
    show Valued.v (incl D.π) = WithZero.exp (-1 : ℤ) from hval,
    residue_prime_valuation D, ← WithZero.exp_nsmul, WithZero.exp_inj] at hv
  have he : D.v.asIdeal.ramificationIdx ℤ = e := by
    rw [nsmul_eq_mul, mul_neg_one] at hv
    omega
  rw [he]
  refine ⟨Nat.pos_of_ne_zero ?_, u, hu⟩
  intro hz
  rw [hz, pow_zero, mul_one] at hu
  have hp := (natCast_mem_of_liesOver D.v D.w.w D.loc.liesOver _).mp D.w.above
  exact (D.v.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp (hu ▸ u.isUnit) hp

private theorem divisionStep_eq_series :
    divisionStep D.w M = series D M (D.w.p : O) := by
  simpa only [series, divisionStep, map_natCast] using
    ((completedAction_spec D M).1 (D.w.p : 𝓞 F)).symm

private theorem division_power_product {A : Type*} [CommRing A] (q n : ℕ) (hq : 1 ≤ q) :
    (PowerSeries.X : PowerSeries A) *
        ∏ j ∈ Finset.Icc 1 n, PowerSeries.X ^ (q ^ (j - 1) * (q - 1)) =
      PowerSeries.X ^ q ^ n := by
  induction n with
  | zero => simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.prod_empty,
      pow_zero, pow_one, mul_one]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ← mul_assoc, ih,
      Nat.add_sub_cancel, ← pow_add, pow_succ]
    congr 1
    calc
      q ^ n + q ^ n * (q - 1) = q ^ n * (1 + (q - 1)) := by rw [Nat.mul_add, Nat.mul_one]
      _ = q ^ n * q := by rw [Nat.add_sub_of_le hq]

private theorem reduced_residue_prime_order :
    ((series D M (D.w.p : O)).map (IsLocalRing.residue V)).order =
      (D.q ^ D.v.asIdeal.ramificationIdx ℤ : ℕ) := by
  let r := IsLocalRing.residue V
  obtain ⟨u, hu⟩ := M.localIntQuotient_residueChar_eq_unit_mul_prod D.loc.liesOver
  have hstep : divisionStep D.w M =
      PowerSeries.X * localDiscMap D.w.w (M.intQuotient (residueChar D.v : ℤ)) := by
    rw [divisionStep, ← D.q_spec.2.2, ← Int.cast_natCast (R := 𝓞 F),
      ← M.X_mul_intQuotient, map_mul, localDiscMap, PowerSeries.map_X]
  rw [← divisionStep_eq_series D M, hstep, hu, map_mul, map_mul, map_prod, PowerSeries.map_X]
  have hprod : ∏ j ∈ Finset.Icc 1 (D.v.asIdeal.ramificationIdx ℤ),
      (M.localDivisionFactor D.v D.w.w j).map r =
        ∏ j ∈ Finset.Icc 1 (D.v.asIdeal.ramificationIdx ℤ),
          PowerSeries.X ^ (D.q ^ (j - 1) * (D.q - 1)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj₁ := (Finset.mem_Icc.mp hj).1
    have h := local_division_reduction D M (j - 1)
    rwa [Nat.sub_add_cancel hj₁] at h
  rw [hprod, mul_left_comm, division_power_product D.q _ D.q_spec.1.le,
    PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit (u.isUnit.map (PowerSeries.map r)),
    zero_add, PowerSeries.order_X_pow]

private theorem exists_frobenius_factor {A : Type*} [Field A] {p : ℕ}
    [Fact p.Prime] [CharP A p] {S T : FormalGroup A} (f : FormalGroupHom S T)
    (hf : PowerSeries.coeff 1 f.toPowerSeries = 0) :
    ∃ g : FormalGroupHom (S.map (frobenius A p)) T,
      PowerSeries.expand p (Fact.out : p.Prime).ne_zero g.toPowerSeries = f.toPowerSeries := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let P := PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) f.toPowerSeries
  have hP : P.constantCoeff = 0 := by
    simp only [P, PowerSeries.constantCoeff_mk, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, f.zero_constantCoeff]
  have hExpand : PowerSeries.expand p hp P = f.toPowerSeries := by
    apply PowerSeries.ext
    intro n
    by_cases hn : p ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk]
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hn]
      exact (PowerSeries.coeff_eq_zero_of_derivative_eq_zero
        (f.derivative_eq_zero_iff.mpr hf) hn).symm
  refine ⟨⟨P, hP, ?_⟩, hExpand⟩
  have hTwist : MvPowerSeries.expand p hp (S.map (frobenius A p)).toPowerSeries =
      S.toPowerSeries ^ p := by
    rw [FormalGroup.map_toPowerSeries, ← MvPowerSeries.map_expand, MvPowerSeries.map_frobenius_expand]
  have hCoords (i : Fin 2) :
      MvPowerSeries.expand p hp (P.toMvPowerSeries i) = f.toPowerSeries.toMvPowerSeries i := by
    rw [← PowerSeries.toMvPowerSeries_expand, hExpand]
  have heq := f.hom
  rw [← hExpand, PowerSeries.subst_expand _ _
    (.of_constantCoeff_zero S.zero_constantCoeff), ← hTwist,
    ← PowerSeries.expand_subst _ _ (.of_constantCoeff_zero (S.map (frobenius A p)).zero_constantCoeff),
    hExpand] at heq
  apply MvPowerSeries.ext
  intro n
  have h := congrArg (MvPowerSeries.coeff (p • n)) heq
  rw [← show MvPowerSeries.expand p hp
      (MvPowerSeries.subst (fun i : Fin 2 ↦ P.toMvPowerSeries i) T.toPowerSeries) =
      MvPowerSeries.subst (fun i : Fin 2 ↦ f.toPowerSeries.toMvPowerSeries i) T.toPowerSeries by
        rw [MvPowerSeries.expand_subst _ _ (.toMvPowerSeries hP)]
        simp only [hCoords]] at h
  simpa only [MvPowerSeries.coeff_expand_smul] using h

private theorem subst_X_pow_of_order {A : Type*} [Field A] {p : ℕ} [Fact p.Prime] [CharP A p]
    {S T : FormalGroup A} (f : FormalGroupHom S T) (h : ℕ)
    (hf : f.toPowerSeries.order = (p ^ h : ℕ)) :
    ∃ u : PowerSeries A, u.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 u) ∧
      f.toPowerSeries = u.subst (PowerSeries.X ^ p ^ h) := by
  have hp : p.Prime := Fact.out
  induction h generalizing S with
  | zero =>
    refine ⟨f.toPowerSeries, f.zero_constantCoeff, isUnit_iff_ne_zero.mpr ?_, ?_⟩
    · exact (PowerSeries.order_eq_nat.mp (by simpa only [pow_zero] using hf)).1
    · simp only [pow_zero, pow_one, PowerSeries.X_subst]
  | succ h ih =>
    have hf₁ : PowerSeries.coeff 1 f.toPowerSeries = 0 := by
      apply PowerSeries.coeff_of_lt_order
      rw [hf]
      exact_mod_cast one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero h)
    obtain ⟨g, hg⟩ := exists_frobenius_factor f hf₁
    have ho : g.toPowerSeries.order = (p ^ h : ℕ) :=
      PowerSeries.order_eq_of_order_expand_eq p hp.ne_zero (by rw [hg, hf, pow_succ'])
    obtain ⟨u, h0, h1, hu⟩ := ih g ho
    refine ⟨u, h0, h1, ?_⟩
    rw [← hg, hu, ← PowerSeries.expand_apply _ (pow_ne_zero _ hp.ne_zero), pow_succ',
      ← PowerSeries.expand_mul, PowerSeries.expand_apply]

private theorem reduced_uniformizer_order :
    ((series D M D.π).map (IsLocalRing.residue V)).order = D.q := by
  let ρ := (completedAction D M).specialFiber
  let e := D.v.asIdeal.ramificationIdx ℤ
  obtain ⟨he, u, hu⟩ := residue_prime_factorization D
  have hAssoc : Associated (D.w.p : O) (D.π ^ e) :=
    ⟨u⁻¹, by rw [hu, mul_right_comm, u.mul_inv, one_mul]⟩
  have h := ρ.order_act_eq_of_associated hAssoc
  rw [ρ.order_act_pow] at h
  let n := ((series D M D.π).map (IsLocalRing.residue V)).order
  have hpow : ((D.q ^ e : ℕ) : ℕ∞) = n ^ e := by
    rw [← reduced_residue_prime_order D M]
    simpa only [ρ, FormalModule.specialFiber_act, FormalGroupHom.map_toPowerSeries, n, series] using h
  have hn : n ≠ ⊤ := by
    intro ht
    rw [ht, ENat.top_pow he.ne'] at hpow
    exact ENat.natCast_ne_top _ hpow
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
  rw [← hm, ← Nat.cast_pow, ENat.natCast_inj] at hpow
  exact hm.symm.trans (congrArg (fun a : ℕ ↦ (a : ℕ∞))
    (Nat.pow_left_injective he.ne' hpow.symm))

end

/-- Paper: Complete IV.1.6.2, p. 391. Relative height one for the uniformizer
endomorphism. Its reduction need only be q-Frobenius up to a change of coordinate. -/
theorem height_one :
    ∃ u : PowerSeries k, u.constantCoeff = 0 ∧ IsUnit (PowerSeries.coeff 1 u) ∧
      (series D M D.π).map (IsLocalRing.residue V) =
        u.subst (PowerSeries.X ^ D.q : PowerSeries k) := by
  have : Fact D.w.p.Prime := ⟨D.w.prime⟩
  have : CharP k D.w.p := D.w.w.charP_residueField_adicCompletionIntegers _ D.w.above
  have hq : D.q = D.w.p ^ D.v.asIdeal.inertiaDeg ℤ := by
    rw [Place.q, absNorm_eq_residueChar_pow_inertiaDeg, D.q_spec.2.2]
  let f := ((completedAction D M).act D.π).map (IsLocalRing.residue V)
  have hf : f.toPowerSeries = (series D M D.π).map (IsLocalRing.residue V) :=
    FormalGroupHom.map_toPowerSeries _ _
  have ho : f.toPowerSeries.order = (D.w.p ^ D.v.asIdeal.inertiaDeg ℤ : ℕ) := by
    rw [hf, reduced_uniformizer_order D M, hq]
  simpa only [hf, ← hq] using subst_X_pow_of_order f _ ho

section Perfection

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {L : FormalGroup R} (ρ : FormalModule A L)

private theorem subst_act_mul (a b : A) (P : PowerSeries R) :
    PowerSeries.subst (ρ.act b).toPowerSeries (P.subst (ρ.act a).toPowerSeries) =
      P.subst (ρ.act (a * b)).toPowerSeries := by
  rw [PowerSeries.subst_comp_subst_apply (ρ.act a).hasSubst (ρ.act b).hasSubst,
    ρ.act_mul_toPowerSeries]

private theorem discStage_act_pow (b : A) (i d : ℕ) (P : PowerSeries R) :
    discStage (ρ.act b).toPowerSeries (i + d) (P.subst (ρ.act (b ^ d)).toPowerSeries) =
      discStage (ρ.act b).toPowerSeries i P := by
  induction d with
  | zero =>
    rw [Nat.add_zero, pow_zero, ρ.act_one, FormalGroupHom.id_toPowerSeries, PowerSeries.X_subst]
  | succ d ih =>
    rw [Nat.add_succ, pow_succ, ← subst_act_mul, discStage_succ, ih]

-- A single relation a * t = b^d accounts for both directions of the comparison.
private theorem discUnion_scalar_lift (a b t : A) (d : ℕ) (h : a * t = b ^ d) :
    ∃ φ : DiscUnion (ρ.act a).toPowerSeries →+* DiscUnion (ρ.act b).toPowerSeries,
      ∀ i P, φ (discStage (ρ.act a).toPowerSeries i P) =
        discStage (ρ.act b).toPowerSeries (d * i) (P.subst (ρ.act (t ^ i)).toPowerSeries) := by
  let maps (i : ℕ) := (discStage (ρ.act b).toPowerSeries (d * i)).comp
    (PowerSeries.substAlgHom (R := R) (ρ.act (t ^ i)).hasSubst).toRingHom
  have hm (i : ℕ) (P : PowerSeries R) : maps i P =
      discStage (ρ.act b).toPowerSeries (d * i) (P.subst (ρ.act (t ^ i)).toPowerSeries) :=
    congrArg (discStage (ρ.act b).toPowerSeries (d * i))
      (congrFun (PowerSeries.coe_substAlgHom (R := R) (ρ.act (t ^ i)).hasSubst) P)
  have hs (i : ℕ) (P : PowerSeries R) :
      maps (i + 1) (P.subst (ρ.act a).toPowerSeries) = maps i P := by
    rw [hm, hm, Nat.mul_succ, subst_act_mul, pow_succ, mul_left_comm a, h,
      ← subst_act_mul, discStage_act_pow]
  obtain ⟨φ, hφ⟩ := DiscUnion.exists_lift _ maps hs
  exact ⟨φ, fun i P ↦ (hφ i P).trans (hm i P)⟩

private theorem discUnion_scalar_equiv (a b : A) (e : ℕ) (u : Aˣ)
    (he : 0 < e) (ha : a = u.val * b ^ e) :
    ∃ φ : DiscUnion (ρ.act a).toPowerSeries ≃+* DiscUnion (ρ.act b).toPowerSeries,
      ∀ i P, φ (discStage (ρ.act a).toPowerSeries i P) =
        discStage (ρ.act b).toPowerSeries (e * i)
          (P.subst (ρ.act ((u⁻¹ : Aˣ).val ^ i)).toPowerSeries) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let s := (u⁻¹ : Aˣ).val
  let t := u.val * b ^ m
  have ht : b * t = a := by
    rw [ha, pow_succ']
    exact mul_left_comm b u.val _
  have hts : t * s = b ^ m := by
    dsimp only [s, t]
    rw [mul_right_comm, u.mul_inv, one_mul]
  have hs : a * s = b ^ (m + 1) := by rw [← ht, mul_assoc, hts, pow_succ']
  have hst : s * t ^ (m + 1) = a ^ m := by
    rw [pow_succ', ← mul_assoc, mul_comm s, hts, ← mul_pow, ht]
  obtain ⟨φ, hφ⟩ := discUnion_scalar_lift ρ a b s (m + 1) hs
  obtain ⟨ψ, hψ⟩ := discUnion_scalar_lift ρ b a t 1 (ht.trans (pow_one a).symm)
  -- Both composites move level i forward by m * i transitions.
  have hφψ : φ.comp ψ = RingHom.id _ := by
    apply DiscUnion.hom_ext
    intro i P
    rw [RingHom.comp_apply, hψ, Nat.one_mul, hφ, RingHom.id_apply, subst_act_mul,
      ← mul_pow, hts, ← pow_mul, Nat.succ_mul, Nat.add_comm (m * i), discStage_act_pow]
  have hψφ : ψ.comp φ = RingHom.id _ := by
    apply DiscUnion.hom_ext
    intro i P
    rw [RingHom.comp_apply, hφ, hψ, Nat.one_mul, RingHom.id_apply, subst_act_mul,
      pow_mul t, ← mul_pow, hst, ← pow_mul, Nat.succ_mul, Nat.add_comm (m * i), discStage_act_pow]
  exact ⟨RingEquiv.ofRingHom φ ψ hφψ hψφ, hφ⟩

private theorem completedTower_scalar_equiv (π : R) (a b : A) (e : ℕ) (u : Aˣ)
    (he : 0 < e) (ha : a = u.val * b ^ e) :
    ∃ Φ : CompletedTower π (ρ.act a).toPowerSeries ≃+* CompletedTower π (ρ.act b).toPowerSeries,
      ∀ i P, Φ (towerStage π (ρ.act a).toPowerSeries i P) =
        towerStage π (ρ.act b).toPowerSeries (e * i)
          (P.subst (ρ.act ((u⁻¹ ^ i : Aˣ) : A)).toPowerSeries) := by
  obtain ⟨φ, hφ⟩ := discUnion_scalar_equiv ρ a b e u he ha
  have h0 (P : PowerSeries R) : φ (discStage (ρ.act a).toPowerSeries 0 P) =
      discStage (ρ.act b).toPowerSeries 0 P := by
    rw [hφ, Nat.mul_zero, pow_zero, ρ.act_one, FormalGroupHom.id_toPowerSeries,
      PowerSeries.X_subst]
  have hI : (discIdeal π (ρ.act a).toPowerSeries).map φ.toIntAlgEquiv =
      discIdeal π (ρ.act b).toPowerSeries := by
    rw [discIdeal, discIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
      RingEquiv.coe_toIntAlgEquiv, h0, h0]
  refine ⟨(AdicCompletion.congrₐ φ.toIntAlgEquiv hI).toRingEquiv, fun i P ↦ ?_⟩
  rw [towerStage_apply, towerStage_apply, Units.val_pow_eq_pow_val]
  exact (AdicCompletion.congrₐ_of φ.toIntAlgEquiv hI _).trans
    (congrArg (AdicCompletion.of _ _) (hφ i P))

end Perfection

/-- Paper: Complete IV.1.6.2, p. 391. The [p]-tower is the cofinal [π]-tower.
When p = uπᵉ, the n-th p-division coordinate is [u⁻ⁿ] of coordinate en. -/
theorem perfection_equiv :
    ∃ (e : ℕ) (u : Oˣ), 0 < e ∧ (D.w.p : O) = u.val * D.π ^ e ∧
      ∃ φ : CompletedTower D.w.π (divisionStep D.w M) ≃+*
          CompletedTower D.w.π (series D M D.π),
        ∀ n f, φ (towerStage D.w.π (divisionStep D.w M) n f) =
          towerStage D.w.π (series D M D.π) (e * n)
            (f.subst (series D M ((u⁻¹ ^ n : Oˣ) : O))) := by
  obtain ⟨he, u, hu⟩ := residue_prime_factorization D
  refine ⟨_, u, he, hu, ?_⟩
  rw [divisionStep_eq_series]
  exact completedTower_scalar_equiv (completedAction D M) D.w.π (D.w.p : O) D.π _ u he hu

end Formal

variable {M}

/-- Paper: Complete IV.1.6.2, p. 391. The value of a scalar a, clearing any
denominator pᵐ before evaluating on division coordinates. HasSum includes convergence. -/
@[expose] def Translates (a : Eˣ) (W : IntegralLocalTest M D.w.w)
    (y : PuncturedTowerPoint M.action W.test) : Prop :=
  ∀ (m : ℕ) (b : O), (b : E) = (a : E) * (D.w.p : E) ^ m → ∀ n : ℕ+,
    HasSum (fun i : ℕ ↦ W.toV (PowerSeries.coeff i (series D M b)) *
      W.pt.coord (n * ⟨D.w.p ^ m, pow_pos D.w.prime.pos m⟩) ^ i) (y.coord n)

/-- Every local scalar can be made integral by a power of the residue prime. -/
theorem clear_denominator (a : Eˣ) :
    ∃ (m : ℕ) (b : O), (b : E) = (a : E) * (D.w.p : E) ^ m := by
  let v : Valuation E (WithZero (Multiplicative ℤ)) := Valued.v
  have ha : v (a : E) ≠ 0 := (map_ne_zero v).mpr a.ne_zero
  let e := D.v.asIdeal.ramificationIdx ℤ
  let s := WithZero.log (v (a : E))
  let m := s.toNat
  have he : (1 : ℤ) ≤ (e : ℤ) := by exact_mod_cast (residue_prime_factorization D).1
  have hm : (m : ℤ) ≤ (m : ℤ) * (e : ℤ) :=
    le_mul_of_one_le_right (Int.natCast_nonneg m) he
  have hint : (a : E) * (D.w.p : E) ^ m ∈ D.v.adicCompletionIntegers F := by
    calc
      v ((a : E) * (D.w.p : E) ^ m) = WithZero.exp (s - (m : ℤ) * (e : ℤ)) := by
        rw [map_mul, map_pow, show v (D.w.p : E) = WithZero.exp (-(e : ℤ)) from
          residue_prime_valuation D, ← WithZero.exp_log ha, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul,
          mul_neg, sub_eq_add_neg, WithZero.exp_inj]
      _ ≤ 1 := WithZero.exp_le_one_iff.mpr (by omega)
  exact ⟨m, ⟨_, hint⟩, rfl⟩

section

attribute [local instance] instLocalCompletionAlgebra

variable (W : IntegralLocalTest M D.w.w)

private def coefficientTest : UniformTateTest V :=
  { W.test with algebraMapB := W.toV, map_mem_plus := W.map_plus }

private def evalScalar (b : O) (x : W.test.carrier) (hx : IsTopologicallyNilpotent x) :
    W.test.carrier :=
  (coefficientTest D W).evalFormalEndo ((completedAction D M).act b) x hx

private theorem evalScalar_hasSum (b : O) (x : W.test.carrier)
    (hx : IsTopologicallyNilpotent x) :
    HasSum (fun i : ℕ ↦ W.toV (PowerSeries.coeff i (series D M b)) * x ^ i)
      (evalScalar D W b x hx) :=
  (coefficientTest D W).hasSum_evalFormalEndo ((completedAction D M).act b) x hx

private theorem evalScalar_nilpotent (b : O) (x : W.test.carrier)
    (hx : IsTopologicallyNilpotent x) : IsTopologicallyNilpotent (evalScalar D W b x hx) :=
  (coefficientTest D W).evalFormalEndo_isTopologicallyNilpotent ((completedAction D M).act b) x hx

private theorem evalScalar_mul (b d : O) (x : W.test.carrier) (hx : IsTopologicallyNilpotent x) :
    evalScalar D W (b * d) x hx =
      evalScalar D W b (evalScalar D W d x hx) (evalScalar_nilpotent D W d x hx) := by
  simp only [evalScalar, FormalModule.act_mul]
  exact (coefficientTest D W).evalFormalEndo_comp _ _ x hx

private theorem evalScalar_congr {b d : O} (hb : b = d) {x y : W.test.carrier} (hxy : x = y)
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) :
    evalScalar D W b x hx = evalScalar D W d y hy := by
  subst b x
  rfl

private theorem evalScalar_global (b : 𝓞 F) (x : W.test.carrier)
    (hx : IsTopologicallyNilpotent x) :
    evalScalar D W (algebraMap (𝓞 F) O b) x hx = W.test.evalFormalEndo (M.action.act b) x hx := by
  have h := evalScalar_hasSum D W (algebraMap (𝓞 F) O b) x hx
  simp only [series, (completedAction_spec D M).1 b, localDiscMap, PowerSeries.coeff_map,
    ← RingHom.comp_apply, W.commutes] at h
  exact h.unique (W.test.hasSum_evalFormalEndo (M.action.act b) x hx)

private def coefficientMap : V →+* W.test.plus :=
  W.toV.codRestrict W.test.plus W.map_plus

private theorem continuous_coefficientMap : Continuous (coefficientMap D W) :=
  W.continuous_toV.subtype_mk W.map_plus

private theorem evalScalar_eq_eval₂ (b : O) (x : W.test.carrier)
    (hx : IsTopologicallyNilpotent x) :
    evalScalar D W b x hx =
      W.test.plus.subtype (PowerSeries.eval₂ (coefficientMap D W)
        ⟨x, W.test.mem_plus_of_isTopologicallyNilpotent hx⟩ (series D M b)) := by
  have : IsUniformAddGroup W.test.plus := W.test.isUniformAddGroup_plus
  have : CompleteSpace W.test.plus := W.test.completeSpace_plus
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  let t : W.test.plus := ⟨x, W.test.mem_plus_of_isTopologicallyNilpotent hx⟩
  have ht : PowerSeries.HasEval t := W.test.isTopologicallyNilpotent_plus hx
  have h := (PowerSeries.hasSum_eval₂ (continuous_coefficientMap D W) ht
    (series D M b)).map W.test.plus.subtype continuous_subtypeVal
  refine (evalScalar_hasSum D W b x hx).unique ?_
  convert h using 1
  funext i
  rw [Function.comp_apply, map_mul, map_pow]
  rfl

private theorem evalScalar_dvd (b : O) (x : W.test.carrier) (hx : IsTopologicallyNilpotent x) :
    x ∣ evalScalar D W b x hx := by
  have : IsUniformAddGroup W.test.plus := W.test.isUniformAddGroup_plus
  have : CompleteSpace W.test.plus := W.test.completeSpace_plus
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  let t : W.test.plus := ⟨x, W.test.mem_plus_of_isTopologicallyNilpotent hx⟩
  have ht : PowerSeries.HasEval t := W.test.isTopologicallyNilpotent_plus hx
  let E₀ := PowerSeries.eval₂Hom (continuous_coefficientMap D W) ht
  have hval : W.test.plus.subtype (E₀ (series D M b)) = evalScalar D W b x hx := by
    rw [evalScalar_eq_eval₂]
    exact congrArg W.test.plus.subtype
      (congrFun (PowerSeries.coe_eval₂Hom (continuous_coefficientMap D W) ht) _)
  have h0 : (series D M b).constantCoeff = 0 := ((completedAction D M).act b).zero_constantCoeff
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr h0
  refine ⟨W.test.plus.subtype (E₀ g), ?_⟩
  rw [← hval, hg, map_mul, map_mul]
  congr 1
  exact congrArg W.test.plus.subtype
    ((congrFun (PowerSeries.coe_eval₂Hom (continuous_coefficientMap D W) ht) _).trans
      (PowerSeries.eval₂_X (coefficientMap D W) t))

private theorem coordinate_compat_local (n r : ℕ+) :
    W.pt.coord n =
      evalScalar D W (r : O) (W.pt.coord (n * r)) (W.pt.isTopologicallyNilpotent (n * r)) := by
  rw [← map_natCast (algebraMap (𝓞 F) O) (r : ℕ), evalScalar_global]
  exact W.pt.compat n r

private def primePowerIndex (m : ℕ) : ℕ+ := ⟨D.w.p ^ m, pow_pos D.w.prime.pos m⟩

private theorem primePowerIndex_mul (m n : ℕ) :
    primePowerIndex D m * primePowerIndex D n = primePowerIndex D (m + n) :=
  PNat.eq (pow_add _ _ _).symm

private theorem primePowerIndex_cast (m : ℕ) : ((primePowerIndex D m : ℕ+) : E) = (D.w.p : E) ^ m :=
  Nat.cast_pow _ _

private def translatedCoord (b : O) (r n : ℕ+) : W.test.carrier :=
  evalScalar D W b (W.pt.coord (n * r)) (W.pt.isTopologicallyNilpotent (n * r))

private theorem translatedCoord_nilpotent (b : O) (r n : ℕ+) :
    IsTopologicallyNilpotent (translatedCoord D W b r n) :=
  evalScalar_nilpotent D W b _ _

private theorem evalScalar_coord_mul (b : O) (n r : ℕ+) :
    evalScalar D W b (W.pt.coord n) (W.pt.isTopologicallyNilpotent n) =
      evalScalar D W (b * (r : O)) (W.pt.coord (n * r)) (W.pt.isTopologicallyNilpotent (n * r)) := by
  rw [evalScalar_mul]
  exact evalScalar_congr D W rfl (coordinate_compat_local D W n r) _ _

private theorem translatedCoord_eq (b d : O) (r s n : ℕ+) (h : b * (s : O) = d * (r : O)) :
    translatedCoord D W b r n = translatedCoord D W d s n := by
  rw [translatedCoord, translatedCoord, evalScalar_coord_mul D W b (n * r) s,
    evalScalar_coord_mul D W d (n * s) r]
  exact evalScalar_congr D W h (congrArg W.pt.coord (by ac_rfl)) _ _

private theorem localPNat_cast (r : ℕ+) : ((r : O) : E) = (r : E) :=
  map_natCast (D.v.adicCompletionIntegers F).subtype (r : ℕ)

private theorem denominator_cross_mul {x : E} {b d : O} {r s : ℕ+}
    (hb : (b : E) = x * (r : E)) (hd : (d : E) = x * (s : E)) :
    b * (s : O) = d * (r : O) := by
  apply Subtype.ext
  calc
    ((b * (s : O) : O) : E) = x * (r : E) * (s : E) :=
      (map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans
        (congrArg₂ (· * ·) hb (localPNat_cast D s))
    _ = x * (s : E) * (r : E) := by rw [mul_right_comm]
    _ = ((d * (r : O) : O) : E) :=
      ((map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans
        (congrArg₂ (· * ·) hd (localPNat_cast D r))).symm

private theorem translatedCoord_compat (b : O) (r n s : ℕ+) :
    translatedCoord D W b r n =
      W.test.evalFormalEndo (M.action.act (s : 𝓞 F)) (translatedCoord D W b r (n * s))
        (translatedCoord_nilpotent D W b r (n * s)) := by
  have hcast := map_natCast (algebraMap (𝓞 F) O) (s : ℕ)
  rw [← evalScalar_global, hcast]
  calc
    translatedCoord D W b r n =
        evalScalar D W (b * (s : O)) (W.pt.coord (n * r * s))
          (W.pt.isTopologicallyNilpotent _) := evalScalar_coord_mul D W b (n * r) s
    _ = evalScalar D W ((s : O) * b) (W.pt.coord (n * s * r)) (W.pt.isTopologicallyNilpotent _) :=
      evalScalar_congr D W (mul_comm _ _) (congrArg W.pt.coord (mul_right_comm _ _ _)) _ _
    _ = _ := evalScalar_mul D W (s : O) b _ _

private theorem inverse_numerator_mul {a : Eˣ} {b d : O} {r s : ℕ+}
    (hb : (b : E) = (a : E) * (r : E)) (hd : (d : E) = (a⁻¹ : Eˣ).val * (s : E)) :
    d * b = ((s * r : ℕ+) : O) := by
  apply Subtype.ext
  calc
    ((d * b : O) : E) = ((a⁻¹ : Eˣ).val * (s : E)) * ((a : E) * (r : E)) :=
      (map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans (congrArg₂ (· * ·) hd hb)
    _ = (s : E) * (r : E) := by
      rw [Units.val_inv_eq_inv_val, mul_mul_mul_comm, inv_mul_cancel₀ a.ne_zero, one_mul]
    _ = (((s * r : ℕ+) : O) : E) := by
      rw [localPNat_cast, PNat.mul_coe, Nat.cast_mul]

private theorem translatedCoord_isUnit {a : Eˣ} {b : O} {r : ℕ+}
    (hb : (b : E) = (a : E) * (r : E)) :
    ∃ n, IsUnit (translatedCoord D W b r n) := by
  obtain ⟨m, d, hd⟩ := clear_denominator D a⁻¹
  let s := primePowerIndex D m
  have hdb := inverse_numerator_mul D hb (show (d : E) = (a⁻¹ : Eˣ).val * (s : E) by
    rw [primePowerIndex_cast]; exact hd)
  obtain ⟨n, hn⟩ := W.pt.exists_isUnit
  refine ⟨n * s, isUnit_of_dvd_unit
    (evalScalar_dvd D W d _ (translatedCoord_nilpotent D W b r (n * s))) ?_⟩
  have hcoord :
      evalScalar D W d (translatedCoord D W b r (n * s))
        (translatedCoord_nilpotent D W b r (n * s)) = W.pt.coord n := by
    calc
      _ = evalScalar D W (d * b) (W.pt.coord (n * s * r))
          (W.pt.isTopologicallyNilpotent _) := (evalScalar_mul D W d b _ _).symm
      _ = evalScalar D W ((s * r : ℕ+) : O) (W.pt.coord (n * (s * r)))
          (W.pt.isTopologicallyNilpotent _) :=
        evalScalar_congr D W hdb (congrArg W.pt.coord (mul_assoc _ _ _)) _ _
      _ = _ := (coordinate_compat_local D W n (s * r)).symm
  exact hcoord.symm ▸ hn

private theorem translates_coord {a : Eˣ} {y : PuncturedTowerPoint M.action W.test}
    (hy : Translates D a W y) {m : ℕ} {b : O}
    (hb : (b : E) = (a : E) * (D.w.p : E) ^ m) (n : ℕ+) :
    y.coord n = translatedCoord D W b (primePowerIndex D m) n :=
  (hy m b hb n).unique (evalScalar_hasSum D W b _ _)

end

/-- Paper: Complete IV.1.6.2, p. 391. Clearing denominators specifies a unique punctured tower
point. -/
theorem existsUnique_translate (a : Eˣ) (W : IntegralLocalTest M D.w.w) :
    ∃! y, Translates D a W y := by
  obtain ⟨m, b, hb⟩ := clear_denominator D a
  let r := primePowerIndex D m
  have hr : (b : E) = (a : E) * (r : E) := by rw [primePowerIndex_cast]; exact hb
  let y : PuncturedTowerPoint M.action W.test :=
    { coord := translatedCoord D W b r
      isTopologicallyNilpotent := translatedCoord_nilpotent D W b r
      compat := translatedCoord_compat D W b r
      punctured := (PuncturedTowerPoint.punctured_iff_exists_isUnit W.test _
        (translatedCoord_nilpotent D W b r) (translatedCoord_compat D W b r)).mpr
        (translatedCoord_isUnit D W hr) }
  refine ⟨y, ?_, fun z hz ↦ PuncturedTowerPoint.ext (funext (translates_coord D W hz hb))⟩
  intro l d hd n
  let s := primePowerIndex D l
  have hs : (d : E) = (a : E) * (s : E) := by rw [primePowerIndex_cast]; exact hd
  have h := translatedCoord_eq D W b d r s n (denominator_cross_mul D hr hs)
  change HasSum _ (translatedCoord D W b r n)
  rw [h]
  exact evalScalar_hasSum D W d _ _

/-- Paper: Complete IV.1.6.2, p. 391. Local scalars act over the coefficients. -/
@[expose] def translate (a : Eˣ) (W : IntegralLocalTest M D.w.w) :
    IntegralLocalTest M D.w.w :=
  { W with pt := (existsUnique_translate D a W).exists.choose }

/-- The chosen translate satisfies the convergent coordinate identities. -/
theorem translate_spec (a : Eˣ) (W : IntegralLocalTest M D.w.w) :
    Translates D a W (translate D a W).pt :=
  (existsUnique_translate D a W).exists.choose_spec

/-- The local translations respect multiplication. -/
theorem translate_mul (a b : Eˣ) (W : IntegralLocalTest M D.w.w) :
    translate D (a * b) W = translate D a (translate D b W) := by
  obtain ⟨m, x, hx⟩ := clear_denominator D a
  obtain ⟨l, y, hy⟩ := clear_denominator D b
  have hxy : ((x * y : O) : E) = ((a * b : Eˣ) : E) * (D.w.p : E) ^ (m + l) := by
    calc
      ((x * y : O) : E) = ((a : E) * (D.w.p : E) ^ m) * ((b : E) * (D.w.p : E) ^ l) :=
        (map_mul (D.v.adicCompletionIntegers F).subtype _ _).trans (congrArg₂ (· * ·) hx hy)
      _ = _ := by rw [Units.val_mul, pow_add, mul_mul_mul_comm]
  suffices h : (translate D (a * b) W).pt = (translate D a (translate D b W)).pt by
    exact congrArg (fun pt ↦ { W with pt := pt }) h
  apply PuncturedTowerPoint.ext
  funext n
  rw [translates_coord D W (translate_spec D (a * b) W) hxy,
    translates_coord D (translate D b W) (translate_spec D a (translate D b W)) hx]
  change evalScalar D W (x * y) (W.pt.coord (n * primePowerIndex D (m + l))) _ =
    evalScalar D W x ((translate D b W).pt.coord (n * primePowerIndex D m)) _
  rw [evalScalar_mul]
  refine evalScalar_congr D W rfl ?_ _ _
  rw [translates_coord D W (translate_spec D b W) hy]
  exact evalScalar_congr D W rfl (congrArg W.pt.coord (by rw [mul_assoc, primePowerIndex_mul])) _ _

/-- Paper: Complete IV.1.6.2, p. 391. Translation restricts to the given global action. -/
theorem translate_global (a : Fˣ) (W : IntegralLocalTest M D.w.w) :
    translate D (Units.map (algebraMap F E).toMonoidHom a) W = W.scalarAct a := by
  let aE := Units.map (algebraMap F E).toMonoidHom a
  obtain ⟨m, b, hb⟩ := clear_denominator D aE
  obtain ⟨r, d, hd⟩ := exists_pos_nat_mul_mem_ringOfIntegers a
  have hd' : ((algebraMap (𝓞 F) O d : O) : E) = (aE : E) * (r : E) := by
    calc
      _ = algebraMap (𝓞 F) E d := by
        rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply,
          IsScalarTower.algebraMap_apply (𝓞 F) F E, HeightOneSpectrum.algebraMap_adicCompletion,
          Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
      _ = algebraMap F E ((a : F) * (r : F)) := by
        rw [IsScalarTower.algebraMap_apply (𝓞 F) F E, hd, mul_comm (r : F)]
      _ = _ := by rw [map_mul, map_natCast]; rfl
  have hb' : (b : E) = (aE : E) * (primePowerIndex D m : E) := by
    rw [primePowerIndex_cast]
    exact hb
  suffices h : (translate D aE W).pt = (W.scalarAct a).pt by
    exact congrArg (fun pt ↦ { W with pt := pt }) h
  apply PuncturedTowerPoint.ext
  funext n
  rw [translates_coord D W (translate_spec D aE W) hb,
    translatedCoord_eq D W _ _ _ _ n (denominator_cross_mul D hb' hd')]
  calc
    translatedCoord D W (algebraMap (𝓞 F) O d) r n =
        evalScalar D W (algebraMap (𝓞 F) O d) (W.pt.coord (r * n))
          (W.pt.isTopologicallyNilpotent _) :=
      evalScalar_congr D W rfl (congrArg W.pt.coord (mul_comm n r)) _ _
    _ = W.test.evalFormalEndo (M.action.act d) (W.pt.coord (r * n))
        (W.pt.isTopologicallyNilpotent _) := evalScalar_global D W d _ _
    _ = (a • W.pt).coord n := (scalarAct_coord_of_mul_eq M W.test W.pt a hd n).symm

section

open scoped PowerSeries.WithPiTopology

private theorem evalScalar_continuous (W : IntegralLocalTest M D.w.w) (x : W.test.carrier)
    (hx : IsTopologicallyNilpotent x) :
    Continuous (fun b : O ↦ evalScalar D W b x hx) := by
  have : IsUniformAddGroup W.test.plus := W.test.isUniformAddGroup_plus
  have : CompleteSpace W.test.plus := W.test.completeSpace_plus
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  have ht : PowerSeries.HasEval
      (⟨x, W.test.mem_plus_of_isTopologicallyNilpotent hx⟩ : W.test.plus) :=
    W.test.isTopologicallyNilpotent_plus hx
  have hseries : Continuous (series D M) := by
    refine continuous_iff_continuousAt.mpr fun b ↦
      (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun i ↦ ?_
    exact ((completedAction_spec D M).2 i).continuousAt
  have h := continuous_subtypeVal.comp
    ((PowerSeries.continuous_eval₂ (continuous_coefficientMap D W) ht).comp hseries)
  convert h using 1
  exact funext fun b ↦ evalScalar_eq_eval₂ D W b x hx

end

/-- Paper: Complete IV.1.6.2, p. 391. Every coordinate of a scalar orbit varies continuously. -/
theorem translate_continuous (W : IntegralLocalTest M D.w.w) (n : ℕ+) :
    @Continuous Eˣ W.test.carrier _ _ (fun a ↦ (translate D a W).pt.coord n) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  obtain ⟨m, b, hb⟩ := clear_denominator D a
  let clear := fun d : Eˣ ↦ (d : E) * (D.w.p : E) ^ m
  have hc : Continuous clear := Units.continuous_val.mul continuous_const
  let U := clear ⁻¹' (D.v.adicCompletionIntegers F : Set E)
  have hU : IsOpen U := (Valued.isOpen_valuationSubring E).preimage hc
  have ha : a ∈ U := by
    change (a : E) * (D.w.p : E) ^ m ∈ D.v.adicCompletionIntegers F
    rw [← hb]
    exact b.property
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds ha)
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  let intoIntegers : U → O := fun d ↦ ⟨clear d.val, d.property⟩
  have hI : Continuous intoIntegers := (hc.comp continuous_subtypeVal).subtype_mk _
  have he := (evalScalar_continuous D W (W.pt.coord (n * primePowerIndex D m))
    (W.pt.isTopologicallyNilpotent _)).comp hI
  convert he using 1
  funext d
  exact translates_coord D W (translate_spec D d.val W) (b := intoIntegers d) rfl n

/-- Local translation commutes with changes of the affinoid test. -/
theorem translate_natural (a : Eˣ) {W W' : IntegralLocalTest M D.w.w}
    (f : IntegralLocalTest.Hom W W') :
    (translate D a W).pt.map f.hom = (translate D a W').pt := by
  obtain ⟨m, b, hb⟩ := clear_denominator D a
  have hcoord (i : ℕ+) : f.hom.toRingHom (W.pt.coord i) = W'.pt.coord i :=
    congrArg (fun pt ↦ pt.coord i) f.map_pt
  apply PuncturedTowerPoint.ext
  funext n
  change f.hom.toRingHom ((translate D a W).pt.coord n) = (translate D a W').pt.coord n
  have h := ((translate_spec D a W) m b hb n).map f.hom.toRingHom f.hom.continuous_toRingHom
  have hcoeff (v : V) : f.hom.toRingHom (W.toV v) = W'.toV v :=
    RingHom.congr_fun f.comm_toV v
  refine h.unique ?_
  simpa only [Function.comp_def, map_mul, map_pow, hcoord, hcoeff] using
    (translate_spec D a W') m b hb n

end Masullo.PartIV.Chapter1.LocalCompletion
