module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
public import Mathlib.RingTheory.Perfection
import Masullo.PartIV.Chapter1.LocalCompletionGeometry_Imports

/-! Complete IV.1.6 (2026-12-13), the untilt description and contraction (pp. 392–393). -/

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

/-! We work fibrewise over Spd V. An untilt with its V-map is fixed.
A map to Spd L is described on the unit ball of L by its compatible
sharp coordinates. The formula for addition below is the tilt addition
law, not coordinatewise addition in mixed characteristic. -/

variable (A : ClosureData D)

/-- Paper: Complete IV.1.6.3, p. 392. The standard Lubin–Tate polynomial
πX + X^q evaluated in the completed algebraic closure. -/
@[expose] def ltStep (x : A.C) : A.C :=
  (A.integers D.w.π : A.C) * x + x ^ D.q

/-- Paper: Complete IV.1.6.3, p. 392. The integers in the completed field
generated over E by all the division points of the standard module. -/
@[expose] def ltIntegers : Subring A.C :=
  let S := Set.range (fun b : O ↦ (A.integers (D.loc.intMap b) : A.C)) ∪
    {x : A.C | ∃ n : ℕ, (ltStep A)^[n] x = 0}
  (Subfield.closure S).topologicalClosure.toSubring ⊓ normedFieldPlus A.C

/-- The residue prime is a nonunit in the integers of the division field. -/
theorem lt_nonunit : ¬IsUnit (D.w.p : ltIntegers A) := by
  have hval (x : 𝓞 H) : Valued.v (algebraMap (𝓞 H) K x) = D.w.w.intValuation x :=
    (D.w.w.valuedAdicCompletion_eq_valuation x).trans (D.w.w.valuation_of_algebraMap x)
  have hv : Valued.v (D.w.p : K) < 1 := by
    simpa only [map_natCast] using (hval (D.w.p : 𝓞 H)).trans_lt
      ((D.w.w.intValuation_lt_one_iff_mem (D.w.p : 𝓞 H)).mpr D.w.above)
  intro h
  have hinv : (D.w.p : A.C)⁻¹ ∈ normedFieldPlus A.C :=
    (show ltIntegers A ≤ normedFieldPlus A.C from inf_le_right) (Submonoid.inv_mem_of_isUnit h)
  have hb : Valued.v ((D.w.p : K)⁻¹) ≤ 1 := (A.bounded _).mp (by
    rw [map_inv₀, map_natCast]
    exact hinv)
  have hp : (D.w.p : K) ≠ 0 := by
    intro hz
    have hc := congrArg A.inc hz
    rw [map_natCast, map_zero] at hc
    exact (h.map (ltIntegers A).subtype).ne_zero hc
  rw [Valuation.map_inv, inv_le_one₀ (Valued.v.pos_iff.mpr hp)] at hb
  exact hv.not_ge hb

local instance instLocalCompletionPrime : Fact D.w.p.Prime := ⟨D.w.prime⟩
local instance instLocalCompletionLTNonunit : Fact (¬IsUnit (D.w.p : ltIntegers A)) :=
  ⟨lt_nonunit A⟩

local notation "Fq" => IsLocalRing.ResidueField O
local notation "OL" => PreTilt (ltIntegers A) D.w.p

/-- Paper: Complete IV.1.6.3, p. 392. The integer ring of the tilt L in
a perfected parameter. This is the field-of-norms input used with
[W′, Proposition 4.0.7] in the proof of (IV.1.6.3.4). -/
theorem tilt_presentation :
    Nonempty (CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL) := by sorry

/-- Paper: Complete IV.1.6.3, p. 392. A test on the coefficient factor
Spd V. No point of the division tower is assumed. -/
structure OverV (D : Place g) where
  test : UniformTateTest (𝓞 H)
  ι : D.w.w.adicCompletionIntegers H →+* test.carrier
  cont : Continuous ι
  bounded : ∀ b, ι b ∈ test.plus
  over : ι.comp (algebraMap (𝓞 H) (D.w.w.adicCompletionIntegers H)) = test.algebraMapB

/-- A division point over the fixed coefficient test. -/
@[expose] def OverV.point (U : OverV D) (x : PuncturedTowerPoint M.action U.test) :
    IntegralLocalTest M D.w.w :=
  ⟨⟨U.test, x⟩, U.ι, U.cont, U.bounded, U.over⟩

/-- Level zero in the completed perfection of the residue disc. -/
@[expose] def residueStage (D' : Place g) :=
  towerStage (0 : IsLocalRing.ResidueField (D'.v.adicCompletionIntegers F))
    (PowerSeries.X ^ D'.w.p) 0

/-- Paper: Complete (IV.1.6.3.4), p. 392. Points of Spd L over the fixed
untilt, written as bounded homomorphisms into the tilt. Inverting the
image of t gives the field map. The F_q structure is fixed by the
Teichmüller representatives in O_E. -/
structure TiltPoint (e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL)
    (U : OverV D) where
  sharp : ℕ → OL →* U.test.carrier
  zero : ∀ n, sharp n 0 = 0
  bounded : ∀ n b, sharp n b ∈ U.test.plus
  compatible : ∀ n b, sharp (n + 1) b ^ D.w.p = sharp n b
  add : ∀ n x y, Filter.Tendsto
    (fun m : ℕ ↦ (sharp (n + m) x + sharp (n + m) y) ^ (D.w.p ^ m))
    Filter.atTop (nhds (sharp n (x + y)))
  constants : ∀ b : O, b ^ D.q = b →
    sharp 0 (e (residueStage D
      (PowerSeries.C (IsLocalRing.residue O b)))) = U.ι (D.loc.intMap b)
  puncture : Huber.IsPseudoUniformizer
    (sharp 0 (e (residueStage D PowerSeries.X)))

section SharpReduction

private theorem adic_pair {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {a b : R} (ha : IsAdic (Ideal.span {a})) (hb : IsTopologicallyNilpotent b) :
    IsAdic (Ideal.span {b, a}) := by
  rw [Ideal.span_insert, isAdic_iff]
  constructor
  · intro n
    apply ((Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ n).toAddSubgroup.isOpen_of_mem_nhds
      (g := 0)
    exact Filter.mem_of_superset (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)
      (Ideal.pow_right_mono le_sup_right n)
  · intro U hU
    obtain ⟨n, _, hn⟩ := ha.hasBasis_nhds_zero.mem_iff.mp hU
    obtain ⟨m, hm⟩ := (hb.eventually_mem (ha.hasBasis_nhds_zero.mem_of_mem (i := n) trivial)).exists
    refine ⟨m + n, Set.Subset.trans ?_ hn⟩
    have hle : (Ideal.span {b} ⊔ Ideal.span {a} : Ideal R) ^ (m + n) ≤
        Ideal.span {a} ^ n := Ideal.sup_pow_add_le_pow_sup_pow.trans
      (sup_le (by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hm) le_rfl)
    exact hle

variable (D)

private theorem residue_char : CharP Fq D.w.p := by
  apply D.v.charP_residueField_adicCompletionIntegers («K» := F) D.w.p
  rw [D.q_spec.2.2, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero (𝓞 F ⧸ D.v.asIdeal) (residueChar D.v)

private theorem fixed_lift (b : Fq) :
    ∃ a : O, a ^ D.q = a ∧ IsLocalRing.residue O a = b := by
  have : CharP Fq D.w.p := residue_char D
  have : CharP (O ⧸ IsLocalRing.maximalIdeal O) D.w.p := residue_char D
  let f := Perfection.lift D.w.p Fq Fq (RingHom.id _)
  let t := Perfection.teichmuller D.w.p (IsLocalRing.maximalIdeal O)
  let _ := Fintype.ofFinite Fq
  have hb : b ^ D.q = b := by
    rw [D.q_spec.2.1, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card b
  refine ⟨t (f b), ?_, Perfection.mk_teichmuller (f b)⟩
  exact (map_pow t (f b) D.q).symm.trans
    (congrArg t ((map_pow f b D.q).symm.trans (congrArg f hb)))

variable {D}

private theorem test_ideal (U : OverV D) [Nontrivial U.test.plus] (t : U.test.plus)
    (ht : Huber.IsPseudoUniformizer (t : U.test.carrier)) :
    ∃ J : Ideal U.test.plus, IsAdic J ∧ CharP (U.test.plus ⧸ J) D.w.p ∧
      t ∈ J ∧ (⟨U.ι D.w.π, U.bounded _⟩ : U.test.plus) ∈ J := by
  let j := U.ι.codRestrict U.test.plus U.bounded
  let J := Ideal.span {j D.w.π, t}
  have hπ : IsTopologicallyNilpotent (D.w.π : V) := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
  have ha : IsAdic J := adic_pair (U.test.plus.isAdic_span_singleton_of_isOpen_of_isBounded
    U.test.isOpen_plus (Huber.IsUniform.isBounded_powerBoundedSubring.subset U.test.le_powerBounded)
    ht t.property) (tendsto_subtype_rng.mpr (hπ.map U.cont))
  have : IsUniformAddGroup U.test.plus := U.test.isUniformAddGroup_plus
  have : IsAdicComplete J U.test.plus := ha.isAdicComplete_iff.mpr
    ⟨U.test.completeSpace_plus, inferInstance⟩
  have hne := (lt_of_le_of_lt (IsAdicComplete.le_jacobson J) (Ring.jacobson_lt_top _)).ne
  have : Nontrivial (U.test.plus ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hm : j D.w.π ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  refine ⟨J, ha, ?_, Ideal.subset_span (Set.mem_insert_of_mem _ rfl), hm⟩
  have hp : (D.w.p : V) ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
      (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
  have hgen : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
  rw [hgen] at hp
  apply (CharP.charP_iff_prime_eq_zero D.w.prime).mpr
  rw [← map_natCast (Ideal.Quotient.mk J), ← map_natCast j]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mem_of_dvd (map_dvd j (Ideal.mem_span_singleton.mp hp)) hm)

private theorem stage_constant {R : Type*} [CommRing R] (π : R) (f : PowerSeries R)
    (i : ℕ) (b : R) :
    towerStage π f i (PowerSeries.C b) = towerStage π f 0 (PowerSeries.C b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := towerStage_succ π f i (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

private theorem root_stage_pow {R : Type*} [CommRing R] (π : R) {p : ℕ} (hp : p ≠ 0) (i : ℕ) :
    towerStage π (PowerSeries.X ^ p) i PowerSeries.X ^ (p ^ i) =
      towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih =>
    have h := towerStage_succ π (PowerSeries.X ^ p) i PowerSeries.X
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp), map_pow] at h
    rw [pow_succ', pow_mul, h, ih]

-- The quotient kills t, so a single stage and a finite truncation suffice.
private theorem residue_tower_ext {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}
    (hp : p ≠ 0) (φ ψ : CompletedTower (0 : R) (PowerSeries.X ^ p) →+* S)
    (hC : ∀ b, φ (towerStage 0 (PowerSeries.X ^ p) 0 (PowerSeries.C b)) =
      ψ (towerStage 0 (PowerSeries.X ^ p) 0 (PowerSeries.C b)))
    (hX : ∀ i, φ (towerStage 0 (PowerSeries.X ^ p) i PowerSeries.X) =
      ψ (towerStage 0 (PowerSeries.X ^ p) i PowerSeries.X))
    (ht : φ (towerStage 0 (PowerSeries.X ^ p) 0 PowerSeries.X) = 0) : φ = ψ := by
  let f : PowerSeries R := PowerSeries.X ^ p
  have hker (ρ : CompletedTower (0 : R) f →+* S) (hz : ρ (towerStage 0 f 0 PowerSeries.X) = 0) :
      towerIdeal 0 f ≤ RingHom.ker ρ := by
    rw [towerIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨by rw [map_zero, map_zero]; exact (RingHom.ker ρ).zero_mem, hz⟩
  apply RingHom.ext
  intro x
  obtain ⟨i, P, hP⟩ := chart_stage_approx 0 f x 1
  rw [pow_one] at hP
  have hψ := (hX 0).symm.trans ht
  have h₁ := RingHom.mem_ker.mp (hker φ ht hP)
  have h₂ := RingHom.mem_ker.mp (hker ψ hψ hP)
  rw [map_sub, sub_eq_zero] at h₁ h₂
  rw [h₁, h₂]
  let σ := towerStage 0 f i
  have hc : (φ.comp σ).comp PowerSeries.C = (ψ.comp σ).comp PowerSeries.C := by
    apply RingHom.ext
    intro b
    simp only [RingHom.comp_apply, σ, stage_constant 0 f i]
    exact hC b
  have hx : (φ.comp σ) PowerSeries.X = (ψ.comp σ) PowerSeries.X := hX i
  have hz : (ψ.comp σ) PowerSeries.X ^ (p ^ i) = 0 := by
    rw [RingHom.comp_apply, ← map_pow, root_stage_pow 0 hp, hψ]
  suffices (φ.comp σ) P = (ψ.comp σ) P from this
  rw [P.eq_X_pow_mul_shift_add_trunc (p ^ i), map_add, map_add, map_mul, map_mul,
    map_pow, map_pow, hx, hz, zero_mul, zero_mul, PowerSeries.ringHom_coe_eq_eval₂,
    PowerSeries.ringHom_coe_eq_eval₂, hc, hx]

variable {A} {U : OverV D}

private def sharpRoots {e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL}
    (x : TiltPoint A e U) (b : OL) : Perfection U.test.plus D.w.p :=
  ⟨fun n ↦ ⟨x.sharp n b, x.bounded n b⟩, fun n ↦ Subtype.ext (x.compatible n b)⟩

private theorem sharp_pow {e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL}
    (x : TiltPoint A e U) (b : OL) (n : ℕ) :
    x.sharp n b ^ (D.w.p ^ n) = x.sharp 0 b :=
  Perfection.coeffMonoidHom_pow_p_pow_self
    (⟨fun i ↦ x.sharp i b, fun i ↦ x.compatible i b⟩ : Perfection U.test.carrier D.w.p) n

private theorem sharp_reduction {e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL}
    (x : TiltPoint A e U) (J : Ideal U.test.plus)
    (ha : IsAdic J) [CharP (U.test.plus ⧸ J) D.w.p] :
    ∃ φ : OL →+* U.test.plus ⧸ J, ∀ b, φ b = Ideal.Quotient.mk J ((sharpRoots x b).val 0) := by
  let f := (x.sharp 0).codRestrict U.test.plus (x.bounded 0)
  let q := Ideal.Quotient.mk J
  refine ⟨{ q.toMonoidHom.comp f with
    map_zero' := (congrArg q (Subtype.ext (x.zero 0) : f 0 = 0)).trans (map_zero q)
    map_add' := ?_ }, fun _ ↦ rfl⟩
  intro a b
  let z (m : ℕ) := ((sharpRoots x a).val m + (sharpRoots x b).val m) ^ (D.w.p ^ m)
  have hz : Filter.Tendsto z Filter.atTop (nhds (f (a + b))) := tendsto_subtype_rng.mpr (by
    have hadd := x.add 0 a b
    simp only [Nat.zero_add] at hadd
    exact hadd)
  have ht := hz.sub_const (f (a + b))
  rw [sub_self] at ht
  have hopen : (J : Set U.test.plus) ∈ nhds 0 := by
    simpa only [pow_one] using ha.hasBasis_nhds_zero.mem_of_mem (i := 1) trivial
  obtain ⟨m, hm⟩ := (ht.eventually_mem hopen).exists
  have he : q (z m) = q (f (a + b)) := Ideal.Quotient.eq.mpr hm
  have hpow (c : OL) : (sharpRoots x c).val m ^ (D.w.p ^ m) = f c :=
    Perfection.coeffMonoidHom_pow_p_pow_self (sharpRoots x c) m
  suffices q (f (a + b)) = q (f a) + q (f b) from this
  rw [← he]
  dsimp only [z]
  rw [map_pow, map_add, add_pow_expChar_pow,
    ← map_pow, ← map_pow, hpow, hpow]

private theorem sharp_eq_of_reduction {e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL}
    (x y : TiltPoint A e U) (J : Ideal U.test.plus)
    [CharP (U.test.plus ⧸ J) D.w.p] [IsAdicComplete J U.test.plus]
    (h : ∀ b, Ideal.Quotient.mk J ((sharpRoots x b).val 0) =
      Ideal.Quotient.mk J ((sharpRoots y b).val 0)) : x = y := by
  have hmod (n : ℕ) (b : OL) : Ideal.Quotient.mk J ((sharpRoots x b).val n) =
      Ideal.Quotient.mk J ((sharpRoots y b).val n) := by
    induction n generalizing b with
    | zero => exact h b
    | succ n ih =>
      obtain ⟨a, rfl⟩ := (powMulEquiv OL D.w.p).surjective b
      have hstep (z : TiltPoint A e U) :
          (sharpRoots z (powMulEquiv OL D.w.p a)).val (n + 1) = (sharpRoots z a).val n :=
        Subtype.ext ((map_pow (z.sharp (n + 1)) a D.w.p).trans (z.compatible n a))
      rw [hstep, hstep, ih]
  have he (b : OL) : sharpRoots x b = sharpRoots y b :=
    (Perfection.quotientMulEquiv D.w.p J).injective (Perfection.ext fun n ↦ hmod n b)
  have hs : x.sharp = y.sharp := funext fun n ↦ MonoidHom.ext fun b ↦
    congrArg (fun r : Perfection U.test.plus D.w.p ↦ (r.val n).val) (he b)
  cases x
  cases y
  cases hs
  rfl

end SharpReduction

/-- The coordinate description determines the Spd L point uniquely. -/
theorem tiltPoint_ext (e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL)
    {U : OverV D} (x y : TiltPoint A e U)
    (h : ∀ n : ℕ, x.sharp n (e (residueStage D PowerSeries.X)) =
      y.sharp n (e (residueStage D PowerSeries.X))) :
    x = y := by
  rcases subsingleton_or_nontrivial U.test.plus with hS | hS
  · have hs : x.sharp = y.sharp := funext fun n ↦ MonoidHom.ext fun b ↦
      congrArg Subtype.val (hS.elim ((sharpRoots x b).val n) ((sharpRoots y b).val n))
    cases x
    cases y
    cases hs
    rfl
  let t := residueStage D PowerSeries.X
  obtain ⟨J, ha, hchar, ht, _⟩ := test_ideal U ((sharpRoots x (e t)).val 0) x.puncture
  have : IsUniformAddGroup U.test.plus := U.test.isUniformAddGroup_plus
  have : IsAdicComplete J U.test.plus := ha.isAdicComplete_iff.mpr
    ⟨U.test.completeSpace_plus, inferInstance⟩
  obtain ⟨φ, hφ⟩ := sharp_reduction x J ha
  obtain ⟨ψ, hψ⟩ := sharp_reduction y J ha
  have same (b : OL) (hb : x.sharp 0 b = y.sharp 0 b) : φ b = ψ b :=
    (hφ b).trans ((congrArg (Ideal.Quotient.mk J) (Subtype.ext hb)).trans (hψ b).symm)
  have he : φ.comp e.toRingHom = ψ.comp e.toRingHom := by
    apply residue_tower_ext D.w.prime.ne_zero
    · intro b
      obtain ⟨a, ha, rfl⟩ := fixed_lift D b
      exact same _ ((x.constants a ha).trans (y.constants a ha).symm)
    · intro i
      let z := e (towerStage (0 : Fq) (PowerSeries.X ^ D.w.p) i PowerSeries.X)
      have hz : z ^ (D.w.p ^ i) = e t := (map_pow e _ _).symm.trans
        (congrArg e (root_stage_pow 0 D.w.prime.ne_zero i))
      have hs (w : TiltPoint A e U) : w.sharp i (e t) = w.sharp 0 z := by
        rw [← hz, map_pow, sharp_pow]
      exact same z ((hs x).symm.trans ((h i).trans (hs y)))
    · exact (hφ (e t)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ht)
  apply sharp_eq_of_reduction x y J
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [← hφ, ← hψ]
  exact RingHom.congr_fun he a

-- Adapt the private root and division constructions of LocalChartTorsion
-- to arbitrary coefficient tests. No Laurent chart or band is required.
section TestRoots

variable {v : ChartPlace H}

private theorem parameter_tower_map_ideal (T : TowerParameter v M) :
    (towerIdeal v.π (PowerSeries.X ^ v.p)).map T.equiv.toRingHom =
      towerIdeal v.π (divisionStep v M) := by
  let b := towerStage v.π (divisionStep v M) 0 (PowerSeries.C v.π)
  let h := towerStage v.π (divisionStep v M) 0 PowerSeries.X
  let t := T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X)
  have hδ : t - h ∈ Ideal.span {b} := T.mod_pi
  rw [towerIdeal, Ideal.map_span, Set.image_pair]
  change Ideal.span {T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C v.π)), t} =
    Ideal.span {b, h}
  rw [T.constants]
  have hb₁ : Ideal.span {b} ≤ Ideal.span {b, h} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hb₂ : Ideal.span {b} ≤ Ideal.span {b, t} :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_add_cancel t h ▸ (Ideal.span {b, h}).add_mem (hb₁ hδ)
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    exact sub_sub_cancel t h ▸ (Ideal.span {b, t}).sub_mem
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) (hb₂ hδ)

private theorem extend_root_stages {R₀ R : Type u} [CommRing R₀] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [IsLinearTopology R R]
    (π : R₀) {p : ℕ} (hp : p ≠ 0) (E₀ : ℕ → PowerSeries R₀ →+* R)
    (hc : ∀ n b, E₀ n (PowerSeries.C b) = E₀ 0 (PowerSeries.C b))
    (ht : ∀ i, E₀ (i + 1) PowerSeries.X ^ p = E₀ i PowerSeries.X)
    (hn : ∀ i, IsTopologicallyNilpotent (E₀ i PowerSeries.X))
    (J : Ideal R) [IsAdicComplete J R] (hJ : IsAdic J)
    (ha : E₀ 0 (PowerSeries.C π) ∈ J) (hb : E₀ 0 PowerSeries.X ∈ J) :
    ∃ φ : CompletedTower π (PowerSeries.X ^ p) →+* R,
      (∀ i P, φ (towerStage π (PowerSeries.X ^ p) i P) = E₀ i P) ∧
      ∀ U ∈ nhds (0 : R), ∃ n : ℕ, ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U := by
  let f : PowerSeries R₀ := PowerSeries.X ^ p
  have hf : f.constantCoeff = 0 := by rw [show f = PowerSeries.X ^ p from rfl, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hp]
  let L := (PowerSeries.substAlgHom (R := R₀) (PowerSeries.HasSubst.X_pow (R := R₀) hp)).toRingHom
  have hL (P) : L P = P.subst f := congrFun (PowerSeries.coe_substAlgHom (R := R₀)
    (PowerSeries.HasSubst.X_pow hp)) P
  -- Every stage is used. The extension property needs no extra power condition,
  -- so we take the auxiliary exponent of the chain to be one.
  have C := chart_chain π 1 0 f L L hL (fun _ ↦ rfl)
    (fun b ↦ by rw [hL, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hL, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ ⟨L P, by rw [pow_one, sub_self]; exact dvd_zero _⟩)
  have step (i : ℕ) (P : PowerSeries R₀) : E₀ (i + 1) (L P) = E₀ i P := by
    rw [hL]
    exact chart_eval_compatible hf (fun b ↦ (hc (i + 1) b).trans (hc i b).symm)
      ((map_pow (E₀ (i + 1)) _ p).trans (ht i)) (hn i) P
  obtain ⟨φ, hφ, he⟩ := C.extend J E₀ step ha hb
  refine ⟨φ, fun i P ↦ by simpa only [Nat.zero_add, mul_one] using he i P, fun U hU ↦ ?_⟩
  obtain ⟨n, _, hn'⟩ := hJ.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨n, fun x hx ↦ hn' (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) n ?_)⟩
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hx

private theorem root_evaluation (S : UniformTateTest (𝓞 H))
    (j : v.w.adicCompletionIntegers H →+* S.plus) (hj : IsTopologicallyNilpotent (j v.π))
    (t : ℕ → S.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ φ : CompletedTower v.π (PowerSeries.X ^ v.p) →+* S.plus,
      (∀ b, φ (towerStage v.π (PowerSeries.X ^ v.p) 0 (PowerSeries.C b)) = j b) ∧
      (∀ i, (φ (towerStage v.π (PowerSeries.X ^ v.p) i PowerSeries.X)).val = t i) ∧
      ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
        ∀ x ∈ towerIdeal v.π (PowerSeries.X ^ v.p) ^ n, φ x ∈ U := by
  choose E₀ hX hC _ using fun n ↦ chart_eval_series_plus S j (hn n)
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have he (n) : IsTopologicallyNilpotent (E₀ n PowerSeries.X) := by
    have eq : E₀ n PowerSeries.X = ⟨t n, S.mem_plus_of_isTopologicallyNilpotent (hn n)⟩ :=
      Subtype.ext (hX n)
    rw [eq]
    exact S.isTopologicallyNilpotent_plus (hn n)
  let J := Ideal.span {j v.π, E₀ 0 PowerSeries.X}
  have ha : IsAdic J := by
    have hu' : IsUnit (E₀ 0 PowerSeries.X).val := by rw [hX]; exact hu
    exact adic_pair (S.plus.isAdic_span_singleton_of_isOpen_of_isBounded S.isOpen_plus
      (Huber.IsUniform.isBounded_powerBoundedSubring.subset S.le_powerBounded)
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu', tendsto_subtype_rng.mp (he 0)⟩)
      (E₀ 0 PowerSeries.X).property) hj
  have : IsAdicComplete J S.plus := ha.isAdicComplete_iff.mpr ⟨S.completeSpace_plus, inferInstance⟩
  obtain ⟨φ, hφ, hc⟩ := extend_root_stages v.π v.prime.ne_zero E₀
    (fun n b ↦ (hC n b).trans (hC 0 b).symm)
    (fun i ↦ Subtype.ext (by rw [Subring.coe_pow, hX, hX, ht])) he J ha
    (by rw [hC]; exact Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  exact ⟨φ, fun b ↦ (hφ 0 _).trans (hC 0 b),
    fun i ↦ (congrArg Subtype.val (hφ i _)).trans (hX i), hc⟩

section DivisionEvaluation

-- At n = p^i m, invert the action of the prime-to-p part m on coordinate i.
private theorem complete_coordinates {E₀ : Type*} {p : ℕ} (hp : p.Prime) (d : ℕ → E₀ → E₀)
    (h1 : ∀ x, d 1 x = x) (hm : ∀ n m x, d (n * m) x = d n (d m x))
    (hb : ∀ m : ℕ+, Nat.Coprime m p → Function.Bijective (d m))
    (x : ℕ → E₀) (hx : ∀ i, d p (x (i + 1)) = x i) :
    ∃ y : ℕ+ → E₀, (∀ n m : ℕ+, y n = d m (y (n * m))) ∧
      ∀ i, y ⟨p ^ i, pow_pos hp.pos i⟩ = x i := by
  have step (i r₀ : ℕ) : d (p ^ r₀) (x (i + r₀)) = x i := by
    induction r₀ with
    | zero => rw [pow_zero, add_zero, h1]
    | succ r₀ ih => rw [pow_succ, hm, ← add_assoc, hx, ih]
  have h (n : ℕ+) : Function.Bijective (d (ordCompl[p] n.val)) :=
    hb ⟨_, Nat.ordCompl_pos p n.pos.ne'⟩ (Nat.coprime_ordCompl hp n.pos.ne').symm
  choose y hy using fun n : ℕ+ ↦ (h n).surjective (x (n.val.factorization p))
  refine ⟨y, fun n m ↦ (h n).injective ?_, fun i ↦ ?_⟩
  · have he : ordCompl[p] n.val * m.val = p ^ (m.val.factorization p) *
        (ordCompl[p] (n * m).val) := by
      rw [PNat.mul_coe, Nat.ordCompl_mul, mul_left_comm, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hy, ← hm, he, hm, hy, PNat.mul_coe, Nat.factorization_mul n.pos.ne' m.pos.ne',
      Finsupp.add_apply, step]
  · have hpow : d (ordCompl[p] (p ^ i)) (y ⟨p ^ i, pow_pos hp.pos i⟩) =
        x ((p ^ i).factorization p) := hy ⟨p ^ i, pow_pos hp.pos i⟩
    rwa [Nat.ordCompl_self_pow hp, Nat.factorization_pow_self hp, h1] at hpow

variable (S : UniformTateTest (𝓞 H))

private def localAction (M : IntegralModel c) (m : ℕ)
    (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    {y : S.carrier // IsTopologicallyNilpotent y} :=
  ⟨S.evalFormalEndo (M.action.act (m : 𝓞 F)) x.val x.property,
    S.evalFormalEndo_isTopologicallyNilpotent _ _ _⟩

private theorem apply_localAction (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (E₀ : PowerSeries (v.w.adicCompletionIntegers H) →+* S.plus)
    (hC : ∀ b, E₀ (PowerSeries.C b) = j b)
    (hX : IsTopologicallyNilpotent (E₀ PowerSeries.X)) (m : ℕ) :
    (localAction S M m ⟨(E₀ PowerSeries.X).val, tendsto_subtype_rng.mp hX⟩).val =
      (E₀ (localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val := by
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have hn : IsTopologicallyNilpotent (E₀ PowerSeries.X).val := tendsto_subtype_rng.mp hX
  obtain ⟨G, hg, hc, hsum⟩ := chart_eval_series_plus S j hn
  have he : G = E₀ := chart_series_hom_ext_plus
    (RingHom.ext fun b ↦ (hc b).trans (hC b).symm) (Subtype.ext hg) hX
  subst G
  let e := M.action.act (m : 𝓞 F)
  have hs := hsum (localDiscMap v.w e.toPowerSeries)
  simp only [localDiscMap, PowerSeries.coeff_map, hj] at hs
  exact (S.hasSum_evalFormalEndo e _ hn).unique hs

private theorem localAction_evaluation (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (x : {y : S.carrier // IsTopologicallyNilpotent y}) :
    ∃ E₀ : PowerSeries (v.w.adicCompletionIntegers H) →+* S.plus, (∀ b, E₀ (PowerSeries.C b) = j b) ∧
      (E₀ PowerSeries.X).val = x.val ∧
      (E₀ (localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries)).val =
        (localAction S M m x).val := by
  obtain ⟨E₀, hx, hc, _⟩ := chart_eval_series_plus S j x.property
  have hn : IsTopologicallyNilpotent (E₀ PowerSeries.X) := by
    rw [show E₀ PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
      from Subtype.ext hx]
    exact S.isTopologicallyNilpotent_plus x.property
  refine ⟨E₀, hc, hx, (apply_localAction S M j hj E₀ hc hn m).symm.trans ?_⟩
  exact congrArg (fun z ↦ (localAction S M m z).val) (Subtype.ext hx)

private theorem inverse_substitution_dvd {R₀ : Type*} [CommRing R₀] {P : PowerSeries R₀}
    (hP : P.constantCoeff = 0) (e : PowerSeries R₀ ≃+* PowerSeries R₀)
    (hsub : ∀ Q, e Q = Q.subst P) : PowerSeries.X ∣ e.symm PowerSeries.X := by
  apply PowerSeries.X_dvd_iff.mpr
  have h := e.apply_symm_apply PowerSeries.X
  rw [hsub] at h
  simpa only [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hP,
    Algebra.algebraMap_self_apply, PowerSeries.constantCoeff_X] using
      congrArg PowerSeries.constantCoeff h

private theorem primeToP_equiv (M : IntegralModel c)
    (m : ℕ+) (hm : Nat.Coprime m v.p) :
    ∃ e : PowerSeries (v.w.adicCompletionIntegers H) ≃+* PowerSeries (v.w.adicCompletionIntegers H),
      (∀ b, e (PowerSeries.C b) = PowerSeries.C b) ∧
      e PowerSeries.X = localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries ∧
      PowerSeries.X ∣ e.symm PowerSeries.X := by
  let P := localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries
  have hP : P.constantCoeff = 0 := by
    dsimp only [P]
    rw [localDiscMap, PowerSeries.constantCoeff_map,
      (M.action.act _).zero_constantCoeff, map_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  let e := RingEquiv.ofBijective (PowerSeries.substAlgHom (R := (v.w.adicCompletionIntegers H)) hs)
    (show Function.Bijective ⇑(PowerSeries.substAlgHom (R := (v.w.adicCompletionIntegers H)) hs) by
      rw [PowerSeries.coe_substAlgHom]; exact primeToP_substitution v M m hm)
  have hsub (Q) : e Q = Q.subst P :=
    congrFun (PowerSeries.coe_substAlgHom (R := (v.w.adicCompletionIntegers H)) hs) Q
  have hC (b) : e (PowerSeries.C b) = PowerSeries.C b := by rw [hsub, PowerSeries.subst_C]; rfl
  have hX : e PowerSeries.X = P := by rw [hsub, PowerSeries.subst_X hs]
  exact ⟨e, hC, hX, inverse_substitution_dvd hP e hsub⟩

private theorem localAction_bijective (M : IntegralModel c)
    (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (m : ℕ+) (hm : Nat.Coprime m v.p) : Function.Bijective (localAction S M m) := by
  let P := localDiscMap v.w (M.action.act (m : 𝓞 F)).toPowerSeries
  obtain ⟨e, hC, hX, hd⟩ := primeToP_equiv (v := v) M m hm
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  have eval := localAction_evaluation S M j hj m
  constructor
  · intro x y hxy
    obtain ⟨E₀, hc, hx, he⟩ := eval x
    obtain ⟨G, hc', hy, hg⟩ := eval y
    have hnil : IsTopologicallyNilpotent (G P) := by
      rw [show G P = ⟨_, S.mem_plus_of_isTopologicallyNilpotent (localAction S M m y).property⟩
        from Subtype.ext hg]
      exact S.isTopologicallyNilpotent_plus (localAction S M m y).property
    have heq : E₀.comp e.toRingHom = G.comp e.toRingHom := by
      apply chart_series_hom_ext_plus
      · exact RingHom.ext fun b ↦ by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hC, hc, hc']
      · exact Subtype.ext (by
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX, he, hg, hxy])
      · simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hX] using hnil
    have hx' : E₀ = G := RingHom.ext fun Q ↦ by
      obtain ⟨R, rfl⟩ := e.surjective Q
      exact RingHom.congr_fun heq R
    exact Subtype.ext (hx.symm.trans ((congrArg (fun φ ↦ (φ PowerSeries.X).val) hx').trans hy))
  · intro x
    obtain ⟨E₀, hc, hx, _⟩ := eval x
    let G := E₀.comp e.symm.toRingHom
    have hc' (b) : G (PowerSeries.C b) = j b := by
      exact (congrArg E₀ (e.symm_apply_eq.mpr (hC b).symm)).trans (hc b)
    have hn : IsTopologicallyNilpotent (G PowerSeries.X) := by
      have he : IsTopologicallyNilpotent (E₀ PowerSeries.X) := by
        rw [show E₀ PowerSeries.X = ⟨x.val, S.mem_plus_of_isTopologicallyNilpotent x.property⟩
          from Subtype.ext hx]
        exact S.isTopologicallyNilpotent_plus x.property
      obtain ⟨Q, hQ⟩ := hd
      rw [show G PowerSeries.X = E₀ (e.symm PowerSeries.X) from rfl, hQ, map_mul]
      exact he.mul_right _
    refine ⟨⟨_, tendsto_subtype_rng.mp hn⟩,
      Subtype.ext ((apply_localAction S M j hj G hc' hn m).trans ?_)⟩
    exact (congrArg (fun Q ↦ (E₀ Q).val) (e.symm_apply_eq.mpr hX.symm)).trans hx

end DivisionEvaluation

-- A maximal ideal containing all division coordinates would contain the entire
-- augmentation ideal under evaluation, including the unit t.
private theorem coords_punctured (T : TowerParameter v M) (S : UniformTateTest (𝓞 H))
    (φ : CompletedTower v.π (divisionStep v M) →+* S.plus)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U)
    (hu : IsUnit (φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))).val)
    (y : ℕ+ → S.carrier)
    (hy : ∀ i, y ⟨v.p ^ i, pow_pos v.prime.pos i⟩ =
      (φ (towerStage v.π (divisionStep v M) i PowerSeries.X)).val) :
    Ideal.span (Set.range y) = ⊤ := by
  let f := divisionStep v M
  by_contra h
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ h
  let := hJ
  have hcl := Ideal.isClosed_of_isMaximal_of_isOpen_isUnit (chart_unit_open S) J
  have hi (i) : (φ (towerStage v.π f i PowerSeries.X)).val ∈ J :=
    hle (Ideal.subset_span ⟨_, hy i⟩)
  have hcont (U) (hU : U ∈ nhds (0 : S.carrier)) :=
    hφ _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)
  have ht := chart_aug_mem_closed v.π f T.aug T.aug_division (S.plus.subtype.comp φ)
    hcont J hcl hi (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))
    (by rw [T.aug_roots, PowerSeries.constantCoeff_X])
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ ht hu)

private theorem division_coordinates (T : TowerParameter v M)
    (S : UniformTateTest (𝓞 H)) (j : v.w.adicCompletionIntegers H →+* S.plus)
    (hj : ∀ b, (j (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).val = S.algebraMapB b)
    (φ : CompletedTower v.π (divisionStep v M) →+* S.plus)
    (hc : ∀ b, φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = j b)
    (hφ : ∀ U ∈ nhds (0 : S.plus), ∃ n : ℕ,
      ∀ x ∈ towerIdeal v.π (divisionStep v M) ^ n, φ x ∈ U)
    (hu : IsUnit (φ (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) 0 PowerSeries.X))).val) :
    ∃ pt : PuncturedTowerPoint M.action S, ∀ i,
      (φ (towerStage v.π (divisionStep v M) i PowerSeries.X)).val =
        pt.coord ⟨v.p ^ i, pow_pos v.prime.pos i⟩ := by
  let f := divisionStep v M
  let E₀ (i) := φ.comp (towerStage v.π f i)
  have hC (i b) : E₀ i (PowerSeries.C b) = j b :=
    (congrArg φ (stage_constant v.π f i b)).trans (hc b)
  have hn (i) : IsTopologicallyNilpotent (E₀ i PowerSeries.X) := by
    obtain ⟨m, hm⟩ := chart_stage_radical v M i
    apply (isTopologicallyNilpotent_pow_iff (Nat.succ_ne_zero m)).mp
    dsimp only [E₀, RingHom.comp_apply]
    rw [← map_pow]
    apply chart_mem_ideal_nilpotent_eval _ _ hφ
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ hm
  let x := fun i ↦ (⟨(E₀ i PowerSeries.X).val, tendsto_subtype_rng.mp (hn i)⟩ :
    {y : S.carrier // IsTopologicallyNilpotent y})
  have step (i) : localAction S M v.p (x (i + 1)) = x i := by
    have h := towerStage_succ v.π f i PowerSeries.X
    have hf : f.constantCoeff = 0 := by
      dsimp only [f, divisionStep, localDiscMap]
      rw [PowerSeries.constantCoeff_map, (M.action.act _).zero_constantCoeff, map_zero]
    rw [PowerSeries.subst_X (.of_constantCoeff_zero' hf)] at h
    exact Subtype.ext ((apply_localAction S M j hj _ (hC _) (hn (i + 1)) v.p).trans
      (congrArg (fun z ↦ (φ z).val) h))
  have h1 (y) : localAction S M 1 y = y := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_one, M.action.act_one, S.evalFormalEndo_id]
  have hmul (n m y) : localAction S M (n * m) y = localAction S M n (localAction S M m y) := by
    apply Subtype.ext
    dsimp only [localAction]
    rw [Nat.cast_mul, M.action.act_mul, S.evalFormalEndo_comp]
  obtain ⟨y, hy, hy'⟩ := complete_coordinates v.prime _ h1 hmul
    (localAction_bijective S M j hj) x step
  refine ⟨⟨fun n ↦ (y n).val, fun n ↦ (y n).property,
    fun n m ↦ congrArg Subtype.val (hy n m), ?_⟩, fun i ↦ congrArg Subtype.val (hy' i).symm⟩
  exact coords_punctured T S φ hφ hu _ (fun i ↦ congrArg Subtype.val (hy' i))

private theorem division_of_roots (T : TowerParameter v M) (S : UniformTateTest (𝓞 H))
    (f : v.w.adicCompletionIntegers H →+* S.carrier) (hf : Continuous f)
    (hp : ∀ b, f b ∈ S.plus)
    (hc : f.comp (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H)) = S.algebraMapB)
    (t : ℕ → S.carrier) (hu : IsUnit (t 0)) (hn : ∀ n, IsTopologicallyNilpotent (t n))
    (ht : ∀ n, t (n + 1) ^ v.p = t n) :
    ∃ pt : PuncturedTowerPoint M.action S,
      ∀ n, T.root ⟨⟨S, pt⟩, f, hf, hp, hc⟩ n = t n := by
  let j := f.codRestrict S.plus hp
  have hπ : IsTopologicallyNilpotent v.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le)
  obtain ⟨ψ, hC, hX, hψ⟩ := root_evaluation (v := v) S j
    (S.isTopologicallyNilpotent_plus (hπ.map hf)) t hu hn ht
  let φ := ψ.comp T.equiv.symm.toRingHom
  have he (a) : φ (T.equiv a) = ψ a := congrArg ψ (T.equiv.symm_apply_apply a)
  have hconst (b) : φ (towerStage v.π (divisionStep v M) 0 (PowerSeries.C b)) = j b := by
    rw [← T.constants, he, hC]
  have hmap : (towerIdeal v.π (divisionStep v M)).map T.equiv.symm.toRingHom ≤
      towerIdeal v.π (PowerSeries.X ^ v.p) := by
    rw [← parameter_tower_map_ideal T, Ideal.map_map]
    exact le_of_eq (by rw [show T.equiv.symm.toRingHom.comp T.equiv.toRingHom = RingHom.id _
      from RingHom.ext T.equiv.symm_apply_apply, Ideal.map_id])
  have hcont := chart_continuous_comp _ _ _ _ hmap hψ
  obtain ⟨pt, hpt⟩ := division_coordinates T S j (fun b ↦ RingHom.congr_fun hc b)
    φ hconst hcont (by rw [he, hX]; exact hu)
  let W : IntegralLocalTest M v.w := ⟨⟨S, pt⟩, f, hf, hp, hc⟩
  have hφ : IsTowerEvaluation v W (S.plus.subtype.comp φ) := by
    refine ⟨fun b ↦ congrArg Subtype.val (hconst b), hpt, fun U hU ↦ ?_⟩
    exact hcont _ (continuous_subtypeVal.continuousAt (x := (0 : S.plus)) |>.preimage_mem_nhds hU)
  have eq := (existsUnique_towerEvaluation v W).unique
    (existsUnique_towerEvaluation v W).exists.choose_spec hφ
  refine ⟨pt, fun n ↦ (RingHom.congr_fun eq
    (T.equiv (towerStage v.π (PowerSeries.X ^ v.p) n PowerSeries.X))).trans ?_⟩
  exact (congrArg Subtype.val (he _)).trans (hX n)

section RootUniqueness

open scoped PowerSeries.WithPiTopology

private theorem eq_of_adic_approximations {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (I : Ideal R)
    {f g : R →+* S}
    (hf : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, f x ∈ U)
    (hg : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, g x ∈ U)
    {x : R} (a : ℕ → R) (ha : ∀ n : ℕ, x - a n ∈ I ^ n) (he : ∀ n, f (a n) = g (a n)) :
    f x = g x := by
  have limit_of_approximation (φ : R →+* S)
      (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ I ^ n, φ x ∈ U) :
      Filter.Tendsto (fun n ↦ φ (a n)) Filter.atTop (nhds (φ x)) := by
    have ht : Filter.Tendsto (fun n ↦ φ (x - a n)) Filter.atTop (nhds 0) := by
      intro U hU
      obtain ⟨r₀, hk⟩ := hφ U hU
      exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop r₀).mono fun n hn ↦
        hk _ (Ideal.pow_le_pow_right hn (ha n)))
    simpa only [map_sub, sub_sub_cancel, sub_zero] using ht.const_sub (φ x)
  exact tendsto_nhds_unique (limit_of_approximation f hf)
    ((limit_of_approximation g hg).congr fun n ↦ (he n).symm)

-- Compare truncations within each stage, then approximate in the completed tower.
private theorem root_tower_ext {R₀ S : Type*} [CommRing R₀] [CommRing S] (π : R₀)
    [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] {p : ℕ} (hp : p ≠ 0)
    {φ ψ : CompletedTower π (PowerSeries.X ^ p) →+* S}
    (hφ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, φ x ∈ U)
    (hψ : ∀ U ∈ nhds (0 : S), ∃ n : ℕ,
      ∀ x ∈ towerIdeal π (PowerSeries.X ^ p) ^ n, ψ x ∈ U)
    (hC : ∀ b, φ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)) =
      ψ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)))
    (hX : ∀ n, φ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X) =
      ψ (towerStage π (PowerSeries.X ^ p) n PowerSeries.X)) :
    φ = ψ := by
  let f : PowerSeries R₀ := PowerSeries.X ^ p
  let J := towerIdeal π f
  have hstage (n : ℕ) (P : PowerSeries R₀) : φ (towerStage π f n P) = ψ (towerStage π f n P) := by
    let σ := towerStage π f n
    let a (r₀ : ℕ) := σ (↑(PowerSeries.trunc (p ^ n * r₀) P))
    have hmem (r₀ : ℕ) : σ P - a r₀ ∈ J ^ r₀ := by
      have hdiv : PowerSeries.X ^ (p ^ n * r₀) ∣
          P - (↑(PowerSeries.trunc (p ^ n * r₀) P) : PowerSeries R₀) := by
        apply PowerSeries.X_pow_dvd_iff.mpr
        intro i hi
        rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]
      have hh := map_dvd σ hdiv
      rw [map_sub, map_pow, pow_mul, root_stage_pow π hp n] at hh
      exact (J ^ r₀).mem_of_dvd hh
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) _)
    apply eq_of_adic_approximations J hφ hψ a hmem
    intro r₀
    let Pₖ := PowerSeries.trunc (p ^ n * r₀) P
    have hφC : (φ.comp σ).comp PowerSeries.C = (ψ.comp σ).comp PowerSeries.C :=
      RingHom.ext fun b ↦ by
        simp only [RingHom.comp_apply, σ, stage_constant π f n]
        exact hC b
    have ht : (φ.comp σ) PowerSeries.X = (ψ.comp σ) PowerSeries.X := hX n
    change (φ.comp σ) (Pₖ : PowerSeries R₀) = (ψ.comp σ) (Pₖ : PowerSeries R₀)
    simp only [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, hφC, ht]
  apply RingHom.ext
  intro x
  choose i P hP using chart_stage_approx π f x
  exact eq_of_adic_approximations J hφ hψ (fun n ↦ towerStage π f (i n) (P n)) hP
    (fun n ↦ hstage _ _)

private theorem primeToP_eval_injective (W : IntegralLocalTest M v.w)
    (m : ℕ+) (hm : Nat.Coprime m v.p) {a b : W.test.carrier}
    (ha : IsTopologicallyNilpotent a) (hb : IsTopologicallyNilpotent b)
    (h : W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) a ha =
      W.test.evalFormalEndo (M.action.act (m : 𝓞 F)) b hb) : a = b := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  have hbij := localAction_bijective (v := v) W.test M j
    (fun b ↦ RingHom.congr_fun W.commutes b) m hm
  have he : localAction W.test M m ⟨a, ha⟩ = localAction W.test M m ⟨b, hb⟩ := Subtype.ext h
  exact congrArg Subtype.val (hbij.injective he)

private theorem point_of_roots_injective (T : TowerParameter D.w M) (U : OverV D)
    (x y : PuncturedTowerPoint M.action U.test)
    (h : ∀ n, T.root (U.point x) n = T.root (U.point y) n) : x = y := by
  let W := U.point x
  let Z := U.point y
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  let ψ := (existsUnique_towerEvaluation D.w Z).exists.choose
  have hφ : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  have hψ : IsTowerEvaluation D.w Z ψ := (existsUnique_towerEvaluation D.w Z).exists.choose_spec
  have hm := (parameter_tower_map_ideal T).le
  have he : φ.comp T.equiv.toRingHom = ψ.comp T.equiv.toRingHom := by
    apply root_tower_ext D.w.π D.w.prime.ne_zero
      (chart_continuous_comp _ _ _ _ hm hφ.continuous)
      (chart_continuous_comp _ _ _ _ hm hψ.continuous)
    · intro b
      exact ((congrArg φ (T.constants b)).trans (hφ.constants b)).trans
        ((congrArg ψ (T.constants b)).trans (hψ.constants b)).symm
    · exact h
  have hp (i : ℕ) : x.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩ =
      y.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩ := by
    obtain ⟨a, ha⟩ := T.equiv.surjective (towerStage D.w.π (divisionStep D.w M) i PowerSeries.X)
    exact ((congrArg φ ha).trans (hφ.coord i)).symm.trans
      ((RingHom.congr_fun he a).trans ((congrArg ψ ha).trans (hψ.coord i)))
  refine PuncturedTowerPoint.ext (funext fun n ↦ ?_)
  obtain ⟨r₀, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.pos.ne' D.w.p D.w.prime.ne_one
  let q : ℕ+ := ⟨D.w.p ^ r₀, pow_pos D.w.prime.pos r₀⟩
  let m' : ℕ+ := ⟨m, Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hn
    exact n.pos.ne' hn)⟩
  have hqm : q * m' = n := Subtype.ext hn.symm
  apply primeToP_eval_injective Z m' (D.w.prime.coprime_iff_not_dvd.mpr hm).symm
    (W.pt.isTopologicallyNilpotent n) (Z.pt.isTopologicallyNilpotent n)
  have hW := W.pt.compat q m'
  have hY := Z.pt.compat q m'
  rw [hqm] at hW hY
  exact hW.symm.trans ((hp r₀).trans hY)

end RootUniqueness

end TestRoots

section SharpConstruction

open Filter

private theorem nilpotent_evaluation {B S : Type u} [CommRing B] [CommRing S] {p : ℕ}
    (hp : p ≠ 0) (j : B →+* S) (r : Perfection S p) (hr : r.val 0 = 0) :
    ∃ φ : CompletedTower (0 : B) (PowerSeries.X ^ p) →+* S,
      (∀ b, φ (towerStage 0 (PowerSeries.X ^ p) 0 (PowerSeries.C b)) = j b) ∧
      ∀ i, φ (towerStage 0 (PowerSeries.X ^ p) i PowerSeries.X) = r.val i := by
  let _ : UniformSpace B := ⊥
  let _ : UniformSpace S := ⊥
  have : DiscreteUniformity B := ⟨rfl⟩
  have : DiscreteUniformity S := ⟨rfl⟩
  have hn (i : ℕ) : IsTopologicallyNilpotent (r.val i) :=
    IsNilpotent.isTopologicallyNilpotent ⟨p ^ i,
      (Perfection.coeffMonoidHom_pow_p_pow_self r i).trans hr⟩
  have hj : Continuous j := continuous_of_discreteTopology
  let G (i : ℕ) := PowerSeries.eval₂Hom hj (hn i)
  have hx (i) : G i PowerSeries.X = r.val i :=
    (congrFun (PowerSeries.coe_eval₂Hom hj (hn i)) _).trans (PowerSeries.eval₂_X _ _)
  have hc (i b) : G i (PowerSeries.C b) = j b :=
    (congrFun (PowerSeries.coe_eval₂Hom hj (hn i)) _).trans (PowerSeries.eval₂_C _ _ _)
  have ha : IsAdic (⊥ : Ideal S) := by
    rw [isAdic_iff]
    refine ⟨fun _ ↦ isOpen_discrete _, fun s hs ↦ ⟨1, ?_⟩⟩
    rw [pow_one]
    intro a ha
    exact (Ideal.mem_bot.mp ha).symm ▸ mem_of_mem_nhds hs
  obtain ⟨φ, hφ, _⟩ := extend_root_stages 0 hp G
    (fun n b ↦ (hc n b).trans (hc 0 b).symm)
    (fun i ↦ by rw [hx, hx]; exact r.property i)
    (fun i ↦ by rw [hx]; exact hn i) ⊥ ha
    (by rw [map_zero, map_zero]; exact Ideal.zero_mem _)
    (by rw [hx, hr]; exact Ideal.zero_mem _)
  exact ⟨φ, fun b ↦ (hφ 0 _).trans (hc 0 b), fun i ↦ (hφ i _).trans (hx i)⟩

variable {B S : Type u} [CommRing B] [CommRing S] {p : ℕ} [Fact p.Prime]
  [CharP B p] [PerfectRing B p]

-- A residue evaluation determines the full multiplicative sequence.
private theorem lift_sharp (J : Ideal S) [IsAdicComplete J S] [CharP (S ⧸ J) p]
    (φ : B →+* S ⧸ J) :
    ∃ s : B →* Perfection S p, s 0 = ⟨fun _ ↦ 0, fun _ ↦ zero_pow (Fact.out : p.Prime).ne_zero⟩ ∧
      (∀ b, Ideal.Quotient.mk J ((s b).val 0) = φ b) ∧
      ∀ n a b, Ideal.Quotient.mk J ((s (a + b)).val n) =
        Ideal.Quotient.mk J ((s a).val n + (s b).val n) := by
  let f := Perfection.lift p B (S ⧸ J) φ
  let e := Perfection.quotientMulEquiv p J
  let s := e.symm.toMonoidHom.comp f.toMonoidHom
  have he (b : B) : e (s b) = f b := e.apply_symm_apply _
  have hc (b : B) (n : ℕ) : Ideal.Quotient.mk J ((s b).val n) =
      Perfection.coeff _ p n (f b) := congrArg (Perfection.coeff _ p n) (he b)
  refine ⟨s, e.injective ?_, fun b ↦ hc b 0, fun n a b ↦ ?_⟩
  · rw [he, map_zero]
    apply Perfection.ext
    intro n
    rw [map_zero]
    exact (map_zero (Ideal.Quotient.mk J)).symm
  · rw [hc, map_add, map_add, map_add, hc, hc]

private theorem sharp_limit [TopologicalSpace S] [IsTopologicalRing S]
    (J : Ideal S) [CharP (S ⧸ J) p] (ha : IsAdic J)
    (s : B →* Perfection S p)
    (hs : ∀ n a b, Ideal.Quotient.mk J ((s (a + b)).val n) =
        Ideal.Quotient.mk J ((s a).val n + (s b).val n)) (n : ℕ) (a b : B) :
    Tendsto (fun m : ℕ ↦ ((s a).val (n + m) + (s b).val (n + m)) ^ (p ^ m))
      atTop (nhds ((s (a + b)).val n)) := by
  let z (m : ℕ) := ((s a).val (n + m) + (s b).val (n + m)) ^ (p ^ m)
  have h : Tendsto (fun m ↦ (s (a + b)).val n - z m) atTop (nhds 0) := by
    rw [ha.hasBasis_nhds_zero.tendsto_right_iff]
    intro i _
    filter_upwards [eventually_ge_atTop i] with m hm
    have he := (SModEq.idealQuotientMk.mpr (hs (n + m) a b)).pow_pow_add_one
      (J.natCast_mem_of_charP_quotient p) m
    have hx : (s (a + b)).val (n + m) ^ (p ^ m) = (s (a + b)).val n :=
      Perfection.coeffMonoidHom_pow_p_pow' _ n m
    rw [hx] at he
    exact Ideal.pow_le_pow_right (hm.trans (Nat.le_succ m)) (SModEq.sub_mem.mp he)
  simpa only [sub_sub_cancel, sub_zero, z] using h.const_sub ((s (a + b)).val n)

private theorem sharp_fixed (J : Ideal S) [IsAdicComplete J S] {q : ℕ} (hq : (q : S) ∈ J)
    {x y : S} (hx : x ^ q = x) (hy : y ^ q = y)
    (he : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y) : x = y := by
  have h (a : S) (ha : a ^ q = a) (n : ℕ) : a ^ (q ^ n) = a := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ, pow_mul, ih, ha]
  refine congrFun (IsHausdorff.funext' J (f := fun _ : Unit ↦ x) (g := fun _ ↦ y) ?_) ()
  intro n _
  have hm := (SModEq.idealQuotientMk.mpr he).pow_pow_add_one hq n
  rw [h x hx, h y hy] at hm
  exact SModEq.idealQuotientMk.mp (hm.mono (Ideal.pow_le_pow_right (Nat.le_succ n)))

private theorem sharp_on_roots (J : Ideal S) [IsAdicComplete J S] [CharP (S ⧸ J) p]
    (s : B →* Perfection S p) (b : Perfection B p) (r : Perfection S p)
    (h : ∀ i, Ideal.Quotient.mk J ((s (b.val i)).val 0) = Ideal.Quotient.mk J (r.val i)) :
    s (b.val 0) = r := by
  apply (Perfection.quotientMulEquiv p J).injective
  apply Perfection.ext
  intro i
  have he : b.val i ^ (p ^ i) = b.val 0 := Perfection.coeffMonoidHom_pow_p_pow_self b i
  rw [Perfection.coeff_quotientMulEquiv, Perfection.coeff_quotientMulEquiv, ← he,
    map_pow, map_pow, Perfection.coeffMonoidHom_pow_p_pow_self]
  exact h i

end SharpConstruction

section TiltEvaluation

private theorem residue_constants (U : OverV D) (J : Ideal U.test.plus)
    (hπ : (⟨U.ι D.w.π, U.bounded _⟩ : U.test.plus) ∈ J) :
    let j := (U.ι.codRestrict U.test.plus U.bounded).comp D.loc.intMap
    ∃ ι : Fq →+* U.test.plus ⧸ J,
      ∀ b, ι (IsLocalRing.residue O b) = Ideal.Quotient.mk J (j b) := by
  intro j
  have h : j D.π ∈ J := by
    dsimp only [j, RingHom.comp_apply]
    rw [D.common]
    exact hπ
  let f := (Ideal.Quotient.mk J).comp j
  have hz (b) (hb : b ∈ IsLocalRing.maximalIdeal O) : f b = 0 := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer D.π).mp D.prime] at hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (J.mem_of_dvd (map_dvd j (Ideal.mem_span_singleton.mp hb)) h)
  exact ⟨Ideal.Quotient.lift _ f hz, fun b ↦ Ideal.Quotient.lift_mk _ _ _⟩

private theorem sharp_coordinates (e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL)
    (U : OverV D) (r : Perfection U.test.plus D.w.p)
    (J : Ideal U.test.plus) [IsAdicComplete J U.test.plus] [CharP (U.test.plus ⧸ J) D.w.p]
    (ht : r.val 0 ∈ J) (hπ : (⟨U.ι D.w.π, U.bounded _⟩ : U.test.plus) ∈ J) :
    ∃ s : OL →* Perfection U.test.plus D.w.p, (∀ n, (s 0).val n = 0) ∧
      (∀ n a b, Ideal.Quotient.mk J ((s (a + b)).val n) =
        Ideal.Quotient.mk J ((s a).val n + (s b).val n)) ∧
      (∀ b : O, b ^ D.q = b →
        ((s (e (residueStage D (PowerSeries.C (IsLocalRing.residue O b))))).val 0).val =
          U.ι (D.loc.intMap b)) ∧
      s (e (residueStage D PowerSeries.X)) = r := by
  obtain ⟨ι, hι⟩ := residue_constants U J hπ
  let r' := Perfection.quotientMulEquiv D.w.p J r
  obtain ⟨φ, hC, hX⟩ := nilpotent_evaluation D.w.prime.ne_zero ι r'
    (Ideal.Quotient.eq_zero_iff_mem.mpr ht)
  obtain ⟨s, hzero, hs, hadd⟩ := lift_sharp (p := D.w.p) J (φ.comp e.symm.toRingHom)
  have he (a) : Ideal.Quotient.mk J ((s (e a)).val 0) = φ a :=
    (hs _).trans (congrArg φ (e.symm_apply_apply a))
  refine ⟨s, fun n ↦ congrArg (fun z : Perfection U.test.plus D.w.p ↦ z.val n) hzero,
    hadd, ?_, ?_⟩
  · intro b hb
    let j := (U.ι.codRestrict U.test.plus U.bounded).comp D.loc.intMap
    let C := (Perfection.coeffMonoidHom U.test.plus D.w.p 0).comp (s.comp
      (e.toMonoidHom.comp ((residueStage D).toMonoidHom.comp
        (PowerSeries.C.toMonoidHom.comp (IsLocalRing.residue O).toMonoidHom))))
    have hq : (D.q : U.test.plus) ∈ J := by
      let _ := Fintype.ofFinite Fq
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_natCast, ← map_natCast ι, D.q_spec.2.1, Nat.card_eq_fintype_card,
        Nat.cast_card_eq_zero, map_zero]
    have hv : C b = j b := sharp_fixed J hq
      ((map_pow C b D.q).symm.trans (congrArg C hb))
      ((map_pow j b D.q).symm.trans (congrArg j hb))
      ((he _).trans ((hC _).trans (hι b)))
    exact congrArg Subtype.val hv
  · let z (i : ℕ) := e (towerStage (0 : Fq) (PowerSeries.X ^ D.w.p) i PowerSeries.X)
    have hz (i) : z (i + 1) ^ D.w.p = z i := by
      have h := towerStage_succ (0 : Fq) (PowerSeries.X ^ D.w.p) i PowerSeries.X
      rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow D.w.prime.ne_zero), map_pow] at h
      exact (map_pow e _ _).symm.trans (congrArg e h)
    exact sharp_on_roots J s ⟨z, hz⟩ r (fun i ↦ (he _).trans (hX i))

private theorem tilt_of_roots (e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL)
    (U : OverV D) (t : ℕ → U.test.carrier)
    (ht : Huber.IsPseudoUniformizer (t 0)) (hc : ∀ n, t (n + 1) ^ D.w.p = t n) :
    ∃ x : TiltPoint A e U, ∀ n, x.sharp n (e (residueStage D PowerSeries.X)) = t n := by
  rcases subsingleton_or_nontrivial U.test.plus with h | h
  · have hS : Subsingleton U.test.carrier := subsingleton_of_zero_eq_one
      (congrArg Subtype.val (h.elim 0 1))
    refine ⟨⟨fun _ ↦ 1, fun _ ↦ hS.elim _ _, fun _ _ ↦ U.test.plus.one_mem,
      fun _ _ ↦ hS.elim _ _, fun _ _ _ ↦ ?_, fun _ _ ↦ hS.elim _ _, ?_⟩, fun _ ↦ hS.elim _ _⟩
    · exact tendsto_const_nhds.congr (fun _ ↦ hS.elim _ _)
    · exact (congrArg Huber.IsPseudoUniformizer (hS.elim (t 0) 1)).mp ht
  let z : Perfection U.test.carrier D.w.p := ⟨t, hc⟩
  have hn (n : ℕ) : IsTopologicallyNilpotent (t n) := by
    apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
    have hpow : t n ^ (D.w.p ^ n) = t 0 := Perfection.coeffMonoidHom_pow_p_pow_self z n
    rw [hpow]
    exact ht.isTopologicallyNilpotent
  let r : Perfection U.test.plus D.w.p :=
    ⟨fun i ↦ ⟨t i, U.test.mem_plus_of_isTopologicallyNilpotent (hn i)⟩, fun i ↦ Subtype.ext (hc i)⟩
  obtain ⟨J, ha, hchar, hr, hπ⟩ := test_ideal U (r.val 0) ht
  have : IsUniformAddGroup U.test.plus := U.test.isUniformAddGroup_plus
  have : IsAdicComplete J U.test.plus := ha.isAdicComplete_iff.mpr
    ⟨U.test.completeSpace_plus, inferInstance⟩
  obtain ⟨s, hs, hadd, hC, hX⟩ := sharp_coordinates A e U r J hr hπ
  let f (n) := U.test.plus.subtype.toMonoidHom.comp
    ((Perfection.coeffMonoidHom U.test.plus D.w.p n).comp s)
  have hf (n) : f n (e (residueStage D PowerSeries.X)) = t n :=
    congrArg (fun b : Perfection U.test.plus D.w.p ↦ (b.val n).val) hX
  refine ⟨⟨f, fun n ↦ congrArg Subtype.val (hs n), fun n b ↦ ((s b).val n).property,
    fun n b ↦ congrArg Subtype.val ((s b).property n), fun n a b ↦ ?_, hC, ?_⟩, hf⟩
  · exact tendsto_subtype_rng.mp (sharp_limit J ha s hadd n a b)
  · rw [hf]
    exact ht

end TiltEvaluation

/-- Paper: Complete (IV.1.6.3.4) (iv:FF), p. 392. The untilt description
used from [FS, Proposition II.1.2], in coordinates on affinoid tests over V.
It identifies all the sharp coordinates of the same t, not just its norm. -/
theorem ivFF (e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL)
    (M : IntegralModel c) (T : TowerParameter D.w M) (U : OverV D) :
    ∃ φ : PuncturedTowerPoint M.action U.test ≃ TiltPoint A e U,
      ∀ x n, (φ x).sharp n (e (residueStage D PowerSeries.X)) =
        T.root (U.point x) n := by
  choose f hf using fun x : PuncturedTowerPoint M.action U.test ↦
    tilt_of_roots A e U (T.root (U.point x)) (T.punctured (U.point x)) (T.root_pow (U.point x))
  have hinj : Function.Injective f := by
    intro x y h
    apply point_of_roots_injective T U
    intro n
    rw [← hf, ← hf, h]
  have hsurj : Function.Surjective f := by
    intro y
    let b := e (residueStage D PowerSeries.X)
    let t (n) := y.sharp n b
    have hn (n : ℕ) : IsTopologicallyNilpotent (t n) := by
      apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero n D.w.prime.ne_zero)).mp
      rw [show t n ^ (D.w.p ^ n) = t 0 from sharp_pow y b n]
      exact y.puncture.isTopologicallyNilpotent
    obtain ⟨x, hx⟩ := division_of_roots T U.test U.ι U.cont U.bounded U.over t
      y.puncture.isUnit hn (fun i ↦ y.compatible i b)
    exact ⟨x, tiltPoint_ext A e (f x) y fun n ↦ (hf x n).trans (hx n)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- Naturality of the coordinates in (IV.1.6.3.4). -/
theorem root_natural (T : TowerParameter D.w M) {W W' : IntegralLocalTest M D.w.w}
    (f : IntegralLocalTest.Hom W W') (n : ℕ) :
    f.hom.toRingHom (T.root W n) = T.root W' n := by
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  let ψ := (existsUnique_towerEvaluation D.w W').exists.choose
  have hφ : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  have hψ : IsTowerEvaluation D.w W' ψ := (existsUnique_towerEvaluation D.w W').exists.choose_spec
  have hcomp : IsTowerEvaluation D.w W' (f.hom.toRingHom.comp φ) := by
    constructor
    · intro b
      rw [RingHom.comp_apply, hφ.constants]
      exact RingHom.congr_fun f.comm_toV b
    · intro i
      rw [RingHom.comp_apply, hφ.coord]
      exact congrArg (fun z : PuncturedTowerPoint M.action W'.test ↦
        z.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩) f.map_pt
    · intro U hU
      obtain ⟨i, hi⟩ := hφ.continuous _
        (f.hom.continuous_toRingHom.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
      exact ⟨i, fun z hz ↦ hi z hz⟩
  have he := (existsUnique_towerEvaluation D.w W').unique hcomp hψ
  exact RingHom.congr_fun he (T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) n PowerSeries.X))

/-- Paper: Complete IV.1.6.3, p. 392. In standard Lubin–Tate coordinates
[π] induces the partial q-Frobenius on the first factor. This condition
is imposed only after passing to the standard module. -/
@[expose] def FrobeniusParameter (T : TowerParameter D.w M) : Prop :=
  ∀ (a : Eˣ), (a : E) = D.π → ∀ (W : IntegralLocalTest M D.w.w) n,
    T.root (translate D a W) n = T.root W n ^ D.q

section FrobeniusRoots

-- Even if the test quotient has nilpotents, its evaluation admits Frobenius
-- preimages. Shift the roots and take inverse Frobenius on the coefficients.
private theorem shifted_evaluation {R S : Type u} [CommRing R] [CommRing S]
    {p : ℕ} [Fact p.Prime] [CharP S p] (π : R) (j : R →+* S) (hj : j π = 0)
    (r : Perfection S p) (hr : IsNilpotent (r.val 0)) :
    ∃ φ : CompletedTower π (PowerSeries.X ^ p) →+* S,
      (∀ b, φ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C b)) = j b) ∧
      ∀ i, φ (towerStage π (PowerSeries.X ^ p) i PowerSeries.X) = r.val i := by
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace S := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  have : DiscreteUniformity S := ⟨rfl⟩
  obtain ⟨m, hm⟩ := hr
  have hn (i : ℕ) : IsTopologicallyNilpotent (r.val i) := by
    have he : r.val i ^ (p ^ i) = r.val 0 := Perfection.coeffMonoidHom_pow_p_pow_self r i
    exact IsNilpotent.isTopologicallyNilpotent ⟨p ^ i * m, by rw [pow_mul, he, hm]⟩
  have hc : Continuous j := continuous_of_discreteTopology
  let G (i : ℕ) := PowerSeries.eval₂Hom hc (hn i)
  have hx (i) : G i PowerSeries.X = r.val i :=
    (congrFun (PowerSeries.coe_eval₂Hom hc (hn i)) _).trans (PowerSeries.eval₂_X _ _)
  have hb (i b) : G i (PowerSeries.C b) = j b :=
    (congrFun (PowerSeries.coe_eval₂Hom hc (hn i)) _).trans (PowerSeries.eval₂_C _ _ _)
  let I := Ideal.span {r.val 0}
  have ha : IsAdic I := by
    rw [isAdic_iff]
    refine ⟨fun _ ↦ isOpen_discrete _, fun s hs ↦ ⟨m, ?_⟩⟩
    rw [Ideal.span_singleton_pow, hm, Ideal.span_singleton_zero]
    intro a ha
    exact (Ideal.mem_bot.mp ha).symm ▸ mem_of_mem_nhds hs
  have : IsAdicComplete I S := ha.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨φ, hφ, _⟩ := extend_root_stages π (Fact.out : p.Prime).ne_zero G
    (fun n b ↦ (hb n b).trans (hb 0 b).symm)
    (fun i ↦ by rw [hx, hx]; exact r.property i)
    (fun i ↦ by rw [hx]; exact hn i) I ha
    (by rw [hb, hj]; exact I.zero_mem)
    (by rw [hx]; exact Ideal.mem_span_singleton_self _)
  exact ⟨φ, fun b ↦ (hφ 0 _).trans (hb 0 b), fun i ↦ (hφ i _).trans (hx i)⟩

private theorem nil_tower_continuous {R S : Type u} [CommRing R] [CommRing S]
    [TopologicalSpace S] {π : R} {f : PowerSeries R}
    (φ : CompletedTower π f →+* S) (hπ : φ (towerStage π f 0 (PowerSeries.C π)) = 0)
    (ht : IsNilpotent (φ (towerStage π f 0 PowerSeries.X))) :
    ∀ U ∈ nhds (0 : S), ∃ n : ℕ, ∀ x ∈ towerIdeal π f ^ n, φ x ∈ U := by
  obtain ⟨m, hm⟩ := ht
  intro U hU
  refine ⟨m, fun x hx ↦ ?_⟩
  have h := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow, towerIdeal, Ideal.map_span, Set.image_pair, hπ,
    Ideal.span_insert_zero, Ideal.span_singleton_pow, hm, Ideal.span_singleton_zero] at h
  rw [Ideal.mem_bot.mp h]
  exact mem_of_mem_nhds hU

private theorem root_evaluation_preimage {R S : Type u} [CommRing R] [IsLocalRing R]
    [CommRing S] {p : ℕ} [Fact p.Prime] [CharP S p]
    [CharP (IsLocalRing.ResidueField R) p] [Finite (IsLocalRing.ResidueField R)]
    {π : R} (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (φ : CompletedTower π (PowerSeries.X ^ p) →+* S)
    (hz : φ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C π)) = 0)
    (hn : IsNilpotent (φ (towerStage π (PowerSeries.X ^ p) 0 PowerSeries.X))) (n : ℕ) :
    ∃ ψ : CompletedTower π (PowerSeries.X ^ p) →+* S,
      ψ (towerStage π (PowerSeries.X ^ p) 0 (PowerSeries.C π)) = 0 ∧
      ∀ x, ψ x ^ (p ^ n) = φ x := by
  let s := towerStage π (PowerSeries.X ^ p)
  let a := (φ.comp (s 0)).comp PowerSeries.C
  have hk : IsLocalRing.maximalIdeal R ≤ RingHom.ker a := by
    rw [hπ, Ideal.span_singleton_le_iff_mem]
    exact hz
  let j : IsLocalRing.ResidueField R →+* S := Ideal.Quotient.lift _ a (fun _ h ↦ hk h)
  let c := (Perfection.lift p _ S j).comp (IsLocalRing.residue R)
  have hπ' : c π = 0 := by
    rw [RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff _).mpr
      (hπ.symm ▸ Ideal.mem_span_singleton_self π), map_zero]
  have hp := (Fact.out : p.Prime).ne_zero
  let r : Perfection S p := ⟨fun i ↦ φ (s i PowerSeries.X), fun i ↦ by
    have h := towerStage_succ π (PowerSeries.X ^ p) i PowerSeries.X
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow hp), map_pow] at h
    exact (map_pow φ _ _).symm.trans (congrArg φ h)⟩
  let t : Perfection S p := ⟨fun i ↦ r.val (i + n), fun i ↦
    (congrArg (fun l ↦ r.val l ^ p) (Nat.succ_add i n)).trans (r.property (i + n))⟩
  have ht (i) : t.val i ^ (p ^ n) = φ (s i PowerSeries.X) :=
    Perfection.coeffMonoidHom_pow_p_pow' r i n
  obtain ⟨m, hm⟩ := hn
  obtain ⟨ψ, hc, hx⟩ := shifted_evaluation π ((Perfection.coeff S p n).comp c)
    (by rw [RingHom.comp_apply, hπ', map_zero]) t
    ⟨p ^ n * m, by rw [pow_mul, ht]; exact hm⟩
  have hψ : ψ (s 0 (PowerSeries.C π)) = 0 := by
    rw [hc, RingHom.comp_apply, hπ', map_zero]
  let Fₙ := (iterateFrobenius S p n).comp ψ
  have hX (i) : Fₙ (s i PowerSeries.X) = φ (s i PowerSeries.X) := by
    rw [RingHom.comp_apply, iterateFrobenius_def, hx, ht]
  let _ : UniformSpace S := ⊥
  have : DiscreteUniformity S := ⟨rfl⟩
  have he : Fₙ = φ := by
    apply root_tower_ext π hp (nil_tower_continuous Fₙ
      (by rw [RingHom.comp_apply, hψ, map_zero]) (by rw [hX]; exact ⟨m, hm⟩))
      (nil_tower_continuous φ hz ⟨m, hm⟩) _ hX
    intro b
    rw [RingHom.comp_apply, iterateFrobenius_def, hc, RingHom.comp_apply]
    exact Perfection.coeffMonoidHom_pow_p_pow_self (c b) n
  exact ⟨ψ, hψ, fun x ↦ RingHom.congr_fun he x⟩

local notation "sD" => towerStage D.w.π (divisionStep D.w M)
local notation "sP" => towerStage D.w.π (PowerSeries.X ^ D.w.p)
local notation "DivRing" => CompletedTower D.w.π (divisionStep D.w M)
local notation "RootRing" => CompletedTower D.w.π (PowerSeries.X ^ D.w.p)

private theorem scalar_series_mul (a b : O) :
    series D M (a * b) = (series D M a).subst (series D M b) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  exact (completedAction D M).act_mul_toPowerSeries a b

private theorem scalar_stage_pow (n : ℕ) :
    sD n (series D M ((D.w.p : O) ^ n)) = sD 0 PowerSeries.X := by
  have hp : divisionStep D.w M = series D M (D.w.p : O) := by
    simpa only [series, divisionStep, map_natCast] using
      ((completedAction_spec D M).1 (D.w.p : 𝓞 F)).symm
  induction n with
  | zero =>
    let : Algebra O V := D.loc.intMap.toAlgebra
    rw [pow_zero, series, (completedAction D M).act_one, FormalGroupHom.id_toPowerSeries]
  | succ n ih =>
    rw [pow_succ, scalar_series_mul, ← hp, towerStage_succ, ih]

private theorem scalar_series_mod {S : Type u} [CommRing S]
    (h : (series D M D.π).map (IsLocalRing.residue V) = PowerSeries.X ^ D.q)
    (f : PowerSeries V →+* S) (hz : f (PowerSeries.C D.w.π) = 0) (b : O) :
    f (series D M (D.π * b)) = f (series D M b) ^ D.q := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  have hπ : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
  have hd : PowerSeries.C D.w.π ∣ series D M D.π - PowerSeries.X ^ D.q := by
    rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ, map_sub, map_pow, PowerSeries.map_X]
    exact sub_eq_zero.mpr h
  have hs : PowerSeries.HasSubst (series D M b) := ((completedAction D M).act b).hasSubst
  obtain ⟨g, hg⟩ := hd
  have hc : (PowerSeries.C D.w.π).subst (series D M b) = PowerSeries.C D.w.π :=
    PowerSeries.subst_C _
  have he := congrArg (PowerSeries.subst (series D M b)) hg
  rw [PowerSeries.subst_sub hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
    PowerSeries.subst_mul hs, hc] at he
  rw [scalar_series_mul, ← map_pow, ← sub_eq_zero, ← map_sub, he, map_mul, hz, zero_mul]

private theorem scalar_stage_reduction {S : Type u} [CommRing S]
    (h : (series D M D.π).map (IsLocalRing.residue V) = PowerSeries.X ^ D.q)
    (φ : DivRing →+* S) (hz : φ (sD 0 (PowerSeries.C D.w.π)) = 0)
    (n : ℕ) (b : O) (hb : (D.w.p : O) ^ n = D.π ^ n * b) :
    φ (sD 0 PowerSeries.X) = φ (sD n (series D M b)) ^ (D.q ^ n) := by
  let f := φ.comp (sD n)
  have hf : f (PowerSeries.C D.w.π) = 0 := by
    rw [RingHom.comp_apply, stage_constant, hz]
  have he (i : ℕ) : f (series D M (D.π ^ i * b)) = f (series D M b) ^ (D.q ^ i) := by
    induction i with
    | zero => rw [pow_zero, one_mul, pow_zero, pow_one]
    | succ i ih => rw [pow_succ', mul_assoc, scalar_series_mod h f hf, ih, ← pow_mul, pow_succ]
  rw [← scalar_stage_pow (D := D) (M := M) n, hb]
  exact he n

-- The n-th p-root modulo the test ideal can be read on the n-th division
-- stage by removing n powers of π from p^n.
private theorem parameter_reduction {S : Type u} [CommRing S] [CharP S D.w.p]
    (h : (series D M D.π).map (IsLocalRing.residue V) = PowerSeries.X ^ D.q)
    (T : TowerParameter D.w M) (φ : DivRing →+* S)
    (hz : φ (sD 0 (PowerSeries.C D.w.π)) = 0)
    (hn : IsNilpotent (φ (T.equiv (sP 0 PowerSeries.X))))
    (n d : ℕ) (hd : D.q ^ n = D.w.p ^ n * d)
    (b : O) (hb : (D.w.p : O) ^ n = D.π ^ n * b) :
    φ (T.equiv (sP n PowerSeries.X)) = φ (sD n (series D M b)) ^ d := by
  have hπ : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
  have : CharP k D.w.p := D.w.w.charP_residueField_adicCompletionIntegers
    («K» := H) D.w.p D.w.above
  obtain ⟨ψ, hψ, he⟩ := root_evaluation_preimage (p := D.w.p) hπ (φ.comp T.equiv.toRingHom)
    ((congrArg φ (T.constants _)).trans hz) hn n
  let ρ := ψ.comp T.equiv.symm.toRingHom
  have hi (x : RootRing) : ρ (T.equiv x) = ψ x := congrArg ψ (T.equiv.symm_apply_apply x)
  have hr (x : DivRing) : ρ x ^ (D.w.p ^ n) = φ x :=
    (he (T.equiv.symm x)).trans (congrArg φ (T.equiv.apply_symm_apply x))
  have hz' : ρ (sD 0 (PowerSeries.C D.w.π)) = 0 := by
    rw [← T.constants, hi, hψ]
  have hm := map_dvd ρ (Ideal.mem_span_singleton.mp T.mod_pi)
  rw [map_sub, hz', zero_dvd_iff, sub_eq_zero, hi] at hm
  rw [← hr, hi, ← map_pow, root_stage_pow _ D.w.prime.ne_zero, hm,
    scalar_stage_reduction h ρ hz' n b hb, hd, pow_mul, hr]

private theorem parameter_plus (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ φ : DivRing →+* W.test.plus,
      (∀ b, (φ (sD 0 (PowerSeries.C b))).val = W.toV b) ∧
      (∀ i, (φ (sD i PowerSeries.X)).val = W.pt.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩) ∧
      ∀ i, (φ (T.equiv (sP i PowerSeries.X))).val = T.root W i := by
  let j := W.toV.codRestrict W.test.plus W.map_plus
  have hπ : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
  have hn (i) : IsTopologicallyNilpotent (T.root W i) := by
    let r : Perfection W.test.carrier D.w.p := ⟨T.root W, T.root_pow W⟩
    have hr : T.root W i ^ (D.w.p ^ i) = T.root W 0 :=
      Perfection.coeffMonoidHom_pow_p_pow_self r i
    apply (isTopologicallyNilpotent_pow_iff (pow_ne_zero i D.w.prime.ne_zero)).mp
    rw [hr]
    exact (T.punctured W).isTopologicallyNilpotent
  obtain ⟨ψ, hc, hx, hψ⟩ := root_evaluation (v := D.w) W.test j
    (W.test.isTopologicallyNilpotent_plus (hπ.map W.continuous_toV)) (T.root W)
    (T.punctured W).isUnit hn (T.root_pow W)
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have he : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  have heq : φ.comp T.equiv.toRingHom = W.test.plus.subtype.comp ψ := by
    apply root_tower_ext D.w.π D.w.prime.ne_zero
      (chart_continuous_comp _ _ _ _ (parameter_tower_map_ideal T).le he.continuous)
    · intro U hU
      exact hψ _ (continuous_subtypeVal.continuousAt (x := (0 : W.test.plus)) |>.preimage_mem_nhds hU)
    · intro b
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, T.constants,
        he.constants, RingHom.comp_apply, hc]
      rfl
    · exact fun i ↦ (hx i).symm
  let ρ := ψ.comp T.equiv.symm.toRingHom
  have hρ (x : DivRing) : (ρ x).val = φ x :=
    (RingHom.congr_fun heq (T.equiv.symm x)).symm.trans (congrArg φ (T.equiv.apply_symm_apply x))
  exact ⟨ρ, fun b ↦ (hρ _).trans (he.constants b), fun i ↦ (hρ _).trans (he.coord i),
    fun i ↦ hρ _⟩

private theorem parameter_translate_stage (a : Eˣ) (ha : (a : E) = D.π)
    (W : IntegralLocalTest M D.w.w) (i : ℕ)
    (φ ψ : DivRing →+* W.test.plus)
    (hc : ∀ b, (φ (sD 0 (PowerSeries.C b))).val = W.toV b)
    (hc' : ∀ b, (ψ (sD 0 (PowerSeries.C b))).val = W.toV b)
    (hx : (φ (sD i PowerSeries.X)).val = W.pt.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩)
    (hx' : (ψ (sD i PowerSeries.X)).val =
      (translate D a W).pt.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩) (b : O) :
    ψ (sD i (series D M b)) = φ (sD i (series D M (D.π * b))) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  have : IsLinearTopology W.test.plus W.test.plus := W.test.isLinearTopology_plus
  let m : ℕ+ := ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩
  let j := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨G, hg, hG, hs⟩ := chart_eval_series_plus W.test j (W.pt.isTopologicallyNilpotent m)
  have eq : φ.comp (sD i) = G := by
    apply chart_series_hom_ext_plus
    · apply RingHom.ext
      intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, stage_constant, hG]
      exact Subtype.ext (hc x)
    · exact Subtype.ext (hx.trans hg.symm)
    · have hn : IsTopologicallyNilpotent (G PowerSeries.X).val := by
        rw [hg]
        exact W.pt.isTopologicallyNilpotent m
      exact tendsto_subtype_rng.mpr hn
  have ht := translate_spec D a W 0 D.π (by rw [pow_zero, mul_one, ha]) m
  simp only [pow_zero, PNat.mk_one, mul_one] at ht
  have hy : (φ.comp (sD i)) (series D M D.π) = (ψ.comp (sD i)) PowerSeries.X := by
    rw [eq]
    exact Subtype.ext (((hs _).unique ht).trans hx'.symm)
  have hn : IsTopologicallyNilpotent (ψ (sD i PowerSeries.X)).val := by
    rw [hx']
    exact (translate D a W).pt.isTopologicallyNilpotent m
  rw [mul_comm D.π, scalar_series_mul]
  have hzero : (series D M D.π).constantCoeff = 0 :=
    ((completedAction D M).act D.π).zero_constantCoeff
  exact (chart_eval_compatible hzero
    («E» := φ.comp (sD i)) (G := ψ.comp (sD i)) (fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, stage_constant]
      exact Subtype.ext ((hc x).trans (hc' x).symm)) hy (tendsto_subtype_rng.mpr hn) (series D M b)).symm

private theorem parameter_mod_ideal (T : TowerParameter D.w M)
    (h : (series D M D.π).map (IsLocalRing.residue V) = PowerSeries.X ^ D.q)
    (W : IntegralLocalTest M D.w.w) (J : Ideal W.test.plus) (ha : IsAdic J)
    [hchar : CharP (W.test.plus ⧸ J) D.w.p] (φ : DivRing →+* W.test.plus)
    (hz : φ (sD 0 (PowerSeries.C D.w.π)) ∈ J)
    (hr : ∀ i, (φ (T.equiv (sP i PowerSeries.X))).val = T.root W i)
    (n d : ℕ) (hd : D.q ^ n = D.w.p ^ n * d)
    (b : O) (hb : (D.w.p : O) ^ n = D.π ^ n * b) :
    Ideal.Quotient.mk J (φ (T.equiv (sP n PowerSeries.X))) =
      Ideal.Quotient.mk J (φ (sD n (series D M b))) ^ d := by
  refine parameter_reduction h T ((Ideal.Quotient.mk J).comp φ)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hz) ?_ n d hd b hb
  have hn' : IsTopologicallyNilpotent (φ (T.equiv (sP 0 PowerSeries.X))).val := by
    rw [hr]
    exact (T.punctured W).isTopologicallyNilpotent
  have hn : IsTopologicallyNilpotent (φ (T.equiv (sP 0 PowerSeries.X))) :=
    tendsto_subtype_rng.mpr hn'
  have hj : (J : Set W.test.plus) ∈ nhds 0 := by
    simpa only [pow_one] using ha.hasBasis_nhds_zero.mem_of_mem (i := 1) trivial
  obtain ⟨m, hm⟩ := (hn.eventually_mem hj).exists
  exact ⟨m, (map_pow (Ideal.Quotient.mk J) _ m).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm)⟩

private theorem parameter_root_chain {S : Type u} [CommRing S]
    (T : TowerParameter D.w M) (φ : DivRing →+* S) (i : ℕ) :
    φ (T.equiv (sP (i + 1) PowerSeries.X)) ^ D.w.p = φ (T.equiv (sP i PowerSeries.X)) := by
  have hs := towerStage_succ D.w.π (PowerSeries.X ^ D.w.p) i PowerSeries.X
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow D.w.prime.ne_zero), map_pow] at hs
  rw [← map_pow, ← map_pow, hs]

variable (D)

private theorem place_divisibilities : D.w.p ∣ D.q ∧ D.π ∣ (D.w.p : O) := by
  constructor
  · have : CharP Fq D.w.p := residue_char D
    let _ := Fintype.ofFinite Fq
    rw [← CharP.cast_eq_zero_iff Fq D.w.p, D.q_spec.2.1, Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero Fq
  · rw [← Ideal.mem_span_singleton, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer
      D.π).mp D.prime, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
    have : CharP Fq D.w.p := residue_char D
    exact CharP.cast_eq_zero Fq D.w.p

end FrobeniusRoots

/-- Paper: Complete IV.1.6.3, p. 392. The standard reduction admits a Teichmüller parameter. -/
theorem frobeniusParameter_exists (h : (series D M D.π).map (IsLocalRing.residue V) =
    PowerSeries.X ^ D.q) :
    ∃ T : TowerParameter D.w M, FrobeniusParameter (D := D) T := by
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  refine ⟨T, fun a ha W ↦ ?_⟩
  rcases subsingleton_or_nontrivial W.test.plus with hS | hS
  · have h₀ : Subsingleton W.test.carrier := subsingleton_of_zero_eq_one
      (congrArg Subtype.val (hS.elim 0 1))
    exact fun _ ↦ h₀.elim _ _
  obtain ⟨φ, hc, hx, hr⟩ := parameter_plus T W
  obtain ⟨ψ₀, hc', hx', hr'⟩ := parameter_plus T (translate D a W)
  let ψ : CompletedTower D.w.π (divisionStep D.w M) →+* W.test.plus := ψ₀
  let z := fun i ↦ T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) i PowerSeries.X)
  let r : Perfection W.test.plus D.w.p := ⟨fun i ↦ φ (z i), parameter_root_chain T φ⟩
  let t : Perfection W.test.plus D.w.p := ⟨fun i ↦ ψ (z i), parameter_root_chain T ψ⟩
  let U : OverV D := ⟨W.test, W.toV, W.continuous_toV, W.map_plus, W.commutes⟩
  obtain ⟨J, hJ, hchar, _, hπ⟩ := test_ideal U (r.val 0)
    (by rw [show (r.val 0).val = T.root W 0 from hr 0]; exact T.punctured W)
  have : IsUniformAddGroup W.test.plus := W.test.isUniformAddGroup_plus
  have : IsAdicComplete J W.test.plus := hJ.isAdicComplete_iff.mpr
    ⟨W.test.completeSpace_plus, inferInstance⟩
  let π₀ := towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π)
  have hz : φ π₀ ∈ J := by
    have h₀ : φ π₀ = (⟨U.ι D.w.π, U.bounded _⟩ : U.test.plus) := Subtype.ext (hc _)
    exact h₀.symm ▸ hπ
  have hz' : ψ π₀ ∈ J := by
    have h₀ : ψ π₀ = (⟨U.ι D.w.π, U.bounded _⟩ : U.test.plus) := Subtype.ext (hc' _)
    exact h₀.symm ▸ hπ
  obtain ⟨hpq, hdiv⟩ := place_divisibilities D
  have he : t = r ^ D.q := by
    apply (Perfection.quotientMulEquiv D.w.p J).injective
    apply Perfection.ext
    intro n
    obtain ⟨d, hd⟩ := pow_dvd_pow_of_dvd hpq n
    obtain ⟨b, hb⟩ := pow_dvd_pow_of_dvd hdiv n
    have H := parameter_mod_ideal T h W J hJ φ hz hr n d hd b hb
    have H' : Ideal.Quotient.mk J (ψ (z n)) = Ideal.Quotient.mk J
        (ψ (towerStage D.w.π (divisionStep D.w M) n (series D M b))) ^ d :=
      parameter_mod_ideal (hchar := hchar) T h (translate D a W) J hJ ψ hz' hr' n d hd b hb
    let f := (Ideal.Quotient.mk J).comp (φ.comp (towerStage D.w.π (divisionStep D.w M) n))
    have hf : f (PowerSeries.C D.w.π) = 0 := by
      rw [RingHom.comp_apply, RingHom.comp_apply, stage_constant]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [parameter_translate_stage a ha W n φ ψ hc hc' (hx n) (hx' n) b] at H'
    rw [map_pow, map_pow, Perfection.coeff_quotientMulEquiv, Perfection.coeff_quotientMulEquiv]
    exact H'.trans ((congrArg (· ^ d) (scalar_series_mod h f hf b)).trans
      ((pow_right_comm _ D.q d).trans (congrArg (· ^ D.q) H.symm)))
  intro n
  let e := W.test.plus.subtype.toMonoidHom.comp
    (Perfection.coeffMonoidHom W.test.plus D.w.p n)
  exact (hr' n).symm.trans (((congrArg e he).trans (map_pow e r D.q)).trans
    (congrArg (· ^ D.q) (hr n)))

/-- Paper: Complete IV.1.6.3, p. 392. The rational band U_N on tests,
using the plus ring for the bound |π| ≤ |t|^N. -/
@[expose] def Band (T : TowerParameter D.w M) (N : ℕ) (W : IntegralLocalTest M D.w.w) : Prop :=
  ∃ h : 1 < N, LocalChart.Factors T W (.integral N h)

section BandHelpers

private theorem band_iff (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    {N : ℕ} (hN : 1 < N) :
    Band T N W ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = T.root W 0 ^ N * b :=
  ⟨fun ⟨_, hb⟩ ↦ hb, fun hb ↦ ⟨hN, hb⟩⟩

private theorem one_lt_place_q : 1 < D.q := by
  rw [Place.q, Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff,
    ne_eq, Ideal.absNorm_eq_one_iff]
  exact ⟨D.v.ne_bot, D.v.isPrime.ne_top⟩

end BandHelpers

section UnitBandHelpers

open Filter Topology

private theorem series_eval_in_plus {B R : Type u} [CommRing B] [CommRing R]
    (S : UniformTateTest B) (j : R →+* S.plus) {x : S.carrier} (hx : IsTopologicallyNilpotent x) :
    ∃ f : PowerSeries R →+* S.plus, (f PowerSeries.X : S.carrier) = x ∧
      ∀ P, HasSum (fun n : ℕ ↦ (j (PowerSeries.coeff n P) : S.carrier) * x ^ n) (f P : S.carrier) := by
  let _ : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  have : IsUniformAddGroup S.plus := S.isUniformAddGroup_plus
  have : CompleteSpace S.plus := S.completeSpace_plus
  have : IsLinearTopology S.plus S.plus := S.isLinearTopology_plus
  let z : S.plus := ⟨x, S.mem_plus_of_isTopologicallyNilpotent hx⟩
  have hz : PowerSeries.HasEval z := S.isTopologicallyNilpotent_plus hx
  have hj : Continuous j := continuous_of_discreteTopology
  refine ⟨PowerSeries.eval₂Hom hj hz, ?_, fun P ↦ ?_⟩
  · exact congrArg Subtype.val ((congrFun (PowerSeries.coe_eval₂Hom hj hz) _).trans
      (PowerSeries.eval₂_X _ _))
  · have h := (PowerSeries.hasSum_eval₂ hj hz P).map S.plus.subtype continuous_subtypeVal
    rw [← congrFun (PowerSeries.coe_eval₂Hom hj hz) P] at h
    exact h

private theorem unit_one_add {B : Type u} [CommRing B] (S : UniformTateTest B)
    {x : S.carrier} (hx : IsTopologicallyNilpotent x) :
    ∃ u : S.plusˣ, (u.val : S.carrier) = 1 + x := by
  obtain ⟨f, hf, _⟩ := series_eval_in_plus S (RingHom.id _) hx
  have h : IsUnit (1 + PowerSeries.X : PowerSeries S.plus) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
    exact isUnit_one
  obtain ⟨v, hv⟩ := h.map f
  exact ⟨v, by rw [hv, map_add, map_one, Subring.coe_add, Subring.coe_one, hf]⟩

private theorem witness_of_unit_multiple {B : Type u} [CommRing B] (S : UniformTateTest B)
    {r x y : S.carrier} {N : ℕ} (u : S.plusˣ) (hy : y = x * u.val) :
    (∃ b ∈ S.plus, r = x ^ N * b) → ∃ b ∈ S.plus, r = y ^ N * b := by
  rintro ⟨b, hb, he⟩
  have hu : (u.val : S.carrier) * (u⁻¹.val : S.carrier) = 1 :=
    Units.mul_inv (u.map S.plus.subtype.toMonoidHom)
  refine ⟨(u⁻¹.val : S.carrier) ^ N * b, S.plus.mul_mem (S.plus.pow_mem u⁻¹.val.property _) hb, ?_⟩
  calc
    r = x ^ N * b := he
    _ = x ^ N * (((u.val : S.carrier) * (u⁻¹.val : S.carrier)) ^ N * b) := by rw [hu, one_pow, one_mul]
    _ = y ^ N * ((u⁻¹.val : S.carrier) ^ N * b) := by simp only [hy, mul_pow]; ring

private theorem witness_of_congruence {B : Type u} [CommRing B] (S : UniformTateTest B)
    {r x y d : S.carrier} {N : ℕ} (hN : 1 < N) (hy : y = x + r * d)
    (hx : x ∈ S.plus) (hd : IsTopologicallyNilpotent (x * d)) :
    (∃ b ∈ S.plus, r = x ^ N * b) → ∃ b ∈ S.plus, r = y ^ N * b := by
  rintro ⟨b, hb, hr⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let s := (x * d) * (x ^ n * b)
  have hbdd : Huber.IsBounded (S.plus : Set S.carrier) :=
    (Huber.IsUniform.isBounded_powerBoundedSubring (A := S.carrier)).subset S.le_powerBounded
  have hs : IsTopologicallyNilpotent s := by
    intro U hU
    have h := hbdd.tendsto_mul hd (Filter.Eventually.of_forall fun m : ℕ ↦
      S.plus.pow_mem (S.plus.mul_mem (S.plus.pow_mem hx n) hb) m)
    simpa only [s, mul_pow] using h hU
  obtain ⟨u, hu⟩ := unit_one_add S hs
  have hmul : y = x * u.val := by
    rw [hu, hy, hr]
    dsimp only [s]
    ring
  exact witness_of_unit_multiple S u hmul ⟨b, hb, hr⟩

private theorem root_small_difference (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    ∃ d : W.test.carrier, T.root W 0 = W.pt.coord 1 + W.toV D.w.π * d ∧
      IsTopologicallyNilpotent (T.root W 0 * d) ∧ IsTopologicallyNilpotent (W.pt.coord 1 * d) := by
  let I := towerIdeal D.w.π (divisionStep D.w M)
  let φ := (existsUnique_towerEvaluation D.w W).exists.choose
  have hφ : IsTowerEvaluation D.w W φ := (existsUnique_towerEvaluation D.w W).exists.choose_spec
  let X := towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X
  let t := T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)
  have hX : X ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hπ : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp T.mod_pi
  have ht : t ∈ I := by
    have ha' : t - X ∈ I := ha ▸ I.mul_mem_right a hπ
    exact sub_add_cancel t X ▸ I.add_mem ha' hX
  have hnil (z : CompletedTower D.w.π (divisionStep D.w M)) (hz : z ∈ I) :
      IsTopologicallyNilpotent (φ z * φ a) := by
    rw [← map_mul]
    intro U hU
    obtain ⟨n, hn⟩ := hφ.continuous U hU
    refine eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩
    simpa only [map_pow] using hn ((z * a) ^ m)
      (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (I.mul_mem_right a hz) m))
  have he := congrArg φ ha
  rw [map_sub, map_mul, hφ.constants, hφ.coord] at he
  have hcoord : φ X = W.pt.coord 1 := hφ.coord 0
  have hx := hnil X hX
  rw [hcoord] at hx
  exact ⟨φ a, sub_eq_iff_eq_add'.mp he, hnil t ht, hx⟩

private theorem band_iff_coord (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w)
    {N : ℕ} (hN : 1 < N) :
    Band T N W ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = W.pt.coord 1 ^ N * b := by
  obtain ⟨d, he, ht, hx⟩ := root_small_difference T W
  have hrev : W.pt.coord 1 = T.root W 0 + W.toV D.w.π * (-d) := by rw [he]; ring
  rw [band_iff T W hN]
  exact ⟨witness_of_congruence W.test hN hrev
      (W.test.mem_plus_of_isTopologicallyNilpotent (T.punctured W).isTopologicallyNilpotent)
      (by simpa only [mul_neg] using ht.neg),
    witness_of_congruence W.test hN he (W.test.mem_plus_of_isTopologicallyNilpotent
      (W.pt.isTopologicallyNilpotent 1)) hx⟩

private theorem unit_translate_coord (a : Eˣ) (ha : a ∈ D.units) (W : IntegralLocalTest M D.w.w) :
    ∃ u : W.test.plusˣ, (translate D a W).pt.coord 1 = W.pt.coord 1 * (u.val : W.test.carrier) := by
  let : Algebra O V := D.loc.intMap.toAlgebra
  obtain ⟨b, hb⟩ := ha
  let f := series D M (b : O)
  have h0 : f.constantCoeff = 0 := ((completedAction D M).act (b : O)).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hP₁ : P.constantCoeff = D.loc.intMap (b : O) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hP]
    exact (completedAction D M).coeff_one_act (b : O)
  have hp : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP₁ ▸ b.isUnit.map D.loc.intMap)
  let ι : V →+* W.test.plus := W.toV.codRestrict W.test.plus W.map_plus
  obtain ⟨ψ, hψ, hs⟩ := series_eval_in_plus W.test ι (W.pt.isTopologicallyNilpotent 1)
  have hb' : ((b : O) : E) = (a : E) * (D.w.p : E) ^ 0 := by
    rw [pow_zero, mul_one]
    exact congrArg Units.val hb
  have htrans := translate_spec D a W 0 (b : O) hb' 1
  have hseries : HasSum (fun n : ℕ ↦ W.toV (PowerSeries.coeff n f) * W.pt.coord 1 ^ n)
      ((translate D a W).pt.coord 1 : W.test.carrier) := by
    simpa only [pow_zero, PNat.mk_one, mul_one] using htrans
  obtain ⟨u, hu⟩ := hp.map ψ
  refine ⟨u, ?_⟩
  have he : (ψ f : W.test.carrier) = (translate D a W).pt.coord 1 := (hs f).unique hseries
  rw [← he, hP, map_mul, Subring.coe_mul, hψ, hu]

end UnitBandHelpers

/-- Paper: Complete IV.1.6.3, p. 392. Scalar units preserve the bands for N greater than one. -/
theorem units_stable (T : TowerParameter D.w M) (N : ℕ) (hN : 1 < N)
    (a : Eˣ) (ha : a ∈ D.units) (W : IntegralLocalTest M D.w.w) :
    Band T N (translate D a W) ↔ Band T N W := by
  let y : W.test.carrier := (translate D a W).pt.coord 1
  have hband : Band T N (translate D a W) ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = y ^ N * b :=
    band_iff_coord T (translate D a W) hN
  obtain ⟨u, hu⟩ := unit_translate_coord a ha W
  have he : y = W.pt.coord 1 * (u.val : W.test.carrier) := hu
  have hi : W.pt.coord 1 = y * (u⁻¹.val : W.test.carrier) := by
    have h : (u.val : W.test.carrier) * (u⁻¹.val : W.test.carrier) = 1 :=
      Units.mul_inv (u.map W.test.plus.subtype.toMonoidHom)
    rw [he, mul_assoc, h, mul_one]
  rw [hband, band_iff_coord T W hN]
  exact ⟨witness_of_unit_multiple W.test u⁻¹ hi, witness_of_unit_multiple W.test u he⟩

/-- Paper: Complete IV.1.6.3, p. 392. The equality bU_N = U_{qN},
where b is the inverse of the uniformizer action. -/
theorem contract (T : TowerParameter D.w M) (hT : FrobeniusParameter (D := D) T)
    (N : ℕ) (hN : 1 < N) (a : Eˣ) (ha : (a : E) = D.π) (W : IntegralLocalTest M D.w.w) :
    Band T N (translate D a W) ↔ Band T (D.q * N) W := by
  have hqN : 1 < D.q * N := hN.trans_le
    (Nat.le_mul_of_pos_left N (Nat.zero_lt_of_lt (one_lt_place_q (D := D))))
  let t : W.test.carrier := T.root (translate D a W) 0
  have hband : Band T N (translate D a W) ↔
      ∃ b ∈ W.test.plus, W.toV D.w.π = t ^ N * b := band_iff T (translate D a W) hN
  have ht : t = T.root W 0 ^ D.q := hT a ha W 0
  rw [hband, band_iff T _ hqN, ht, ← pow_mul]

section ExhaustionHelpers

open Filter Topology

private theorem translate_one (W : IntegralLocalTest M D.w.w) : translate D 1 W = W := by
  have h : translate D 1 W = W.scalarAct (1 : Fˣ) := by
    simpa only [map_one] using translate_global D (1 : Fˣ) W
  exact h.trans (congrArg (fun x : PuncturedTowerPoint M.action W.test ↦
    { W with pt := x }) (one_smul (Fˣ) W.pt))

private theorem root_congr (T : TowerParameter D.w M) {W Z : IntegralLocalTest M D.w.w}
    (h : W = Z) : HEq (T.root W 0) (T.root Z 0) := by
  cases h
  rfl

private theorem root_translate_pow (T : TowerParameter D.w M) (hT : FrobeniusParameter (D := D) T)
    (a : Eˣ) (ha : (a : E) = D.π) (W : IntegralLocalTest M D.w.w) (j : ℕ) :
    T.root (translate D (a ^ j) W) 0 = T.root W 0 ^ (D.q ^ j) := by
  induction j with
  | zero =>
    have h : translate D (a ^ 0) W = W := by rw [pow_zero, translate_one]
    have he := root_congr T h
    have h0 : T.root (translate D (a ^ 0) W) 0 = T.root W 0 := eq_of_heq he
    simpa only [pow_zero, pow_one] using h0
  | succ j ih =>
    have h : translate D (a ^ (j + 1)) W = translate D a (translate D (a ^ j) W) := by
      rw [pow_succ', translate_mul]
    have he := root_congr T h
    have hstep : (T.root (translate D (a ^ (j + 1)) W) 0 : W.test.carrier) =
        T.root (translate D a (translate D (a ^ j) W)) 0 := eq_of_heq he
    have hF : (T.root (translate D a (translate D (a ^ j) W)) 0 : W.test.carrier) =
        (T.root (translate D (a ^ j) W) 0 : W.test.carrier) ^ D.q := hT a ha _ 0
    have hpow : (T.root W 0 ^ (D.q ^ j)) ^ D.q = T.root W 0 ^ (D.q ^ (j + 1)) := by
      rw [← pow_mul, pow_succ]
    exact hstep.trans (hF.trans ((congrArg (fun z : W.test.carrier ↦ z ^ D.q) ih).trans hpow))

private theorem test_uniformizer_nilpotent (W : IntegralLocalTest M D.w.w) :
    IsTopologicallyNilpotent (W.toV D.w.π) := by
  have hπ : IsTopologicallyNilpotent (D.w.π : V) := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
  exact hπ.map W.continuous_toV

private theorem band_witness_of_pow (S : UniformTateTest (𝓞 H)) (c₀ : S.carrier)
    (u v : S.carrierˣ) (N e : ℕ) (he : 0 < e) (hu : v ^ e = u)
    (h : c₀ ^ e * (↑u⁻¹ : S.carrier) ^ N ∈ S.plus) :
    ∃ b ∈ S.plus, c₀ = (v : S.carrier) ^ N * b := by
  let b := c₀ * (↑v⁻¹ : S.carrier) ^ N
  have hv : (↑v⁻¹ : S.carrier) ^ e = (↑u⁻¹ : S.carrier) := by
    rw [← hu, ← inv_pow, Units.val_pow_eq_pow_val]
  have hb : b ^ e ∈ S.plus := by
    dsimp only [b]
    rwa [mul_pow, ← pow_mul, Nat.mul_comm N e, pow_mul, hv]
  refine ⟨b, S.isIntegrallyClosed_plus b (IsIntegral.of_pow he ?_), ?_⟩
  · exact isIntegral_algebraMap (R := S.plus) (A := S.carrier) (x := ⟨b ^ e, hb⟩)
  · dsimp only [b]
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]

end ExhaustionHelpers

/-- Paper: Complete IV.1.6.3, p. 392. Every test lies in a translate of the chosen band by a
nonnegative power of the uniformizer. -/
theorem exhaust (T : TowerParameter D.w M) (hT : FrobeniusParameter (D := D) T)
    (N : ℕ) (hN : 1 < N) (a : Eˣ) (ha : (a : E) = D.π) (W : IntegralLocalTest M D.w.w) :
    ∃ j : ℕ, Band T N (translate D (a⁻¹ ^ j) W) := by
  obtain ⟨u, hu⟩ := (T.punctured W).isUnit
  have hq := one_lt_place_q (D := D)
  have hlim : Filter.Tendsto (fun j : ℕ ↦ W.toV D.w.π ^ (D.q ^ j) *
      (↑u⁻¹ : W.test.carrier) ^ N) Filter.atTop (nhds 0) := by
    simpa only [zero_mul, Function.comp_apply] using (Filter.Tendsto.mul_const ((↑u⁻¹ : W.test.carrier) ^ N)
      ((test_uniformizer_nilpotent W).comp (tendsto_pow_atTop_atTop_of_one_lt hq)))
  obtain ⟨j, hj⟩ := (hlim.eventually_mem (W.test.isOpen_plus.mem_nhds W.test.plus.zero_mem)).exists
  let Z := translate D (a⁻¹ ^ j) W
  let t : W.test.carrier := T.root Z 0
  have ht : IsUnit t := (T.punctured Z).isUnit
  obtain ⟨v, hv⟩ := ht
  have hcancel : translate D (a ^ j) Z = W := by
    dsimp only [Z]
    rw [← translate_mul, inv_pow, mul_inv_cancel, translate_one]
  have hroot := root_translate_pow T hT a ha Z j
  have he := root_congr T hcancel.symm
  have hbase : T.root W 0 = T.root (translate D (a ^ j) Z) 0 := eq_of_heq he
  have hroot' : T.root W 0 = t ^ (D.q ^ j) := hbase.trans hroot
  have huv : v ^ (D.q ^ j) = u := Units.ext
    ((Units.val_pow_eq_pow_val _ _).trans ((congrArg (· ^ (D.q ^ j)) hv).trans (hroot'.symm.trans hu.symm)))
  have hband : Band T N Z ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = t ^ N * b := band_iff T Z hN
  rw [← hv] at hband
  exact ⟨j, hband.mpr (band_witness_of_pow W.test (W.toV D.w.π) u v N _
    (pow_pos (Nat.zero_lt_of_lt hq) _) huv hj)⟩

/-- Paper: Complete IV.1.6.3, p. 392. On uniform tests the limit of
the bands is exactly the closed fibre. -/
theorem band_limit (T : TowerParameter D.w M) (W : IntegralLocalTest M D.w.w) :
    (∀ N : ℕ, 1 < N → Band T N W) ↔ W.toV D.w.π = 0 := by
  constructor
  · intro h
    by_contra hz
    let U := ({W.toV D.w.π} : Set W.test.carrier)ᶜ
    have hU : U ∈ nhds (0 : W.test.carrier) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by exact Ne.symm hz)
    have hb : Huber.IsBounded (W.test.plus : Set W.test.carrier) :=
      (Huber.IsUniform.isBounded_powerBoundedSubring (A := W.test.carrier)).subset W.test.le_powerBounded
    obtain ⟨Z, hZ, hmul⟩ := Huber.isBounded_iff.mp hb U hU
    obtain ⟨n, hn, hn₀⟩ := (((T.punctured W).isTopologicallyNilpotent.eventually_mem hZ).and
      (Filter.eventually_gt_atTop (1 : ℕ))).exists
    obtain ⟨b, hb, he⟩ := (band_iff T W hn₀).mp (h n hn₀)
    have hm := hmul (Set.mul_mem_mul hn hb)
    exact (show W.toV D.w.π ∈ U from he ▸ hm) rfl
  · intro h N hN
    exact (band_iff T W hN).mpr ⟨0, W.test.plus.zero_mem, by rw [h, mul_zero]⟩

section JointWitnessHelpers

private theorem exists_nonzero_lt_root :
    ∃ z : A.C, z ≠ 0 ∧ ltStep A z = 0 ∧ z ∈ ltIntegers A := by
  let b : A.C := A.integers D.w.π
  have hb : ‖b‖ ≤ 1 := (A.integers D.w.π).property
  have hb₀ : b ≠ 0 := by
    have hπ : (D.w.π : K) ≠ 0 := by
      intro hz
      have h := D.w.uniformizer
      rw [hz, map_zero] at h
      exact WithZero.exp_ne_zero h.symm
    exact fun h ↦ hπ (A.inc.injective ((RingHom.congr_fun A.over D.w.π).symm.trans
      (h.trans (map_zero A.inc).symm)))
  have hq := one_lt_place_q (D := D)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (Nat.sub_pos_of_lt hq)
  have hz₀ : z ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.sub_ne_zero_of_lt hq)] at hz
    exact hb₀ (neg_eq_zero.mp hz.symm)
  have hstep : ltStep A z = 0 := by
    calc
      ltStep A z = b * z + z ^ D.q := rfl
      _ = b * z + (z ^ (D.q - 1)) * z := by rw [← pow_succ, Nat.sub_add_cancel hq.le]
      _ = 0 := by rw [hz, neg_mul, add_neg_cancel]
  have hz₁ : ‖z‖ ≤ 1 := by
    by_contra! h
    have hpow := one_lt_pow₀ h (Nat.sub_ne_zero_of_lt hq)
    rw [← norm_pow, hz, norm_neg] at hpow
    exact hb.not_gt hpow
  refine ⟨z, hz₀, hstep, ?_, hz₁⟩
  exact Subfield.le_topologicalClosure _ (Subfield.subset_closure
    (Set.mem_union_right _ ⟨1, by simpa only [Function.iterate_one] using hstep⟩))

private theorem geometric_rankOne_test {S : UniformTateTest (𝓞 H)} {t : S.carrier} {ρ : ℝ}
    (z : RankOneSpectrum S t ρ) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ (R : UniformTateTest (𝓞 H)) (f : S ⟶ R), Nontrivial R.carrier ∧
      ∀ a, z.seminorm a = 0 → f.toRingHom a = 0 := by
  let L := z.CompletedResidueField
  let : NormedField L := inferInstanceAs (NormedField z.CompletedResidueField)
  let : CompleteSpace L := inferInstanceAs (CompleteSpace z.CompletedResidueField)
  let : IsUltrametricDist L := z.isUltrametricDist_completedResidueField
  let t₀ : L := z.residueMap t
  have ht₀ : ‖t₀‖ = ρ := (z.norm_residueMap t).trans z.normalized
  let : NontriviallyNormedField L :=
    { ‹NormedField L› with
      non_trivial := ⟨t₀⁻¹, by rw [norm_inv, ht₀]; exact (one_lt_inv₀ hρ₀).mpr hρ₁⟩ }
  let J := AlgebraicClosure L
  let : NormedField J := spectralNorm.normedField L J
  let : NormedAlgebra L J := spectralNorm.normedAlgebra L J
  let : IsUltrametricDist J := IsUltrametricDist.of_normedAlgebra L
  let C := UniformSpace.Completion J
  let : NormedField C := inferInstanceAs (NormedField (UniformSpace.Completion J))
  let : CompleteSpace C := inferInstanceAs (CompleteSpace (UniformSpace.Completion J))
  let : IsUltrametricDist C := inferInstanceAs (IsUltrametricDist (UniformSpace.Completion J))
  let j : L →+* C := UniformSpace.Completion.coeRingHom.comp (algebraMap L J)
  have hj (x : L) : ‖j x‖ = ‖x‖ := by
    exact (UniformSpace.Completion.norm_coe (algebraMap L J x)).trans (norm_algebraMap' J x)
  have hc : Continuous j := (AddMonoidHomClass.isometry_of_norm j hj).continuous
  let f := j.comp z.residueMap
  have hf : Continuous f := hc.comp z.continuous_residueMap
  have hnorm (a : S.carrier) : ‖f a‖ = z.seminorm a := (hj (z.residueMap a)).trans (z.norm_residueMap a)
  have htn : ‖f t‖ = ρ := (hnorm t).trans z.normalized
  let R := normedFieldTest C (f t) (htn ▸ hρ₁) (norm_pos_iff.mp (htn ▸ hρ₀))
    (f.comp S.algebraMapB) (fun b ↦ (hnorm _).trans_le (z.le_one_on_plus _ (S.map_mem_plus b)))
  let fR : S ⟶ R := ⟨f, hf, fun a ha ↦ (hnorm a).trans_le (z.le_one_on_plus a ha), rfl⟩
  exact ⟨R, fR, inferInstanceAs (Nontrivial C), fun a ha ↦ norm_eq_zero.mp ((hnorm a).trans ha)⟩

end JointWitnessHelpers

/-- Joint test of the tilt presentation, including a nonzero division
point of the standard polynomial and a nonconstant topologically nilpotent
parameter. Use the geometric special test with its coefficients forgotten. -/
theorem tilt_joint (M : IntegralModel c) :
    ∃ (e : CompletedTower (0 : Fq) (PowerSeries.X ^ D.w.p) ≃+* OL)
      (U : OverV D) (x : PuncturedTowerPoint M.action U.test)
      (y : TiltPoint A e U) (z : A.C) (T : TowerParameter D.w M),
      z ≠ 0 ∧ ltStep A z = 0 ∧ z ∈ ltIntegers A ∧
      U.ι D.w.π = 0 ∧ T.root (U.point x) 0 ≠ 0 ∧
      T.root (U.point x) 0 ≠ 1 ∧
      ∀ n, y.sharp n (e (residueStage D PowerSeries.X)) = T.root (U.point x) n := by
  obtain ⟨e⟩ := tilt_presentation A
  obtain ⟨T⟩ := towerParameter_nonempty D.w M
  obtain ⟨z, hz, hstep, hzint⟩ := exists_nonzero_lt_root A
  obtain ⟨B⟩ := LocalChart.laurentChart_nonempty (LocalChart.baseField D.w) (.integral 2 (by decide))
  obtain ⟨P⟩ := LocalChart.chartPoint_nonempty T B
  obtain ⟨s, hs⟩ := (LocalChart.unique_special_point P).exists
  have hp : (1 : ℝ) < D.w.p := by exact_mod_cast D.w.prime.one_lt
  obtain ⟨R, f, hR, hf⟩ := geometric_rankOne_test s
    (inv_pos.mpr (zero_lt_one.trans hp)) ((inv_lt_one₀ (zero_lt_one.trans hp)).mpr hp)
  let U : OverV D :=
    ⟨R, f.toRingHom.comp P.toV, f.continuous_toRingHom.comp P.continuous,
      fun b ↦ f.map_mem_plus _ (P.plus b), by
        rw [RingHom.comp_assoc, P.commutes]; exact f.commutes⟩
  let x := P.pt.map f
  obtain ⟨φ, hφ⟩ := ivFF A e M T U
  let : Nontrivial U.test.carrier := hR
  let t : U.test.carrier := T.root (U.point x) 0
  have ht := T.punctured (U.point x)
  have hunit : IsUnit t := ht.isUnit
  refine ⟨e, U, x, φ x, z, T, hz, hstep, hzint, hf _ hs, hunit.ne_zero, ?_, hφ x⟩
  intro he
  have h₁ : t = 1 := he
  have hlim : Filter.Tendsto (fun n : ℕ ↦ t ^ n) Filter.atTop (nhds 0) := ht.isTopologicallyNilpotent
  simp only [h₁, one_pow] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Masullo.PartIV.Chapter1.LocalCompletion
