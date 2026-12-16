module

public import Masullo.PartIV.Chapter1.IntermediateQuotientUnits
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_Imports

/-! Complete §IV.1.8 (2026-12-13), division by the cyclic group, p. 398. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F

open TauCeti TauCeti.ValuationSpectrum

variable (a : Generator D) (T : TowerParameter D.w M)
local notation "R" => CompletedTower D.w.π (divisionStep D.w M)
local notation "t" => T.equiv (towerStage D.w.π (PowerSeries.X ^ D.w.p) 0 PowerSeries.X)

/-- Paper: Complete IV.1.8.2, p. 398. Pullback on the formal division
ring by a nonzero integral scalar. Each division coordinate is acted on
by the completed formal module and the map is adically continuous. -/
structure FormalPull (M : IntegralModel c) (D : Place g) (x : (D.v.adicCompletion F)ˣ) where
  b : D.v.adicCompletionIntegers F
  value : (b : D.v.adicCompletion F) = x.val
  φ : CompletedTower D.w.π (divisionStep D.w M) →+* CompletedTower D.w.π (divisionStep D.w M)
  stage : ∀ n (f : PowerSeries (D.w.w.adicCompletionIntegers H)), φ (towerStage D.w.π (divisionStep D.w M) n f) =
    towerStage D.w.π (divisionStep D.w M) n (f.subst (series D M b))
  continuous : ∀ n : ℕ, ∃ m : ℕ, ∀ y ∈ towerIdeal D.w.π (divisionStep D.w M) ^ m,
    φ y ∈ towerIdeal D.w.π (divisionStep D.w M) ^ n

section RootLifting

variable {A S : Type} [CommRing A] [CommRing S] {p : ℕ}

-- A map on the union with nilpotent ideal of definition extends by a finite projection.
private theorem extend_root (I : Ideal A) (fg : I.FG)
    (φ : AdicCompletion I A →+* S)
    (hc : ∃ n : ℕ, (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker φ)
    (g : A →+* S) (hg : ∀ x, g x ^ p = φ (AdicCompletion.of I A x)) :
    ∃ ψ : AdicCompletion I A →+* S, (∀ x, ψ x ^ p = φ x) ∧
      (∀ x, ψ (AdicCompletion.of I A x) = g x) ∧
      ∃ n : ℕ, (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker ψ := by
  obtain ⟨m, hm⟩ := hc
  have hrad : I ≤ (RingHom.ker g).radical := by
    intro x hx
    refine ⟨m * p, RingHom.mem_ker.mpr ?_⟩
    rw [pow_mul, map_pow, hg]
    exact hm (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hx m))
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad fg
  let n := max k m
  let l := Ideal.Quotient.lift (I ^ n) g
    (fun _ h ↦ RingHom.mem_ker.mp (hk (Ideal.pow_le_pow_right (le_max_left k m) h)))
  let ψ := l.comp (AdicCompletion.evalₐ I n).toRingHom
  have he (x : A) : ψ (AdicCompletion.of I A x) = g x :=
    (congrArg l (AdicCompletion.evalₐ_of I n x)).trans (Ideal.Quotient.lift_mk _ _ _)
  have hn : (I ^ n).map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker ψ := by
    rw [← AdicCompletion.ker_evalₐ_eq_map_powTC fg n]
    intro x hx
    exact RingHom.mem_ker.mpr ((congrArg l (RingHom.mem_ker.mp hx)).trans (map_zero l))
  refine ⟨ψ, fun x ↦ ?_, he, n, hn⟩
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg n x
  have hψ := RingHom.mem_ker.mp (hn hy)
  have hφ := RingHom.mem_ker.mp (hm (Ideal.map_mono
    (Ideal.pow_le_pow_right (le_max_right k m)) hy))
  rw [map_sub, sub_eq_zero] at hψ hφ
  rw [hψ, hφ]
  exact (congrArg (fun z : S ↦ z ^ p) (he y)).trans (hg y)

-- A stage evaluation that kills the uniformizer descends coefficientwise.
private theorem residue_stage {V : Type} [CommRing V] [IsLocalRing V]
    (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    (d : PowerSeries V) (φ : DiscUnion d →+* S)
    (hz : φ (discStage d 0 (PowerSeries.C π)) = 0) (i : ℕ) :
    ∃ e : PowerSeries (IsLocalRing.ResidueField V) →+* S,
      ∀ P, e (PowerSeries.map (IsLocalRing.residue V) P) = φ (discStage d i P) := by
  let r := IsLocalRing.residue V
  have hC (i : ℕ) : φ (discStage d i (PowerSeries.C π)) = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      have h := discStage_succ d i (PowerSeries.C π)
      rw [PowerSeries.subst_C] at h
      exact (congrArg φ h).trans ih
  have hker : RingHom.ker (PowerSeries.map r) ≤ RingHom.ker (φ.comp (discStage d i)) := by
    intro P hP
    have hd : PowerSeries.C π ∣ P := by
      rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ]
      exact hP
    obtain ⟨Q, rfl⟩ := hd
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_mul, hC, zero_mul]
  have hs := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective
  exact ⟨_, RingHom.liftOfSurjective_comp_apply _ hs ⟨_, hker⟩⟩

-- On the root tower, shift one stage and take inverse Frobenius on coefficients.
private theorem union_root [Fact p.Prime] [CharP S p] {V : Type} [CommRing V] [IsLocalRing V]
    (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [PerfectRing (IsLocalRing.ResidueField V) p]
    (φ : DiscUnion (PowerSeries.X ^ p : PowerSeries V) →+* S)
    (hz : φ (discStage (PowerSeries.X ^ p) 0 (PowerSeries.C π)) = 0) :
    ∃ ψ : DiscUnion (PowerSeries.X ^ p : PowerSeries V) →+* S,
      (∀ x, ψ x ^ p = φ x) ∧ ψ (discStage (PowerSeries.X ^ p) 0 (PowerSeries.C π)) = 0 := by
  let k := IsLocalRing.ResidueField V
  let r := IsLocalRing.residue V
  let d : PowerSeries V := PowerSeries.X ^ p
  have hp := (Fact.out : p.Prime).ne_zero
  choose e he using residue_stage π hπ d φ hz
  have hnext (i : ℕ) (P : PowerSeries k) : e (i + 1) (PowerSeries.expand p hp P) = e i P := by
    obtain ⟨Q, rfl⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective P
    rw [← PowerSeries.map_expand, he, he, PowerSeries.expand_apply]
    exact congrArg φ (discStage_succ d i Q)
  let b : k →+* k := (frobeniusEquiv k p).symm.toRingHom
  let a := b.comp r
  let G (i : ℕ) := (e (i + 1)).comp (PowerSeries.map a)
  obtain ⟨ψ, hψ⟩ := DiscUnion.exists_lift d G (fun i P ↦ by
    dsimp only [G, RingHom.comp_apply, d]
    rw [← PowerSeries.expand_apply p hp, PowerSeries.map_expand, hnext])
  have hG (i : ℕ) (P : PowerSeries V) :
      ψ (discStage d i P) = e (i + 1) (PowerSeries.map a P) := hψ i P
  refine ⟨ψ, ?_, ?_⟩
  · have hmap (P : PowerSeries V) :
        PowerSeries.map (frobenius k p) (PowerSeries.map a P) = PowerSeries.map r P := by
      apply PowerSeries.ext
      intro n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
      exact (frobeniusEquiv k p).apply_symm_apply _
    have hfg : (frobenius S p).comp ψ = φ := by
      apply DiscUnion.hom_ext
      intro i P
      rw [RingHom.comp_apply, frobenius_def, hG,
        ← map_pow, ← PowerSeries.map_frobenius_expand p hp,
        PowerSeries.map_expand, hmap, hnext, he]
    exact fun x ↦ RingHom.congr_fun hfg x
  · have hr : r π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hπ ▸ Ideal.mem_span_singleton_self _)
    have ha : a π = 0 := (congrArg b hr).trans (map_zero b)
    rw [hG, PowerSeries.map_C, ha, map_zero, map_zero]

end RootLifting

section MultiplicativeLift

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

-- Teichmüller lifting fixes every element that already has compatible roots.
private theorem lift_from_roots (J : Ideal A) [IsAdicComplete J A] [CharP (A ⧸ J) p]
    (π : A) (f : ℕ → A →+* A ⧸ J) (hf : f 0 = Ideal.Quotient.mk J)
    (hs : ∀ n x, f (n + 1) x ^ p = f n x) (hz : ∀ n, f n π = 0) :
    ∃ L : A →* A, (∀ x y, π ∣ x - y → L x = L y) ∧
      ∀ x : Perfection A p, L (x.val 0) = x.val 0 := by
  let r : A →* Perfection (A ⧸ J) p :=
    { toFun := fun x ↦ ⟨fun n ↦ f n x, fun n ↦ hs n x⟩
      map_one' := Perfection.extMonoid fun n ↦ map_one (f n)
      map_mul' := fun x y ↦ Perfection.extMonoid fun n ↦ map_mul (f n) x y }
  refine ⟨(Perfection.teichmuller p J).comp r, fun x y h ↦ ?_, fun x ↦ ?_⟩
  · apply congrArg (Perfection.teichmuller p J)
    apply Perfection.extMonoid
    intro n
    have hdiv := map_dvd (f n) h
    rw [hz, map_sub, zero_dvd_iff, sub_eq_zero] at hdiv
    exact hdiv
  · have hpow (n : ℕ) (b : A) : f n (b ^ (p ^ n)) = Ideal.Quotient.mk J b := by
      induction n with
      | zero => rw [pow_zero, pow_one, hf]
      | succ n ih =>
        rw [pow_succ, pow_mul, map_pow, hs, ih]
    have hr : r (x.val 0) = Perfection.mapMonoidHom p (Ideal.Quotient.mk J).toMonoidHom x := by
      apply Perfection.extMonoid
      intro n
      have he : x.val n ^ (p ^ n) = x.val 0 := Perfection.coeffMonoidHom_pow_p_pow_self x n
      exact (congrArg (f n) he.symm).trans (hpow n (x.val n))
    rw [MonoidHom.comp_apply, hr]
    exact Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk

-- Use the full ideal (π, X) for completeness. Each successive root still kills π,
-- so the resulting multiplicative map depends only on reduction modulo π.
private theorem root_retraction {V : Type} [CommRing V] [IsLocalRing V]
    (π : V) (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π})
    [CharP (IsLocalRing.ResidueField V) p] [PerfectRing (IsLocalRing.ResidueField V) p]
    (hp : π ∣ (p : V)) :
    let d : PowerSeries V := PowerSeries.X ^ p
    let B := CompletedTower π d
    ∃ L : B →* B,
      (∀ x y, towerStage π d 0 (PowerSeries.C π) ∣ x - y → L x = L y) ∧
      ∀ x : Perfection B p, L (x.val 0) = x.val 0 := by
  let d : PowerSeries V := PowerSeries.X ^ p
  let A₀ := DiscUnion d
  let I := discIdeal π d
  let B := AdicCompletion I A₀
  let j := algebraMap A₀ B
  let J := I.map j
  let a := discStage d 0 (PowerSeries.C π)
  have fg : I.FG := Submodule.fg_span (Set.toFinite _)
  have : IsAdicComplete J B := (IsAdicComplete.map_algebraMap_iff (S := B) I B).mpr
    (AdicCompletion.isAdicComplete fg)
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨MonoidHom.id B, fun _ _ _ ↦ h.elim _ _, fun _ ↦ rfl⟩
  have hne : J ≠ ⊤ := (lt_of_le_of_lt (IsAdicComplete.le_jacobson J) (Ring.jacobson_lt_top B)).ne
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have ha : j a ∈ J := Ideal.mem_map_of_mem j (Ideal.subset_span (Set.mem_insert _ _))
  have : CharP (B ⧸ J) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (Ideal.Quotient.mk J)]
    have hd : j a ∣ (p : B) := by
      simpa only [map_natCast] using map_dvd j (map_dvd (discStage d 0) (map_dvd PowerSeries.C hp))
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_of_dvd _ hd ha)
  let C := {φ : B →+* B ⧸ J // φ (j a) = 0 ∧ ∃ n : ℕ, (I ^ n).map j ≤ RingHom.ker φ}
  let z : C := ⟨Ideal.Quotient.mk J, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
    1, by rw [pow_one]; exact fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩
  have step (φ : C) : ∃ ψ : C, ∀ x, ψ.val x ^ p = φ.val x := by
    obtain ⟨g, hg, hz⟩ := union_root (p := p) π hπ (φ.val.comp j) φ.property.1
    obtain ⟨ψ, hs, he, hc⟩ := extend_root I fg φ.val φ.property.2 g hg
    exact ⟨⟨ψ, (he a).trans hz, hc⟩, hs⟩
  choose advance hn using step
  let f (n : ℕ) := advance^[n] z
  have hs (n : ℕ) (x : B) : (f (n + 1)).val x ^ p = (f n).val x := by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact hn _ x
  obtain ⟨L, hL, hfix⟩ := lift_from_roots (p := p) J (j a) (fun n ↦ (f n).val) rfl hs
    (fun n ↦ (f n).property.1)
  refine ⟨L, fun x y h ↦ hL x y ?_, hfix⟩
  rw [towerStage_apply] at h
  exact h

end MultiplicativeLift

section ScalarPullback

-- Present all stages, with the tautological first-power approximation.
private theorem extend_substitution {V : Type} [CommRing V] (π : V) (f g : PowerSeries V)
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0)
    (comm : ∀ P : PowerSeries V, PowerSeries.subst g (P.subst f : PowerSeries V) =
      PowerSeries.subst f (P.subst g : PowerSeries V)) :
    ∃ e : CompletedTower π f →+* CompletedTower π f,
      (∀ i P, e (towerStage π f i P) = towerStage π f i (P.subst g)) ∧
      (towerIdeal π f).map e ≤ towerIdeal π f := by
  have makeHom (b : PowerSeries V) (hb : b.constantCoeff = 0) :
      ∃ σ : PowerSeries V →+* PowerSeries V, ∀ P, σ P = P.subst b :=
    ⟨(PowerSeries.substAlgHom («R» := V) (.of_constantCoeff_zero' hb)).toRingHom,
      fun P ↦ congrFun (PowerSeries.coe_substAlgHom («R» := V) (.of_constantCoeff_zero' hb)) P⟩
  obtain ⟨L, hL⟩ := makeHom f hf
  obtain ⟨G, hG⟩ := makeHom g hg
  have C := chart_chain π 1 0 f L L hL (fun _ ↦ rfl)
    (fun x ↦ by rw [hL, PowerSeries.subst_C]; rfl)
    (fun P ↦ by rw [hL, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hf,
      Algebra.algebraMap_self_apply])
    (fun P ↦ ⟨L P, by rw [pow_one, sub_self]; exact dvd_zero _⟩)
  let J := towerIdeal π f
  have : IsAdicComplete J (CompletedTower π f) := C.complete
  let s (i : ℕ) := (towerStage π f i).comp G
  have hs (i : ℕ) (P : PowerSeries V) :
      s i P = towerStage π f i (P.subst g) := congrArg (towerStage π f i) (hG P)
  have hc (i : ℕ) (P : PowerSeries V) : s (i + 1) (L P) = s i P := by
    rw [hs, hs, hL, comm, towerStage_succ]
  have hπ : s 0 (PowerSeries.C π) ∈ J := by
    rw [hs, PowerSeries.subst_C]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hx : s 0 PowerSeries.X ∈ J := by
    rw [hs, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hg)]
    exact Ideal.mem_of_dvd J (map_dvd (towerStage π f 0) (PowerSeries.X_dvd_iff.mpr hg))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨e, he, he'⟩ := C.extend J s hc hπ hx
  refine ⟨e, fun i P ↦ ?_, Ideal.map_le_iff_le_comap.mpr he⟩
  simpa only [Nat.zero_add, mul_one] using (he' i P).trans (hs i P)

private theorem formalPull_exists {x : Eˣ} (b : D.v.adicCompletionIntegers F)
    (hb : (b : E) = x.val) : ∃ f : FormalPull M D x, f.b = b := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  have hd : divisionStep D.w M = series D M (D.w.p : D.v.adicCompletionIntegers F) := by
    simpa only [series, divisionStep, map_natCast] using
      ((completedAction_spec D M).1 (D.w.p : 𝓞 F)).symm
  have h0 : (series D M b).constantCoeff = 0 := ((completedAction D M).act b).zero_constantCoeff
  have hf : (divisionStep D.w M).constantCoeff = 0 := by
    rw [hd]
    exact ((completedAction D M).act _).zero_constantCoeff
  obtain ⟨e, he, hI⟩ := extend_substitution D.w.π (divisionStep D.w M) (series D M b) hf h0
    (fun P ↦ by
      rw [hd, series, series, PowerSeries.subst_comp_subst_apply
        ((completedAction D M).act _).hasSubst ((completedAction D M).act _).hasSubst,
        PowerSeries.subst_comp_subst_apply ((completedAction D M).act _).hasSubst
          ((completedAction D M).act _).hasSubst, ← (completedAction D M).act_mul_toPowerSeries,
          ← (completedAction D M).act_mul_toPowerSeries, mul_comm])
  refine ⟨⟨b, hb, e, he, fun n ↦ ⟨n, fun y hy ↦ ?_⟩⟩, rfl⟩
  have h := Ideal.mem_map_of_mem e hy
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hI n h

private theorem scalar_stage_X {x : Eˣ} (f : FormalPull M D x)
    {b : D.v.adicCompletionIntegers F} (hb : f.b = b) (i : ℕ) :
    f.φ (towerStage D.w.π (divisionStep D.w M) i PowerSeries.X) =
      towerStage D.w.π (divisionStep D.w M) i (series D M b) := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  have hX : (PowerSeries.X : PowerSeries (D.w.w.adicCompletionIntegers H)).subst
      (series D M b) = series D M b := PowerSeries.subst_X ((completedAction D M).act b).hasSubst
  rw [f.stage, hb, hX]

end ScalarPullback

section ParameterAction

-- Transport the multiplicative lift to the given division tower.
private theorem parameter_lift :
    ∃ L : R →* R, (∀ x y, towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∣
      x - y → L x = L y) ∧ ∀ ψ : R →+* R, L (ψ t) = ψ t := by
  let V := D.w.w.adicCompletionIntegers H
  let d : PowerSeries V := PowerSeries.X ^ D.w.p
  have hπ : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
  have hp : (D.w.p : V) ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal _).mpr fun h ↦
      (D.w.w.isUnit_natCast_adicCompletionIntegers_iff D.w.p).mp h D.w.above
  have : Fact D.w.p.Prime := ⟨D.w.prime⟩
  have : CharP (IsLocalRing.ResidueField V) D.w.p :=
    D.w.w.charP_residueField_adicCompletionIntegers _ D.w.above
  obtain ⟨L, hL, hfix⟩ := root_retraction (p := D.w.p) D.w.π hπ
    (Ideal.mem_span_singleton.mp (hπ ▸ hp))
  let e := T.equiv
  refine ⟨e.toMonoidHom.comp (L.comp e.symm.toMonoidHom), fun x y h ↦ ?_, fun ψ ↦ ?_⟩
  · have he : e.symm (towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π)) =
        towerStage D.w.π d 0 (PowerSeries.C D.w.π) :=
      e.symm_apply_eq.mpr (T.constants D.w.π).symm
    have hdiv := map_dvd e.symm h
    rw [he, map_sub] at hdiv
    exact congrArg e (hL _ _ hdiv)
  · let z (i : ℕ) := e.symm (ψ (e (towerStage D.w.π d i PowerSeries.X)))
    have hz (i : ℕ) : z (i + 1) ^ D.w.p = z i := by
      have h := towerStage_succ D.w.π (PowerSeries.X ^ D.w.p : PowerSeries V) i PowerSeries.X
      rw [PowerSeries.subst_X (PowerSeries.HasSubst.X_pow D.w.prime.ne_zero), map_pow] at h
      dsimp only [z]
      rw [← map_pow, ← map_pow, ← map_pow, h]
    have h0 : L (z 0) = z 0 := hfix ⟨z, hz⟩
    exact (congrArg e h0).trans (e.apply_symm_apply (ψ t))

-- The lifted parameter and its pullback both have compatible roots.
-- Applying the multiplicative lift to the stage-zero congruence gives equality.
private theorem lift_parameter_factor {x : Eˣ} (f : FormalPull M D x) (n : ℕ)
    (u : Rˣ) (h : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∣
      f.φ (towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X) -
        towerStage D.w.π (divisionStep D.w M) 0 PowerSeries.X ^ n * u.val) :
    ∃ ε : Rˣ, f.φ t = t ^ n * ε.val := by
  let σ := towerStage D.w.π (divisionStep D.w M) 0
  let π := σ (PowerSeries.C D.w.π)
  have hd : π ∣ t - σ PowerSeries.X := Ideal.mem_span_singleton.mp T.mod_pi
  have hf : f.φ π = π := by
    have he := f.stage 0 (PowerSeries.C D.w.π)
    rw [PowerSeries.subst_C] at he
    exact he
  have hm := map_dvd f.φ hd
  rw [hf, map_sub] at hm
  obtain ⟨L, hL, hfix⟩ := parameter_lift T
  have ht : L (σ PowerSeries.X) = t := (hL _ _ hd).symm.trans (hfix (RingHom.id _))
  refine ⟨u.map L, ?_⟩
  calc
    f.φ t = L (f.φ t) := (hfix f.φ).symm
    _ = L (f.φ (σ PowerSeries.X)) := hL _ _ hm
    _ = L (σ PowerSeries.X ^ n * u.val) := hL _ _ h
    _ = t ^ n * L u.val := by rw [map_mul, map_pow, ht]

end ParameterAction

section UniformizerAction

private theorem generator_integral :
    ∃ b : D.v.adicCompletionIntegers F, (b : E) = a.localScalar.val ∧ Associated D.π b := by
  let v : Valuation E (WithZero (Multiplicative ℤ)) := Valued.v
  have hne : v (a.localScalar : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.localScalar.ne_zero
  have hlog : -WithZero.log (v (a.localScalar : E)) = 1 := a.order
  have hv : v (a.localScalar : E) = WithZero.exp (-1 : ℤ) :=
    (WithZero.exp_log hne).symm.trans (congrArg WithZero.exp (neg_eq_iff_eq_neg.mp hlog))
  let b : D.v.adicCompletionIntegers F :=
    ⟨a.localScalar.val, hv.le.trans (WithZero.exp_le_one_iff.mpr (by decide))⟩
  have hb : Irreducible b := (IsDiscreteValuationRing.irreducible_iff_uniformizer b).mpr
    (TauCeti.isUniformizer_adicCompletion_iff.mpr hv).is_generator
  exact ⟨b, rfl, IsDiscreteValuationRing.associated_of_irreducible _ D.prime hb⟩

private theorem height_factor {V : Type} [CommRing V] [IsLocalRing V] (π : V)
    (hπ : IsLocalRing.maximalIdeal V = Ideal.span {π}) {q : ℕ} (hq : q ≠ 0)
    (P : PowerSeries V) (u : PowerSeries (IsLocalRing.ResidueField V))
    (hu : u.constantCoeff = 0) (hu' : IsUnit (PowerSeries.coeff 1 u))
    (h : P.map (IsLocalRing.residue V) = u.subst (PowerSeries.X ^ q)) :
    ∃ Q : PowerSeries V, IsUnit Q ∧ PowerSeries.C π ∣ P - PowerSeries.X ^ q * Q := by
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.mpr hu
  have hw' : IsUnit w.constantCoeff := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hw]
    exact hu'
  let r := IsLocalRing.residue V
  obtain ⟨Q, hQ⟩ := PowerSeries.map_surjective r Ideal.Quotient.mk_surjective
    (PowerSeries.expand q hq w)
  refine ⟨Q, PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_map_unit r _ ?_), ?_⟩
  · rw [← PowerSeries.constantCoeff_map, hQ, PowerSeries.constantCoeff_expand]
    exact hw'
  · rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, ← hπ]
    suffices PowerSeries.map r (P - PowerSeries.X ^ q * Q) = 0 from this
    have he : PowerSeries.map r P = PowerSeries.expand q hq u :=
      h.trans (PowerSeries.expand_apply q hq u).symm
    rw [map_sub, he, hw, map_mul, PowerSeries.expand_X, map_mul, map_pow,
      PowerSeries.map_X, hQ, sub_self]

private theorem generator_factor (b : D.v.adicCompletionIntegers F) (hb : Associated D.π b) :
    ∃ Q : PowerSeries (D.w.w.adicCompletionIntegers H), IsUnit Q ∧
      PowerSeries.C D.w.π ∣ series D M b - PowerSeries.X ^ D.q * Q := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  have hass : Associated (series D M D.π) (series D M b) :=
    associated_of_dvd_dvd ((completedAction D M).act_dvd_act_of_dvd hb.dvd)
      ((completedAction D M).act_dvd_act_of_dvd hb.dvd')
  obtain ⟨v, hv⟩ := hass
  obtain ⟨u, hu, hu', h⟩ := height_one D M
  obtain ⟨Q, hQ, hdiv⟩ := height_factor D.w.π
    (TauCeti.isUniformizer_adicCompletion_iff.mpr D.w.uniformizer).is_generator
    (Nat.ne_of_gt (Nat.zero_lt_of_lt D.q_spec.1)) (series D M D.π) u hu hu' h
  refine ⟨Q * v.val, hQ.mul v.isUnit, ?_⟩
  rw [← hv, ← mul_assoc, ← sub_mul]
  exact hdiv.mul_right _

end UniformizerAction

/-- Paper: Complete IV.1.8.2, p. 398. The uniformizer identity in the
formal ring itself, for the given module over the integers of K. -/
theorem uniformizer_parameter :
    ∃ (f : FormalPull M D a.localScalar) (ε : Rˣ), f.φ t = t ^ D.q * ε.val := by
  obtain ⟨b, hb, ha⟩ := generator_integral a
  obtain ⟨f, hf⟩ := formalPull_exists (M := M) (D := D) (x := a.localScalar) b hb
  obtain ⟨Q, hQ, hd⟩ := generator_factor (M := M) (D := D) b ha
  let σ := towerStage D.w.π (divisionStep D.w M) 0
  obtain ⟨u, hu⟩ := hQ.map σ
  have hx : f.φ (σ PowerSeries.X) = σ (series D M b) := scalar_stage_X f hf 0
  have hm := map_dvd σ hd
  rw [map_sub, map_mul, map_pow, ← hu, ← hx] at hm
  obtain ⟨ε, hε⟩ := lift_parameter_factor T f D.q u hm
  exact ⟨f, ε, hε⟩

/-- Paper: Complete IV.1.8.2, p. 398. Units act on the same formal parameter by unit multiples. -/
theorem unit_parameter (u : D.units) :
    ∃ (f : FormalPull M D u.val) (ε : Rˣ), f.φ t = t * ε.val := by
  let : Algebra (D.v.adicCompletionIntegers F) (D.w.w.adicCompletionIntegers H) :=
    D.loc.intMap.toAlgebra
  obtain ⟨b, hb⟩ := u.property
  let y := series D M b.val
  have h0 : y.constantCoeff = 0 := ((completedAction D M).act b.val).zero_constantCoeff
  obtain ⟨P, hP⟩ := PowerSeries.X_dvd_iff.mpr h0
  have hP₁ : P.constantCoeff = D.loc.intMap b.val := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0, ← hP]
    exact (completedAction D M).coeff_one_act b.val
  have hp : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP₁ ▸ b.isUnit.map D.loc.intMap)
  obtain ⟨f, hf⟩ := formalPull_exists (M := M) (D := D) (x := u.val) b.val (congrArg Units.val hb)
  let σ := towerStage D.w.π (divisionStep D.w M) 0
  obtain ⟨v, hv⟩ := hp.map σ
  have hx : f.φ (σ PowerSeries.X) = σ PowerSeries.X * v.val :=
    (scalar_stage_X f hf 0).trans ((congrArg σ hP).trans (by rw [map_mul, hv]))
  have hd : towerStage D.w.π (divisionStep D.w M) 0 (PowerSeries.C D.w.π) ∣
      f.φ (σ PowerSeries.X) - σ PowerSeries.X ^ 1 * v.val := by
    rw [pow_one, hx, sub_self]
    exact dvd_zero _
  obtain ⟨ε, hε⟩ := lift_parameter_factor T f 1 v hd
  rw [pow_one] at hε
  exact ⟨f, ε, hε⟩

/-- Paper: Complete IV.1.8.2, p. 398. Evaluation of the formal pullback agrees with translation. -/
theorem formalPull_eval {x : Eˣ} (f : FormalPull M D x) (U : IntegralLocalTest M D.w.w) :
    T.root (translate D x U) 0 = (existsUnique_towerEvaluation D.w U).exists.choose (f.φ t) :=
  by sorry

/-- Paper: Complete IV.1.8.2, p. 398. The cyclic presentation of M on
generic fibres. On S it retains the specified generator isomorphism.
The subgroup of powers has discrete induced topology. -/
@[expose] def cyclic (a : Generator D) (B : Base D) : Presentation D :=
  ⟨B, Subgroup.zpowers a.localScalar⟩

/-- Paper: Complete IV.1.8.2, p. 398. The powers of a form a discrete subgroup. -/
theorem cyclic_discrete : DiscreteTopology (Subgroup.zpowers a.localScalar) := by
  let v : Valuation E (WithZero (Multiplicative ℤ)) := Valued.v
  have hne : v (a.localScalar : E) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.localScalar.ne_zero
  have hlog : -WithZero.log (v (a.localScalar : E)) = 1 := a.order
  have hv : v (a.localScalar : E) = WithZero.exp (-1 : ℤ) :=
    (WithZero.exp_log hne).symm.trans (congrArg WithZero.exp (neg_eq_iff_eq_neg.mp hlog))
  have hpre : Subtype.val ⁻¹' (D.units : Set Eˣ) = ({1} : Set (Subgroup.zpowers a.localScalar)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
      obtain ⟨u, hu⟩ := (show (x : Eˣ) ∈ D.units from hx)
      have hunit : v ((u : D.v.adicCompletionIntegers F) : E) = 1 :=
        HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
      have he : (a.localScalar ^ n : Eˣ) = Units.map (D.v.adicCompletionIntegers F).subtype u :=
        hn.trans hu.symm
      have hp : v ((a.localScalar ^ n : Eˣ) : E) = 1 :=
        (congrArg (fun b : Eˣ ↦ v (b : E)) he).trans hunit
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hv, ← WithZero.exp_zsmul,
        zsmul_eq_mul, Int.cast_id, mul_neg_one, ← WithZero.exp_zero, WithZero.exp_inj,
        neg_eq_zero] at hp
      rw [hp, zpow_zero] at hn
      exact Set.mem_singleton_iff.mpr (Subtype.ext hn.symm)
    · rintro (rfl : x = 1)
      exact D.units.one_mem
  exact discreteTopology_of_isOpen_singleton_one
    (hpre ▸ D.density.2.2.1.preimage continuous_subtypeVal)

section BandProofs

open Topology

private theorem stage_constant (v : ChartPlace H) (f : PowerSeries (v.w.adicCompletionIntegers H))
    (i : ℕ) (b : v.w.adicCompletionIntegers H) :
    towerStage v.π f i (PowerSeries.C b) = towerStage v.π f 0 (PowerSeries.C b) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := towerStage_succ v.π f i (PowerSeries.C b)
    rw [PowerSeries.subst_C] at h
    exact h.trans ih

private theorem towerEvaluation_mem_plus (U : IntegralLocalTest M D.w.w)
    {φ : R →+* U.test.carrier} (hφ : IsTowerEvaluation D.w U φ) (x : R) :
    φ x ∈ U.test.plus := by
  obtain ⟨n, hn⟩ :=
    hφ.continuous U.test.plus (U.test.isOpen_plus.mem_nhds U.test.plus.zero_mem)
  obtain ⟨i, P, hP⟩ := chart_stage_approx D.w.π (divisionStep D.w M) x n
  let σ := towerStage D.w.π (divisionStep D.w M) i
  let ψ := φ.comp σ
  let z := U.pt.coord ⟨D.w.p ^ i, pow_pos D.w.prime.pos i⟩
  have hz : z ∈ U.test.plus :=
    U.test.mem_plus_of_isTopologicallyNilpotent (U.pt.isTopologicallyNilpotent _)
  have hC : ψ.comp PowerSeries.C = U.toV :=
    RingHom.ext fun b ↦ (congrArg φ (stage_constant D.w _ i b)).trans (hφ.constants b)
  obtain ⟨m, hm⟩ := chart_stage_radical D.w M i
  have hp : ψ ((PowerSeries.trunc (m * n) P : PowerSeries _)) ∈ U.test.plus := by
    rw [PowerSeries.ringHom_coe_eq_eval₂, hC, show ψ PowerSeries.X = z from hφ.coord i,
      PowerSeries.eval₂_trunc_eq_sum_range]
    exact U.test.plus.sum_mem fun j _ ↦ U.test.plus.mul_mem (U.map_plus _) (U.test.plus.pow_mem hz j)
  have ht : σ (PowerSeries.X ^ (m * n) * PowerSeries.mk
      (fun j ↦ PowerSeries.coeff (j + m * n) P)) ∈ towerIdeal D.w.π (divisionStep D.w M) ^ n := by
    rw [map_mul, map_pow, pow_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hm n)
  have hsum := congrArg ψ (P.eq_X_pow_mul_shift_add_trunc (m * n))
  have hstage : ψ P ∈ U.test.plus := by
    rw [hsum, map_add]
    exact U.test.plus.add_mem (hn _ ht) hp
  have hdiff := hn _ hP
  rw [map_sub] at hdiff
  have hstage' : φ (towerStage D.w.π (divisionStep D.w M) i P) ∈ U.test.plus := hstage
  exact sub_add_cancel (φ x) _ ▸ U.test.plus.add_mem hdiff hstage'

private theorem root_uniformizer_multiple (U : IntegralLocalTest M D.w.w) :
    ∃ ε : U.test.plusˣ,
      T.root (translate D a.localScalar U) 0 =
        T.root U 0 ^ D.q * (ε.val : U.test.carrier) := by
  obtain ⟨f, ε, hε⟩ := uniformizer_parameter a T
  let φ := (existsUnique_towerEvaluation D.w U).exists.choose
  have hφ : IsTowerEvaluation D.w U φ := (existsUnique_towerEvaluation D.w U).exists.choose_spec
  let φplus := φ.codRestrict U.test.plus (towerEvaluation_mem_plus U hφ)
  refine ⟨ε.map φplus.toMonoidHom, (formalPull_eval T f U).trans ?_⟩
  exact (congrArg φ hε).trans (by rw [map_mul, map_pow]; rfl)

private theorem translate_identity (U : IntegralLocalTest M D.w.w) : translate D 1 U = U := by
  have h : translate D 1 U = U.scalarAct (1 : Fˣ) := by
    simpa only [map_one] using translate_global D (1 : Fˣ) U
  exact h.trans (congrArg (fun x : PuncturedTowerPoint M.action U.test ↦
    { U with pt := x }) (one_smul (Fˣ) U.pt))

private theorem root_congr (T : TowerParameter D.w M) {U W : IntegralLocalTest M D.w.w}
    (h : U = W) : HEq (T.root U 0) (T.root W 0) := by
  cases h
  rfl

private theorem band_iff_witness (U : IntegralLocalTest M D.w.w) {N : ℕ} (hN : 1 < N) :
    Band T N U ↔ ∃ b ∈ U.test.plus, U.toV D.w.π = T.root U 0 ^ N * b :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hN, h⟩⟩

private theorem band_mul_unit {S : Type*} [CommRing S] (P : Subring S)
    (u : Pˣ) {x r : S} {n : ℕ} :
    (∃ b ∈ P, r = (x * (u.val : S)) ^ n * b) ↔ ∃ b ∈ P, r = x ^ n * b := by
  have hu : (u.val : S) * (u⁻¹.val : S) = 1 := Units.mul_inv (u.map P.subtype.toMonoidHom)
  constructor
  · rintro ⟨b, hb, he⟩
    refine ⟨(u.val : S) ^ n * b, P.mul_mem (P.pow_mem u.val.property _) hb, ?_⟩
    simpa only [mul_pow, mul_assoc] using he
  · rintro ⟨b, hb, he⟩
    refine ⟨(u⁻¹.val : S) ^ n * b, P.mul_mem (P.pow_mem u⁻¹.val.property _) hb, ?_⟩
    rw [he, mul_pow, mul_assoc, ← mul_assoc ((u.val : S) ^ n), ← mul_pow, hu, one_pow, one_mul]

end BandProofs

/-- Paper: Complete IV.1.8.2, p. 398. The rational bands of §IV.1.6
contract by the denominator q under b = [a]⁻¹. -/
theorem band_image (N : ℕ) (hN : 1 < N) (U : IntegralLocalTest M D.w.w) :
    Band T N U ↔ Band T (D.q * N) (translate D a.localScalar⁻¹ U) := by
  let W := translate D a.localScalar⁻¹ U
  have hqN : 1 < D.q * N := hN.trans_le
    (Nat.le_mul_of_pos_left N (Nat.zero_lt_of_lt D.q_spec.1))
  have hcancel : translate D a.localScalar W = U := by
    dsimp only [W]
    rw [← translate_mul, mul_inv_cancel, translate_identity]
  obtain ⟨ε, hε⟩ := root_uniformizer_multiple a T W
  let x : W.test.carrier := T.root U 0
  have hroot : x = T.root (translate D a.localScalar W) 0 :=
    eq_of_heq (root_congr T hcancel.symm)
  have he : x = T.root W 0 ^ D.q * (ε.val : W.test.carrier) := hroot.trans hε
  have hU : Band T N U ↔ ∃ b ∈ W.test.plus, W.toV D.w.π = x ^ N * b :=
    band_iff_witness T U hN
  refine hU.trans (Iff.trans ?_ (band_iff_witness T W hqN).symm)
  rw [he, pow_mul]
  exact band_mul_unit W.test.plus ε

section ExhaustionProof

open Filter Topology

-- Keep the unit factor inside the plus ring at each iteration.
private theorem iterated_root_multiple (U : IntegralLocalTest M D.w.w) (j : ℕ) :
    ∃ ε : U.test.plusˣ, T.root (translate D (a.localScalar ^ j) U) 0 =
      T.root U 0 ^ (D.q ^ j) * (ε.val : U.test.carrier) := by
  induction j with
  | zero =>
    have h : translate D (a.localScalar ^ 0) U = U := by rw [pow_zero, translate_identity]
    have he : @Eq U.test.carrier (T.root (translate D (a.localScalar ^ 0) U) 0) (T.root U 0) :=
      eq_of_heq (root_congr T h)
    refine ⟨1, he.trans ?_⟩
    simp only [pow_zero, pow_one, Units.val_one, Subring.coe_one, mul_one]
  | succ j ih =>
    let W := translate D (a.localScalar ^ j) U
    obtain ⟨ε, hε⟩ := ih
    obtain ⟨δ, hδ⟩ := root_uniformizer_multiple a T W
    have h : translate D (a.localScalar ^ (j + 1)) U = translate D a.localScalar W := by
      rw [pow_succ', translate_mul]
    let x : U.test.carrier := T.root W 0
    let y : U.test.carrier := T.root (translate D a.localScalar W) 0
    have hw : x = T.root U 0 ^ (D.q ^ j) * (ε.val : U.test.carrier) := hε
    have hy : @Eq U.test.carrier (T.root (translate D (a.localScalar ^ (j + 1)) U) 0) y :=
      eq_of_heq (root_congr T h)
    let δ' : U.test.plusˣ := δ
    refine ⟨ε ^ D.q * δ', hy.trans ?_⟩
    calc
      y = x ^ D.q * (δ'.val : U.test.carrier) := hδ
      _ = T.root U 0 ^ (D.q ^ (j + 1)) * (((ε ^ D.q * δ').val : U.test.plus) : U.test.carrier) := by
        rw [pow_succ, pow_mul, hw, mul_pow, Units.val_mul, Subring.coe_mul,
          Units.val_pow_eq_pow_val, Subring.coe_pow, mul_assoc]

private theorem uniformizer_nilpotent (U : IntegralLocalTest M D.w.w) :
    IsTopologicallyNilpotent (U.toV D.w.π) := by
  have hπ : IsTopologicallyNilpotent D.w.π := tendsto_subtype_rng.mpr
    (Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le)
  exact hπ.map U.continuous_toV

-- The candidate quotient is integral since its e-th power belongs to the plus ring.
private theorem witness_of_power_multiple (S : UniformTateTest (𝓞 H)) (s : S.carrier)
    (u v : S.carrierˣ) (ε : S.plusˣ) (N e : ℕ) (he : 0 < e)
    (hu : v ^ e * ε.map S.plus.subtype.toMonoidHom = u)
    (hb : s ^ e * (↑u⁻¹ : S.carrier) ^ N ∈ S.plus) :
    ∃ b ∈ S.plus, s = (v : S.carrier) ^ N * b := by
  let w := ε.map S.plus.subtype.toMonoidHom
  have hi : v⁻¹ ^ e = u⁻¹ * w := by
    have hw : v ^ e * w = u := hu
    rw [inv_pow, ← hw, mul_inv_rev, mul_comm w⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hi' : (↑v⁻¹ : S.carrier) ^ e = (↑u⁻¹ : S.carrier) * (ε.val : S.carrier) := by
    have hw : (w : S.carrier) = (ε.val : S.carrier) := rfl
    have h : ((v⁻¹ ^ e : S.carrierˣ) : S.carrier) = ((u⁻¹ * w : S.carrierˣ) : S.carrier) :=
      congrArg Units.val hi
    rw [Units.val_pow_eq_pow_val, Units.val_mul, hw] at h
    exact h
  let b := s * (↑v⁻¹ : S.carrier) ^ N
  have hbe : b ^ e ∈ S.plus := by
    dsimp only [b]
    rw [mul_pow, ← pow_mul, Nat.mul_comm N e, pow_mul, hi', mul_pow, ← mul_assoc]
    exact S.plus.mul_mem hb (S.plus.pow_mem ε.val.property _)
  refine ⟨b, S.isIntegrallyClosed_plus b (IsIntegral.of_pow he ?_), ?_⟩
  · let e' : S.plus := ⟨b ^ e, hbe⟩
    exact (isIntegral_algebraMap (x := e') : IsIntegral S.plus (algebraMap S.plus S.carrier e'))
  · dsimp only [b]
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one]

end ExhaustionProof

/-- Paper: Complete IV.1.8.2, p. 398. The inverse translates of the band exhaust the puncture. -/
theorem band_exhaust (N : ℕ) (hN : 1 < N) (U : IntegralLocalTest M D.w.w) :
    ∃ j : ℕ, Band T N (translate D (a.localScalar⁻¹ ^ j) U) := by
  obtain ⟨u, hu⟩ := (T.punctured U).isUnit
  have hlim := (uniformizer_nilpotent U).comp (tendsto_pow_atTop_atTop_of_one_lt D.q_spec.1)
  have hlim' := hlim.mul_const ((↑u⁻¹ : U.test.carrier) ^ N)
  rw [zero_mul] at hlim'
  obtain ⟨j, hj⟩ :=
    (hlim'.eventually_mem (U.test.isOpen_plus.mem_nhds U.test.plus.zero_mem)).exists
  let W := translate D (a.localScalar⁻¹ ^ j) U
  obtain ⟨v, hv⟩ := (T.punctured W).isUnit
  have hcancel : translate D (a.localScalar ^ j) W = U := by
    dsimp only [W]
    rw [← translate_mul, inv_pow, mul_inv_cancel, translate_identity]
  obtain ⟨ε, hε⟩ := iterated_root_multiple a T W j
  let u' : W.test.carrierˣ := u
  have hroot : (T.root U 0 : W.test.carrier) = T.root (translate D (a.localScalar ^ j) W) 0 :=
    eq_of_heq (root_congr T hcancel.symm)
  have hprod : v ^ (D.q ^ j) * ε.map W.test.plus.subtype.toMonoidHom = u' := by
    apply Units.ext
    exact (congrArg (fun y : W.test.carrier ↦ y ^ (D.q ^ j) * (ε.val : W.test.carrier)) hv).trans
      (hε.symm.trans (hroot.symm.trans hu.symm))
  refine ⟨j, (band_iff_witness T W hN).mpr ?_⟩
  rw [← hv]
  exact witness_of_power_multiple W.test _ u' v ε N _ (pow_pos (Nat.zero_lt_of_lt D.q_spec.1) _)
    hprod hj

variable {B : Base D}

section RadiusProof

open Filter Topology

private theorem generic_uniformizer_unit (U : X M B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : IsUnit (U.toV D.w.π) := by
  have hn : (D.w.π : D.w.w.adicCompletion H) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  rcases hB with rfl | ⟨A, rfl⟩
  · rw [← RingHom.congr_fun U.comm D.w.π]
    exact hn.isUnit.map U.coeff
  · rw [← RingHom.congr_fun U.comm D.w.π]
    exact (hn.isUnit.map A.inc).map U.coeff

private theorem seminorm_in_open_unit_interval {S : UniformTateTest (𝓞 H)}
    {p : S.carrier} {r : ℝ} (x : RankOneSpectrum S p r) {b : S.carrier}
    (hu : IsUnit b) (hn : IsTopologicallyNilpotent b) :
    0 < x.seminorm b ∧ x.seminorm b < 1 := by
  refine ⟨lt_of_le_of_ne (apply_nonneg x.seminorm b) (hu.map x.seminorm).ne_zero.symm, ?_⟩
  have hlim := (x.continuous_seminorm.tendsto 0).comp hn
  rw [map_zero] at hlim
  simpa only [abs_of_nonneg (apply_nonneg x.seminorm b)] using
    tendsto_pow_atTop_nhds_zero_iff.mp (hlim.congr fun k ↦ map_pow x.seminorm b k)

private theorem seminorm_of_plus_unit {S : UniformTateTest (𝓞 H)}
    {p : S.carrier} {r : ℝ} (x : RankOneSpectrum S p r) (u : S.plusˣ) :
    x.seminorm (u.val : S.carrier) = 1 := by
  have hm : (u.val : S.carrier) * (u⁻¹.val : S.carrier) = 1 :=
    Units.mul_inv (u.map S.plus.subtype.toMonoidHom)
  have h := congrArg x.seminorm hm
  rw [map_mul, map_one] at h
  refine le_antisymm (x.le_one_on_plus _ u.val.property) ?_
  calc
    1 = x.seminorm (u.val : S.carrier) * x.seminorm (u⁻¹.val : S.carrier) := h.symm
    _ ≤ x.seminorm (u.val : S.carrier) * 1 :=
      mul_le_mul_of_nonneg_left (x.le_one_on_plus _ u⁻¹.val.property) (apply_nonneg _ _)
    _ = x.seminorm (u.val : S.carrier) := mul_one _

end RadiusProof

/-- Paper: Complete IV.1.8.2, p. 398. Radius on rank-one points with
both logarithms strictly negative. The point is evaluated on the same
test before and after translation. -/
theorem radius (U : X M B) {π : U.test.carrier} {r : ℝ} (x : RankOneSpectrum U.test π r)
    (hr : 0 < r) (hr' : r < 1) (hπ : Huber.IsPseudoUniformizer π)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    let s := x.seminorm (U.toV D.w.π)
    let y := x.seminorm (T.root U.toIntegralLocalTest 0)
    let z := x.seminorm (T.root (translate D a.localScalar U.toIntegralLocalTest) 0)
    0 < s ∧ s < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1 ∧
      Real.log z / Real.log s = D.q * (Real.log y / Real.log s) := by
  let W := U.toIntegralLocalTest
  let W' := translate D a.localScalar W
  let y : U.test.carrier := T.root W 0
  let z : U.test.carrier := T.root W' 0
  have hwy := T.punctured W
  have hwz := T.punctured W'
  have hs := seminorm_in_open_unit_interval x (generic_uniformizer_unit U hB) (uniformizer_nilpotent W)
  have hy := seminorm_in_open_unit_interval x (b := y) hwy.isUnit hwy.isTopologicallyNilpotent
  have hz := seminorm_in_open_unit_interval x (b := z) hwz.isUnit hwz.isTopologicallyNilpotent
  obtain ⟨u, hu⟩ := root_uniformizer_multiple a T W
  have hm : z = y ^ D.q * (u.val : U.test.carrier) := hu
  have hpow : x.seminorm z = x.seminorm y ^ D.q := by
    rw [hm, map_mul, map_pow, seminorm_of_plus_unit x u, mul_one]
  refine ⟨hs.1, hs.2, hy.1, hy.2, hz.1, hz.2, ?_⟩
  calc
    Real.log (x.seminorm z) / Real.log (x.seminorm (U.toV D.w.π)) =
        (D.q * Real.log (x.seminorm y)) / Real.log (x.seminorm (U.toV D.w.π)) := by
      rw [hpow, Real.log_pow]
    _ = _ := mul_div_assoc _ _ _

/-- Paper: Complete IV.1.8.2, p. 398. A representable rational annulus
small enough to miss every nonidentity translate. The two exponents in
LocalChart.Factors are for the reciprocal radius log|π|/log|t|. -/
structure Annulus (T : TowerParameter D.w M) (B : Base D) where
  l : ℚ
  r : ℚ
  pos : 0 < l
  lt : l < r
  small : r < D.q * l
  chart : X M B
  represents : ∀ U : X M B, LocalChart.Factors T U.toIntegralLocalTest (.mixed l r pos lt) ↔
    Nonempty (LocalCompletion.Arrow ⟨B, ⊥⟩ chart U)
  unique : ∀ U : X M B, Subsingleton (LocalCompletion.Arrow ⟨B, ⊥⟩ chart U)

/-- Paper: Complete IV.1.8.2, p. 398. Presentation of the analytic
quotient by open affinoid annuli. The gluing relation on all adic points
is exactly common refinement by arrows with a power of a as scalar.
The tests and their arrows supply the analytic functions on these charts. -/
structure OrbitAtlas (a : Generator D) (T : TowerParameter D.w M) (B : Base D) where
  space : Type
  [topology : TopologicalSpace space]
  proj : ∀ U : X M B, C(↥(spa U.test.plus), space)
  orbit : ∀ (U W' : X M B) (x : spa U.test.plus) (y : spa W'.test.plus),
    proj U x = proj W' y ↔ ∃ (Z' : X M B)
      (f : LocalCompletion.Arrow (cyclic a B) U Z')
      (h : LocalCompletion.Arrow (cyclic a B) W' Z') (z : spa Z'.test.plus),
      comap f.φ.toRingHom z.val = x.val ∧ comap h.φ.toRingHom z.val = y.val
  charts : ∀ A : Annulus T B, Topology.IsOpenEmbedding (proj A.chart)
  cover : ∀ y : space, ∃ A : Annulus T B, y ∈ Set.range (proj A.chart)

attribute [instance] OrbitAtlas.topology

/-- Paper: Complete IV.1.8.2, p. 398. On either generic fibre the quotient admits the annular atlas. -/
theorem orbitAtlas_nonempty (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    Nonempty (OrbitAtlas a T B) := by sorry

/-- Paper: Complete IV.1.8.2, p. 398. Connectedness of the annular quotient. -/
theorem orbit_connected (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : ConnectedSpace Q.space := by sorry

/-- Paper: Complete IV.1.8.2, p. 398. Quasi-compactness of the annular quotient. -/
theorem orbit_compact (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) : CompactSpace Q.space := by sorry

/-- Paper: Complete IV.1.8.2, p. 398. Quasi-separatedness includes the higher-rank points. -/
theorem orbit_separated (Q : OrbitAtlas a T B)
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A) :
    QuasiSeparatedSpace Q.space := by sorry

/-- Paper: Complete IV.1.8.2, p. 398. Translation by any local unit over the same coefficients. -/
@[expose] def shift (u : D.units) (U : X M B) : X M B :=
  { U with pt := (translate D u.val U.toIntegralLocalTest).pt }

section ShiftPoint

private theorem point_congr {U W : IntegralLocalTest M D.w.w} (h : U = W) : HEq U.pt W.pt :=
  h ▸ HEq.rfl

end ShiftPoint

/-- Paper: Complete IV.1.8.2, p. 398. Unit translation commutes with the generator. -/
theorem shift_point (u : D.units) {U Z' : X M B} (f : LocalCompletion.Arrow (cyclic a B) U Z') :
    (shift u U).pt.map f.φ = (translate D f.a (shift u Z').toIntegralLocalTest).pt := by
  let W := translate D f.a Z'.toIntegralLocalTest
  have hc : f.φ.toRingHom.comp U.toV = Z'.toV := calc
    _ = f.φ.toRingHom.comp (U.coeff.comp B.ι) := congrArg f.φ.toRingHom.comp U.comm.symm
    _ = Z'.coeff.comp B.ι := (RingHom.comp_assoc _ _ _).symm.trans
      (congrArg (fun φ ↦ φ.comp B.ι) f.coeff)
    _ = _ := Z'.comm
  let h : IntegralLocalTest.Hom U.toIntegralLocalTest W := ⟨⟨f.φ, f.point⟩, hc⟩
  have hn := translate_natural D u.val h
  have hcomm : translate D u.val W = translate D f.a (shift u Z').toIntegralLocalTest := calc
    _ = translate D (u.val * f.a) Z'.toIntegralLocalTest := (translate_mul D _ _ _).symm
    _ = translate D (f.a * u.val) Z'.toIntegralLocalTest := congrArg
      (fun b ↦ translate D b Z'.toIntegralLocalTest) (mul_comm _ _)
    _ = _ := translate_mul D _ _ _
  exact hn.trans (eq_of_heq (point_congr hcomm))

/-- Paper: Complete IV.1.8.2, p. 398. Pullback on cyclic descent arrows. -/
@[expose] def shiftArrow (u : D.units) {U Z' : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) U Z') :
    LocalCompletion.Arrow (cyclic a B) (shift u U) (shift u Z') :=
  ⟨f.a, f.allowed, f.φ, f.coeff, shift_point a u f⟩

/-- Paper: Complete IV.1.8.2, p. 398. Pulled-back section algebras under a unit. -/
@[expose] def shiftFamily (u : D.units) (Y : Cover M (cyclic a B)) : Family M (cyclic a B) where
  alg U := Y.alg (shift u U)
  pull f := Y.pull (shiftArrow a u f)

/-- Paper: Complete IV.1.8.2, p. 398. Unit translation preserves cyclic descent. -/
theorem shift_descent (u : D.units) (Y : Cover M (cyclic a B)) :
    (shiftFamily a u Y).Descent := by
  constructor
  · intro U W f
    exact Y.descent.cartesian (shiftArrow a u f)
  · intro U f ha hφ
    exact Y.descent.identity (shiftArrow a u f) ha hφ
  · intro U W Z' f h j ha hφ
    exact Y.descent.composition (shiftArrow a u f) (shiftArrow a u h) (shiftArrow a u j) ha hφ
  · intro U S x
    let S' : Stable (cyclic a B) (shift u U) :=
      { group := S.group
        isOpen := S.isOpen
        act := fun b ↦ shiftArrow a u (S.act b)
        scalar := S.scalar
        one := S.one
        mul := S.mul
        continuous := S.continuous }
    exact Y.descent.continuous (shift u U) S' x

/-- Paper: Complete IV.1.8.2, p. 398. Unit pullback on covers equipped with the generator. -/
@[expose] def unitPull (M : IntegralModel c) (B : Base D) (u : D.units) :
    Cover M (cyclic a B) ⥤ Cover M (cyclic a B) where
  obj Y := ⟨shiftFamily a u Y, shift_descent a u Y⟩
  map f := ⟨fun U ↦ f.app (shift u U), fun h x ↦ f.natural (shiftArrow a u h) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete (IV.1.8.2.2), p. 398. Restriction with a single generator. -/
@[expose] def cyclicMap (a : Generator D) : Map (cyclic a (special D)) (cyclic a (integral D)) :=
  ⟨reduce D, le_rfl⟩

/-- Paper: Complete (IV.1.8.2.2) (iv:ainter), p. 398. Equivalence on
finite étale covers with their specified lift of the generator. -/
theorem ainter (M : IntegralModel c) : ((cyclicMap a).restrict M).IsEquivalence := by sorry

/-- Paper: Complete (IV.1.8.2.2), p. 398. Restriction commutes with every unit pullback. -/
theorem ainter_unit (M : IntegralModel c) (u : D.units) :
    unitPull a M (integral D) u ⋙ (cyclicMap a).restrict M =
      (cyclicMap a).restrict M ⋙ unitPull a M (special D) u := rfl

/-- Paper: Complete IV.1.8.2, p. 398. Restriction after lifting the separate discrete unit isomorphisms. -/
theorem discrete_germs (M : IntegralModel c) (D : Place g) :
    (restrict M (reduce D)).IsEquivalence := by sorry

/-- Paper: Complete IV.1.8.2, p. 398. The continuous unit version of restriction. -/
theorem continuous_germs (M : IntegralModel c) (D : Place g) :
    ((sToV D).restrict M).IsEquivalence := LocalCompletion.germs D M

/-- Paper: Complete IV.1.8.2, p. 398. Both restrictions retain the same
scalar pullback, including its action on morphisms. -/
theorem germs_square (M : IntegralModel c) (D : Place g) :
    right M (integral D) ⋙ restrict M (reduce D) =
      (sToV D).restrict M ⋙ right M (special D) := rfl

end Masullo.PartIV.Chapter1.IntermediateQuotient
