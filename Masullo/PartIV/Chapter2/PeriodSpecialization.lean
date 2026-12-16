module

public import Masullo.PartIV.Chapter2.DivisionDiscs
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Masullo.PartIV.Chapter2.PeriodSpecialization_Imports

/-! Complete IV.2.7.1, pp. 432–433 (edition 2026-12-13).
Use a copy of the completed algebraic closure C = ℂ_p with an embedding of V.
The ramified Witt ring is specified by its strict uniformizer-adic presentation.
The convention for indices here includes the disc at zero. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]

/-- Paper: Complete IV.2.7.1, p. 432. The given map identifies the target with
the completion after inverting p, at the extended ideal I. -/
@[expose] def IsPeriodCompletion (p : ℕ) {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (f : A →+* B) : Prop :=
  let U := Localization.Away (p : A)
  let u := algebraMap A U
  ∃ e : AdicCompletion (I.map u) U ≃+* B,
    ∀ x : A, e (AdicCompletion.of (I.map u) U (u x)) = f x

/-- Paper: Complete IV.2.7.1, p. 432. The residue prime is a nonunit in 𝒪_C. -/
theorem period_prime_nonunit (p : ℕ) [Fact p.Prime] : ¬ IsUnit (p : 𝓞_ℂ_[p]) := by
  rw [(PadicComplexInt.integers p).isUnit_iff_valuation_eq_one, map_natCast,
    PadicComplex.valuation_p, one_div, inv_eq_one, Nat.cast_eq_one]
  exact (Fact.out : p.Prime).ne_one

local instance instComplexNonunitPeriod (p : ℕ) [Fact p.Prime] :
    Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩

/-- Paper: Complete IV.2.7.1, p. 432. Ordinary periods with named carriers
A = W(𝒪_{C♭}), B = B_dR⁺, K = B_dR. The Witt equivalence fixes both θ and
ordinary Frobenius. The residue of B is the chosen untilt. -/
structure DeRhamPeriods (p : ℕ) [Fact p.Prime] where
  complete : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]
  A : Type
  [ringA : CommRing A]
  [zpA : Algebra ℤ_[p] A]
  witt : A ≃+* WittVector p (PreTilt 𝓞_ℂ_[p] p)
  φp : A ≃+* A
  frob_spec (x : A) : witt (φp x) = WittVector.frobeniusEquiv p _ (witt x)
  θ : A →+* 𝓞_ℂ_[p]
  theta_spec (x : A) :
    letI := complete
    θ x = WittVector.fontaineTheta 𝓞_ℂ_[p] p (witt x)
  ξ : A
  ker_theta : RingHom.ker θ = Ideal.span {ξ}
  B : Type
  [ringB : CommRing B]
  [qpB : Algebra ℚ_[p] B]
  inc : A →+* B
  inc_zp (a : ℤ_[p]) : inc (algebraMap ℤ_[p] A a) =
    algebraMap ℚ_[p] B (algebraMap ℤ_[p] ℚ_[p] a)
  completion : IsPeriodCompletion p (Ideal.span {ξ}) inc
  res : B →ₐ[ℚ_[p]] ℂ_[p]
  reduce_inc (x : A) : res (inc x) = (θ x : ℂ_[p])
  K : Type
  [fieldK : Field K]
  [algK : Algebra B K]
  [away : IsLocalization.Away (inc ξ) K]

attribute [instance] DeRhamPeriods.ringA DeRhamPeriods.zpA DeRhamPeriods.ringB
  DeRhamPeriods.qpB DeRhamPeriods.fieldK DeRhamPeriods.algK DeRhamPeriods.away

section PeriodResidue

private theorem theta_surjective (R : DeRhamPeriods p) : Function.Surjective R.θ := by
  have := R.complete
  have : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  have : TauCeti.IsAbsolutelyIntegrallyClosed 𝓞_ℂ_[p] :=
    .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  have hf : Function.Surjective (frobenius (ModP 𝓞_ℂ_[p] p) p) := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, hy⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x
      (Fact.out : p.Prime).pos
    exact ⟨Ideal.Quotient.mk _ y, by rw [frobenius_def, ← map_pow, hy]⟩
  intro a
  obtain ⟨x, hx⟩ := surjective_fontaineTheta hf a
  exact ⟨R.witt.symm x, by rw [R.theta_spec, R.witt.apply_symm_apply, hx]⟩

/-- Inverting the residue prime extends the kernel and gives the full residue field. -/
private theorem localized_period_residue {A : Type*} [CommRing A]
    [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]
    (θ : A →+* 𝓞_ℂ_[p]) (hθ : Function.Surjective θ) :
    ∃ f : Localization.Away (p : A) →+* ℂ_[p],
      f.comp (algebraMap A _) = (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp θ ∧
      Function.Surjective f ∧ RingHom.ker f = (RingHom.ker θ).map (algebraMap A _) := by
  let g := (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp θ
  have hp : (p : 𝓞_ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have : IsLocalization.Away (p : 𝓞_ℂ_[p]) ℂ_[p] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing hp _
  let f : Localization.Away (p : A) →+* ℂ_[p] :=
    IsLocalization.Away.lift (p : A) (g := g) (by
      rw [map_natCast]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hf (x : A) : f (algebraMap A _ x) = g x := IsLocalization.Away.lift_eq _ _ _
  refine ⟨f, RingHom.ext hf, ?_, le_antisymm ?_ ?_⟩
  · intro y
    obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (p : 𝓞_ℂ_[p])) y
    obtain ⟨a, rfl⟩ := hθ x
    let s : Submonoid.powers (p : A) := ⟨(p : A) ^ n, n, rfl⟩
    refine ⟨IsLocalization.mk' _ a s, ?_⟩
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    change g a = g ((p : A) ^ n) * _
    rw [map_pow, map_natCast, ← map_natCast (algebraMap 𝓞_ℂ_[p] ℂ_[p]) p, ← map_pow]
    exact (IsLocalization.mk'_spec' ℂ_[p] (θ a) (⟨(p : 𝓞_ℂ_[p]) ^ n, n, rfl⟩ : Submonoid.powers (p : 𝓞_ℂ_[p]))).symm
  · intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (p : A)) z
    have ha : a ∈ RingHom.ker θ := by
      apply (IsFractionRing.injective 𝓞_ℂ_[p] ℂ_[p])
      rw [map_zero]
      exact (IsLocalization.lift_mk'_spec _ _ _ _).mp hz |>.trans (mul_zero _)
    rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ s), mul_comm,
      IsLocalization.mk'_spec]
    exact Ideal.mem_map_of_mem _ ha
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rwa [Ideal.mem_comap, RingHom.mem_ker, hf, RingHom.comp_apply, map_eq_zero_iff _
      (IsFractionRing.injective 𝓞_ℂ_[p] ℂ_[p])]

private theorem period_residue_data (R : DeRhamPeriods p) :
    Function.Surjective R.res ∧ RingHom.ker R.res.toRingHom = Ideal.span {R.inc R.ξ} ∧
      IsAdicComplete (Ideal.span {R.inc R.ξ}) R.B := by
  have := R.complete
  let L := Localization.Away (p : R.A)
  let I := (Ideal.span {R.ξ}).map (algebraMap R.A L)
  obtain ⟨e, he⟩ := R.completion
  obtain ⟨f, hf, hs, hk⟩ := localized_period_residue R.θ (theta_surjective R)
  have hk' : RingHom.ker f = I := hk.trans (congrArg (Ideal.map (algebraMap R.A L)) R.ker_theta)
  have hI : I = Ideal.span {algebraMap R.A L R.ξ} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  have fg : I.FG := hI.symm ▸ Submodule.fg_span_singleton _
  let k := (RingHom.quotientKerEquivOfSurjective hs).toRingHom.comp
    (Ideal.quotEquivOfEq hk'.symm).toRingHom
  let proj := k.comp (AdicCompletion.evalOneₐ I).toRingHom
  have hproj (x : L) : proj (AdicCompletion.of I L x) = f x := by
    simp only [proj, k, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalOneₐ_of, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
  have heq : R.res.toRingHom.comp e.toRingHom = proj := by
    apply AdicCompletion.ringHom_ext (J := (⊥ : Ideal ℂ_[p])) fg
    · rw [← RingHom.ker_eq_comap_bot, Ideal.map_le_iff_le_comap]
      have hzero : R.res (R.inc R.ξ) = 0 := by
        rw [R.reduce_inc]
        have hm : R.ξ ∈ RingHom.ker R.θ := R.ker_theta.symm ▸
          Ideal.mem_span_singleton_self _
        rw [RingHom.mem_ker.mp hm]
        rfl
      refine hI.le.trans ?_
      exact Ideal.span_le.mpr fun _ h ↦ by
        rw [Set.mem_singleton_iff.mp h]
        exact RingHom.mem_ker.mpr ((congrArg R.res (he R.ξ)).trans hzero)
    · rw [← RingHom.ker_eq_comap_bot, Ideal.map_le_iff_le_comap]
      intro x hx
      exact RingHom.mem_ker.mpr ((hproj x).trans (RingHom.mem_ker.mp (hk'.symm ▸ hx)))
    · apply IsLocalization.ringHom_ext (Submonoid.powers (p : R.A))
      exact RingHom.ext fun x ↦ by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          hproj]
        exact (congrArg R.res (he x)).trans ((R.reduce_inc x).trans (RingHom.congr_fun hf x).symm)
  have hmap : (I.map (algebraMap L (AdicCompletion I L))).map e.toRingHom =
      Ideal.span {R.inc R.ξ} := by
    calc
      _ = ((Ideal.span {algebraMap R.A L R.ξ}).map
          (algebraMap L (AdicCompletion I L))).map e.toRingHom :=
        congrArg (fun K : Ideal L ↦ (K.map (algebraMap L (AdicCompletion I L))).map e.toRingHom) hI
      _ = _ := by
        simp only [Ideal.map_span, Set.image_singleton, AdicCompletion.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        exact congrArg (fun t ↦ Ideal.span {t}) (he R.ξ)
  refine ⟨?_, ?_, hmap ▸ (IsAdicComplete.congr_ringEquiv _ e).mpr
    (AdicCompletion.isAdicComplete_self _ fg)⟩
  · intro x
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨e (AdicCompletion.of I L a), (RingHom.congr_fun heq _).trans (hproj a)⟩
  · have hker : RingHom.ker proj = I.map (algebraMap L (AdicCompletion I L)) :=
      (RingHom.ker_comp_of_injective _ ((RingHom.quotientKerEquivOfSurjective hs).injective.comp
        (Ideal.quotEquivOfEq hk'.symm).injective)).trans (AdicCompletion.ker_evalOneₐ_eq_map I fg)
    rw [← hmap, ← hker, ← heq, ← RingHom.comap_ker]
    exact (Ideal.map_comap_of_surjective e.toRingHom e.surjective _).symm

private theorem period_residue_unit (R : DeRhamPeriods p) {x : R.B}
    (hx : R.res x ≠ 0) : IsUnit x := by
  obtain ⟨hs, hk, hc⟩ := period_residue_data R
  have : IsAdicComplete (Ideal.span {R.inc R.ξ}) R.B := hc
  have hm : (Ideal.span {R.inc R.ξ}).IsMaximal :=
    hk ▸ RingHom.ker_isMaximal_of_surjective _ hs
  have : IsLocalRing R.B := isLocalRing_of_isAdicComplete_maximal (Ideal.span {R.inc R.ξ})
  rwa [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hm, ← hk, RingHom.mem_ker]

end PeriodResidue

section OrdinaryPeriods

open scoped nonZeroDivisors

private theorem complex_mem_norm (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt,
    Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
    ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
  exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm

private theorem complex_norm_integers (p : ℕ) [Fact p.Prime] :
    (NormedField.valuation (K := ℂ_[p])).Integers 𝓞_ℂ_[p] := by
  have h (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ NormedField.valuation x ≤ 1 := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm]
    exact complex_mem_norm p x
  exact ⟨Subtype.val_injective, fun x ↦ (h x).mp x.property,
    fun {x} hx ↦ ⟨⟨x, (h x).mpr hx⟩, rfl⟩⟩

private theorem complex_fontaine_data (p : ℕ) [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]] :
    Function.Surjective (WittVector.fontaineTheta 𝓞_ℂ_[p] p) ∧
      ∃ ξ : WittVector p (PreTilt 𝓞_ℂ_[p] p), IsRegular ξ ∧
        RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {ξ} := by
  let O := 𝓞_ℂ_[p]
  have hp := (Fact.out : p.Prime)
  have : IsIntegrallyClosed O := (PadicComplexInt.integers p).isIntegrallyClosed
  have : TauCeti.IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed ℂ_[p]
  obtain ⟨π, hπ⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (p : O) hp.pos
  have hπ₀ : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hπ
    exact Nat.cast_ne_zero.mpr hp.ne_zero hπ.symm
  have : IsAdicComplete (Ideal.span {π}) O :=
    IsAdicComplete.of_span_singleton_pow_eq hp.ne_zero (congrArg (fun x : O ↦ Ideal.span {x}) hπ)
  have hd : π ^ p ∣ (p : O) := hπ ▸ dvd_rfl
  have hb : Function.Bijective (TauCeti.frobeniusModPow p hd) := by
    refine ⟨(TauCeti.frobeniusModPow_injective_iff hd).mpr fun x hx ↦
      (IsIntegrallyClosed.pow_dvd_pow_iff hp.ne_zero).mp hx,
      (TauCeti.frobeniusModPow_surjective_iff hd).mpr fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.pos
    exact ⟨y, by rw [hy, sub_self]; exact dvd_zero _⟩
  obtain ⟨ξ, _, hreg, hker⟩ :=
    WittVector.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta
      (mem_nonZeroDivisors_iff_ne_zero.mpr hπ₀) hb
  exact ⟨WittVector.surjective_fontaineTheta_of_frobeniusModPow_surjective hb.2,
    ξ, isRegular_iff_mem_nonZeroDivisors.mpr hreg, hker⟩

private theorem field_of_complete_regular_parameter {B : Type*} [CommRing B] {t : B}
    (ht : IsRegular t) (hm : (Ideal.span {t}).IsMaximal)
    [IsAdicComplete (Ideal.span {t}) B] : IsField (Localization.Away t) := by
  have : (Ideal.span {t}).IsMaximal := hm
  have : IsLocalRing B := isLocalRing_of_isAdicComplete_maximal (Ideal.span {t})
  let K := Localization.Away t
  have hinj : Function.Injective (algebraMap B K) := by
    apply IsLocalization.injectiveₛ (M := Submonoid.powers t)
    rintro _ ⟨n, rfl⟩
    exact ht.pow n
  have : Nontrivial K := hinj.nontrivial
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {z} hz ↦ ?_⟩
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers t) z
  have hx : x ≠ 0 := fun h ↦ hz ((IsLocalization.mk'_eq_zero_iff _ _).mpr ⟨1, by rw [h, mul_zero]⟩)
  have hfin : FiniteMultiplicity t x := by
    apply FiniteMultiplicity.not_iff_forall.not_right.mpr
    intro h
    exact hx (IsHausdorff.haus (I := Ideal.span {t}) inferInstance x fun n ↦ by
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] using h n)
  obtain ⟨u, hu, hnu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hu' : IsUnit u := by
    rwa [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hm, Ideal.mem_span_singleton]
  have huK : IsUnit (algebraMap B K x) := by
    rw [hu, map_mul, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := K) t).pow _).mul (hu'.map _)
  rw [← IsLocalization.mk'_spec K x s] at huK
  exact isUnit_iff_exists_inv.mp (isUnit_of_dvd_unit (dvd_mul_right _ _) huK)

end OrdinaryPeriods

/-- Paper: Complete IV.2.7.1, p. 432. Existence of the ordinary period rings
with nonzero parameter. -/
theorem deRhamPeriods_exist (p : ℕ) [Fact p.Prime] :
    ∃ R : DeRhamPeriods p, R.inc R.ξ ≠ 0 := by
  let O := 𝓞_ℂ_[p]
  have hO : IsAdicComplete (Ideal.span {(p : O)}) O :=
    (complex_norm_integers p).isAdicComplete_span_singleton
      ((complex_norm_integers p).norm_algebraMap_lt_one_iff.mpr (period_prime_nonunit p))
  let A := WittVector p (PreTilt O p)
  let θ := WittVector.fontaineTheta O p
  obtain ⟨hθ, ξ, hξr, hξ⟩ := complex_fontaine_data p
  let L := Localization.Away (p : A)
  let t := algebraMap A L ξ
  let I : Ideal L := Ideal.span {t}
  obtain ⟨f, hf, hs, hk⟩ := localized_period_residue θ hθ
  have hI : (Ideal.span {ξ}).map (algebraMap A L) = I := by
    simp only [I, t, Ideal.map_span, Set.image_singleton]
  have hker : RingHom.ker f = I := by rw [hk, hξ, hI]
  have hm : I.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective _ hs
  have ht : IsRegular t := isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (p : A)) L
      (isRegular_iff_mem_nonZeroDivisors.mp hξr))
  let B := AdicCompletion I L
  let inc : A →+* B := (algebraMap L B).comp (algebraMap A L)
  let res : B →+* ℂ_[p] :=
    ((RingHom.quotientKerEquivOfSurjective hs).toRingHom.comp (Ideal.quotEquivOfEq hker.symm).toRingHom).comp
      (AdicCompletion.evalOneₐ I).toRingHom
  have hres (x : A) : res (inc x) = (θ x : ℂ_[p]) := RingHom.congr_fun hf x
  let z : ℤ_[p] →+* A :=
    (WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt O p))).comp (WittVector.fromPadicInt p)
  let : Algebra ℤ_[p] A := z.toAlgebra
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
    PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstanceAs
      (IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p])
  have : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] :=
    TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) _
  have hp : IsUnit (inc (p : A)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := L) (p : A)).map (algebraMap L B)
  let q : ℚ_[p] →+* B := IsLocalization.Away.lift (p : ℤ_[p]) (g := inc.comp z)
    (by simpa only [RingHom.comp_apply, map_natCast] using hp)
  let : Algebra ℚ_[p] B := q.toAlgebra
  have hq (a : ℤ_[p]) : q (algebraMap ℤ_[p] ℚ_[p] a) = inc (z a) :=
    IsLocalization.Away.lift_eq (p : ℤ_[p]) _ a
  let coeff : ℤ_[p] →+* O :=
    ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun a ↦ by
      exact (complex_mem_norm p _).mpr ((PadicComplex.norm_extends' p _).trans_le a.norm_le_one)
  have hcoeff : θ.comp z = coeff := PadicInt.ringHom_eq_of_isHausdorff _ _
  have hscalar : res.comp q = algebraMap ℚ_[p] ℂ_[p] := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p]))
    exact RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, hq, hres]
      exact congrArg Subtype.val (RingHom.congr_fun hcoeff a)
  have htB : IsRegular (inc ξ) := ht.adicCompletion
  have hinj : Nontrivial B := res.domain_nontrivial
  have hext : I.map (algebraMap L B) = Ideal.span {inc ξ} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
    rfl
  have hmax : (Ideal.span {inc ξ}).IsMaximal :=
    hext ▸ AdicCompletion.isMaximal_map_of_le I I le_rfl (Submodule.fg_span_singleton t)
  have : IsAdicComplete (Ideal.span {inc ξ}) B :=
    hext ▸ AdicCompletion.isAdicComplete_self I (Submodule.fg_span_singleton t)
  let K := Localization.Away (inc ξ)
  let : Field K := (field_of_complete_regular_parameter htB hmax).toField
  refine ⟨{ complete := hO
            A := A
            witt := RingEquiv.refl _
            φp := WittVector.frobeniusEquiv p _
            frob_spec := fun _ ↦ rfl
            θ := θ
            theta_spec := fun _ ↦ rfl
            ξ := ξ
            ker_theta := hξ
            B := B
            inc := inc
            inc_zp := fun a ↦ (hq a).symm
            completion := ?_
            res := { res with commutes' := fun a ↦ RingHom.congr_fun hscalar a }
            reduce_inc := hres
            K := K
            away := inferInstanceAs (IsLocalization.Away (inc ξ) K) }, htB.ne_zero⟩
  exact ⟨(AdicCompletion.congrₐ (AlgEquiv.refl : L ≃ₐ[L] L)
    ((Ideal.map_id _).trans hI)).toRingEquiv, fun x ↦
      AdicCompletion.congrₐ_of (AlgEquiv.refl : L ≃ₐ[L] L) _
        (algebraMap A L x)⟩

/-- Paper: Complete IV.2.7.1, p. 432. Finite extensions inside C have a unique
lift over ℚ_p. There is no choice of a section on the whole of C. -/
theorem DeRhamPeriods.lift_unique (R : DeRhamPeriods p) {E : Type*} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (ι : E →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃! l : E →ₐ[ℚ_[p]] R.B, R.res.comp l = ι := by
  let I := Ideal.span {R.inc R.ξ}
  obtain ⟨hs, hk₀, hc⟩ := period_residue_data R
  have hk : RingHom.ker R.res.toRingHom = I := hk₀
  have : IsAdicComplete I R.B := hc
  have : I.IsMaximal := hk ▸ RingHom.ker_isMaximal_of_surjective _ hs
  have : IsLocalRing R.B := isLocalRing_of_isAdicComplete_maximal I
  have hunit (x : R.B) (hx : R.res x ≠ 0) : IsUnit x := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal (inferInstance : I.IsMaximal),
      ← hk]
    exact hx
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ_[p] E
  let f := minpoly ℚ_[p] pb.gen
  let fB := f.map (algebraMap ℚ_[p] R.B)
  have eval_res (x : R.B) (q : Polynomial ℚ_[p]) :
      R.res (Polynomial.aeval x q) = Polynomial.aeval (R.res x) q :=
    (Polynomial.aeval_algHom_apply R.res x q).symm
  have hroot : Polynomial.aeval (ι pb.gen) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hsimple : Polynomial.aeval (ι pb.gen) f.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ_[p] pb.gen).aeval_derivative_ne_zero hroot
  obtain ⟨x, hx⟩ := hs (ι pb.gen)
  have hx₁ : fB.eval x ∈ I := by
    rw [← hk, RingHom.mem_ker, Polynomial.eval_map]
    exact (eval_res x f).trans (by rw [hx]; exact hroot)
  have hx₂ : IsUnit (Ideal.Quotient.mk I (fB.derivative.eval x)) := by
    apply IsUnit.map _ (hunit _ ?_)
    simpa only [fB, Polynomial.derivative_map, Polynomial.eval_map,
      ← Polynomial.aeval_def, eval_res, hx] using hsimple
  obtain ⟨y, hy, hyx⟩ := HenselianRing.is_henselian fB
    ((minpoly.monic (pb.isIntegral_gen)).map _) x hx₁ hx₂
  have hyroot : Polynomial.aeval y f = 0 := (Polynomial.eval_map _ _).symm.trans hy
  have hyres : R.res y = ι pb.gen := by
    rw [← hk, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      sub_eq_zero, hx] at hyx
    exact hyx
  refine ⟨pb.lift y hyroot, pb.algHom_ext ?_, ?_⟩
  · rw [AlgHom.comp_apply, pb.lift_gen, hyres]
  · intro l hl
    apply pb.algHom_ext
    rw [pb.lift_gen]
    have hlres : R.res (l pb.gen) = ι pb.gen := DFunLike.congr_fun hl pb.gen
    refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := fB) ?_ hy ?_ ?_
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    · exact fun hu ↦ (hu.map R.res.toRingHom).ne_zero (by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hlres, hyres, sub_self])
    · apply hunit
      simpa only [fB, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def,
        eval_res, hlres] using hsimple

/-- Paper: Complete IV.2.7.1, p. 432. The canonical lift of a finite coefficient field. -/
def DeRhamPeriods.lift (R : DeRhamPeriods p) {E : Type*} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (ι : E →ₐ[ℚ_[p]] ℂ_[p]) :
    E →ₐ[ℚ_[p]] R.B := (R.lift_unique ι).choose

/-- Paper: Complete IV.2.7.1, p. 432. Reduction of the canonical lift. -/
theorem DeRhamPeriods.res_lift (R : DeRhamPeriods p) {E : Type*} [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (ι : E →ₐ[ℚ_[p]] ℂ_[p]) :
    R.res.comp (R.lift ι) = ι := (R.lift_unique ι).choose_spec.1

/-- Paper: Complete IV.2.7.1, p. 432. Splitting of the finite separable coefficient
algebra into all embeddings, with the specified lifts on pure tensors. -/
theorem DeRhamPeriods.split (R : DeRhamPeriods p) (E : Type*) [Field E]
    [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] :
    ∃ e : R.B ⊗[ℚ_[p]] E ≃ₐ[R.B] ((E →ₐ[ℚ_[p]] ℂ_[p]) → R.B),
      ∀ b x ι, e (b ⊗ₜ[ℚ_[p]] x) ι = b * R.lift ι x := by
  classical
  let B := R.B
  let S := R.B ⊗[ℚ_[p]] E
  let T := E →ₐ[ℚ_[p]] ℂ_[p]
  let f : S →ₐ[B] (T → B) :=
    AlgHom.pi fun ι ↦ (R.lift ι).liftEquiv ℚ_[p] B E B
  have hf (b : B) (x : E) (ι : T) : f (b ⊗ₜ[ℚ_[p]] x) ι = b * R.lift ι x := rfl
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ_[p] E
  let n := pb.dim
  let b := pb.basis.baseChange B
  let e : Fin n ≃ T := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card]
    exact pb.finrank.symm)
  let a : Fin n → B := fun i ↦ R.lift (e i) pb.gen
  have ha (i : Fin n) : R.res (a i) = e i pb.gen := DFunLike.congr_fun (R.res_lift (e i)) _
  obtain ⟨hs, hk, hc⟩ := period_residue_data R
  let I := Ideal.span {R.inc R.ξ}
  have hk' : RingHom.ker R.res.toRingHom = I := hk
  have : IsAdicComplete I B := hc
  have hm : I.IsMaximal := hk' ▸ RingHom.ker_isMaximal_of_surjective _ hs
  have : IsLocalRing B := isLocalRing_of_isAdicComplete_maximal I
  let M := Matrix.vandermonde a
  have hM : IsUnit M.det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hm, ← hk',
      RingHom.mem_ker, RingHom.map_det]
    have hM' : R.res.toRingHom.mapMatrix M = Matrix.vandermonde (fun i ↦ e i pb.gen) := by
      ext i j
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply, map_pow,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha]
    rw [hM']
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    exact fun _ _ h ↦ e.injective (pb.algHom_ext h)
  let lin := (b.equivFun.trans (M.toLinearEquiv' (M.invertibleOfIsUnitDet hM))).trans
    (LinearEquiv.funCongrLeft B B e.symm)
  have hlin : lin.toLinearMap = f.toLinearMap := by
    apply b.ext
    intro j
    funext ι
    have hb : b.equivFun (b j) = Pi.single j 1 := by
      funext i
      simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    have hleft : lin (b j) ι = a (e.symm ι) ^ (j : ℕ) := by
      change ((M.toLinearEquiv' _) (b.equivFun (b j))) (e.symm ι) = _
      rw [hb, ← LinearEquiv.coe_toLinearMap, Matrix.toLinearEquiv'_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_single_one]
      rfl
    change lin (b j) ι = f (b j) ι
    rw [hleft, Module.Basis.baseChange_apply, hf, one_mul, pb.basis_eq_pow, map_pow]
    exact congrArg (fun ι : T ↦ R.lift ι pb.gen ^ (j : ℕ)) (e.apply_symm_apply ι)
  refine ⟨AlgEquiv.ofBijective f ?_, hf⟩
  exact (congrArg (fun g : S →ₗ[B] (T → B) ↦ Function.Bijective g) hlin).mp lin.bijective

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {G : IntegralModel c}
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "D" => LocalDisc F H w (𝓞 F)
local notation "V" => w.adicCompletionIntegers H
local notation "Oₗ" => v.adicCompletionIntegers F

section
variable (G v w)

/-- Paper: Complete IV.2.7.1.1 (sht:evaluation), p. 432. The chosen embedding
of V and the primitive points, expressed as evaluations with kernel (d_{v,j}).
At level zero d_{v,0} = h, and constants at level j are twisted by σ_v^{-j}. -/
structure DivisionTower (p : ℕ) [Fact p.Prime] where
  hw : w.asIdeal.LiesOver v.asIdeal
  below : residueChar v = p
  emb : V →+* 𝓞_ℂ_[p]
  injective : Function.Injective emb
  continuous : Continuous emb
  ι (j : ℕ) : D →+* 𝓞_ℂ_[p]
  constants (j : ℕ) (x : V) :
    ι j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C x)) =
      emb (((canonicalLocalGround g hw).tauInt.symm ^ j) x)
  primitive (j : ℕ) : RingHom.ker (ι j) = Ideal.span {familyDivisionFactor G v w (𝓞 F) j}
  small (j : ℕ) : ‖(ι j (familyDivisionFactor G v w (𝓞 F) 0) : ℂ_[p])‖ < 1
  compatible (j : ℕ) : (ι (j + 1)).comp
    (familyLocalFrobenius G (canonicalLocalGround g hw) (𝓞 F)) = ι j

end

section DivisionEmbeddings

open IsDedekindDomain.HeightOneSpectrum
open scoped AdicCompletionExtension

private theorem integral_embedding_injective {A B T : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [CommRing T]
    [Algebra A B] [Algebra.IsIntegral A B] (f : B →+* T)
    (hf : Function.Injective (f.comp (algebraMap A B))) : Function.Injective f :=
  (RingHom.injective_iff_ker_eq_bot f).mpr (Ideal.eq_bot_of_under_eq_bot (R := A)
    ((RingHom.injective_iff_ker_eq_bot _).mp hf))

private theorem extend_integral_embedding {A B : Type*}
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    (u : A →+* B) (hu : Function.Injective u) (hi : u.IsIntegral)
    (f : A →+* 𝓞_ℂ_[p]) (hf : Function.Injective f) :
    ∃ l : B →+* 𝓞_ℂ_[p], Function.Injective l ∧ l.comp u = f := by
  let : Algebra A B := u.toAlgebra
  let : Algebra A ℂ_[p] := ((algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp f).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hu
  have : Module.IsTorsionFree A ℂ_[p] := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subtype.val_injective.comp hf)
  let l : B →ₐ[A] ℂ_[p] := IsAlgClosed.lift
  have h : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  have hm (x : B) : l x ∈ 𝓞_ℂ_[p] := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (IsIntegral.map_of_comp_eq f l.toRingHom l.comp_algebraMap.symm
        (Algebra.IsIntegral.isIntegral x))
    exact hy ▸ y.property
  let k := l.toRingHom.codRestrict 𝓞_ℂ_[p] hm
  have hk : k.comp u = f := RingHom.ext fun a ↦ Subtype.ext (l.commutes a)
  exact ⟨k, integral_embedding_injective (A := A) k (hk.symm ▸ hf), hk⟩

private theorem tower_base_embedding (hw : w.asIdeal.LiesOver v.asIdeal)
    (hp : residueChar v = p) : ∃ e : V →+* 𝓞_ℂ_[p], Function.Injective e := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let q := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm pp
  have hpw : (p : 𝓞 H) ∈ w.asIdeal := by
    rw [← map_natCast (algebraMap (𝓞 F) (𝓞 H)), ← Ideal.mem_comap, ← Ideal.under,
      ← hw.over, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hp]
    exact CharP.cast_eq_zero _ _
  have : w.asIdeal.LiesOver q.asIdeal :=
    (Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff (R := 𝓞 ℚ) w.isPrime.ne_top pp).mpr hpw
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) pp
  let f := adicCompletionIntegersExtension ℚ H q w
  let z := f.comp e.toRingEquiv.toRingHom
  let := z.toAlgebra
  let : Algebra ℤ_[p] (q.adicCompletionIntegers ℚ) := e.toRingEquiv.toRingHom.toAlgebra
  have : IsScalarTower ℤ_[p] (q.adicCompletionIntegers ℚ) V := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [algebraMap_adicCompletionIntegersExtensionAlgebra ℚ H q w]
    rfl
  have : Module.Finite ℤ_[p] (q.adicCompletionIntegers ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℤ_[p] _) e.surjective
  have : Module.Finite ℤ_[p] V := Module.Finite.trans (q.adicCompletionIntegers ℚ) V
  let i := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])
  have hi (x : ℤ_[p]) : i x ∈ 𝓞_ℂ_[p] := by
    rw [complex_mem_norm, RingHom.comp_apply, norm_algebraMap']
    exact PadicInt.norm_le_one x
  obtain ⟨l, hl, _⟩ := extend_integral_embedding (algebraMap ℤ_[p] V)
    ((adicCompletionIntegersExtension_injective ℚ H q w).comp e.injective)
    (algebraMap_isIntegral_iff.mpr inferInstance) (i.codRestrict 𝓞_ℂ_[p] hi)
    (fun _ _ h ↦ IsFractionRing.injective ℤ_[p] ℚ_[p]
      ((algebraMap ℚ_[p] ℂ_[p]).injective (congrArg Subtype.val h)))
  exact ⟨l, hl⟩

private theorem tower_nonunit (e : V →+* 𝓞_ℂ_[p]) {a : V} (ha : Irreducible a) :
    ¬ IsUnit (e a) := by
  obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : V) ≠ 0) ha
  have hd := map_dvd e h.dvd
  rw [map_natCast, map_pow] at hd
  exact fun hu ↦ period_prime_nonunit p (isUnit_of_dvd_unit hd (hu.pow n))

private theorem tower_continuous (e : V →+* 𝓞_ℂ_[p]) {a : V} (ha : Irreducible a) :
    Continuous e := by
  let k := (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp e
  have h : ‖k a‖ < 1 := (complex_norm_integers p).norm_algebraMap_lt_one_iff.mpr
    (tower_nonunit e ha)
  have ht : IsAdic (Ideal.span {a}) := by
    have hm : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha
    rw [IsLocalRing.eq_maximalIdeal hm]
    exact w.isAdic_maximalIdeal_adicCompletionIntegers
  apply continuous_induced_rng.mpr
  apply continuous_of_continuousAt_zero k
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h
  apply ht.hasBasis_nhds_zero.eventually_iff.mpr
  refine ⟨n, trivial, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp
    (Ideal.span_singleton_pow a n ▸ (hx : x ∈ Ideal.span {a} ^ n))
  rw [dist_zero_right, map_mul, map_pow, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    ((complex_mem_norm p _).mp (e y).property)) hn

private def tower_originQuotient (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) :
    (PowerSeries (w.adicCompletionIntegers H) ⧸ Ideal.span {G.localDivisionFactor v w 0}) ≃+*
      w.adicCompletionIntegers H :=
  let hc : RingHom.ker (PowerSeries.constantCoeff (R := w.adicCompletionIntegers H)) =
      Ideal.span {G.localDivisionFactor v w 0} :=
    Ideal.ext fun _ => by
      rw [RingHom.mem_ker, Ideal.mem_span_singleton,
        show G.localDivisionFactor v w 0 = PowerSeries.X from PowerSeries.map_X _,
        PowerSeries.X_dvd_iff]
  (Ideal.quotEquivOfEq hc.symm).trans
    (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)

private theorem tower_quotient_data (G : IntegralModel c)
    (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ) :
    let Q := PowerSeries V ⧸ Ideal.span {G.localDivisionFactor v w j}
    IsDomain Q ∧
      Function.Injective (algebraMap V Q) ∧ Algebra.IsIntegral V Q := by
  dsimp only
  cases j with
  | zero =>
    let e := tower_originQuotient G v w
    have he (a : w.adicCompletionIntegers H) : e (algebraMap _ _ a) = a :=
      PowerSeries.constantCoeff_C a
    refine ⟨e.injective.isDomain e, fun x y h => ?_, Algebra.isIntegral_of_surjective ?_⟩
    · exact (he x).symm.trans ((congrArg e h).trans (he y))
    · intro q
      exact ⟨e q, e.injective (he (e q))⟩
  | succ j =>
    obtain ⟨P, u, hm, hE, hdeg, hfactor⟩ := G.localDivisionFactor_exists_eisenstein hw j
    have hnorm : 0 < v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    have hne : v.asIdeal.absNorm ≠ 1 :=
      fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have hpos : 0 < P.natDegree := by
      rw [hdeg]
      exact Nat.mul_pos (pow_pos hnorm _) (by omega)
    have hP : Irreducible P :=
      hE.irreducible inferInstance hm.isPrimitive hpos
    let hW : (G.localDivisionFactor v w (j + 1)).IsWeierstrassFactorization P
        (u : PowerSeries _) :=
      ⟨⟨hE.isWeaklyEisensteinAt, hm⟩, u.isUnit, hfactor.trans (mul_comm _ _)⟩
    let e : AdjoinRoot P ≃ₐ[w.adicCompletionIntegers H]
        (PowerSeries (w.adicCompletionIntegers H) ⧸
          Ideal.span {G.localDivisionFactor v w (j + 1)}) := hW.algEquivQuotient
    have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp hP)
    refine ⟨e.symm.injective.isDomain e.symm, ?_,
      e.isIntegral_iff.mp (AdjoinRoot.isIntegral_of_monic hm)⟩
    · rw [← e.toAlgHom.comp_algebraMap]
      exact e.injective.comp (AdjoinRoot.of.injective_of_monic_of_degree_pos hm
        (Polynomial.natDegree_pos_iff_degree_pos.mp hpos))

/-- Frobenius induces an integral injection of consecutive quotients. On constants
its twist is invertible, so integrality follows from integrality over the base. -/
private theorem tower_step (G : IntegralModel c) (hw : w.asIdeal.LiesOver v.asIdeal)
    (j : ℕ) :
    let I := fun n ↦ Ideal.span {G.localDivisionFactor v w n}
    let Q := fun n ↦ PowerSeries V ⧸ I n
    let q := fun n ↦ Ideal.Quotient.mk (I n)
    let φ := G.localFrobenius (canonicalLocalGround g hw)
    ∀ e : Q j →+* 𝓞_ℂ_[p], Function.Injective e →
      ∃ l : Q (j + 1) →+* 𝓞_ℂ_[p], Function.Injective l ∧
        (l.comp (q (j + 1))).comp φ = e.comp (q j) := by
  intro I Q q φ e he
  let s := canonicalLocalGround g hw
  have h : I j ≤ RingHom.ker ((q (j + 1)).comp φ) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    cases j with
    | zero =>
      rw [G.localFrobenius_divisionFactor_zero s]
      exact dvd_mul_left _ _
    | succ j => rw [G.localFrobenius_divisionFactor_succ s]
  let u : Q j →+* Q (j + 1) := Ideal.Quotient.lift (I j) ((q (j + 1)).comp φ) fun _ hx ↦ h hx
  have hu (x : V) : u (algebraMap V (Q j) x) = algebraMap V (Q (j + 1)) (s.tauInt x) :=
    congrArg (q (j + 1)) (G.localFrobenius_C s x)
  obtain ⟨hd, _, hi⟩ := tower_quotient_data G hw j
  obtain ⟨hd', hinj, hi'⟩ := tower_quotient_data G hw (j + 1)
  have hu₁ : Function.Injective u := by
    apply integral_embedding_injective (A := V)
    intro x y hxy
    rw [RingHom.comp_apply, RingHom.comp_apply, hu, hu] at hxy
    exact s.tauInt.injective (hinj hxy)
  have hu₂ : u.IsIntegral := by
    apply RingHom.IsIntegral.tower_top ((algebraMap V (Q j)).comp s.tauInt.symm.toRingHom)
    have heq : u.comp ((algebraMap V (Q j)).comp s.tauInt.symm.toRingHom) =
        algebraMap V (Q (j + 1)) := RingHom.ext fun x ↦
      (hu (s.tauInt.symm x)).trans (congrArg _ (s.tauInt.apply_symm_apply x))
    rw [heq]
    exact algebraMap_isIntegral_iff.mpr hi'
  obtain ⟨l, hl, hl'⟩ := extend_integral_embedding u hu₁ hu₂ e he
  exact ⟨l, hl, RingHom.ext fun x ↦ RingHom.congr_fun hl' (q j x)⟩

private theorem tower_evaluations (G : IntegralModel c) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hp : residueChar v = p) :
    ∃ E : ℕ → PowerSeries V →+* 𝓞_ℂ_[p],
      Function.Injective ((E 0).comp PowerSeries.C) ∧
      (∀ j, RingHom.ker (E j) = Ideal.span {G.localDivisionFactor v w j}) ∧
      ∀ j, (E (j + 1)).comp (G.localFrobenius (canonicalLocalGround g hw)) = E j := by
  let I := fun n ↦ Ideal.span {G.localDivisionFactor v w n}
  let Q := fun n ↦ PowerSeries V ⧸ I n
  let T := fun n ↦ {e : Q n →+* 𝓞_ℂ_[p] // Function.Injective e}
  obtain ⟨e, he⟩ := tower_base_embedding hw hp
  let a : T 0 := ⟨e.comp (tower_originQuotient G v w).toRingHom,
    he.comp (tower_originQuotient G v w).injective⟩
  let nextE (j : ℕ) (b : T j) : T (j + 1) :=
    ⟨(tower_step G hw j b.val b.property).choose, (tower_step G hw j b.val b.property).choose_spec.1⟩
  let b : ∀ j, T j := Nat.rec a nextE
  refine ⟨fun j ↦ (b j).val.comp (Ideal.Quotient.mk (I j)), ?_, ?_, ?_⟩
  · exact (b 0).property.comp (tower_quotient_data G hw 0).2.1
  · intro j
    rw [RingHom.ker_comp_of_injective _ (b j).property, Ideal.mk_ker]
  · intro j
    exact (tower_step G hw j (b j).val (b j).property).choose_spec.2

private theorem tower_small (G : IntegralModel c) (hw : w.asIdeal.LiesOver v.asIdeal)
    (j : ℕ) (E : PowerSeries V →+* 𝓞_ℂ_[p])
    (hk : RingHom.ker E = Ideal.span {G.localDivisionFactor v w j}) :
    ‖(E (G.localDivisionFactor v w 0) : ℂ_[p])‖ < 1 := by
  have hz : E (G.localDivisionFactor v w j) = 0 := by
    rw [← RingHom.mem_ker, hk]
    exact Ideal.mem_span_singleton_self _
  apply (complex_norm_integers p).norm_algebraMap_lt_one_iff.mpr
  cases j with
  | zero => rw [hz]; exact not_isUnit_zero
  | succ j =>
    let s := canonicalLocalGround g hw
    let a := s.intMap (canonicalLocalUniformizer v)
    let n := v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1)
    have hd : PowerSeries.C a ∣ G.localDivisionFactor v w (j + 1) - PowerSeries.X ^ n := by
      rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
        G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible v),
        map_pow, PowerSeries.map_X, sub_self]
    have h := map_dvd E hd
    rw [map_sub, hz, zero_sub, map_pow] at h
    rw [show G.localDivisionFactor v w 0 = PowerSeries.X from PowerSeries.map_X _]
    exact fun hu ↦ tower_nonunit (E.comp PowerSeries.C)
      (localUniformizer_irreducible s _ (canonicalLocalUniformizer_irreducible v))
      (isUnit_of_dvd_unit h (hu.pow n).neg)

end DivisionEmbeddings

/-- Paper: Complete IV.2.7.1, p. 432. A tower exists at each place over p. -/
theorem divisionTower_exists (G : IntegralModel c) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hp : residueChar v = p) : Nonempty (DivisionTower G v w p) := by
  obtain ⟨E, hi, hk, hc⟩ := tower_evaluations G hw hp
  let s := canonicalLocalGround g hw
  let b := LocalDisc.fromBase F H w (𝓞 F)
  let e : PowerSeries V ≃+* D := RingEquiv.ofBijective b
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
      PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩
  let ι : ℕ → D →+* 𝓞_ℂ_[p] := fun j ↦ (E j).comp e.symm.toRingHom
  have hι (j : ℕ) (x : PowerSeries V) : ι j (b x) = E j x :=
    congrArg (E j) (e.symm_apply_apply x)
  have hs : Function.Surjective b := e.surjective
  refine ⟨⟨hw, hp, (E 0).comp PowerSeries.C, hi, tower_continuous _
    (localUniformizer_irreducible s _ (canonicalLocalUniformizer_irreducible v)), ι,
    ?_, ?_, fun j ↦ ?_, ?_⟩⟩
  · intro j x
    rw [hι]
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      have h := RingHom.congr_fun (hc j) (PowerSeries.C (s.tauInt.symm x))
      rw [RingHom.comp_apply, G.localFrobenius_C s, s.tauInt.apply_symm_apply] at h
      rw [pow_succ]
      exact h.trans (ih (s.tauInt.symm x))
  · intro j
    apply Ideal.ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    rw [RingHom.mem_ker, hι, ← RingHom.mem_ker, hk, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton]
    exact (map_dvd_iff e).symm
  · rw [familyDivisionFactor, hι]
    exact tower_small G hw j (E j) (hk j)
  · intro j
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    have h := RingHom.congr_fun (familyLocalFrobenius_fromBase G s (𝓞 F)) y
    rw [RingHom.comp_apply, RingHom.comp_apply] at h
    rw [RingHom.comp_apply, h, hι, hι]
    exact RingHom.congr_fun (hc j) y

variable {R : DeRhamPeriods p}
variable {U : DivisionTower G v w p}

/-- Paper: Complete IV.2.7.1.1, p. 432. Ramified Witt vectors as a π-torsion-free,
π-adically complete 𝒪_L-algebra reducing to the tilt. The ordinary Witt map induces
zeroth coordinate on reduction. θ_L extends both θ and the chosen coefficient map. -/
structure RamifiedPeriods (R : DeRhamPeriods p) (U : DivisionTower G v w p) where
  P : Type
  [ringP : CommRing P]
  [domain : IsDomain P]
  ol : Oₗ →+* P
  faithful : Function.Injective ol
  base : R.A →+* P
  complete : IsAdicComplete (Ideal.span {ol (canonicalLocalUniformizer v)}) P
  modπ : P →+* PreTilt 𝓞_ℂ_[p] p
  onto : Function.Surjective modπ
  kernel : RingHom.ker modπ = Ideal.span {ol (canonicalLocalUniformizer v)}
  coeff (x : R.A) : modπ (base x) = (R.witt x).coeff 0
  φ : P ≃+* P
  phi_ol (x : Oₗ) : φ (ol x) = ol x
  phi_base (x : R.A) : φ (base x) = base ((R.φp ^ v.asIdeal.inertiaDeg ℤ) x)
  phi_mod (x : P) : modπ (φ x) = modπ x ^ v.asIdeal.absNorm
  θL : P →+* 𝓞_ℂ_[p]
  theta_ol (x : Oₗ) : θL (ol x) = U.emb ((canonicalLocalGround g U.hw).intMap x)
  theta_base (x : R.A) : θL (base x) = R.θ x

attribute [instance] RamifiedPeriods.ringP RamifiedPeriods.domain

/-- Paper: Complete IV.2.7.1.1, p. 432. The lift η of the whole compatible
system of points is Frobenius equivariant. -/
structure PeriodEvaluation (R : DeRhamPeriods p) (U : DivisionTower G v w p) where
  W : RamifiedPeriods R U
  η : D →+* W.P
  equivariant : η.comp (familyLocalFrobenius G (canonicalLocalGround g U.hw) (𝓞 F)) =
    W.φ.toRingHom.comp η
  evaluation (j : ℕ) : W.θL.comp ((W.φ.symm ^ j).toRingHom.comp η) = U.ι j

/- Use the successive evaluations as coordinates. A sequence is admissible to order
n + 1 when its difference from the q-th power of its shift is π times a sequence
admissible to order n. The intersection is saturated for coordinatewise division
by π, so its reduction is computed in the product of the residue rings. -/
section StrictSequences
variable {S : Type*} [CommRing S] (s : S →+* S) (t : S) (q : ℕ)

private def admissible : ℕ → S → Prop
  | 0, _ => True
  | n + 1, x => ∃ y, x - s x ^ q = t * y ∧ admissible n y

private theorem admissible_shift (ht : s t = t) (n : ℕ) (x : S)
    (hx : admissible s t q n x) : admissible s t q n (s x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := hx
    exact ⟨s y, by simpa only [map_sub, map_pow, map_mul, ht] using congrArg s hy, ih _ h⟩

private theorem admissible_down (n : ℕ) (x : S)
    (hx : admissible s t q (n + 1) x) : admissible s t q n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := hx
    exact ⟨y, hy, ih _ h⟩

private theorem admissible_image (ht : s t = t) {A : Type*} [CommRing A] (a : A →+* S)
    (F : A →+* A) (hc : ∀ x, s (a (F x)) = a x)
    (hd : ∀ x, ∃ y, a (F x - x ^ q) = t * a y)
    (n : ℕ) (x : A) : admissible s t q n (a x) := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y, hy⟩ := hd x
    have h := congrArg s hy
    rw [map_sub, map_pow, map_sub, hc, map_pow, map_mul, ht] at h
    exact ⟨s (a y), h, admissible_shift s t q ht _ _ (ih y)⟩

/-- At the next order, reduction and the q-th power of the shift must agree
modulo t in the preceding subring. Their equalizer gives the ring operations. -/
private theorem admissible_ring (ht : s t = t) (hnu : ¬IsUnit t) {f : ℕ} (hq : q = p ^ f)
    (ht' : ∀ n, admissible s t q n t)
    (hp : ∃ b, (p : S) = t * b ∧ ∀ n, admissible s t q n b)
    (n : ℕ) : ∃ T : Subring S, ∀ x, x ∈ T ↔ admissible s t q n x := by
  induction n with
  | zero => exact ⟨⊤, fun _ ↦ by simp [admissible]⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    let a : T := ⟨t, (hT _).mpr (ht' n)⟩
    let I := Ideal.span {a}
    let r := Ideal.Quotient.mk I
    have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (Ideal.span_singleton_ne_top (fun h ↦ hnu (h.map T.subtype)))
    have : CharP (T ⧸ I) p := by
      obtain ⟨b, hb, h⟩ := hp
      apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      rw [← map_natCast r, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨⟨b, (hT _).mpr (h n)⟩, Subtype.ext (by simpa using hb)⟩
    let σ := s.restrict T T (fun x hx ↦ (hT _).mpr
      (admissible_shift s t q ht _ _ ((hT _).mp hx)))
    let B := r.eqLocus ((iterateFrobenius _ p f).comp (r.comp σ))
    have he (x : T) : x ∈ B ↔ a ∣ x - σ x ^ q := by
      rw [RingHom.mem_eqLocus, RingHom.comp_apply, RingHom.comp_apply,
        iterateFrobenius_def, ← hq, ← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨B.map T.subtype, fun x ↦ ?_⟩
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy⟩ := (he z).mp hz
      exact ⟨y, congrArg T.subtype hy, (hT _).mp y.property⟩
    · intro hx
      let z : T := ⟨x, (hT _).mpr (admissible_down s t q n x hx)⟩
      obtain ⟨y, hy, h⟩ := hx
      exact ⟨z, (he z).mpr ⟨⟨y, (hT _).mpr h⟩, Subtype.ext hy⟩, rfl⟩

private theorem admissible_close (ht : s t = t)
    (n : ℕ) {x y : S} (hy : admissible s t q n y) (h : t ^ n ∣ x - y) :
    admissible s t q n x := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨z, hz, hz'⟩ := hy
    have h' := map_dvd s h
    rw [map_pow, ht, map_sub] at h'
    obtain ⟨w, hw⟩ := dvd_sub h (dvd_trans h' (sub_dvd_pow_sub_pow (s x) (s y) q))
    rw [pow_succ'] at hw
    refine ⟨z + t ^ n * w, ?_, ih hz' ?_⟩
    · linear_combination hw + hz
    · rw [add_sub_cancel_left]; exact dvd_mul_right _ _

/-- Saturation follows by iterating the equation for y obtained from admissibility
of t·y. The coefficient of the shifted y is divisible by t since q > 1. -/
private theorem strict_subring (ht : s t = t) (ht0 : IsLeftRegular t)
    (hnu : ¬IsUnit t) {f : ℕ} (hq : q = p ^ f) (hq' : 1 < q)
    (ht' : ∀ n, admissible s t q n t)
    (hp : ∃ b, (p : S) = t * b ∧ ∀ n, admissible s t q n b) :
    ∃ T : Subring S, (∀ x, x ∈ T ↔ ∀ n, admissible s t q n x) ∧
      ∀ y, t * y ∈ T → y ∈ T := by
  choose B hB using admissible_ring s t q ht hnu hq ht' hp
  let T := ⨅ n, B n
  have hT (x : S) : x ∈ T ↔ ∀ n, admissible s t q n x := by simp only [T, Subring.mem_iInf, hB]
  have hst (x : S) (hx : x ∈ T) : s x ∈ T := (hT _).mpr fun n ↦
    admissible_shift s t q ht n _ ((hT _).mp hx n)
  refine ⟨T, hT, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, _⟩ := (hT _).mp hy 1
  have hz' : z ∈ T := by
    refine (hT _).mpr fun n ↦ ?_
    obtain ⟨z', hz', h⟩ := (hT _).mp hy (n + 1)
    exact ht0 (hz'.symm.trans hz) ▸ h
  let a := s (t * y) ^ (q - 1)
  have ha : a ∈ T := T.pow_mem (hst _ hy) _
  have ha' : t ∣ a := by
    dsimp only [a]
    rw [map_mul, ht]
    exact dvd_pow (dvd_mul_right _ _) (by omega)
  have hey : y = z + a * s y := by
    apply ht0
    have h : s (t * y) ^ q = a * (t * s y) := by
      have he : t * s y = s (t * y) := by rw [map_mul, ht]
      rw [he, ← pow_succ, Nat.sub_add_cancel hq'.le]
    linear_combination hz + h
  have approx (n : ℕ) : ∃ b ∈ T, t ^ n ∣ y - b := by
    induction n with
    | zero => exact ⟨0, T.zero_mem, by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      obtain ⟨b, hb, h⟩ := ih
      refine ⟨z + a * s b, T.add_mem hz' (T.mul_mem ha (hst _ hb)), ?_⟩
      have hm := map_dvd s h
      rw [map_pow, ht, map_sub] at hm
      rw [pow_succ', hey, add_sub_add_left_eq_sub, ← mul_sub]
      exact mul_dvd_mul ha' hm
  refine (hT _).mpr fun n ↦ ?_
  obtain ⟨b, hb, h⟩ := approx n
  exact admissible_close s t q ht n ((hT _).mp hb n) h

private theorem strict_complete [IsAdicComplete (Ideal.span {t}) S]
    (ht : s t = t)
    (T : Subring S) (hT : ∀ x, x ∈ T ↔ ∀ n, admissible s t q n x)
    (hs : ∀ y, t * y ∈ T → y ∈ T) (a : T) (ha : (a : S) = t) :
    IsAdicComplete (Ideal.span {a}) T := by
  have hd (x : T) (n : ℕ) : a ^ n ∣ x ↔ t ^ n ∣ (x : S) := by
    constructor
    · intro h
      simpa only [map_pow, Subring.subtype_apply, ha] using map_dvd T.subtype h
    · rintro ⟨y, hy⟩
      have h (k : ℕ) (z : S) (h : t ^ k * z ∈ T) : z ∈ T := by
        induction k with
        | zero => simpa only [pow_zero, one_mul] using h
        | succ k ih => rw [pow_succ', mul_assoc] at h; exact ih (hs _ h)
      exact ⟨⟨y, h n y (hy ▸ x.property)⟩, Subtype.ext (by simpa only [Subring.coe_mul,
        Subring.coe_pow, ha] using hy)⟩
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }
  · intro x hx
    apply Subtype.ext
    apply IsHausdorff.eq_zero_of_forall_pow_dvd t
    intro n
    apply (hd x n).mp
    simpa only [TauCeti.sModEq_span_singleton_pow_iff, sub_zero] using hx n
  · intro u hu
    have hc {m n : ℕ} (h : m ≤ n) : t ^ m ∣ (u m : S) - u n :=
      (hd (u m - u n) m).mp ((TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mp (hu h))
    obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := Ideal.span {t}) (fun n ↦ (u n : S))
      (fun h ↦ (TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mpr (hc h))
    have hxt : x ∈ T := (hT _).mpr fun n ↦ admissible_close s t q ht n
      ((hT _).mp (u n).property n) ((TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mp (hx n).symm)
    refine ⟨⟨x, hxt⟩, fun n ↦ ?_⟩
    rw [TauCeti.sModEq_span_singleton_pow_iff, hd]
    exact (TauCeti.sModEq_span_singleton_pow_iff _ _ _ _).mp (hx n)

end StrictSequences

section SequenceReduction

local notation "C₀" => 𝓞_ℂ_[p]
local notation "Tilt" => PreTilt 𝓞_ℂ_[p] p

/-- Reduction modulo d gives compatible q-power roots. Sampling p-power roots
at multiples of f and changing the ideal of reduction identify these with the tilt. -/
private theorem sequence_reduction (d : C₀) (hd : ¬IsUnit d) (hp : d ∣ (p : C₀))
    [IsAdicComplete (Ideal.span {(p : C₀)}) C₀] [IsAdicComplete (Ideal.span {d}) C₀]
    {f : ℕ} (hf : f ≠ 0) (T : Subring (ℕ → C₀))
    (hc : ∀ x : T, ∀ n : ℕ, d ∣ x.val (n + 1) ^ (p ^ f) - x.val n) :
    let r := Ideal.Quotient.mk (Ideal.span {d})
    let i := Ideal.Quotient.factor (show Ideal.span {(p : C₀)} ≤ Ideal.span {d} from
      Ideal.span_singleton_le_span_singleton.mpr hp)
    ∃ m : T →+* Tilt, ∀ x y, m x = y ↔
      ∀ n : ℕ, r (x.val n) = i (PreTilt.coeff (n * f) y) := by
  intro r i
  let I := Ideal.span {d}
  have : Nontrivial (C₀ ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.span_singleton_ne_top hd)
  have : CharP (C₀ ⧸ I) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast r, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hp
  have hle : Ideal.span {(p : C₀)} ≤ I := Ideal.span_singleton_le_span_singleton.mpr hp
  let e : Tilt ≃+* Perfection (C₀ ⧸ I) p :=
    PreTilt.equivPerfection.trans (Perfection.quotientRingEquiv p hle)
  let u := Perfection.powIndexEquiv (M := C₀ ⧸ I) (p := p) hf
  let l (x : T) : Perfection (C₀ ⧸ I) (p ^ f) :=
    ⟨fun n ↦ r (x.val n), fun n ↦ by
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hc x n⟩
  let m (x : T) := e.symm (u.symm (l x))
  have spec (x : T) (y : Tilt) : m x = y ↔ ∀ n : ℕ, r (x.val n) = i (PreTilt.coeff (n * f) y) := by
    dsimp only [m]
    rw [e.symm_apply_eq, u.symm_apply_eq]
    have eq (n : ℕ) : Perfection.coeffMonoidHom _ _ n (u (e y)) = i (PreTilt.coeff (n * f) y) := by
      rw [Perfection.coeffMonoidHom_powIndexEquiv, Perfection.coeffMonoidHom_eq_coeff,
        RingEquiv.trans_apply, Perfection.coeff_quotientRingEquiv, PreTilt.coeff_equivPerfection]
    simp only [← eq]
    exact ⟨fun h n ↦ congrArg (Perfection.coeffMonoidHom _ _ n) h,
      fun h ↦ Perfection.extMonoid (fun n ↦ h n)⟩
  have h (x : T) := (spec x _).mp rfl
  refine ⟨{ toFun := m
            map_one' := (spec _ _).mpr fun n ↦ by simp
            map_zero' := (spec _ _).mpr fun n ↦ by simp
            map_mul' := fun x y ↦ (spec _ _).mpr fun n ↦ by
              simp only [Subring.coe_mul, Pi.mul_apply, map_mul, h]
            map_add' := fun x y ↦ (spec _ _).mpr fun n ↦ by
              simp only [Subring.coe_add, Pi.add_apply, map_add, h] }, spec⟩

/-- The shift is invertible modulo t with inverse the q-th power map.
Completeness lifts surjectivity, and the t-adic order detects injectivity. -/
private theorem strict_bijective {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    (t : A) [IsAdicComplete (Ideal.span {t}) A] (ht : IsLeftRegular t)
    (m : A →+* B) (hm : RingHom.ker m = Ideal.span {t}) (s : A →+* A)
    (hs : s t = t) (q : ℕ) (hq : ∀ x, m (s x) ^ q = m x) :
    IsDomain A ∧ Function.Bijective s := by
  have hd (x : A) : t ∣ x ↔ m x = 0 := by rw [← Ideal.mem_span_singleton, ← hm, RingHom.mem_ker]
  have fac (x : A) (hx : x ≠ 0) : ∃ n : ℕ, ∃ u, x = t ^ n * u ∧ m u ≠ 0 := by
    have h : FiniteMultiplicity t x := FiniteMultiplicity.not_iff_forall.not_right.mpr
      fun h ↦ hx (IsHausdorff.eq_zero_of_forall_pow_dvd t h)
    obtain ⟨u, hu, hnu⟩ := h.exists_eq_pow_mul_and_not_dvd
    exact ⟨_, u, hu, fun e ↦ hnu ((hd _).mpr e)⟩
  have : Nontrivial A := m.domain_nontrivial
  have dom : IsDomain A := by
    refine (isDomain_iff_noZeroDivisors_and_nontrivial A).mpr ⟨⟨fun {x y} h ↦ ?_⟩, inferInstance⟩
    by_contra! hxy
    obtain ⟨n, u, rfl, hu⟩ := fac x hxy.1
    obtain ⟨k, v, rfl, hv⟩ := fac y hxy.2
    rw [mul_mul_mul_comm, ← pow_add] at h
    have he := (ht.pow (n + k)) (h.trans (mul_zero _).symm)
    exact mul_ne_zero hu hv (by rw [← map_mul, he, map_zero])
  refine ⟨dom, (RingHom.injective_iff_ker_eq_bot _).mpr
    ((RingHom.ker_eq_bot_iff_eq_zero _).mpr fun x hx ↦ ?_), ?_⟩
  · by_contra hn
    obtain ⟨n, u, rfl, hu⟩ := fac x hn
    rw [map_mul, map_pow, hs] at hx
    have he := (ht.pow n) (hx.trans (mul_zero _).symm)
    have h : m u = m 0 := (hq u).symm.trans (by rw [he, ← map_zero s, hq, map_zero s])
    exact hu (h.trans (map_zero _))
  · have he : (Ideal.span {t}).map s = Ideal.span {t} := by
      rw [Ideal.map_span, Set.image_singleton, hs]
    have : IsHausdorff ((Ideal.span {t}).map s) A := he.symm ▸ inferInstanceAs
      (IsHausdorff (Ideal.span {t}) A)
    apply surjective_of_mk_map_comp_surjective (I := Ideal.span {t}) s
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨y ^ q, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, he, ← hm, RingHom.mem_ker, map_sub, map_pow,
      map_pow, hq, sub_self]

end SequenceReduction

section OrdinarySequences

local notation "C₀" => 𝓞_ℂ_[p]

private def seqShift : (ℕ → C₀) →+* (ℕ → C₀) :=
  RingHom.pi fun n ↦ Pi.evalRingHom _ (n + 1)

/-- Ordinary Witt vectors evaluated at successive inverse q-Frobenius translates. -/
private def seqBase (R : DeRhamPeriods p) (f : ℕ) : R.A →+* (ℕ → C₀) :=
  RingHom.pi fun n ↦ R.θ.comp ((R.φp ^ f).symm ^ n).toRingHom

private theorem seqBase_shift (R : DeRhamPeriods p) (f : ℕ) (x : R.A) :
    seqShift (seqBase R f ((R.φp ^ f) x)) = seqBase R f x := by
  funext n
  let F := R.φp ^ f
  exact congrArg R.θ (by rw [pow_succ]; exact congrArg (F.symm ^ n) (F.symm_apply_apply x))

private theorem seqBase_pow (R : DeRhamPeriods p) (x : R.A) (f : ℕ) :
    (R.witt ((R.φp ^ f) x)).coeff 0 = (R.witt x).coeff 0 ^ (p ^ f) := by
  induction f with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ f ih =>
    rw [pow_succ']
    change (R.witt (R.φp ((R.φp ^ f) x))).coeff 0 = _
    rw [R.frob_spec, WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP,
      ih, ← pow_mul, pow_succ]

private theorem seqBase_mod (R : DeRhamPeriods p) (f : ℕ) (x : R.A) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : C₀)}) (seqBase R f x n) =
      PreTilt.coeff (n * f) ((R.witt x).coeff 0) := by
  have := R.complete
  let y := ((R.φp ^ f).symm ^ n) x
  have he : (R.φp ^ (n * f)) y = x := by
    rw [Nat.mul_comm, pow_mul]
    let F := R.φp ^ f
    have hi : F ^ n * F.symm ^ n = 1 := by
      change F ^ n * (F⁻¹) ^ n = 1
      rw [inv_pow, mul_inv_cancel]
    exact congrArg (fun e : R.A ≃+* R.A ↦ e x) hi
  change Ideal.Quotient.mk _ (R.θ y) = _
  rw [R.theta_spec, WittVector.mk_fontaineTheta, ← he, seqBase_pow]
  exact (Perfection.coeffMonoidHom_pow_p_pow_self (R.witt y |>.coeff 0) (n * f)).symm

private theorem seqBase_admissible (R : DeRhamPeriods p) (f : ℕ) (d : C₀)
    (hd : ¬ IsUnit (fun _ : ℕ ↦ d))
    (ht : ∀ n, admissible seqShift (fun _ ↦ d) (p ^ f) n (fun _ ↦ d))
    (hp : ∃ b, (p : ℕ → C₀) = (fun _ ↦ d) * b ∧
      ∀ n, admissible seqShift (fun _ ↦ d) (p ^ f) n b)
    (n : ℕ) (x : R.A) : admissible seqShift (fun _ ↦ d) (p ^ f) n (seqBase R f x) := by
  have h (y : R.A) : (p : R.A) ∣ (R.φp ^ f) y - y ^ (p ^ f) := by
    rw [← map_dvd_iff R.witt, map_natCast, ← Ideal.mem_span_singleton,
      ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, map_pow, map_sub, map_pow]
    exact sub_eq_zero.mpr (seqBase_pow R y f)
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨T, hT⟩ := admissible_ring seqShift (fun _ ↦ d) (p ^ f) rfl hd rfl ht hp n
    obtain ⟨b, hb, hb'⟩ := hp
    let y := (R.φp ^ f).symm x
    obtain ⟨z, hz⟩ := h y
    dsimp only [y] at hz
    rw [RingEquiv.apply_symm_apply] at hz
    have he := congrArg (seqBase R f) hz
    rw [map_sub, map_pow, map_mul, map_natCast, hb, mul_assoc] at he
    refine ⟨_, ?_, (hT _).mp (T.mul_mem ((hT _).mpr (hb' n)) ((hT _).mpr (ih z)))⟩
    have hy := seqBase_shift R f y
    dsimp only [y] at hy
    rw [RingEquiv.apply_symm_apply] at hy
    rw [hy]
    exact he

end OrdinarySequences

section TowerSequences

local notation "C₀" => 𝓞_ℂ_[p]
local notation "Tilt" => PreTilt 𝓞_ℂ_[p] p

private def seqEval (U : DivisionTower G v w p) : D →+* (ℕ → C₀) := RingHom.pi U.ι

private def seqCoeff (U : DivisionTower G v w p) : Oₗ →+* (ℕ → C₀) :=
  RingHom.pi fun _ ↦ U.emb.comp (canonicalLocalGround g U.hw).intMap

private theorem seqCoeff_eq (U : DivisionTower G v w p) (x : Oₗ) :
    let s := canonicalLocalGround g U.hw
    seqEval U (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C (s.intMap x))) = seqCoeff U x := by
  intro s
  funext n
  refine (U.constants n _).trans (congrArg U.emb ?_)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact (congrArg s.tauInt.symm ih).trans (s.tauInt.symm_apply_eq.mpr (s.tauInt_intMap x).symm)

private theorem seqEval_admissible (U : DivisionTower G v w p)
    (hφ : ∀ x : PowerSeries V, PowerSeries.C ((canonicalLocalGround g U.hw).intMap
      (canonicalLocalUniformizer v)) ∣ G.localFrobenius (canonicalLocalGround g U.hw) x -
        x ^ v.asIdeal.absNorm)
    (n : ℕ) (x : D) :
    admissible seqShift (seqCoeff U (canonicalLocalUniformizer v))
      (p ^ v.asIdeal.inertiaDeg ℤ) n (seqEval U x) := by
  let s := canonicalLocalGround g U.hw
  let b := LocalDisc.fromBase F H w (𝓞 F)
  have hb : Function.Surjective b :=
    PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective
  obtain ⟨y, rfl⟩ := hb x
  rw [show p ^ v.asIdeal.inertiaDeg ℤ = v.asIdeal.absNorm by rw [absNorm_eq_residueChar_pow_inertiaDeg, U.below]]
  refine admissible_image seqShift _ _ rfl ((seqEval U).comp b) (G.localFrobenius s) ?_ ?_ n y
  · intro z
    funext k
    have h := RingHom.congr_fun (familyLocalFrobenius_fromBase G s (𝓞 F)) z
    exact (congrArg (U.ι (k + 1)) h.symm).trans (RingHom.congr_fun (U.compatible k) (b z))
  · intro z
    obtain ⟨y, hy⟩ := hφ z
    exact ⟨y, (congrArg ((seqEval U).comp b) hy).trans
      ((map_mul _ _ _).trans (congrArg (· * _) (seqCoeff_eq U _)))⟩

private theorem localFrobenius_sub_pow_dvd (U : DivisionTower G v w p) (x : PowerSeries V) :
    PowerSeries.C ((canonicalLocalGround g U.hw).intMap (canonicalLocalUniformizer v)) ∣
      G.localFrobenius (canonicalLocalGround g U.hw) x - x ^ v.asIdeal.absNorm := by
  let s := canonicalLocalGround g U.hw
  let r := IsLocalRing.residue V
  let Φ := localDiscMap w (G.idealHom (primeIdeal v)).toPowerSeries
  have hΦ : Φ.map r = PowerSeries.X ^ v.asIdeal.absNorm := by
    let f := algebraMap (𝓞 H) V
    have hr (a : 𝓞 H) (ha : a ∈ w.asIdeal) : (r.comp f) a = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (IsLocalRing.mem_maximalIdeal _).mpr
        (fun hu ↦ (w.isUnit_algebraMap_adicCompletionIntegers_iff a).mp hu ha)
    let e := Ideal.Quotient.lift w.asIdeal (r.comp f) hr
    have he : e.comp (Ideal.Quotient.mk w.asIdeal) = r.comp f :=
      Ideal.Quotient.lift_comp_mk _ _ _
    dsimp only [Φ]
    rw [localDiscMap, ← RingHom.comp_apply, ← PowerSeries.map_comp, ← he, PowerSeries.map_comp,
      RingHom.comp_apply, G.primeHom_reduction v w s.liesOver, map_pow, PowerSeries.map_X]
  have hz : Φ.constantCoeff = 0 := by
    dsimp only [Φ]
    rw [localDiscMap, PowerSeries.constantCoeff_map,
      (G.idealHom (primeIdeal v)).zero_constantCoeff, map_zero]
  have hφ : G.localFrobenius s x = (x.map s.tauInt.toRingHom).subst Φ := by
    simp only [IntegralModel.localFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, PowerSeries.coe_substAlgHom, Φ]
  have hp : ¬ IsUnit (p : V) := fun h ↦ period_prime_nonunit p
    (by simpa only [map_natCast] using h.map U.emb)
  have : CharP (IsLocalRing.ResidueField V) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast r, IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hp)
  have hq : v.asIdeal.absNorm = p ^ v.asIdeal.inertiaDeg ℤ := by
    rw [absNorm_eq_residueChar_pow_inertiaDeg, U.below]
  have he : r.comp s.tauInt.toRingHom =
      (iterateFrobenius _ p (v.asIdeal.inertiaDeg ℤ)).comp r := by
    apply RingHom.ext
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, ← hq]
    exact s.residue_pow a
  rw [PowerSeries.C_dvd_iff_map_mk_eq_zero,
    localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)]
  change PowerSeries.map r (G.localFrobenius s x - x ^ v.asIdeal.absNorm) = 0
  have hms : PowerSeries.map r ((x.map s.tauInt.toRingHom).subst Φ) =
      ((x.map s.tauInt.toRingHom).map r).subst (Φ.map r) :=
    PowerSeries.map_subst (.of_constantCoeff_zero' hz) _
  rw [map_sub, hφ, hms, hΦ, map_pow,
    ← RingHom.comp_apply, ← PowerSeries.map_comp, he, PowerSeries.map_comp,
    RingHom.comp_apply, hq, sub_eq_zero,
    ← PowerSeries.expand_apply _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    ← PowerSeries.map_expand, PowerSeries.map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero]

private theorem seqCoeff_injective (U : DivisionTower G v w p) :
    Function.Injective (seqCoeff U) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn
    (canonicalLocalUniformizer_irreducible v)
  have he := map_dvd (seqCoeff U) h.dvd
  rw [hx, zero_dvd_iff, map_pow] at he
  have h0 := congrFun he 0
  have hne := (localUniformizer_irreducible (canonicalLocalGround g U.hw) _
    (canonicalLocalUniformizer_irreducible v)).ne_zero
  exact pow_ne_zero n (fun h ↦ hne (U.injective (h.trans U.emb.map_zero.symm))) h0

private theorem seqData (U : DivisionTower G v w p) :
    let d := seqCoeff U (canonicalLocalUniformizer v) 0
    let t : ℕ → C₀ := fun _ ↦ d
    let q := p ^ v.asIdeal.inertiaDeg ℤ
    d ≠ 0 ∧ ¬IsUnit d ∧ d ∣ (p : C₀) ∧
      (∀ n, admissible seqShift t q n t) ∧
      (∃ b, (p : ℕ → C₀) = t * b ∧ ∀ n, admissible seqShift t q n b) := by
  intro d t q
  have h (x : Oₗ) (n : ℕ) : admissible seqShift t q n (seqCoeff U x) := by
    rw [← seqCoeff_eq U x]
    exact seqEval_admissible U (localFrobenius_sub_pow_dvd U) n _
  have hp : ¬ IsUnit (p : Oₗ) := fun h ↦ period_prime_nonunit p
    (by simpa only [map_natCast] using h.map (U.emb.comp (canonicalLocalGround g U.hw).intMap))
  have hm : (Ideal.span {canonicalLocalUniformizer v}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (canonicalLocalUniformizer_irreducible v)
  have hmem := (IsLocalRing.mem_maximalIdeal _).mpr hp
  rw [← IsLocalRing.eq_maximalIdeal hm, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have he := congrArg (seqCoeff U) hb
  rw [map_natCast, map_mul] at he
  have ha := localUniformizer_irreducible (canonicalLocalGround g U.hw) _
    (canonicalLocalUniformizer_irreducible v)
  exact ⟨fun e ↦ ha.ne_zero (U.injective (e.trans U.emb.map_zero.symm)), tower_nonunit U.emb ha,
    ⟨_, congrFun he 0⟩, h _, _, he, h b⟩

/-- The complete subring contains the three required maps and is stable under the shift. -/
private theorem seqRing (R : DeRhamPeriods p) (U : DivisionTower G v w p) :
    let t := seqCoeff U (canonicalLocalUniformizer v)
    let f := v.asIdeal.inertiaDeg ℤ
    ∃ T : Subring (ℕ → C₀), (∀ x, seqCoeff U x ∈ T) ∧ (∀ x, seqBase R f x ∈ T) ∧
      (∀ x, seqEval U x ∈ T) ∧ (∀ x ∈ T, seqShift x ∈ T) ∧
      (∀ x ∈ T, t ∣ x - seqShift x ^ (p ^ f)) ∧ (∀ y, t * y ∈ T → y ∈ T) ∧
      ∀ a : T, a.val = t → IsAdicComplete (Ideal.span {a}) T := by
  intro t f
  obtain ⟨hn, hnu, _, ht, hb⟩ := seqData U
  have hne : ¬ IsUnit t := fun h ↦ hnu (h.map (Pi.evalRingHom _ 0))
  have hr : IsLeftRegular t := fun x y h ↦ funext fun k ↦ mul_left_cancel₀ hn (congrFun h k)
  have hq : 1 < p ^ f := by
    rw [show p ^ f = v.asIdeal.absNorm by rw [absNorm_eq_residueChar_pow_inertiaDeg, U.below]]
    rw [Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff, ne_eq,
      Ideal.absNorm_eq_one_iff]
    exact ⟨v.ne_bot, v.isPrime.ne_top⟩
  obtain ⟨T, hT, hs⟩ := strict_subring seqShift t _ rfl hr hne (p := p) rfl hq ht hb
  have hE (x : D) := (hT _).mpr (fun n ↦ seqEval_admissible U (localFrobenius_sub_pow_dvd U) n x)
  have : IsAdicComplete (Ideal.span {t 0}) C₀ := (complex_norm_integers p).isAdicComplete_span_singleton
    ((complex_norm_integers p).norm_algebraMap_lt_one_iff.mpr hnu)
  have : IsAdicComplete (Ideal.span {t}) (ℕ → C₀) :=
    IsAdicComplete.pi_span_singleton (A := fun _ : ℕ ↦ C₀) (fun _ ↦ t 0)
  refine ⟨T, fun x ↦ ?_, fun x ↦ (hT _).mpr (fun n ↦ seqBase_admissible R f (t 0) hne ht hb n x),
    hE, fun x hx ↦ (hT _).mpr (fun n ↦ admissible_shift _ _ _ rfl n _ ((hT _).mp hx n)),
    fun x hx ↦ ?_, hs, strict_complete seqShift t _ rfl T hT hs⟩
  · rw [← seqCoeff_eq U x]; exact hE _
  · obtain ⟨y, hy, _⟩ := (hT _).mp hx 1
    exact ⟨y, hy⟩

private theorem seqReduce (R : DeRhamPeriods p) (U : DivisionTower G v w p)
    (T : Subring (ℕ → C₀)) (a : T) (ha : a.val = seqCoeff U (canonicalLocalUniformizer v))
    (b : R.A →+* T) (hb : ∀ x, (b x).val = seqBase R (v.asIdeal.inertiaDeg ℤ) x)
    (hs : ∀ y, a.val * y ∈ T → y ∈ T)
    (hc : ∀ x ∈ T, a.val ∣ x - seqShift x ^ (p ^ v.asIdeal.inertiaDeg ℤ)) :
    ∃ m : T →+* Tilt, RingHom.ker m = Ideal.span {a} ∧
      ∀ x, m (b x) = (R.witt x).coeff 0 := by
  have := R.complete
  let d := seqCoeff U (canonicalLocalUniformizer v) 0
  obtain ⟨_, hnu, hp, _⟩ := seqData U
  have : IsAdicComplete (Ideal.span {d}) C₀ := (complex_norm_integers p).isAdicComplete_span_singleton
    ((complex_norm_integers p).norm_algebraMap_lt_one_iff.mpr hnu)
  have hf : v.asIdeal.inertiaDeg ℤ ≠ 0 := by
    intro h
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by
      rw [absNorm_eq_residueChar_pow_inertiaDeg, h, pow_zero]))
  obtain ⟨m, hm⟩ := sequence_reduction d hnu hp hf T (by
    intro x n
    obtain ⟨z, hz⟩ := hc x x.property
    rw [ha] at hz
    exact dvd_neg.mp (by rw [neg_sub]; exact ⟨z n, congrFun hz n⟩))
  refine ⟨m, ?_, fun x ↦ (hm _ _).mpr fun n ↦ ?_⟩
  · ext x
    rw [RingHom.mem_ker, hm, Ideal.mem_span_singleton]
    simp only [map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro h
      choose z hz using h
      have he : x.val = a.val * z := by rw [ha]; exact funext hz
      exact ⟨⟨z, hs _ (he ▸ x.property)⟩, Subtype.ext he⟩
    · rintro ⟨z, rfl⟩ n
      rw [Subring.coe_mul, ha]
      exact ⟨z.val n, rfl⟩
  · rw [hb, ← seqBase_mod, Ideal.Quotient.factor_mk]

private theorem seqEquiv (U : DivisionTower G v w p) (T : Subring (ℕ → C₀))
    (a : T) (ha : a.val = seqCoeff U (canonicalLocalUniformizer v))
    [IsAdicComplete (Ideal.span {a}) T]
    [IsAdicComplete (Ideal.span {(p : C₀)}) C₀]
    (m : T →+* Tilt) (hm : RingHom.ker m = Ideal.span {a})
    (hs : ∀ x ∈ T, seqShift x ∈ T)
    (sat : ∀ y, a.val * y ∈ T → y ∈ T)
    (hc : ∀ x ∈ T, a.val ∣ x - seqShift x ^ (p ^ v.asIdeal.inertiaDeg ℤ)) :
    IsDomain T ∧ ∃ e : T ≃+* T, (∀ x, (e x).val = seqShift x.val) ∧
      ∀ x, m (e.symm x) = m x ^ v.asIdeal.absNorm := by
  let s := seqShift.restrict T T hs
  have hreg : IsLeftRegular a := by
    intro x y h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    rw [Subring.coe_mul, Subring.coe_mul, ha] at he
    exact funext fun n ↦ mul_left_cancel₀ (seqData U).1 (congrFun he n)
  have h : s a = a := Subtype.ext (by
    change seqShift a.val = a.val
    rw [ha]; rfl)
  have hq (x : T) : m (s x) ^ v.asIdeal.absNorm = m x := by
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hm,
      Ideal.mem_span_singleton, absNorm_eq_residueChar_pow_inertiaDeg, U.below]
    obtain ⟨z, hz⟩ := hc x x.property
    have he : (x - s x ^ (p ^ v.asIdeal.inertiaDeg ℤ) : T).val = a.val * z := hz
    exact ⟨⟨z, sat _ (he ▸ Subtype.property _)⟩, Subtype.ext he⟩
  obtain ⟨hd, hb⟩ := strict_bijective a hreg m hm s h _ hq
  let e := RingEquiv.ofBijective s hb
  refine ⟨hd, e, fun _ ↦ rfl, fun x ↦ ?_⟩
  exact (hq (e.symm x)).symm.trans (congrArg (fun y ↦ m y ^ v.asIdeal.absNorm)
    (e.apply_symm_apply x))

end TowerSequences

/-- Paper: Complete IV.2.7.1.1, p. 432 (invoking Complete Theorem III.4.4.2.1, p. 338).
Existence of the ramified period ring `W_L(𝒪_{C♭})` together with the Frobenius-equivariant
evaluation `η : D → W_L(𝒪_{C♭})` lifting the compatible system of division points
(applying the construction of Marks [Mar, Construction 3.20, Proposition 3.22, Lemma 4.5]
to the relative formal `A`-module `G`). -/
theorem periodEvaluation_exists (R : DeRhamPeriods p) (U : DivisionTower G v w p) :
    Nonempty (PeriodEvaluation R U) := by
  have := R.complete
  obtain ⟨T, ho, hb, hi, hs, hc, sat, ht⟩ := seqRing R U
  let ol := (seqCoeff U).codRestrict T ho
  let a := ol (canonicalLocalUniformizer v)
  let b := (seqBase R (v.asIdeal.inertiaDeg ℤ)).codRestrict T hb
  let η := (seqEval U).codRestrict T hi
  have : IsAdicComplete (Ideal.span {a}) T := ht a rfl
  obtain ⟨m, hm, hb'⟩ := seqReduce R U T a rfl b (fun _ ↦ rfl) sat hc
  obtain ⟨hd, e, he, hq⟩ := seqEquiv U T a rfl m hm hs sat hc
  let θ := (Pi.evalRingHom (fun _ : ℕ ↦ 𝓞_ℂ_[p]) 0).comp T.subtype
  have hout : Function.Surjective m := by
    intro x
    exact ⟨b (R.witt.symm (WittVector.teichmuller p x)), by
      rw [hb', R.witt.apply_symm_apply, WittVector.teichmuller_coeff_zero]⟩
  have heo (x : Oₗ) : e.symm (ol x) = ol x :=
    e.symm_apply_eq.mpr (Subtype.ext (he (ol x)).symm)
  have heb (x : R.A) : e.symm (b x) = b ((R.φp ^ v.asIdeal.inertiaDeg ℤ) x) :=
    e.symm_apply_eq.mpr (Subtype.ext ((he _).trans (seqBase_shift R _ x)).symm)
  let W : RamifiedPeriods R U :=
    { P := T
      ol := ol
      faithful := fun _ _ h ↦ seqCoeff_injective U (congrArg Subtype.val h)
      base := b
      complete := ht a rfl
      modπ := m
      onto := hout
      kernel := hm
      coeff := hb'
      φ := e.symm
      phi_ol := heo
      phi_base := heb
      phi_mod := hq
      θL := θ
      theta_ol := fun _ ↦ rfl
      theta_base := fun _ ↦ rfl }
  refine ⟨⟨W, η, RingHom.ext fun x ↦ ?_, fun j ↦ RingHom.ext fun x ↦ ?_⟩⟩
  · apply e.eq_symm_apply.mpr
    apply Subtype.ext
    exact (he _).trans (funext fun n ↦ RingHom.congr_fun (U.compatible n) x)
  · have h (n k : ℕ) : ((e ^ n) (η x)).val k = U.ι (k + n) x := by
      induction n generalizing k with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']
        exact (congrFun (he ((e ^ n) (η x))) k).trans ((ih (k + 1)).trans
          (congrArg (fun j ↦ U.ι j x) (by omega)))
    exact (h j 0).trans (congrArg (fun j ↦ U.ι j x) (Nat.zero_add _))

namespace PeriodEvaluation

variable (J : PeriodEvaluation R U)

/-- Paper: Complete IV.2.7.1.1, p. 432. The j-th successive substitution. -/
@[expose] def i (j : ℕ) : D →+* J.W.P := (J.W.φ.symm ^ j).toRingHom.comp J.η

/-- Paper: Complete IV.2.7.1.1, p. 432. Reduction gives the prescribed evaluation. -/
theorem theta_i (j : ℕ) : J.W.θL.comp (J.i j) = U.ι j := J.evaluation j

/-- Paper: Complete IV.2.7.1, p. 432. The substitutions intertwine adjacent levels. -/
theorem i_phi (j : ℕ) : (J.i (j + 1)).comp
    (familyLocalFrobenius G (canonicalLocalGround g U.hw) (𝓞 F)) = J.i j := by
  ext x
  change (J.W.φ.symm ^ (j + 1)) ((J.η.comp _) x) = (J.W.φ.symm ^ j) (J.η x)
  rw [J.equivariant, pow_succ]
  exact congrArg (J.W.φ.symm ^ j) (J.W.φ.symm_apply_apply (J.η x))

/-- Paper: Complete IV.2.7.3.1, p. 434. Frobenius commutes with the
first substitution used for the adic extension. -/
theorem first_equivariant : (J.i 1).comp
    (familyLocalFrobenius G (canonicalLocalGround g U.hw) (𝓞 F)) =
      J.W.φ.toRingHom.comp (J.i 1) := by
  rw [J.i_phi 0]
  ext x
  exact (J.W.φ.apply_symm_apply (J.η x)).symm

section CompleteKernel

private theorem complete_kernel_span {A B : Type*} [CommRing A] [CommRing B]
    (θ : A →+* B) {t δ : A} [IsAdicComplete (Ideal.span {t}) A] (hδ : θ δ = 0)
    (hstep : ∀ x : RingHom.ker θ, ∃ y : A, ∃ z : RingHom.ker θ, (x : A) = δ * y + t * z) :
    Ideal.span {δ} = RingHom.ker θ := by
  let J := Ideal.span {t}
  refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hδ) ?_
  intro x hx
  choose y z hz using hstep
  let f : ℕ → A × RingHom.ker θ :=
    Nat.rec (0, ⟨x, hx⟩) fun n a ↦ (a.1 + t ^ n * y a.2, z a.2)
  have hrec (n : ℕ) : x = δ * (f n).1 + t ^ n * (f n).2 := by
    induction n with
    | zero => simp only [f, Nat.rec_zero, mul_zero, pow_zero, one_mul, zero_add]
    | succ n ih =>
      change x = δ * ((f n).1 + t ^ n * y (f n).2) + t ^ (n + 1) * z (f n).2
      calc
        x = δ * (f n).1 + t ^ n * (f n).2 := ih
        _ = _ := by rw [hz (f n).2, pow_succ]; ring
  have hcong (m n : ℕ) (hmn : m ≤ n) : (f m).1 ≡ (f n).1 [SMOD (J ^ m • ⊤ : Ideal A)] := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      change (f n).1 - ((f n).1 + t ^ n * y (f n).2) ∈ J ^ m
      rw [sub_add_cancel_left, Ideal.neg_mem_iff]
      exact Ideal.pow_le_pow_right hmn
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n))
  obtain ⟨b, hb⟩ := IsPrecomplete.prec' (I := J) (fun n ↦ (f n).1) (hcong _ _)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨b, (IsHausdorff.eq_iff_smodEq (I := J)).mpr fun n ↦ ?_⟩
  have hxn : x ≡ δ * (f n).1 [SMOD (J ^ n • ⊤ : Ideal A)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hrec n, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) n)
  exact hxn.trans (SModEq.rfl.mul (hb n))

end CompleteKernel

section RamifiedEvaluation

private theorem period_absNorm_gt_one (v : HeightOneSpectrum (𝓞 F)) : 1 < v.asIdeal.absNorm := by
  rw [Nat.one_lt_iff_ne_zero_and_ne_one, ne_eq, Ideal.absNorm_eq_zero_iff, ne_eq,
    Ideal.absNorm_eq_one_iff]
  exact ⟨v.ne_bot, v.isPrime.ne_top⟩

private theorem ramified_parameter_data (W : RamifiedPeriods R U) :
    let t := W.ol (canonicalLocalUniformizer v)
    W.θL t ≠ 0 ∧ IsAdicComplete (Ideal.span {W.θL t}) 𝓞_ℂ_[p] := by
  let a := (canonicalLocalGround g U.hw).intMap (canonicalLocalUniformizer v)
  have ha : Irreducible a :=
    localUniformizer_irreducible _ _ (canonicalLocalUniformizer_irreducible v)
  have hn : (p : V) ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
      (by simpa only [map_natCast, map_zero] using congrArg U.emb h)
  obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible hn ha
  have hd : (p : 𝓞_ℂ_[p]) ∣ U.emb a ^ n := by
    simpa only [map_natCast, map_pow] using map_dvd U.emb h.dvd
  have hnu : ¬ IsUnit (U.emb a) :=
    fun hu ↦ period_prime_nonunit p (isUnit_of_dvd_unit hd (hu.pow n))
  dsimp only
  rw [W.theta_ol]
  refine ⟨fun hz ↦ ha.ne_zero (U.injective (hz.trans U.emb.map_zero.symm)), ?_⟩
  exact (complex_norm_integers p).isAdicComplete_span_singleton
    ((complex_norm_integers p).norm_algebraMap_lt_one_iff.mpr hnu)

private theorem ramified_untilt_sub_dvd (W : RamifiedPeriods R U) (x : W.P) :
    letI := R.complete
    W.θL (W.ol (canonicalLocalUniformizer v)) ∣ (W.modπ x).untilt - W.θL x := by
  have := R.complete
  let t := W.ol (canonicalLocalUniformizer v)
  let u := R.witt.symm (WittVector.teichmuller p (W.modπ x))
  have hu : x - W.base u ∈ RingHom.ker W.modπ := by
    rw [RingHom.mem_ker, map_sub, W.coeff, R.witt.apply_symm_apply, WittVector.teichmuller_coeff_zero,
      sub_self]
  have hx : t ∣ x - W.base u := Ideal.mem_span_singleton.mp (W.kernel ▸ hu)
  have he : W.θL (W.base u) = (W.modπ x).untilt := by
    rw [W.theta_base, R.theta_spec, R.witt.apply_symm_apply, WittVector.fontaineTheta_teichmuller]
  exact dvd_neg.mp (by simpa only [map_sub, he, neg_sub] using map_dvd W.θL hx)

private theorem ramified_frobenius_eval_separates (W : RamifiedPeriods R U) {x : W.P}
    (hx : ∀ n : ℕ, W.θL ((W.φ.symm ^ n) x) = 0) : x = 0 := by
  have := R.complete
  have := W.complete
  let t := W.ol (canonicalLocalUniformizer v)
  let Q := v.asIdeal.absNorm
  let d := W.θL t
  obtain ⟨hd, hc⟩ := ramified_parameter_data W
  have : IsAdicComplete (Ideal.span {d}) 𝓞_ℂ_[p] := hc
  have hpow (n : ℕ) (y : W.P) : W.modπ ((W.φ ^ n) y) = W.modπ y ^ (Q ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ n ih =>
      rw [pow_succ']
      change W.modπ (W.φ ((W.φ ^ n) y)) = _
      rw [W.phi_mod, ih, ← pow_mul, pow_succ]
  have hmod (y : W.P) (hy : ∀ n : ℕ, W.θL ((W.φ.symm ^ n) y) = 0) : W.modπ y = 0 := by
    apply PreTilt.untilt_eq_zero_iff.mp
    apply IsHausdorff.haus (I := Ideal.span {d}) inferInstance
    intro n
    have hdiv : d ∣ (W.modπ ((W.φ.symm ^ n) y)).untilt := by
      simpa only [hy n, sub_zero] using ramified_untilt_sub_dvd W ((W.φ.symm ^ n) y)
    have hinv : W.φ ^ n * W.φ.symm ^ n = 1 := by
      change W.φ ^ n * (W.φ⁻¹) ^ n = 1
      rw [inv_pow, mul_inv_cancel]
    have he : (W.modπ y).untilt = (W.modπ ((W.φ.symm ^ n) y)).untilt ^ (Q ^ n) := by
      rw [← map_pow, ← hpow]
      exact congrArg (fun e : W.P ≃+* W.P ↦ (W.modπ (e y)).untilt) hinv.symm
    rw [he, SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (Nat.lt_pow_self (period_absNorm_gt_one v)).le).trans
      (pow_dvd_pow_of_dvd hdiv (Q ^ n))
  have hmul (n : ℕ) (y : W.P) :
      (W.φ.symm ^ n) (t * y) = t * (W.φ.symm ^ n) y := by
    have ht : W.φ.symm t = t := W.φ.symm_apply_eq.mpr (W.phi_ol _).symm
    rw [map_mul]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      exact (congrArg (W.φ.symm ^ n) ht).trans ih
  have hdiv (n : ℕ) (y : W.P) (hy : ∀ n : ℕ, W.θL ((W.φ.symm ^ n) y) = 0) :
      t ^ n ∣ y := by
    induction n generalizing y with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      have hy' : y ∈ RingHom.ker W.modπ := RingHom.mem_ker.mpr (hmod y hy)
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (W.kernel ▸ hy')
      have hz (k : ℕ) : W.θL ((W.φ.symm ^ k) z) = 0 := by
        have hk := hy k
        rw [hmul, map_mul] at hk
        exact (mul_eq_zero.mp hk).resolve_left hd
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih z hz)
  apply IsHausdorff.haus (I := Ideal.span {t}) inferInstance
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hdiv n x hx

private theorem tilt_dvd_of_untilt_dvd (R : DeRhamPeriods p) {a b : PreTilt 𝓞_ℂ_[p] p}
    (h : letI := R.complete; a.untilt ≠ 0 ∧ a.untilt ∣ (p : 𝓞_ℂ_[p]) ∧ a.untilt ∣ b.untilt) :
    a ∣ b := by
  open scoped nonZeroDivisors in
  have := R.complete
  have : IsIntegrallyClosed 𝓞_ℂ_[p] := (PadicComplexInt.integers p).isIntegrallyClosed
  let F := (frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpow (x : PreTilt 𝓞_ℂ_[p] p) : (F x).untilt ^ p = x.untilt := by
    rw [← map_pow, frobeniusEquiv_symm_pow_p]
  have ha : (F a).untilt ≠ 0 := fun ha ↦ h.1 ((hpow a).symm.trans (by rw [ha, zero_pow hp]))
  have hd : (F a).untilt ^ p ∣ (p : 𝓞_ℂ_[p]) := (hpow a).symm ▸ h.2.1
  have hi : Function.Injective (TauCeti.frobeniusModPow p hd) :=
    (TauCeti.frobeniusModPow_injective_iff hd).mpr fun x hx ↦
      (IsIntegrallyClosed.pow_dvd_pow_iff hp).mp hx
  have hb : (F a).untilt ∣ (F b).untilt :=
    (IsIntegrallyClosed.pow_dvd_pow_iff hp).mp (by rw [hpow, hpow]; exact h.2.2)
  have hroot := (PreTilt.dvd_iff_untilt_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hi).mpr hb
  simpa only [F, frobeniusEquiv_symm_pow_p] using pow_dvd_pow_of_dvd hroot p

private theorem theta_i_shift (J : PeriodEvaluation R U) (n j : ℕ) (x : D) :
    J.W.θL ((J.W.φ.symm ^ n) (J.i j x)) = U.ι (n + j) x := by
  have he := RingHom.congr_fun (J.theta_i (n + j)) x
  rw [← he]
  exact congrArg J.W.θL (congrArg (fun k : J.W.P ≃+* J.W.P ↦ k (J.η x))
    (pow_add J.W.φ.symm n j).symm)

private theorem ramified_uniformizer_constant (J : PeriodEvaluation R U) (j : ℕ) :
    let s := canonicalLocalGround g U.hw
    J.i j (LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C (s.intMap (canonicalLocalUniformizer v)))) =
      J.W.ol (canonicalLocalUniformizer v) := by
  let s := canonicalLocalGround g U.hw
  let a := s.intMap (canonicalLocalUniformizer v)
  let t := J.W.ol (canonicalLocalUniformizer v)
  let x := LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a)
  change J.i j x = t
  apply sub_eq_zero.mp
  apply ramified_frobenius_eval_separates J.W
  intro n
  have hτ : s.tauInt.symm a = a := s.tauInt.symm_apply_eq.mpr (s.tauInt_intMap _).symm
  have ht : J.W.φ.symm t = t := J.W.φ.symm_apply_eq.mpr (J.W.phi_ol _).symm
  have hτn (n : ℕ) : (s.tauInt.symm ^ n) a = a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      exact (congrArg (s.tauInt.symm ^ n) hτ).trans ih
  have htn (n : ℕ) : (J.W.φ.symm ^ n) t = t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ]
      exact (congrArg (J.W.φ.symm ^ n) ht).trans ih
  rw [map_sub, map_sub, theta_i_shift, htn, U.constants, hτn, J.W.theta_ol, sub_self]

private theorem local_factor_sub_power_dvd (U : DivisionTower G v w p) (j : ℕ) :
    let a := (canonicalLocalGround g U.hw).intMap (canonicalLocalUniformizer v)
    PowerSeries.C a ∣ G.localDivisionFactor v w (j + 1) -
      PowerSeries.X ^ (v.asIdeal.absNorm ^ j * (v.asIdeal.absNorm - 1)) := by
  rw [PowerSeries.C_dvd_iff_map_mk_eq_zero, map_sub,
    G.localDivisionFactor_mod_uniformizer _ _ (canonicalLocalUniformizer_irreducible v),
    map_pow, PowerSeries.map_X, sub_self]

private theorem second_division_factor_constant_span (U : DivisionTower G v w p) :
    Ideal.span {(G.localDivisionFactor v w 2).constantCoeff} =
      Ideal.span {(canonicalLocalGround g U.hw).intMap (canonicalLocalUniformizer v)} := by
  let s := canonicalLocalGround g U.hw
  let a := s.intMap (canonicalLocalUniformizer v)
  let P := G.localDivisionFactor v w 2
  change Ideal.span {P.constantCoeff} = Ideal.span {a}
  have hz : (localDiscMap w (G.idealHom (primeIdeal v)).toPowerSeries).constantCoeff = 0 := by
    rw [localDiscMap, PowerSeries.constantCoeff_map, (G.idealHom (primeIdeal v)).zero_constantCoeff,
      map_zero]
  have hconst : P.constantCoeff = s.tauInt (G.localDivisionFactor v w 1).constantCoeff := by
    rw [show P = G.localFrobenius s (G.localDivisionFactor v w 1) from
      (G.localFrobenius_divisionFactor_succ s 0).symm]
    simp only [IntegralModel.localFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, PowerSeries.coe_substAlgHom]
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero' hz, PowerSeries.constantCoeff_map,
      Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  rw [hconst]
  calc
    _ = (Ideal.span {(G.localDivisionFactor v w 1).constantCoeff}).map s.tauInt.toRingHom := by
      simp only [Ideal.map_span, Set.image_singleton]
      rfl
    _ = (Ideal.span {a}).map s.tauInt.toRingHom := congrArg (Ideal.map s.tauInt.toRingHom)
      (G.localDivisionFactor_one_constantCoeff_span s _ (canonicalLocalUniformizer_irreducible v))
    _ = _ := by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x : V ↦ Ideal.span {x}) (s.tauInt_intMap _)

private theorem second_point_power_associated (U : DivisionTower G v w p) :
    let s := canonicalLocalGround g U.hw
    let a := s.intMap (canonicalLocalUniformizer v)
    let h := familyDivisionFactor G v w (𝓞 F) 0
    let Q := v.asIdeal.absNorm
    Associated (U.ι 2 h ^ (Q * (Q - 1))) (U.emb a) := by
  let s := canonicalLocalGround g U.hw
  let a := s.intMap (canonicalLocalUniformizer v)
  let Q := v.asIdeal.absNorm
  let N := Q * (Q - 1)
  let P := G.localDivisionFactor v w 2
  let b := LocalDisc.fromBase F H w (𝓞 F)
  have h0 : G.localDivisionFactor v w 0 = PowerSeries.X := by
    rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
  have hPconst : Ideal.span {P.constantCoeff} = Ideal.span {a} :=
    second_division_factor_constant_span U
  have hdiv : PowerSeries.C a ∣ P - PowerSeries.X ^ N := by
    simpa only [pow_one] using local_factor_sub_power_dvd U 1
  obtain ⟨S, hS⟩ := hdiv
  have hN : 0 < N := Nat.mul_pos (zero_lt_one.trans (period_absNorm_gt_one v))
    (Nat.sub_pos_of_lt (period_absNorm_gt_one v))
  have hS₀ : P.constantCoeff = a * S.constantCoeff := by
    simpa only [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hN.ne',
      sub_zero, PowerSeries.constantCoeff_C] using congrArg PowerSeries.constantCoeff hS
  have hSu : IsUnit S := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hPconst
    have hcancel : a * (S.constantCoeff * u) = a * 1 := by
      rw [← mul_assoc, ← hS₀, hu, mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨u, mul_left_cancel₀
      (localUniformizer_irreducible s _ (canonicalLocalUniformizer_irreducible v)).ne_zero hcancel⟩
  let E := (U.ι 2).comp b
  have hP : E P = 0 := by
    change U.ι 2 (familyDivisionFactor G v w (𝓞 F) 2) = 0
    rw [← RingHom.mem_ker, U.primitive]
    exact Ideal.mem_span_singleton_self _
  have ha' : E (PowerSeries.C a) = U.emb a := by
    rw [RingHom.comp_apply, U.constants]
    have hfix := s.tauInt.symm_apply_eq.mpr (s.tauInt_intMap (canonicalLocalUniformizer v)).symm
    rw [pow_succ, pow_one]
    exact congrArg U.emb ((congrArg s.tauInt.symm hfix).trans hfix)
  have h := congrArg E hS
  rw [map_sub, hP, zero_sub, map_pow, map_mul, ha'] at h
  have h' : E PowerSeries.X ^ N = U.emb a * (- E S) := by
    rw [mul_neg, ← h, neg_neg]
  change Associated (E (G.localDivisionFactor v w 0) ^ N) (U.emb a)
  rw [h0, h']
  exact (associated_mul_unit_right _ _ (hSu.map E).neg).symm

private theorem untilt_first_parameter_associated (J : PeriodEvaluation R U) :
    letI := R.complete
    Associated (J.W.modπ (J.i 1 (familyDivisionFactor G v w (𝓞 F) 1))).untilt
      (J.W.θL (J.W.ol (canonicalLocalUniformizer v))) := by
  have := R.complete
  let s := canonicalLocalGround g U.hw
  let a := s.intMap (canonicalLocalUniformizer v)
  let t := J.W.ol (canonicalLocalUniformizer v)
  let d := J.W.θL t
  let Q := v.asIdeal.absNorm
  let N := Q * (Q - 1)
  let h := familyDivisionFactor G v w (𝓞 F) 0
  let δ := J.i 1 (familyDivisionFactor G v w (𝓞 F) 1)
  let b := LocalDisc.fromBase F H w (𝓞 F)
  let E := (J.W.modπ.comp (J.i 1)).comp b
  have hx0 : G.localDivisionFactor v w 0 = PowerSeries.X := by
    rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
  have hE : E (PowerSeries.C a) = 0 := by
    change J.W.modπ (J.i 1 (b (PowerSeries.C a))) = 0
    rw [ramified_uniformizer_constant J 1, ← RingHom.mem_ker, J.W.kernel]
    exact Ideal.mem_span_singleton_self _
  have hδm : J.W.modπ δ = (J.W.modπ (J.i 1 h)) ^ (Q - 1) := by
    have hdiv := map_dvd E (local_factor_sub_power_dvd U 0)
    rw [pow_zero, one_mul, hE, map_sub, map_pow, zero_dvd_iff, sub_eq_zero, ← hx0] at hdiv
    exact hdiv
  have hF : (J.W.φ) (J.i 2 h) = J.i 1 h :=
    J.W.φ.apply_symm_apply ((J.W.φ.symm ^ 1) (J.η h))
  let x₂ := U.ι 2 h
  let y₂ := (J.W.modπ (J.i 2 h)).untilt
  have hx₂ : Associated (x₂ ^ N) d := by
    dsimp only [d, t]
    rw [J.W.theta_ol]
    exact second_point_power_associated U
  have hy₂ : d ∣ y₂ - x₂ := by
    have he : J.W.θL (J.i 2 h) = x₂ := RingHom.congr_fun (J.theta_i 2) h
    rw [← he]
    exact ramified_untilt_sub_dvd J.W (J.i 2 h)
  have hq := period_absNorm_gt_one v
  have hN : 2 ≤ N := by
    dsimp only [N, Q]
    exact (Nat.mul_le_mul (show 2 ≤ v.asIdeal.absNorm from hq)
      (Nat.sub_pos_of_lt hq))
  have hx₂j : x₂ ∈ Ring.jacobson 𝓞_ℂ_[p] := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact (IsLocalRing.mem_maximalIdeal _).mpr
      ((complex_norm_integers p).norm_algebraMap_lt_one_iff.mp (U.small 2))
  have hx₂y₂ : Associated x₂ y₂ := by
    apply TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson hx₂j
    rw [← pow_two]
    exact (pow_dvd_pow _ hN).trans (hx₂.dvd.trans hy₂)
  have hpow (n : ℕ) : Associated (x₂ ^ n) (y₂ ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul_mul hx₂y₂
  change Associated (J.W.modπ δ).untilt d
  rw [hδm, ← hF, J.W.phi_mod, map_pow, map_pow, ← pow_mul]
  exact (hpow N).symm.trans hx₂

end RamifiedEvaluation

/-- Paper: Complete Lemma IV.2.7.1.1, p. 432. The first substitution
takes t to a generator of the untilt ideal. -/
theorem first_parameter : Ideal.span {J.i 1 (familyDivisionFactor G v w (𝓞 F) 1)} =
    RingHom.ker J.W.θL := by
  have := R.complete
  have := J.W.complete
  let s := canonicalLocalGround g U.hw
  let t := J.W.ol (canonicalLocalUniformizer v)
  let d := J.W.θL t
  let δ := J.i 1 (familyDivisionFactor G v w (𝓞 F) 1)
  have hd : d ≠ 0 := (ramified_parameter_data J.W).1
  have hδ : J.W.θL δ = 0 := by
    rw [← RingHom.comp_apply, J.theta_i, ← RingHom.mem_ker, U.primitive]
    exact Ideal.mem_span_singleton_self _
  have hδd : Associated (J.W.modπ δ).untilt d := untilt_first_parameter_associated J
  have hdp : d ∣ (p : 𝓞_ℂ_[p]) := by
    have hp : ¬IsUnit (p : V) := fun hu ↦ period_prime_nonunit p
      (by simpa only [map_natCast] using hu.map U.emb)
    have hmem := (IsLocalRing.mem_maximalIdeal _).mpr hp
    rw [← localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)] at hmem
    simpa only [d, t, J.W.theta_ol, map_natCast] using map_dvd U.emb (Ideal.mem_span_singleton.mp hmem)
  apply complete_kernel_span J.W.θL (t := t) hδ
  intro x
  have hx : J.W.θL x = 0 := x.property
  have hxdiv : d ∣ (J.W.modπ x).untilt := by
    simpa only [hx, sub_zero] using ramified_untilt_sub_dvd J.W x
  obtain ⟨y, hy⟩ := tilt_dvd_of_untilt_dvd R (a := J.W.modπ δ) (b := J.W.modπ x)
    ⟨hδd.ne_zero_iff.mpr hd, hδd.dvd.trans hdp, hδd.dvd.trans hxdiv⟩
  obtain ⟨u, hu⟩ := J.W.onto y
  have hx' : (x : J.W.P) - δ * u ∈ RingHom.ker J.W.modπ := by
    rw [RingHom.mem_ker, map_sub, map_mul, hu, hy, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (J.W.kernel ▸ hx')
  have hzt : J.W.θL z = 0 := by
    have he := congrArg J.W.θL hz
    rw [map_sub, map_mul, map_mul, hx, hδ, zero_mul, sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hd
  exact ⟨u, ⟨z, hzt⟩, by rw [← hz]; ring⟩

/-- Paper: Complete Lemma IV.2.7.1.1, p. 432. The same element works at all
positive levels. -/
theorem parameter_succ (j : ℕ) :
    J.i (j + 1) (familyDivisionFactor G v w (𝓞 F) (j + 1)) =
    J.i 1 (familyDivisionFactor G v w (𝓞 F) 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← familyLocalFrobenius_divisionFactor_succ G (canonicalLocalGround g U.hw) (𝓞 F) j,
      ← RingHom.comp_apply, J.i_phi, ih]

end PeriodEvaluation

variable {J : PeriodEvaluation R U}

/-- Paper: Complete IV.2.7.1, p. 432. The chosen coefficient factor gives
B_dR⁺ on completing the ramified period ring. -/
structure RamifiedCompletion (J : PeriodEvaluation R U) where
  toPlus : J.W.P →+* R.B
  extends_base : toPlus.comp J.W.base = R.inc
  reduces (x : J.W.P) : R.res (toPlus x) = (J.W.θL x : ℂ_[p])
  completion : IsPeriodCompletion p (RingHom.ker J.W.θL) toPlus

section RamifiedComparison

open Polynomial

/-- An algebraic integer with a simple reduction in characteristic zero is rigid
to first order. Here the reduction is by the period parameter, not by the prime. -/
private theorem first_order_rigidity {A P O : Type*} [CommRing A] [CommRing P] [IsDomain P]
    [CommRing O] [IsDomain O] (θ : P →+* O) (b : A →+* P)
    {δ t : P} (hδ : δ ≠ 0) (hk : RingHom.ker θ = Ideal.span {δ})
    (h : ∀ a, θ (b a) = 0 → δ ^ 2 ∣ b a)
    (f : ℤ[X]) (hf : aeval t f = 0) (hd : θ (aeval t f.derivative) ≠ 0)
    (a : A) (ha : θ (b a) = θ t) : δ ^ 2 ∣ b a - t := by
  have hdiv (x : P) : δ ∣ x ↔ θ x = 0 := by
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
  have he (u : A) : aeval (b u) f = b (aeval u f) := aeval_algHom_apply b.toIntAlgHom u f
  have hs : δ ^ 2 ∣ aeval (b a) f := by
    rw [he]
    apply h
    rw [← he]
    have hm (x : P) : θ (aeval x f) = aeval (θ x) f :=
      (aeval_algHom_apply θ.toIntAlgHom x f).symm
    rw [hm, ha, ← hm, hf, map_zero]
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (f.map (algebraMap ℤ P)) t (b a - t)
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, hf, add_zero,
    add_comm t (b a - t), sub_add_cancel, eval_map_algebraMap] at hc
  obtain ⟨y, hy⟩ := (hdiv (b a - t)).mpr (by rw [map_sub, ha, sub_self])
  rw [← hc, hy] at hs
  have hz : δ ^ 2 ∣ aeval t f.derivative * (δ * y) :=
    (dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right δ y) 2) c)).mp hs
  rw [pow_two, mul_left_comm] at hz
  have hy' := (hdiv _).mp ((mul_dvd_mul_iff_left hδ).mp hz)
  rw [map_mul] at hy'
  rw [hy, pow_two]
  exact mul_dvd_mul_left _ ((hdiv y).mpr ((mul_eq_zero.mp hy').resolve_left hd))

private theorem coefficient_simple (W : RamifiedPeriods R U) :
    let t := W.ol (canonicalLocalUniformizer v)
    ∃ f : ℤ[X], aeval t f = 0 ∧ W.θL (aeval t f.derivative) ≠ 0 := by
  let a := canonicalGlobalUniformizer v
  let i := W.ol.comp (algebraMap (𝓞 F) Oₗ)
  let f := minpoly ℤ a
  have hi : Function.Injective (W.θL.comp i) := by
    apply integral_embedding_injective (A := ℤ)
    intro x y hxy
    simp only [RingHom.comp_apply, algebraMap_int_eq, Int.coe_castRingHom, map_intCast, Int.cast_inj] at hxy
    exact hxy
  have ha := a.isIntegral
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos ha).ne'
  have hd : aeval a f.derivative ≠ 0 := fun h ↦
    (natDegree_derivative_lt hn).not_ge (natDegree_le_of_dvd
      (minpoly.isIntegrallyClosed_dvd ha h) (derivative_ne_zero.mpr hn))
  refine ⟨f, minpoly.aeval_algHom ℤ i.toIntAlgHom a, ?_⟩
  have he : aeval (i a) f.derivative = i (aeval a f.derivative) :=
    aeval_algHom_apply i.toIntAlgHom a _
  exact fun hz ↦ hd (hi ((congrArg W.θL he.symm).trans (hz.trans (map_zero (W.θL.comp i)).symm)))

/-- The coefficient uniformizer and the ordinary Witt vectors generate modulo
the square of the period ideal. Rigidity rules out ramification at this ideal. -/
private theorem base_parameter_simple (J : PeriodEvaluation R U)
    {δ : J.W.P} (hn : δ ≠ 0) (hk : RingHom.ker J.W.θL = Ideal.span {δ}) :
    ∃ u, J.W.base R.ξ = δ * u ∧ J.W.θL u ≠ 0 := by
  let t := J.W.ol (canonicalLocalUniformizer v)
  have hd (x : J.W.P) : δ ∣ x ↔ J.W.θL x = 0 := by
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]
  have hδ : J.W.θL δ = 0 := (hd _).mp dvd_rfl
  have hb (a : R.A) : R.ξ ∣ a ↔ J.W.θL (J.W.base a) = 0 := by
    rw [← Ideal.mem_span_singleton, ← R.ker_theta, RingHom.mem_ker, J.W.theta_base]
  obtain ⟨u, hu⟩ := (hd _).mpr ((hb _).mp dvd_rfl)
  refine ⟨u, hu, fun hz ↦ ?_⟩
  have hs (a : R.A) (ha : J.W.θL (J.W.base a) = 0) : δ ^ 2 ∣ J.W.base a := by
    refine dvd_trans ?_ (map_dvd J.W.base ((hb _).mpr ha))
    rw [hu, pow_two]
    exact mul_dvd_mul_left _ ((hd _).mpr hz)
  have lift (x : J.W.P) : ∃ a, J.W.θL (J.W.base a) = J.W.θL x := by
    obtain ⟨a, ha⟩ := theta_surjective R (J.W.θL x)
    exact ⟨a, (J.W.theta_base a).trans ha⟩
  obtain ⟨a, ha⟩ := lift t
  obtain ⟨f, hf, hf'⟩ := coefficient_simple J.W
  obtain ⟨z, hz⟩ := first_order_rigidity J.W.θL J.W.base hn hk hs f hf hf' a ha
  let x := R.witt.symm (WittVector.teichmuller p (J.W.modπ δ))
  have hx : δ - J.W.base x ∈ RingHom.ker J.W.modπ := by
    rw [RingHom.mem_ker, map_sub, J.W.coeff, R.witt.apply_symm_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (J.W.kernel ▸ hx)
  obtain ⟨b, hb'⟩ := lift y
  obtain ⟨c, hc⟩ := (hd (y - J.W.base b)).mpr (by rw [map_sub, hb', sub_self])
  obtain ⟨r, hr⟩ := hs (x + a * b) (by
    rw [map_add, map_mul, map_add, map_mul, ha, hb', ← map_mul, ← map_add,
      add_comm, ← hy, sub_add_cancel, hδ])
  have he : δ * 1 = δ * (δ * (r - z * J.W.base b) + t * c) := by
    rw [map_add, map_mul] at hr
    linear_combination hy + hr - J.W.base b * hz + t * hc
  have he' := congrArg J.W.θL (mul_left_cancel₀ hn he)
  rw [map_one, map_add, map_mul, map_mul, hδ, zero_mul, zero_add] at he'
  rw [show J.W.θL t = _ from J.W.theta_ol _] at he'
  exact tower_nonunit U.emb (localUniformizer_irreducible (canonicalLocalGround g U.hw) _
    (canonicalLocalUniformizer_irreducible v)) (isUnit_iff_exists_inv.mpr ⟨_, he'.symm⟩)

section PrincipalComparison

variable {A P K : Type*} [CommRing A] [CommRing P] [IsDomain P] [Field K]

private theorem principal_power_descends
    (f : A →+* P) (r : A →+* K) (s : P →+* K)
    (hc : ∀ x, s (f x) = r x) {a : A} {d u : P}
    (ha : RingHom.ker r = Ideal.span {a}) (hd : RingHom.ker s = Ideal.span {d})
    (hne : d ≠ 0) (hf : f a = d * u) (hu : s u ≠ 0)
    (m : ℕ) (x : A) : d ^ m ∣ f x → a ^ m ∣ x := by
  have hra (x : A) : a ∣ x ↔ r x = 0 := by
    rw [← Ideal.mem_span_singleton, ← ha, RingHom.mem_ker]
  have hsd (x : P) : d ∣ x ↔ s x = 0 := by
    rw [← Ideal.mem_span_singleton, ← hd, RingHom.mem_ker]
  have cancel (m : ℕ) (z : P) : d ^ m ∣ u * z → d ^ m ∣ z := by
    induction m generalizing z with
    | zero => simp only [pow_zero, one_dvd, implies_true]
    | succ m ih =>
      rw [pow_succ']
      intro hz
      have hh := (hsd _).mp (dvd_trans (dvd_mul_right _ _) hz)
      rw [map_mul] at hh
      obtain ⟨w, rfl⟩ := (hsd z).mpr ((mul_eq_zero.mp hh).resolve_left hu)
      rw [mul_left_comm u, mul_dvd_mul_iff_left hne] at hz
      exact mul_dvd_mul_left _ (ih w hz)
  induction m generalizing x with
  | zero => simp only [pow_zero, one_dvd, implies_true]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    intro hx
    have hh := (hsd _).mp (dvd_trans (dvd_mul_right _ _) hx)
    obtain ⟨y, rfl⟩ := (hra x).mpr ((hc x).symm.trans hh)
    rw [map_mul, hf, mul_assoc, mul_dvd_mul_iff_left hne] at hx
    exact mul_dvd_mul_left _ (ih y (cancel m _ hx))

/-- Lift one order at a time by correcting the error with a multiple of aᵐ.
Its leading coefficient changes by uᵐ, invertible in the common residue field. -/
private theorem principal_quotient_bijective
    (f : A →+* P) (r : A →+* K) (s : P →+* K) (hr : Function.Surjective r)
    (hc : ∀ x, s (f x) = r x) {a : A} {d u : P}
    (ha : RingHom.ker r = Ideal.span {a}) (hd : RingHom.ker s = Ideal.span {d})
    (hne : d ≠ 0) (hf : f a = d * u) (hu : s u ≠ 0)
    {I : Ideal A} {L : Ideal P} (hi : I = Ideal.span {a}) (hl : L = Ideal.span {d})
    (n : ℕ) (h : I ^ n ≤ (L ^ n).comap f) :
    Function.Bijective (Ideal.quotientMap (L ^ n) f h) := by
  have hsd (x : P) : d ∣ x ↔ s x = 0 := by
    rw [← Ideal.mem_span_singleton, ← hd, RingHom.mem_ker]
  have lift (m : ℕ) (y : P) : ∃ x : A, d ^ m ∣ f x - y := by
    induction m with
    | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ m ih =>
      obtain ⟨x, z, hz⟩ := ih
      obtain ⟨w, hw⟩ := hr (s z / s u ^ m)
      refine ⟨x - a ^ m * w, ?_⟩
      rw [map_sub, map_mul, map_pow, hf, mul_pow, sub_right_comm, hz, mul_assoc,
        ← mul_sub, pow_succ]
      apply mul_dvd_mul_left
      rw [hsd, map_sub, map_mul, map_pow, hc, hw, mul_div_cancel₀ _ (pow_ne_zero _ hu), sub_self]
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq, ← map_sub, hl,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hxy
    rw [Ideal.Quotient.eq, hi, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact principal_power_descends f r s hc ha hd hne hf hu _ _ hxy
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := lift n y
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, hl, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hx

private theorem principal_completion_equiv
    (f : A →+* P) (r : A →+* K) (s : P →+* K) (hr : Function.Surjective r)
    (hc : ∀ x, s (f x) = r x) {a : A} {d u : P}
    {I : Ideal A} {L : Ideal P} (hi : I = Ideal.span {a}) (hl : L = Ideal.span {d})
    (ha : RingHom.ker r = I) (hd : RingHom.ker s = L)
    (hne : d ≠ 0) (hf : f a = d * u) (hu : s u ≠ 0)
    (red : AdicCompletion I A →+* K) (hred : ∀ x, red (AdicCompletion.of I A x) = r x) :
    ∃ e : AdicCompletion I A ≃+* AdicCompletion L P,
      (∀ x, e (AdicCompletion.of I A x) = AdicCompletion.of L P (f x)) ∧
      ∀ y, red (e.symm (AdicCompletion.of L P y)) = s y := by
  have h : I ≤ L.comap f.toIntAlgHom := by
    intro x hx
    rw [Ideal.mem_comap, ← hd, RingHom.mem_ker, RingHom.toIntAlgHom_apply, hc]
    exact RingHom.mem_ker.mp (ha.symm ▸ hx)
  have hb := AdicCompletion.mapₐ_bijective f.toIntAlgHom h
    (fun n ↦ principal_quotient_bijective f r s hr hc (ha.trans hi) (hd.trans hl)
      hne hf hu hi hl n _)
  let e := (AlgEquiv.ofBijective _ hb).toRingEquiv
  have hm (x : A) : e (AdicCompletion.of I A x) = AdicCompletion.of L P (f x) :=
    AdicCompletion.mapₐ_of f.toIntAlgHom h x
  refine ⟨e, hm, fun y ↦ ?_⟩
  let z := e.symm (AdicCompletion.of L P y)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 1 z)
  have hxy : f x - y ∈ L := by
    have he : AdicCompletion.mapₐ f.toIntAlgHom h z = AdicCompletion.of L P y :=
      e.apply_symm_apply _
    have ht := congrArg (AdicCompletion.evalₐ L 1) he
    rw [AdicCompletion.evalₐ_mapₐ, ← hx, Ideal.quotientMap_mk, AdicCompletion.evalₐ_of,
      Ideal.Quotient.eq, pow_one] at ht
    exact ht
  have hrx : r x = s y := by
    rw [← hc, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, hd]
    exact hxy
  have hm' : I.map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker red := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha'
    exact RingHom.mem_ker.mpr ((hred a).trans (RingHom.mem_ker.mp (ha.symm ▸ ha')))
  have hz : z - AdicCompletion.of I A x ∈ RingHom.ker red := by
    apply hm'
    rw [← AdicCompletion.ker_evalOneₐ_eq_map I (hi.symm ▸ Submodule.fg_span_singleton _),
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hx.symm).trans
      (AdicCompletion.evalOneₐ_of I x).symm
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hred, hrx] at hz
  exact hz

end PrincipalComparison

/-- After inverting p the two residue maps land in the same field. The first-order
comparison therefore induces an equivalence on the completions. -/
private theorem compare_period_completions (R : DeRhamPeriods p)
    {P : Type*} [CommRing P] [IsDomain P] (θ : P →+* 𝓞_ℂ_[p]) (b : R.A →+* P)
    (hb : ∀ x, θ (b x) = R.θ x) {δ u : P} (hd : RingHom.ker θ = Ideal.span {δ})
    (hn : δ ≠ 0) (he : b R.ξ = δ * u) (hu : θ u ≠ 0) :
    ∃ k : P →+* R.B, k.comp b = R.inc ∧ (∀ x, R.res (k x) = (θ x : ℂ_[p])) ∧
      IsPeriodCompletion p (RingHom.ker θ) k := by
  have := R.complete
  let A := Localization.Away (p : R.A)
  let B := Localization.Away (p : P)
  let i := algebraMap R.A A
  let j := algebraMap P B
  let I := (Ideal.span {R.ξ}).map i
  let L := (RingHom.ker θ).map j
  have hp : (p : P) ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
      (by simpa only [map_natCast, map_zero] using congrArg θ h)
  have : IsDomain B := IsLocalization.Away.isDomain B hp
  have hj := IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  have hi : I = Ideal.span {i R.ξ} := by simp only [I, Ideal.map_span, Set.image_singleton]
  have hl : L = Ideal.span {j δ} := by simp only [L, hd, Ideal.map_span, Set.image_singleton]
  have hs : Function.Surjective θ := fun y ↦ by
    obtain ⟨x, hx⟩ := theta_surjective R y
    exact ⟨b x, (hb x).trans hx⟩
  obtain ⟨r, hr, sr, kr⟩ := localized_period_residue R.θ (theta_surjective R)
  obtain ⟨s, hs', _, ks⟩ := localized_period_residue θ hs
  rw [R.ker_theta] at kr
  have : IsLocalization.Away (b (p : R.A)) B := by rw [map_natCast]; infer_instance
  let f := IsLocalization.Away.map A B b (p : R.A)
  have hf (x : R.A) : f (i x) = j (b x) := IsLocalization.Away.map_eq b _ A B x
  have hc : s.comp f = r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : R.A))
    apply RingHom.ext
    intro x
    exact (congrArg s (hf x)).trans ((RingHom.congr_fun hs' (b x)).trans
      ((congrArg Subtype.val (hb x)).trans (RingHom.congr_fun hr x).symm))
  obtain ⟨e, he'⟩ := R.completion
  let red := R.res.toRingHom.comp e.toRingHom
  have hred : red.comp (algebraMap A (AdicCompletion I A)) = r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : R.A))
    exact RingHom.ext fun x ↦ (congrArg R.res (he' x)).trans
      ((R.reduce_inc x).trans (RingHom.congr_fun hr x).symm)
  have hfu : s (j u) ≠ 0 := fun h ↦ hu (Subtype.ext ((RingHom.congr_fun hs' u).symm.trans h))
  obtain ⟨l, h₁, h₂⟩ := principal_completion_equiv f r s sr (RingHom.congr_fun hc)
    hi hl kr ks (fun h ↦ hn (hj (h.trans (map_zero j).symm)))
    ((hf R.ξ).trans (by rw [he, map_mul])) hfu red (RingHom.congr_fun hred)
  let E := l.symm.trans e
  let k := E.toRingHom.comp ((algebraMap B (AdicCompletion L B)).comp j)
  refine ⟨k, RingHom.ext fun x ↦ ?_, fun x ↦ (h₂ (j x)).trans (RingHom.congr_fun hs' x), E, fun _ ↦ rfl⟩
  have hx := h₁ (i x)
  rw [hf] at hx
  exact (congrArg e (l.symm_apply_eq.mpr hx.symm)).trans (he' x)

end RamifiedComparison

/-- Paper: Complete IV.2.7.1, p. 432. Identification with the ordinary completion. -/
theorem ramifiedCompletion_exists (J : PeriodEvaluation R U) :
    Nonempty (RamifiedCompletion J) := by
  let δ := J.i 1 (familyDivisionFactor G v w (𝓞 F) 1)
  have hn : δ ≠ 0 := by
    have := R.complete
    have h := (PeriodEvaluation.untilt_first_parameter_associated J).ne_zero_iff.mpr
      (PeriodEvaluation.ramified_parameter_data J.W).1
    intro hz
    exact h (by rw [show J.i 1 _ = 0 from hz, map_zero, PreTilt.untilt_eq_zero_iff])
  obtain ⟨u, hu, hne⟩ := base_parameter_simple J hn J.first_parameter.symm
  obtain ⟨k, hk, hr, hc⟩ := compare_period_completions R J.W.θL J.W.base J.W.theta_base
    J.first_parameter.symm hn hu hne
  exact ⟨⟨k, hk, hr, hc⟩⟩

/-- Paper: Complete Lemma IV.2.7.1.1 (sht:periodmap), p. 432. The simultaneous
extensions to the completed discs, including the compatibility (IV.2.7.1.2). -/
structure DiscPeriods (J : PeriodEvaluation R U) extends RamifiedCompletion J where
  ε (j : ℕ) : DivisionDisc G v w (𝓞 F) j →+* R.B
  induced (j : ℕ) : (ε j).comp (toDivisionDisc G v w (𝓞 F) j) = toPlus.comp (J.i j)
  parameter (j : ℕ) :
    Ideal.span {ε j (divisionFactorDisc G v w (𝓞 F) j)} = Ideal.span {R.inc R.ξ}
  compatible (j : ℕ) :
    (ε (j + 1)).comp (divisionDiscFrob G (𝓞 F) (canonicalLocalGround g U.hw) j) = ε j

/-- Paper: Complete IV.2.7.1.1, p. 432. The initial division point is zero. -/
theorem DivisionTower.point_zero (U : DivisionTower G v w p) :
    U.ι 0 (familyDivisionFactor G v w (𝓞 F) 0) = 0 := by
  rw [← RingHom.mem_ker, U.primitive]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Paper: Complete Lemma IV.2.7.1.1, p. 432. The first division point is nonzero. -/
theorem DivisionTower.point_one_ne_zero (U : DivisionTower G v w p) :
    U.ι 1 (familyDivisionFactor G v w (𝓞 F) 0) ≠ 0 := by
  intro h
  rw [← RingHom.mem_ker, U.primitive, Ideal.mem_span_singleton] at h
  have hu := divisionDisc_isUnit_X_one G (𝓞 F) U.hw
  exact (divisionFactorDisc_irreducible G U.hw 1).not_isUnit
    (isUnit_of_dvd_unit (map_dvd (toDivisionDisc G v w (𝓞 F) 1) h) hu)

/-- Paper: Complete Lemma IV.2.7.1.1, p. 432. At zero the parameter differs
from the common positive-level generator by the factor i₁(h). -/
theorem period_parameter_zero (J : PeriodEvaluation R U) :
    let h := familyDivisionFactor G v w (𝓞 F) 0
    J.i 0 h = J.i 1 h * J.i 1 (familyDivisionFactor G v w (𝓞 F) 1) := by
  dsimp only
  rw [← J.i_phi 0, RingHom.comp_apply, familyLocalFrobenius_divisionFactor_zero, map_mul]

/-- Paper: Complete Lemma IV.2.7.1.1, p. 432. The extra factor at zero is
a unit after passage to B_dR⁺. -/
theorem first_point_unit (b : RamifiedCompletion J) :
    IsUnit (b.toPlus (J.i 1 (familyDivisionFactor G v w (𝓞 F) 0))) := by
  apply period_residue_unit R
  rw [b.reduces, ← RingHom.comp_apply, J.theta_i]
  exact fun h ↦ U.point_one_ne_zero (Subtype.ext h)

section DiscExtension

private theorem completion_extensions_compatible {A B T : Type*}
    [CommRing A] [CommRing B] [CommRing T] {I : Ideal A} {I' : Ideal B} {J : Ideal T}
    [IsAdicComplete J T] (fg : I.FG) (f : A →+* T) (f' : B →+* T) (g : A →+* B)
    (F : AdicCompletion I A →+* AdicCompletion I' B)
    (hF : ∀ x, F (AdicCompletion.of I A x) = AdicCompletion.of I' B (g x))
    (hf : I.map f ≤ J) (hf' : I'.map f' ≤ J) (hg : I ≤ I'.comap g)
    (hfg : f'.comp g = f) :
    (AdicCompletion.liftOfComplete f' hf').comp F = AdicCompletion.liftOfComplete f hf := by
  apply AdicCompletion.liftOfComplete_unique fg
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change AdicCompletion.liftOfComplete f' hf' (F (AdicCompletion.of I A x)) ∈ J
    rw [hF, AdicCompletion.liftOfComplete_of]
    exact hf' (Ideal.mem_map_of_mem _ (hg hx))
  · exact RingHom.ext fun x ↦ by
      change AdicCompletion.liftOfComplete f' hf' (F (AdicCompletion.of I A x)) = f x
      rw [hF, AdicCompletion.liftOfComplete_of]
      exact RingHom.congr_fun hfg x

end DiscExtension

/-- Paper: Complete Lemma IV.2.7.1.1, p. 432. The extensions exist together
for the given map of ramified periods. -/
theorem periodMap (b : RamifiedCompletion J) :
    ∃ d : DiscPeriods J, d.toRamifiedCompletion = b := by
  let s := canonicalLocalGround g U.hw
  let I := Ideal.span {R.inc R.ξ}
  obtain ⟨_, hk, hc⟩ := period_residue_data R
  have : IsAdicComplete I R.B := hc
  have hmap : (RingHom.ker J.W.θL).map b.toPlus = I := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [← (show RingHom.ker R.res.toRingHom = I from hk)]
      exact RingHom.mem_ker.mpr ((b.reduces x).trans (congrArg Subtype.val (RingHom.mem_ker.mp hx)))
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      have h := DFunLike.congr_fun b.extends_base R.ξ
      rw [← h]
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker, J.W.theta_base, ← RingHom.mem_ker, R.ker_theta]
      exact Ideal.mem_span_singleton_self _
  have hparam (j : ℕ) :
      Ideal.span {b.toPlus (J.i j (familyDivisionFactor G v w (𝓞 F) j))} = I := by
    cases j with
    | zero =>
      rw [period_parameter_zero J, map_mul,
        Ideal.span_singleton_mul_left_unit (first_point_unit b)]
      simp only [← hmap, ← J.first_parameter, Ideal.map_span, Set.image_singleton]
    | succ j =>
      rw [J.parameter_succ]
      simp only [← hmap, ← J.first_parameter, Ideal.map_span, Set.image_singleton]
  let ϖ := localDiscUniformizer F H v w (𝓞 F)
  let a := s.intMap (canonicalLocalUniformizer v)
  have ha : ϖ = LocalDisc.fromBase F H w (𝓞 F) (PowerSeries.C a) := by
    simp only [a, canonicalLocalUniformizer_eq, s.intMap_extends]
    rfl
  have hu (j : ℕ) : IsUnit ((b.toPlus.comp (J.i j)) ϖ) := by
    apply period_residue_unit R
    rw [RingHom.comp_apply, b.reduces, ha, PeriodEvaluation.ramified_uniformizer_constant]
    exact fun h ↦ (PeriodEvaluation.ramified_parameter_data J.W).1 (Subtype.ext h)
  let L := LocalDiscInv F H v w (𝓞 F)
  let f (j : ℕ) : L →+* R.B := IsLocalization.Away.lift ϖ (hu j)
  have hf (j : ℕ) (x : D) : f j (algebraMap D L x) = b.toPlus (J.i j x) :=
    IsLocalization.Away.lift_eq ϖ (hu j) x
  let K (j : ℕ) : Ideal L := Ideal.span {divisionFactorInv G v w (𝓞 F) j}
  have hK (j : ℕ) : (K j).map (f j) ≤ I := by
    rw [show (K j).map (f j) = Ideal.span {f j (divisionFactorInv G v w (𝓞 F) j)} by
      simp only [K, Ideal.map_span, Set.image_singleton]]
    rw [divisionFactorInv, hf, hparam]
  let ε (j : ℕ) : DivisionDisc G v w (𝓞 F) j →+* R.B :=
    AdicCompletion.liftOfComplete (f j) (hK j)
  have hε (j : ℕ) (x : L) :
      ε j (algebraMap L (DivisionDisc G v w (𝓞 F) j) x) = f j x :=
    AdicCompletion.liftOfComplete_algebraMap (f j) (hK j) x
  refine ⟨{ toRamifiedCompletion := b
            ε := ε
            induced := fun j ↦ RingHom.ext fun x ↦ (hε j _).trans (hf j x)
            parameter := fun j ↦ ?_
            compatible := fun j ↦ ?_ }, rfl⟩
  · rw [divisionFactorDisc, hε, divisionFactorInv, hf, hparam]
  · dsimp only [ε]
    refine completion_extensions_compatible (I := K j) (I' := K (j + 1))
      (Submodule.fg_span_singleton _) (f j) (f (j + 1)) (localDiscInvFrobenius G s (𝓞 F))
      (divisionDiscFrob G (𝓞 F) s j) (divisionDiscFrob_algebraMap G (𝓞 F) s j)
      (hK j) (hK (j + 1)) (localDiscInvFrobenius_divisionFactor_mem_span G (𝓞 F) s j) ?_
    apply IsLocalization.ringHom_ext (Submonoid.powers ϖ)
    exact RingHom.ext fun x ↦ by
      have hloc : localDiscInvFrobenius G s (𝓞 F) (algebraMap D L x) =
          algebraMap D L (familyLocalFrobenius G s (𝓞 F) x) :=
        localDiscInvFrobenius_algebraMap G s (𝓞 F) x
      calc
        _ = f (j + 1) (localDiscInvFrobenius G s (𝓞 F) (algebraMap D L x)) := rfl
        _ = f (j + 1) (algebraMap D L (familyLocalFrobenius G s (𝓞 F) x)) :=
          congrArg (f (j + 1)) hloc
        _ = b.toPlus (J.i (j + 1) (familyLocalFrobenius G s (𝓞 F) x)) := hf (j + 1) _
        _ = b.toPlus (J.i j x) := congrArg b.toPlus (RingHom.congr_fun (J.i_phi j) x)
        _ = _ := (hf j x).symm

/-- Paper: Complete IV.2.7.1, p. 433. The tilt element ε whose successive
p-power roots untilt to the chosen primitive roots of unity, q = 1 + h.
The multiplicative coordinate is explicit. In the rational model of
III.1.2.2.5 it is the negative of the canonical parameter (E-056). -/
structure CyclotomicPoints (R : DeRhamPeriods p) (U : DivisionTower G v w p) where
  h : D
  coordinate : Associated h (familyDivisionFactor G v w (𝓞 F) 0)
  factor (j : ℕ) : (Polynomial.cyclotomic (p ^ (j + 1)) D).eval (1 + h) =
    familyDivisionFactor G v w (𝓞 F) (j + 1)
  roots : PreTilt 𝓞_ℂ_[p] p
  primitive (j : ℕ) :
    IsPrimitiveRoot (U.ι j (1 + h)) (p ^ j)
  untilt (j : ℕ) :
    letI := R.complete
    PreTilt.untilt (((frobeniusEquiv _ p).symm ^ j) roots) =
      U.ι j (1 + h)

section RamifiedEvaluation

private theorem ramified_inverse_frobenius_teichmuller (W : RamifiedPeriods R U)
    (r : PreTilt 𝓞_ℂ_[p] p) (n : ℕ) :
    (W.φ.symm ^ n) (W.base (R.witt.symm (WittVector.teichmuller p r))) =
      W.base (R.witt.symm (WittVector.teichmuller p
        (((frobeniusEquiv _ p).symm ^ (n * v.asIdeal.inertiaDeg ℤ)) r))) := by
  let F := (frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm
  let f := v.asIdeal.inertiaDeg ℤ
  let T : PreTilt 𝓞_ℂ_[p] p → R.A := fun r ↦ R.witt.symm (WittVector.teichmuller p r)
  have hT (r : PreTilt 𝓞_ℂ_[p] p) : R.φp.symm (T r) = T (F r) := by
    apply R.witt.injective
    apply (WittVector.frobeniusEquiv p _).injective
    rw [← R.frob_spec, R.φp.apply_symm_apply]
    change R.witt (R.witt.symm _) = WittVector.frobeniusEquiv p _ (R.witt (R.witt.symm _))
    rw [R.witt.apply_symm_apply, R.witt.apply_symm_apply]
    exact ((WittVector.frobeniusEquiv p _).apply_symm_apply _).symm.trans
      (congrArg (WittVector.frobeniusEquiv p _) (WittVector.frobeniusEquiv_symm_teichmuller r))
  have hTp (m : ℕ) (r : PreTilt 𝓞_ℂ_[p] p) : (R.φp.symm ^ m) (T r) = T ((F ^ m) r) := by
    induction m generalizing r with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (congrArg (R.φp.symm ^ m) (hT r)).trans (ih (F r))
  have hstep (r : PreTilt 𝓞_ℂ_[p] p) :
      W.φ.symm (W.base (T r)) = W.base (T ((F ^ f) r)) := by
    apply W.φ.injective
    rw [W.φ.apply_symm_apply, W.phi_base, ← hTp]
    have he : R.φp ^ f * R.φp.symm ^ f = 1 := by
      change R.φp ^ f * (R.φp⁻¹) ^ f = 1
      rw [inv_pow, mul_inv_cancel]
    exact congrArg (fun e : R.A ≃+* R.A ↦ W.base (e (T r))) he.symm
  change (W.φ.symm ^ n) (W.base (T r)) = W.base (T ((F ^ (n * f)) r))
  induction n generalizing r with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, pow_add]
    exact (congrArg (W.φ.symm ^ n) (hstep r)).trans (ih ((F ^ f) r))

end RamifiedEvaluation

section CyclotomicDegree

private theorem cyclotomic_inertia_degree (e : CyclotomicPoints R U) :
    v.asIdeal.inertiaDeg ℤ = 1 := by
  let s := canonicalLocalGround g U.hw
  let a := s.intMap (canonicalLocalUniformizer v)
  have ha : Ideal.span {a} = IsLocalRing.maximalIdeal V :=
    localUniformizer_span_eq_maximalIdeal s _ (canonicalLocalUniformizer_irreducible v)
  let k := IsLocalRing.ResidueField V
  have hc : CharP k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    exact fun h ↦ period_prime_nonunit p (by simpa only [map_natCast] using h.map U.emb))
  let b := LocalDisc.fromBase F H w (𝓞 F)
  let E : PowerSeries V ≃+* D := RingEquiv.ofBijective b
    ⟨PowerSeries.map_injective _ (LocalCoeffRing.fromInt_bijective F H w).injective,
      PowerSeries.map_surjective _ (LocalCoeffRing.fromInt_bijective F H w).surjective⟩
  let f := (PowerSeries.map (IsLocalRing.residue V)).comp E.symm.toRingHom
  let y := f e.h
  have hf (x : PowerSeries V) : f (b x) = PowerSeries.map (IsLocalRing.residue V) x := by
    exact congrArg (PowerSeries.map (IsLocalRing.residue V)) (E.symm_apply_apply x)
  have hzero : G.localDivisionFactor v w 0 = PowerSeries.X := by
    rw [IntegralModel.localDivisionFactor, IntegralModel.divisionFactor, localDiscMap, PowerSeries.map_X]
  have hassoc : Associated y (PowerSeries.X : PowerSeries k) := by
    have h := e.coordinate.map f
    change Associated y (f (b (G.localDivisionFactor v w 0))) at h
    rwa [hzero, hf, PowerSeries.map_X] at h
  have hy0 : y ≠ 0 := hassoc.ne_zero_iff.mpr PowerSeries.X_ne_zero
  have hpoly : (Polynomial.cyclotomic p (PowerSeries k)).eval (1 + y) = y ^ (p - 1) := by
    apply mul_right_cancel₀ hy0
    have h := congrArg (Polynomial.eval (1 + y))
      (Polynomial.cyclotomic_prime_mul_X_sub_one (PowerSeries k) p)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, add_sub_cancel_left] at h
    rw [h, add_pow_char, one_pow, add_sub_cancel_left, ← pow_succ, Nat.sub_add_cancel
      (Fact.out : p.Prime).one_le]
  have hfactor := congrArg f (e.factor 0)
  rw [zero_add, pow_one] at hfactor
  have hfactor' : (Polynomial.cyclotomic p (PowerSeries k)).eval (1 + y) =
      PowerSeries.map (IsLocalRing.residue V) (G.localDivisionFactor v w 1) := by
    rw [← hf]
    simpa only [Polynomial.cyclotomic_prime, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, map_sum, map_pow, map_add, map_one, y, b, familyDivisionFactor] using hfactor
  have hred := G.localDivisionFactor_mod_uniformizer s _ (canonicalLocalUniformizer_irreducible v) 0
  rw [show Ideal.span {s.intMap (canonicalLocalUniformizer v)} =
    IsLocalRing.maximalIdeal V from ha, pow_zero, one_mul] at hred
  have horder : (PowerSeries.X : PowerSeries k) ^ (v.asIdeal.absNorm - 1) = y ^ (p - 1) :=
    hred.symm.trans (hfactor'.symm.trans hpoly)
  have hyorder : PowerSeries.order y = 1 := by
    obtain ⟨u, hu⟩ := hassoc.symm
    rw [← hu, PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit u.isUnit,
      PowerSeries.order_X, add_zero]
  have hn := congrArg PowerSeries.order horder
  rw [PowerSeries.order_X_pow, PowerSeries.order_pow, hyorder, nsmul_eq_mul, mul_one] at hn
  have hN : v.asIdeal.absNorm = p := by
    have hcast := ENat.natCast_inj.mp hn
    have hv := PeriodEvaluation.period_absNorm_gt_one v
    have hp := (Fact.out : p.Prime).one_lt
    omega
  rw [absNorm_eq_residueChar_pow_inertiaDeg, U.below] at hN
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (hN.trans (pow_one p).symm)

end CyclotomicDegree

/-- Paper: Complete IV.2.7.1, p. 433. Teichmüller value of q at every level. -/
theorem cyclotomic_q (J : PeriodEvaluation R U) (e : CyclotomicPoints R U) (j : ℕ) :
    J.i j (1 + e.h) =
      J.W.base (R.witt.symm (WittVector.teichmuller p
        (((frobeniusEquiv _ p).symm ^ j) e.roots))) := by
  have := R.complete
  let f := v.asIdeal.inertiaDeg ℤ
  let F := (frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm
  let T := fun x : PreTilt 𝓞_ℂ_[p] p ↦ R.witt.symm (WittVector.teichmuller p x)
  let x := J.i j (1 + e.h)
  let y := J.W.base (T ((F ^ j) e.roots))
  suffices x - y = 0 from sub_eq_zero.mp this
  apply PeriodEvaluation.ramified_frobenius_eval_separates J.W
  intro n
  rw [map_sub, map_sub, sub_eq_zero]
  have hx : J.W.θL ((J.W.φ.symm ^ n) x) = U.ι (n + j) (1 + e.h) :=
    PeriodEvaluation.theta_i_shift J n j _
  rw [hx, show (J.W.φ.symm ^ n) y = J.W.base (T ((F ^ (n * f)) ((F ^ j) e.roots))) from
    ramified_inverse_frobenius_teichmuller J.W _ n]
  rw [J.W.theta_base, R.theta_spec, R.witt.apply_symm_apply, WittVector.fontaineTheta_teichmuller]
  rw [show (F ^ (n * f)) ((F ^ j) e.roots) = (F ^ (n * f + j)) e.roots from
    congrArg (fun k : PreTilt 𝓞_ℂ_[p] p ≃+* PreTilt 𝓞_ℂ_[p] p ↦ k e.roots)
      (pow_add F (n * f) j).symm]
  have hf : f = 1 := cyclotomic_inertia_degree e
  rw [hf, mul_one]
  exact (e.untilt _).symm

/-- Paper: Complete IV.2.7.1, p. 433. The value of Φ_{p^{j+1}}(q) is
the same Teichmüller sum at all positive levels. -/
theorem cyclotomic_parameter (J : PeriodEvaluation R U) (e : CyclotomicPoints R U) (j : ℕ) :
    J.i (j + 1) ((Polynomial.cyclotomic (p ^ (j + 1)) D).eval
      (1 + e.h)) =
        ∑ a ∈ Finset.range p, J.W.base (R.witt.symm (WittVector.teichmuller p
          ((frobeniusEquiv _ p).symm e.roots))) ^ a := by
  rw [e.factor, J.parameter_succ, ← e.factor 0, zero_add, pow_one, Polynomial.cyclotomic_prime]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, map_sum,
    map_pow, cyclotomic_q J e, pow_one]

section RationalCyclotomicPoints

private theorem rational_cyclotomic_factors {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (G : IntegralModel c) {v : HeightOneSpectrum (𝓞 ℚ)} (s : LocalGround g v v)
    (hd : G.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k)
    (hφ : G.localFrobenius s PowerSeries.X = 1 - (1 - PowerSeries.X) ^ p)
    (j : ℕ) :
    let a := familyDivisionFactor G v v (𝓞 ℚ) 0
    let q := 1 - a
    familyLocalFrobenius G s (𝓞 ℚ) q = q ^ p ∧
      (Polynomial.cyclotomic (p ^ (j + 1)) (LocalDisc ℚ ℚ v (𝓞 ℚ))).eval q =
        familyDivisionFactor G v v (𝓞 ℚ) (j + 1) := by
  let a := familyDivisionFactor G v v (𝓞 ℚ) 0
  let q := 1 - a
  let b := LocalDisc.fromBase ℚ ℚ v (𝓞 ℚ)
  have ha : a = b PowerSeries.X := by
    simp only [a, familyDivisionFactor, IntegralModel.localDivisionFactor, IntegralModel.divisionFactor,
      localDiscMap, PowerSeries.map_X]
    rfl
  have hq : familyLocalFrobenius G s (𝓞 ℚ) q = q ^ p := by
    change familyLocalFrobenius G s (𝓞 ℚ) (1 - a) = _
    rw [map_sub, map_one, ha, ← RingHom.comp_apply, familyLocalFrobenius_fromBase,
      RingHom.comp_apply, hφ]
    simp only [map_sub, map_one, map_pow, sub_sub_cancel, q, ha, b]
  refine ⟨hq, ?_⟩
  have hs (j : ℕ) :
      ∑ k ∈ Finset.range p, (q ^ (p ^ j)) ^ k = familyDivisionFactor G v v (𝓞 ℚ) (j + 1) := by
    induction j with
    | zero =>
      simp only [pow_zero, pow_one, Nat.zero_add, familyDivisionFactor,
        IntegralModel.localDivisionFactor, hd, localDiscMap, map_sum, map_pow, map_sub, map_one,
        PowerSeries.map_X, q, ha, b]
    | succ j ih =>
      rw [← familyLocalFrobenius_divisionFactor_succ G s (𝓞 ℚ) j, ← ih, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_pow, hq, ← pow_mul, pow_succ' p j, Nat.mul_assoc]
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (Fact.out : p.Prime)]
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] using hs j

private theorem rational_cyclotomic_points {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    {G : IntegralModel c} {v : HeightOneSpectrum (𝓞 ℚ)} (R : DeRhamPeriods p)
    (U : DivisionTower G v v p) (s : LocalGround g v v)
    (hd : G.divisionFactor v 1 = ∑ k ∈ Finset.range p, (1 - PowerSeries.X) ^ k)
    (hφ : G.localFrobenius s PowerSeries.X = 1 - (1 - PowerSeries.X) ^ p) :
    ∃ e : CyclotomicPoints R U, e.h = -familyDivisionFactor G v v (𝓞 ℚ) 0 := by
  have := R.complete
  let a := familyDivisionFactor G v v (𝓞 ℚ) 0
  let q := 1 - a
  let s' := canonicalLocalGround g U.hw
  have hφ' : G.localFrobenius s' PowerSeries.X = 1 - (1 - PowerSeries.X) ^ p :=
    (G.localFrobenius_X s').trans ((G.localFrobenius_X s).symm.trans hφ)
  have hstep : familyLocalFrobenius G s' (𝓞 ℚ) q = q ^ p :=
    (rational_cyclotomic_factors G s' hd hφ' 0).1
  have hfac (j : ℕ) : (Polynomial.cyclotomic (p ^ (j + 1))
      (LocalDisc ℚ ℚ v (𝓞 ℚ))).eval q = familyDivisionFactor G v v (𝓞 ℚ) (j + 1) :=
    (rational_cyclotomic_factors G s' hd hφ' j).2
  let z (j : ℕ) := U.ι j q
  have hz (j : ℕ) : z (j + 1) ^ p = z j := by
    rw [← map_pow, ← hstep]
    exact RingHom.congr_fun (U.compatible j) q
  refine ⟨{ h := -a
            coordinate := (Associated.refl a).neg_left
            factor := hfac
            roots := PreTilt.ofRoots z hz
            primitive := ?_
            untilt := fun j ↦ by
              let F := (frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm
              have hiter (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : (F ^ n) x = (F : _ → _)^[n] x := by
                induction n generalizing x with
                | zero => rfl
                | succ n ih =>
                  rw [pow_succ, Function.iterate_succ_apply]
                  exact ih (F x)
              rw [hiter, PreTilt.untilt_iterate_ofRoots]
              rfl }, rfl⟩
  intro j
  change IsPrimitiveRoot (z j) (p ^ j)
  cases j with
  | zero =>
    rw [pow_zero, IsPrimitiveRoot.one_right_iff]
    simp only [z, q, map_sub, map_one, a, U.point_zero, sub_zero]
  | succ j =>
    apply (Polynomial.isRoot_cyclotomic_iff_charZero (pow_pos (Fact.out : p.Prime).pos _)).mp
    change (Polynomial.cyclotomic (p ^ (j + 1)) _).eval (U.ι (j + 1) q) = 0
    rw [← Polynomial.map_cyclotomic (p ^ (j + 1)) (U.ι (j + 1)), Polynomial.eval_map_apply, hfac]
    rw [← RingHom.mem_ker, U.primitive]
    exact Ideal.mem_span_singleton_self _

end RationalCyclotomicPoints

/-- Paper: Complete IV.2.7.1, p. 433. Joint witness over ℚ for a nonconstant
tower, all the maps of discs and the multiplicative example. -/
theorem period_specialization_witness (p : ℕ) [Fact p.Prime] :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ))
      (R : DeRhamPeriods p) (U : DivisionTower G v v p) (J : PeriodEvaluation R U)
      (d : DiscPeriods J) (e : CyclotomicPoints R U),
        e.h = -familyDivisionFactor G v v (𝓞 ℚ) 0 ∧ U.ι 0 ≠ U.ι 1 ∧
        d.ε 0 (divisionFactorDisc G v v (𝓞 ℚ) 0) ≠ 0 ∧
        d.toPlus (J.i 1 (familyDivisionFactor G v v (𝓞 ℚ) 1)) ≠ 0 ∧
        R.res.comp (R.lift (Algebra.ofId ℚ_[p] ℂ_[p])) = Algebra.ofId ℚ_[p] ℂ_[p] := by
  obtain ⟨g, c, v, s, G, _, _, _, hp, _, _, _, hd, _, _, hφ⟩ :=
    multiplicativeGroup_divisionSeries_witness p (Fact.out : p.Prime)
  obtain ⟨R, hR⟩ := deRhamPeriods_exist p
  obtain ⟨U⟩ := divisionTower_exists G s.liesOver hp
  obtain ⟨J⟩ := periodEvaluation_exists R U
  obtain ⟨b⟩ := ramifiedCompletion_exists J
  obtain ⟨d, _⟩ := periodMap b
  obtain ⟨e, he⟩ := rational_cyclotomic_points R U s hd hφ
  have hn {x : R.B} (hx : Ideal.span {x} = Ideal.span {R.inc R.ξ}) : x ≠ 0 := fun h ↦
    hR (Ideal.span_singleton_eq_bot.mp (hx.symm.trans (Ideal.span_singleton_eq_bot.mpr h)))
  refine ⟨g, c, G, v, R, U, J, d, e, he, ?_, hn (d.parameter 0), ?_,
    R.res_lift (Algebra.ofId ℚ_[p] ℂ_[p])⟩
  · intro h
    exact U.point_one_ne_zero ((RingHom.congr_fun h _).symm.trans U.point_zero)
  · apply hn
    have h := d.parameter 1
    rw [show divisionFactorDisc G v v (𝓞 ℚ) 1 = toDivisionDisc G v v (𝓞 ℚ) 1
      (familyDivisionFactor G v v (𝓞 ℚ) 1) from rfl, ← RingHom.comp_apply, d.induced] at h
    exact h

end Masullo.PartIV.Shtukas
