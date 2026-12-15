module

public import Masullo.PartIII.Chapter1.FormalModules.PrimeGenerators
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import TauCeti.RingTheory.FormalGroup.Module.Basic
import Masullo.PartIII.Chapter1.FormalModules.RelativeFrobenius_Imports

/-! Complete, Part III, Chapter 1.

ADIII v1, §1.3. Integral homomorphisms to the Artin conjugates and the local functional
equation in the completed number field. The coordinate on the formal disk is T-adic. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain TauCeti
open scoped nonZeroDivisors

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} (c : CoherentGenerators g)

/-- Paper: Complete Definition III.1.2.3.1, p. 236. The ideal homomorphism in the generic fibre. Its target
has the conjugated logarithm and its linear coefficient is the ideal principalizer. -/
@[expose] def isogenySeries (I : (Ideal (𝓞 F))⁰) : PowerSeries H :=
  let σ := g.sigma I
  let twisted := (idealLog c).map σ.toRingHom
  (twisted.substInvOfIsUnit ((idealLog_coeff_one c σ) ▸ isUnit_one)).subst
    ((idealPrincipalizer c I : H) • idealLog c)

/-- Paper: ADIII Definitions 1.7–1.8 and Theorem 1.9, p. 5. An integral model in the specified
parameter. Both the law and the tangent-normalized scalar action have the generic series
of (1.2.5). Its formal disk is the space `formalDisk H`. -/
structure IntegralModel where
  law : FormalGroup (𝓞 H)
  action : FormalModule (𝓞 F) law
  law_map : law.toPowerSeries.map (algebraMap (𝓞 H) H) = groupSeries c
  action_map (a : 𝓞 F) :
    (action.act a).toPowerSeries.map (algebraMap (𝓞 H) H) = scalarSeries c a

variable {c} (M : IntegralModel c)

section

private theorem isogeny_input_zero (I : (Ideal (𝓞 F))⁰) :
    (((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c).constantCoeff = 0 := by
  rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]

private theorem twistedLog_zero (σ : Gal(H/F)) :
    ((idealLog c).map σ.toRingHom).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, idealLog_constantCoeff, map_zero]

private theorem isogeny_constantCoeff (I : (Ideal (𝓞 F))⁰) :
    (isogenySeries c I).constantCoeff = 0 := by
  rw [isogenySeries, PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
    (isogeny_input_zero I), PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]

private theorem isogeny_log (I : (Ideal (𝓞 F))⁰) :
    ((idealLog c).map (g.sigma I).toRingHom).subst (isogenySeries c I) =
      ((idealPrincipalizer c I : 𝓞 H) : H) • idealLog c := by
  rw [isogenySeries, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.substInvOfIsUnit _ _)
    (.of_constantCoeff_zero' (isogeny_input_zero I)),
    PowerSeries.subst_substInvOfIsUnit_right _ (twistedLog_zero (g.sigma I))]
  exact PowerSeries.subst_X (.of_constantCoeff_zero' (isogeny_input_zero I))

private theorem log_subst_injective {K : Type*} [Field K] {L A B : PowerSeries K}
    (hL : L.constantCoeff = 0) (hL₁ : IsUnit (PowerSeries.coeff 1 L))
    (hA : PowerSeries.HasSubst A) (hB : PowerSeries.HasSubst B)
    (h : L.subst A = L.subst B) : A = B := by
  have he := congrArg (L.substInvOfIsUnit hL₁).subst h
  simpa only [← PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hL) hA,
    ← PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hL) hB,
    PowerSeries.subst_substInvOfIsUnit_left _ hL, PowerSeries.subst_X hA,
    PowerSeries.subst_X hB] using he

private theorem integers_map_commute (σ : Gal(H/F)) (A : PowerSeries (𝓞 H)) :
    (A.map (RingOfIntegers.mapAlgEquiv σ).toRingHom).map (algebraMap (𝓞 H) H) =
      (A.map (algebraMap (𝓞 H) H)).map σ.toRingHom := by
  exact PowerSeries.ext fun n ↦ by simp only [PowerSeries.coeff_map]; rfl

private theorem principalizer_prime (v : HeightOneSpectrum (𝓞 F)) :
    idealPrincipalizer c (primeIdeal v) = c.pi v := by
  have h := congrArg Prod.fst (primePairProduct_eq c (primeIdeal v) [v] (by simp))
  change c.pi v * RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) 1 =
    idealPrincipalizer c (primeIdeal v) at h
  rw [map_one, mul_one] at h
  exact h.symm

private theorem isogeny_mul (I J : (Ideal (𝓞 F))⁰) :
    isogenySeries c (I * J) =
      ((isogenySeries c J).map (g.sigma I).toRingHom).subst (isogenySeries c I) := by
  have hz : ((isogenySeries c J).map (g.sigma I).toRingHom).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, isogeny_constantCoeff, map_zero]
  have hI := PowerSeries.HasSubst.of_constantCoeff_zero' (isogeny_constantCoeff (c := c) I)
  have hJ := PowerSeries.HasSubst.of_constantCoeff_zero' hz
  refine log_subst_injective (twistedLog_zero (g.sigma (I * J)))
    ((idealLog_coeff_one c _) ▸ isUnit_one) (.of_constantCoeff_zero' (isogeny_constantCoeff (c := c) _))
    (by simpa only [PowerSeries.coe_substAlgHom hI] using hJ.comp hI) ?_
  rw [isogeny_log, ← PowerSeries.subst_comp_subst_apply hJ hI]
  have ht : ((idealLog c).map (g.sigma (I * J)).toRingHom) =
      ((idealLog c).map (g.sigma J).toRingHom).map (g.sigma I).toRingHom := by
    have hσ : g.sigma (I * J) = g.sigma I * g.sigma J := by
      simp only [Ground.sigma, map_mul]
    rw [hσ]
    exact PowerSeries.ext fun n ↦ by simp only [PowerSeries.coeff_map]; rfl
  have hm : PowerSeries.map (g.sigma I).toRingHom
      (((idealLog c).map (g.sigma J).toRingHom).subst (isogenySeries c J)) =
      (((idealLog c).map (g.sigma J).toRingHom).map (g.sigma I).toRingHom).subst
        ((isogenySeries c J).map (g.sigma I).toRingHom) :=
    PowerSeries.map_subst (.of_constantCoeff_zero' (isogeny_constantCoeff (c := c) J)) _
  rw [ht, ← hm, isogeny_log, PowerSeries.map_smul_eq_smul_map, PowerSeries.subst_smul hI, isogeny_log,
    smul_smul, idealPrincipalizer_mul]
  congr 1
  exact mul_comm _ _

end

section Completion

open HeightOneSpectrum

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "E" => w.adicCompletion H
local notation "R" => w.adicCompletionIntegers H
local notation "O" => v.adicCompletionIntegers F

/-- Paper: Complete Definition III.1.2.3.3, p. 237. At w above v use the continuous extension of arithmetic
Frobenius to the completed field, its restriction to the valuation ring and the inclusion
of the completed base integers. The residue power is taken with the norm of v. -/
structure LocalGround (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) where
  liesOver : w.asIdeal.LiesOver v.asIdeal
  intMap : v.adicCompletionIntegers F →+* w.adicCompletionIntegers H
  intMap_continuous : Continuous intMap
  intMap_extends (a : 𝓞 F) : intMap (algebraMap _ _ a) =
    algebraMap (𝓞 H) _ (algebraMap (𝓞 F) (𝓞 H) a)
  tau : w.adicCompletion H ≃+* w.adicCompletion H
  tau_continuous : Continuous tau
  tau_extends (a : H) : tau (algebraMap _ _ a) = algebraMap H _ (g.sigma (primeIdeal v) a)
  tauInt : w.adicCompletionIntegers H ≃+* w.adicCompletionIntegers H
  tauInt_coe (x : w.adicCompletionIntegers H) : (tauInt x : w.adicCompletion H) = tau x
  residue_pow (x : w.adicCompletionIntegers H) :
    IsLocalRing.residue _ (tauInt x) = (IsLocalRing.residue _ x) ^ v.asIdeal.absNorm

section

open UniformSpace WithZeroTopology in
private theorem exists_completed_intMap (g : Ground F H) (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ f : O →+* R, Continuous f ∧ ∀ a : 𝓞 F, f (algebraMap (𝓞 F) O a) =
      algebraMap (𝓞 H) R (algebraMap (𝓞 F) (𝓞 H) a) := by
  let := hw
  let := g.unramified w
  let f := algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation H))
  have hf : Continuous f := (uniformContinuous_algebraMap_liesOver F H v w).continuous
  let ext := (adicCompletion.equiv H w).symm.toRingHom.comp
    ((Completion.mapRingHom f hf).comp (adicCompletion.equiv F v).toRingHom)
  have hext : Continuous ext :=
    (adicCompletion.continuous_ofCompletion H w).comp
      (Completion.continuous_map.comp (adicCompletion.continuous_toCompletion F v))
  have hextF (a : F) :
      ext (algebraMap F (v.adicCompletion F) a) = algebraMap H E (algebraMap F H a) := by
    apply adicCompletion.ext
    change ((adicCompletion.equiv H w).symm
      (Completion.mapRingHom f hf ((adicCompletion.equiv F v)
        (algebraMap F (v.adicCompletion F) a)))).toCompletion = _
    rw [← adicCompletion.equiv_apply, RingEquiv.apply_symm_apply,
      adicCompletion.equiv_apply, algebraMap_adicCompletion_toCompletion,
      algebraMap_adicCompletion_toCompletion]
    change Completion.mapRingHom f hf (↑(WithVal.toVal (v.valuation F) a)) =
      ↑(WithVal.toVal (w.valuation H) (algebraMap F H a))
    rw [Completion.mapRingHom_coe]
    rfl
  have hval (a : v.adicCompletion F) : Valued.v (ext a) = Valued.v a := by
    refine congrFun ((v.denseRange_algebraMap F).equalizer
      ((Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective H)).comp hext)
      (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective F)) ?_) a
    funext x
    simp only [Function.comp_apply, hextF]
    simp only [algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
      RingHom.id_apply, valuedAdicCompletion_eq_valuation']
    have h := valuation_liesOver (K := F) H v w x
    rwa [Ideal.ramificationIdx_eq_one, pow_one, eq_comm] at h
  let extI := (ext.comp (v.adicCompletionIntegers F).subtype).codRestrict
    (w.adicCompletionIntegers H).toSubring (fun x ↦ by
      rw [RingHom.comp_apply, ValuationSubring.mem_toSubring, mem_adicCompletionIntegers, hval]
      exact x.property)
  refine ⟨extI, Continuous.subtype_mk (hext.comp continuous_subtypeVal) _, fun a ↦ ?_⟩
  apply Subtype.ext
  change ext (algebraMap (𝓞 F) (v.adicCompletion F) a) =
    algebraMap (𝓞 H) E (algebraMap (𝓞 F) (𝓞 H) a)
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F, hextF, ← IsScalarTower.algebraMap_apply F H E]
  have h (b : 𝓞 H) : algebraMap (𝓞 H) E b = algebraMap H E (algebraMap (𝓞 H) H b) :=
    IsScalarTower.algebraMap_apply (𝓞 H) H E b
  rw [h, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H,
    IsScalarTower.algebraMap_apply (𝓞 F) F H, ← IsScalarTower.algebraMap_apply F H E]

end

/-- Paper: Complete Definitions III.1.2.1.1 and III.1.2.3.3, pp. 234, 237. The unramified local extension supplies this
completion datum for every w above v. -/
theorem localGround_nonempty (g : Ground F H) (hw : w.asIdeal.LiesOver v.asIdeal) :
    Nonempty (LocalGround g v w) := by
  let := hw
  let σ := g.sigma (primeIdeal v)
  let f := RingOfIntegers.mapAlgEquiv σ
  have hFrob : f.toAlgHom.IsArithFrobAt w.asIdeal := g.arithmetic v w hw
  have hcomap : w.asIdeal.comap f.toRingHom = w.asIdeal :=
    (w.isMaximal.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) hFrob.le_comap).symm
  have hmap : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) w.asIdeal := by
    have he := Ideal.map_comap_of_surjective f.toRingHom f.surjective w.asIdeal
    rw [hcomap] at he
    exact he.symm
  have hσ : ∀ x, w.valuation H (σ.toRingEquiv x) = w.valuation H x :=
    σ.toRingEquiv.valuation_apply_of_asIdeal_eq hmap
  let τ := adicCompletionCongr w w σ.toRingEquiv hσ
  have ht (a : H) : τ (algebraMap H E a) = algebraMap H E (σ a) :=
    adicCompletionCongr_algebraMap hσ a
  have hτ (x : E) : τ x ∈ R ↔ x ∈ R :=
    adicCompletionCongr_mem_adicCompletionIntegers_iff hσ
  let τI : R ≃+* R :=
    { toFun := fun x ↦ ⟨τ x, (hτ x).mpr x.property⟩
      invFun := fun x ↦ ⟨τ.symm x, (hτ (τ.symm x)).mp (by rw [τ.apply_symm_apply]; exact x.property)⟩
      left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (τ.apply_symm_apply x)
      map_mul' := fun x y ↦ Subtype.ext (map_mul τ x.val y.val)
      map_add' := fun x y ↦ Subtype.ext (map_add τ x.val y.val) }
  have hτI (a : 𝓞 H) : τI (algebraMap (𝓞 H) R a) = algebraMap (𝓞 H) R (f a) := by
    apply Subtype.ext
    exact ht a
  obtain ⟨intMap, hc, hbase⟩ := exists_completed_intMap g hw
  refine ⟨{
    liesOver := hw
    intMap := intMap
    intMap_continuous := hc
    intMap_extends := hbase
    tau := τ
    tau_continuous := continuous_adicCompletionCongr hσ
    tau_extends := ht
    tauInt := τI
    tauInt_coe := fun _ ↦ rfl
    residue_pow := ?_ }⟩
  · intro x
    obtain ⟨a, ha⟩ := w.residue_algebraMap_adicCompletionIntegers_surjective (K := H)
      (IsLocalRing.residue R x)
    let e := w.residueFieldEquivAdicCompletionIntegers (K := H)
    have he (b : 𝓞 H) : e (Ideal.Quotient.mk w.asIdeal b) =
        IsLocalRing.residue R (algebraMap (𝓞 H) R b) :=
      w.residueFieldEquivAdicCompletionIntegers_apply_mk b
    have hpow := hFrob.mk_apply a
    rw [← Ideal.over_def w.asIdeal v.asIdeal, ← Ideal.absNorm_eq_natCard] at hpow
    have hh : IsLocalRing.residue R (τI (algebraMap (𝓞 H) R a)) =
        (IsLocalRing.residue R (algebraMap (𝓞 H) R a)) ^ v.asIdeal.absNorm := by
      rw [hτI, ← he, ← he]
      exact (congrArg e hpow).trans (map_pow e _ _)
    let e' := IsLocalRing.ResidueField.mapEquiv τI
    have hres (y : R) : e' (IsLocalRing.residue R y) = IsLocalRing.residue R (τI y) := rfl
    rw [← hres, ← ha, hres, hh]

variable (s : LocalGround g v w)


section

private theorem primeGenerator_valuation (c : CoherentGenerators g)
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    Valued.v (algebraMap (𝓞 H) E (c.pi v)) = WithZero.exp (-1 : ℤ) := by
  let := hw
  let := g.unramified w
  have hm : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot v.ne_bot
  have hp : c.pi v ≠ 0 := by
    intro h
    exact hm (by rw [← c.generates, h, Ideal.span_singleton_zero])
  rw [IsScalarTower.algebraMap_apply (𝓞 H) H E]
  change Valued.v (↑((c.pi v : 𝓞 H) : H) : E) = _
  rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap, intValuation_eq_exp_neg_multiplicity w hp, c.generates,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal hm,
    Ideal.ramificationIdx_eq_one, Nat.cast_one]

end

/-- Paper: Complete Definition III.1.2.3.3, p. 237. The chosen prime generator has normalized valuation one
at every prime above v, so it is a uniformizer in the completed valuation ring. -/
theorem primeGenerator_uniformizer (c : CoherentGenerators g) (hw : w.asIdeal.LiesOver v.asIdeal) :
    Irreducible (algebraMap (𝓞 H) R (c.pi v)) := by
  have hv := primeGenerator_valuation c hw
  let d := algebraMap (𝓞 H) R (c.pi v)
  have hval : Valued.v (d : E) = WithZero.exp (-1 : ℤ) := hv
  have hd : (d : E) ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  have hd' : d ≠ 0 := fun h ↦ hd (congrArg Subtype.val h)
  apply Prime.irreducible
  apply (Ideal.span_singleton_prime hd').mp
  suffices hspan : IsLocalRing.maximalIdeal R = Ideal.span {d} by
    rw [← hspan]
    infer_instance
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : ¬ IsUnit x := (IsLocalRing.notMem_maximalIdeal (x := x)).not.mp (not_not_intro hx)
    have hle : Valued.v (x : E) ≤ 1 := x.property
    have hlt : Valued.v (x : E) < 1 :=
      lt_of_le_of_ne hle (adicCompletionIntegers.isUnit_iff_valued_eq_one.not.mp hx')
    have hdiv : (x : E) / (d : E) ∈ R := by
      rw [mem_adicCompletionIntegers, map_div₀, div_le_one₀, hval]
      · rcases eq_or_ne (Valued.v (x : E)) 0 with h | h
        · rw [h]
          exact zero_le
        · rw [← WithZero.exp_log h, WithZero.exp_lt_one_iff] at hlt
          rw [← WithZero.exp_log h, WithZero.exp_le_exp]
          omega
      · rw [hval]
        exact WithZero.exp_pos
    exact Ideal.mem_span_singleton'.mpr ⟨⟨_, hdiv⟩, Subtype.ext (div_mul_cancel₀ _ hd)⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Classical.not_not.mp
    apply (IsLocalRing.notMem_maximalIdeal (x := d)).not.mpr
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, hval]
    exact ((WithZero.exp_lt_one_iff).mpr (by decide : (-1 : ℤ) < 0)).ne

/-- Paper: Complete Definition III.1.2.3.3, p. 237. Subtract the Frobenius-conjugate series with each
variable raised to q, divided by the chosen uniformizer. -/
@[expose] def localOperator {ι : Type*} (d : {a : R // Irreducible a})
    (P : MvPowerSeries ι E) : MvPowerSeries ι E :=
  P - (d.val : E)⁻¹ • MvPowerSeries.expand v.asIdeal.absNorm
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)) (P.map s.tau.toRingHom)

/-- Paper: Complete Definition III.1.2.3.3, p. 237. For positive n, the largest j such that q^j divides n.
The residue cardinality q is the full prime power and may be composite. -/
@[expose] def normMultiplicity (v : HeightOneSpectrum (𝓞 F)) (n : ℕ+) : ℕ :=
  multiplicity v.asIdeal.absNorm (n : ℕ)

section

open scoped Classical in
private def normFiber (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Finset (Ideal (𝓞 F))⁰ :=
  (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 F) n).toFinset.filter
    fun I ↦ I.val.absNorm = n

private theorem mem_normFiber (n : ℕ) (I : (Ideal (𝓞 F))⁰) :
    I ∈ normFiber F n ↔ I.val.absNorm = n := by
  classical
  exact Finset.mem_filter.trans
    ⟨And.right, fun h ↦ ⟨(Ring.HasFiniteQuotients.finite_absNorm_le₀ n).mem_toFinset.mpr h.le, h⟩⟩

private theorem idealSum_coeff (keep : (Ideal (𝓞 F))⁰ → Prop) [DecidablePred keep] (n : ℕ) :
    PowerSeries.coeff n (idealSum c keep) =
      ∑ I ∈ (normFiber F n).filter keep, ((idealPrincipalizer c I : 𝓞 H) : H)⁻¹ := by
  classical
  rw [idealSum, PowerSeries.coeff_mk]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext I
  simp only [Finset.mem_filter, mem_normFiber]
  exact ⟨And.right, fun h ↦ ⟨(Ring.HasFiniteQuotients.finite_absNorm_le₀ n).mem_toFinset.mpr
    h.1.le, h⟩⟩

private theorem idealLog_coeff_sum (n : ℕ) :
    PowerSeries.coeff n (idealLog c) =
      ∑ I ∈ normFiber F n, ((idealPrincipalizer c I : 𝓞 H) : H)⁻¹ := by
  rw [idealLog, idealSum_coeff, Finset.filter_true_of_mem]
  exact fun _ _ ↦ trivial

private theorem primeIdeal_dvd (I : (Ideal (𝓞 F))⁰) :
    v.asIdeal ∣ I.val ↔ ∃ J : (Ideal (𝓞 F))⁰, I = primeIdeal v * J := by
  constructor
  · rintro ⟨J, hJ⟩
    have hj : J ≠ 0 := by
      intro hz
      exact nonZeroDivisors.ne_zero I.property (by rw [hJ, hz, mul_zero])
    exact ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩, Subtype.ext hJ⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.val, rfl⟩

private theorem nonzeroIdeal_mul_injective {A : Type*} [CommRing A] [IsDedekindDomain A]
    (I : (Ideal A)⁰) : Function.Injective (I * ·) := by
  intro J K h
  have h' : I.val * J.val = I.val * K.val := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero I.property) h')

open scoped Classical in
private theorem normFiber_prime_mul (m : ℕ) :
    ∑ I ∈ (normFiber F (v.asIdeal.absNorm * m)).filter (fun I ↦ v.asIdeal ∣ I.val),
        ((idealPrincipalizer c I : 𝓞 H) : H)⁻¹ =
      ∑ J ∈ normFiber F m, ((idealPrincipalizer c (primeIdeal v * J) : 𝓞 H) : H)⁻¹ := by
  classical
  have hq : 0 < v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
  symm
  refine Finset.sum_nbij (fun J ↦ primeIdeal v * J) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro J hJ
    refine Finset.mem_filter.mpr ⟨(mem_normFiber _ _).mpr ?_, (primeIdeal_dvd _).mpr ⟨J, rfl⟩⟩
    have hj := (mem_normFiber _ _).mp hJ
    exact (map_mul Ideal.absNorm v.asIdeal J.val).trans (congrArg (v.asIdeal.absNorm * ·) hj)
  · exact (nonzeroIdeal_mul_injective (primeIdeal v)).injOn
  · intro I hI
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hI
    obtain ⟨J, rfl⟩ := (primeIdeal_dvd I).mp hd
    have hn : (v.asIdeal * J.val).absNorm = v.asIdeal.absNorm * m :=
      (mem_normFiber _ _).mp hi
    rw [map_mul] at hn
    exact ⟨J, (mem_normFiber _ _).mpr (Nat.eq_of_mul_eq_mul_left hq hn), rfl⟩

private theorem primeMultiple_coeff (n : ℕ) :
    PowerSeries.coeff n (idealSum c (fun I ↦ v.asIdeal ∣ I.val)) =
      ((c.pi v : 𝓞 H) : H)⁻¹ *
        (if v.asIdeal.absNorm ∣ n
         then (g.sigma (primeIdeal v)) (PowerSeries.coeff (n / v.asIdeal.absNorm) (idealLog c))
         else 0) := by
  classical
  have hq : 0 < v.asIdeal.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
  rw [idealSum_coeff]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hq, normFiber_prime_mul, idealLog_coeff_sum]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [idealPrincipalizer_mul, principalizer_prime, map_inv₀]
    change ((((c.pi v : 𝓞 H) : H) * (g.sigma (primeIdeal v))
      ((idealPrincipalizer c J : 𝓞 H) : H))⁻¹) = _
    exact mul_inv _ _
  · have he : (normFiber F n).filter (fun I ↦ v.asIdeal ∣ I.val) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hI
      exact h ((mem_normFiber _ _).mp hi ▸ map_dvd Ideal.absNorm hd)
    rw [he, Finset.sum_empty, mul_zero]

end

section

private theorem idealLog_global_split (v : HeightOneSpectrum (𝓞 F)) :
    idealLog c - ((c.pi v : 𝓞 H) : H)⁻¹ •
      PowerSeries.expand v.asIdeal.absNorm (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v))
        ((idealLog c).map (g.sigma (primeIdeal v)).toRingHom) =
      idealSum c (fun I ↦ ¬v.asIdeal ∣ I.val) := by
  classical
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  apply PowerSeries.ext
  intro n
  have hsplit := Finset.sum_filter_add_sum_filter_not (normFiber F n)
    (fun I ↦ v.asIdeal ∣ I.val) (fun I ↦ ((idealPrincipalizer c I : 𝓞 H) : H)⁻¹)
  rw [← idealSum_coeff (c := c) (fun I ↦ v.asIdeal ∣ I.val),
    ← idealSum_coeff (c := c) (fun I ↦ ¬v.asIdeal ∣ I.val)] at hsplit
  have hex := PowerSeries.coeff_expand v.asIdeal.absNorm hq
    ((idealLog c).map (g.sigma (primeIdeal v)).toRingHom) (n := n)
  have ht : PowerSeries.coeff n (idealSum c (fun I ↦ v.asIdeal ∣ I.val)) =
      ((c.pi v : 𝓞 H) : H)⁻¹ * (if v.asIdeal.absNorm ∣ n then
        (g.sigma (primeIdeal v)).toRingHom (PowerSeries.coeff (n / v.asIdeal.absNorm) (idealLog c))
        else 0) := primeMultiple_coeff (c := c) n
  rw [map_sub, PowerSeries.coeff_smul, hex, PowerSeries.coeff_map, smul_eq_mul,
    ← ht, idealLog_coeff_sum, ← hsplit, add_comm, add_sub_cancel_right]

open scoped IsMulCommutative in
private theorem twistedLocalEquation (s : LocalGround g v w) (σ : Gal(H/F))
    (c : CoherentGenerators g) (d' : {a : R // Irreducible a})
    (hd' : (d'.val : E) = algebraMap H E (σ (c.pi v : H))) :
    localOperator s d' (((idealLog c).map σ.toRingHom).map (algebraMap H E)) =
      ((idealSum c (fun I ↦ ¬v.asIdeal ∣ I.val)).map σ.toRingHom).map (algebraMap H E) := by
  let := g.abelian
  let e := algebraMap H E
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hD (P : PowerSeries E) : localOperator s d' P =
      P - (d'.val : E)⁻¹ • PowerSeries.expand v.asIdeal.absNorm hq (P.map s.tau.toRingHom) := rfl
  have ht : ((((idealLog c).map (g.sigma (primeIdeal v)).toRingHom).map σ.toRingHom).map e) =
      (((idealLog c).map σ.toRingHom).map e).map s.tau.toRingHom := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map]
    have hG (x : H) : σ (g.sigma (primeIdeal v) x) = g.sigma (primeIdeal v) (σ x) :=
      congrArg (fun t : Gal(H/F) ↦ t x) (mul_comm σ (g.sigma (primeIdeal v)))
    exact (congrArg e (hG _)).trans (s.tau_extends _).symm
  have hsplit : idealLog c - ((c.pi v : 𝓞 H) : H)⁻¹ • PowerSeries.expand v.asIdeal.absNorm hq
      ((idealLog c).map (g.sigma (primeIdeal v)).toRingHom) = idealSum c (fun I ↦ ¬v.asIdeal ∣ I.val) :=
    idealLog_global_split (c := c) v
  rw [← hsplit, hD, map_sub, map_sub,
    PowerSeries.map_smul_eq_smul_map, PowerSeries.map_smul_eq_smul_map, map_inv₀, map_inv₀,
    PowerSeries.map_expand, PowerSeries.map_expand, ht, hd']
  rfl

private theorem principalizer_span_conj (I : (Ideal (𝓞 F))⁰) (σ : Gal(H/F)) :
    Ideal.span {RingOfIntegers.mapAlgEquiv σ (idealPrincipalizer c I)} =
      I.val.map (algebraMap (𝓞 F) (𝓞 H)) := by
  let f := (RingOfIntegers.mapAlgEquiv σ).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (idealPrincipalizer c I)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (idealPrincipalizer_generates c I)

private theorem primeToSum_integral (s : LocalGround g v w) (σ : Gal(H/F)) (n : ℕ) :
    PowerSeries.coeff n (((idealSum c (fun I ↦ ¬v.asIdeal ∣ I.val)).map σ.toRingHom).map
      (algebraMap H E)) ∈ R := by
  classical
  let := s.liesOver
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, idealSum_coeff, map_sum, map_sum]
  apply Subring.sum_mem (w.adicCompletionIntegers H).toSubring
  intro I hi
  let a := RingOfIntegers.mapAlgEquiv σ (idealPrincipalizer c I)
  have hprime := (Finset.mem_filter.mp hi).2
  have hx : a ∉ w.asIdeal := by
    intro hm
    apply hprime
    rw [Ideal.dvd_iff_le, Ideal.over_def w.asIdeal v.asIdeal, ← Ideal.map_le_iff_le_comap,
      ← principalizer_span_conj (c := c) I σ, Ideal.span_singleton_le_iff_mem]
    exact hm
  rw [ValuationSubring.mem_toSubring, map_inv₀, map_inv₀, mem_adicCompletionIntegers, map_inv₀]
  have ha : Valued.v (algebraMap H E (σ.toRingHom (idealPrincipalizer c I : H))) = 1 := by
    change Valued.v (↑((a : 𝓞 H) : H) : E) = 1
    rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]
    exact (w.intValuation_eq_one_iff_mem_primeCompl _).mpr hx
  rw [ha, inv_one]

private theorem idealSeries_map_identity (P : PowerSeries H) :
    P.map (1 : Gal(H/F)).toRingHom = P :=
  PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_map]; rfl

end

/-- Paper: Complete Lemma III.1.2.3.4, p. 237. Subtracting the prime-multiple terms leaves exactly the
sum over integral ideals prime to v, in the completed field. -/
theorem localEquation (c : CoherentGenerators g) :
    localOperator s ⟨_, primeGenerator_uniformizer c s.liesOver⟩ ((idealLog c).map (algebraMap H E)) =
      (idealSum c (fun I ↦ ¬ v.asIdeal ∣ I.val)).map (algebraMap H E) := by
  simpa only [idealSeries_map_identity (F := F)] using
    twistedLocalEquation s (1 : Gal(H/F)) c
      ⟨_, primeGenerator_uniformizer c s.liesOver⟩
      (show ((algebraMap (𝓞 H) R (c.pi v) : R) : E) = _ from rfl)

/-- Paper: Complete Lemma III.1.2.3.4, p. 237. The remaining series has coefficients in the completed
valuation ring. -/
theorem localEquation_integral (c : CoherentGenerators g) (n : ℕ) :
    PowerSeries.coeff n (localOperator s ⟨_, primeGenerator_uniformizer c s.liesOver⟩
      ((idealLog c).map (algebraMap H E))) ∈ R := by
  rw [localEquation]
  simpa only [idealSeries_map_identity (F := F)] using
    primeToSum_integral (c := c) s (1 : Gal(H/F)) n

section

private theorem primeNorm_one_lt (v : HeightOneSpectrum (𝓞 F)) : 1 < v.asIdeal.absNorm :=
  lt_of_le_of_ne (Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v))
    (fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))

private theorem principalizer_conj_integral (c : CoherentGenerators g)
    (hw : w.asIdeal.LiesOver v.asIdeal) (I : (Ideal (𝓞 F))⁰) (σ : Gal(H/F))
    (j : ℕ) (hj : multiplicity v.asIdeal I.val ≤ j) :
    (algebraMap (𝓞 H) E (c.pi v)) ^ j *
      (algebraMap H E (σ (idealPrincipalizer c I : H)))⁻¹ ∈ R := by
  let := hw
  let := g.unramified w
  let a := RingOfIntegers.mapAlgEquiv σ (idealPrincipalizer c I)
  have ha : a ≠ 0 := by
    intro ha
    apply idealPrincipalizer_ne_zero c I
    apply (RingOfIntegers.mapAlgEquiv σ).injective
    rw [map_zero]
    exact ha
  have hval : Valued.v (algebraMap H E (σ (idealPrincipalizer c I : H))) =
      WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ)) := by
    change Valued.v (↑((a : 𝓞 H) : H) : E) = _
    rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap,
      intValuation_eq_exp_neg_multiplicity w ha, principalizer_span_conj,
      Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul v.asIdeal w.asIdeal w.ne_bot,
      Ideal.ramificationIdx_eq_one, one_mul]
  rw [mem_adicCompletionIntegers, map_mul, map_pow, map_inv₀, hval,
    primeGenerator_valuation c hw, ← div_eq_mul_inv]
  apply (div_le_one₀ WithZero.exp_pos).mpr
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul, mul_neg_one, neg_le_neg_iff]
  exact_mod_cast hj

end

/-- Paper: Complete Lemma III.1.2.3.4, p. 237. Multiplication by the j_q(n)-th power of the uniformizer
makes the n-th coefficient integral, for every conjugate including the identity. -/
theorem idealLog_conjugate_bound (c : CoherentGenerators g) (hw : w.asIdeal.LiesOver v.asIdeal)
    (σ : Gal(H/F)) (n : ℕ+) :
    (algebraMap (𝓞 H) E (c.pi v)) ^ normMultiplicity v n *
      algebraMap H E (σ (PowerSeries.coeff n (idealLog c))) ∈ R := by
  classical
  rw [idealLog_coeff_sum, map_sum, map_sum, Finset.mul_sum]
  apply Subring.sum_mem (w.adicCompletionIntegers H).toSubring
  intro I hI
  have hn := (mem_normFiber _ _).mp hI
  have hdiv : v.asIdeal.absNorm ^ multiplicity v.asIdeal I.val ∣ (n : ℕ) := by
    rw [← hn, ← map_pow]
    exact map_dvd Ideal.absNorm (pow_multiplicity_dvd _ _)
  have hfin : FiniteMultiplicity v.asIdeal.absNorm (n : ℕ) :=
    Nat.finiteMultiplicity_iff.mpr ⟨(primeNorm_one_lt v).ne', n.pos⟩
  have hj : multiplicity v.asIdeal I.val ≤ normMultiplicity v n :=
    hfin.le_multiplicity_of_le_emultiplicity (le_emultiplicity_of_pow_dvd hdiv)
  rw [ValuationSubring.mem_toSubring, map_inv₀, map_inv₀]
  exact principalizer_conj_integral c hw I σ _ hj

/-- Paper: Complete Lemma III.1.2.3.5, p. 237. Conditions on the logarithm in the local inverse lemma:
normalization, the coefficient valuation bounds and integrality of its functional equation
for a uniformizer of the completed valuation ring. -/
structure LocalLogHypotheses (d : R) (L : PowerSeries E) : Prop where
  uniformizer : Irreducible d
  constantCoeff : L.constantCoeff = 0
  linear : PowerSeries.coeff 1 L = 1
  bound (n : ℕ+) :
    (d : E) ^ normMultiplicity v n * PowerSeries.coeff n L ∈ R
  equation (n : ℕ) : PowerSeries.coeff n (localOperator s ⟨d, uniformizer⟩ L) ∈ R

section

private theorem span_irreducible_eq_maximal {K : Type*} [Field K] (A : ValuationSubring K)
    {d : A} (hd : Irreducible d) : Ideal.span {d} = IsLocalRing.maximalIdeal ↥A := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (IsLocalRing.mem_maximalIdeal d).mpr hd.not_isUnit
  · intro x hx
    rw [Ideal.mem_span_singleton]
    rcases ValuationRing.dvd_total d x with h | ⟨y, hy⟩
    · exact h
    · rcases hd.isUnit_or_isUnit hy with hu | hu
      · exact ((IsLocalRing.mem_maximalIdeal x).mp hx hu).elim
      · have hi : y * (↑hu.unit⁻¹ : A) = 1 := by
          conv_lhs => arg 1; rw [← hu.unit_spec]
          simp only [← Units.val_mul, mul_inv_cancel, Units.val_one]
        exact ⟨↑hu.unit⁻¹, by rw [hy, mul_assoc, hi, mul_one]⟩

private theorem nat_dvd_uniformizer (s : LocalGround g v w) {d : R} (hd : Irreducible d)
    (n : ℕ) (hbase : (n : 𝓞 F) ∈ v.asIdeal) : d ∣ (n : R) := by
  let := s.liesOver
  have htop : (n : 𝓞 H) ∈ w.asIdeal := by
    simpa only [Ideal.mem_comap, map_natCast] using
      (show (n : 𝓞 F) ∈ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 H)) by
        have hover : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 H)) = v.asIdeal :=
          (Ideal.over_def w.asIdeal v.asIdeal).symm
        rwa [hover])
  rw [← Ideal.mem_span_singleton, span_irreducible_eq_maximal _ hd, IsLocalRing.mem_maximalIdeal]
  intro hu
  have hval := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
  have hcast : ((n : R) : E) =
      (↑((n : 𝓞 H) : H) : E) := by
    exact (map_natCast (w.adicCompletionIntegers H).subtype _).trans
      ((congrArg (algebraMap H E) (map_natCast (algebraMap (𝓞 H) H) _)).trans
        (map_natCast (algebraMap H E) _)).symm
  rw [hcast, valuedAdicCompletion_eq_valuation', valuation_of_algebraMap] at hval
  exact ((w.intValuation_lt_one_iff_mem _).mpr htop).ne hval

private theorem norm_mem_uniformizer (s : LocalGround g v w) {d : R} (hd : Irreducible d) :
    d ∣ (v.asIdeal.absNorm : R) :=
  nat_dvd_uniformizer s hd _ (Ideal.span_singleton_absNorm_le _ (Ideal.mem_span_singleton_self _))

private theorem pow_congruence_dvd {A : Type*} [CommRing A] {d U V : A} {q n : ℕ}
    (hq : d ∣ (q : A)) (hUV : d ∣ U - V) :
    d ^ (multiplicity q n + 1) ∣ U ^ n - V ^ n := by
  have hm : (q : A) ∈ Ideal.span {d} := Ideal.mem_span_singleton.mpr hq
  have h : U ≡ V [SMOD Ideal.span {d}] :=
    SModEq.sub_mem.mpr (Ideal.mem_span_singleton.mpr hUV)
  have hp := SModEq.sub_mem.mp (h.pow_pow_add_one hm (multiplicity q n))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
  obtain ⟨k, hk⟩ := pow_multiplicity_dvd q n
  have hh := sub_dvd_pow_sub_pow (U ^ q ^ multiplicity q n) (V ^ q ^ multiplicity q n) k
  rw [← pow_mul, ← pow_mul, ← hk] at hh
  exact hp.trans hh

private theorem scaled_log_diff_integral {K : Type*} [Field K] (A : Subring K) {q : ℕ}
    {d : A} (hd : (d : K) ≠ 0) (hq : d ∣ (q : A)) {L : PowerSeries K}
    (hL : L.constantCoeff = 0)
    (hb : ∀ n : ℕ+, (d : K) ^ multiplicity q (n : ℕ) * PowerSeries.coeff n L ∈ A)
    {ι : Type*} {U V : MvPowerSeries ι A} (hU : U.constantCoeff = 0) (hV : V.constantCoeff = 0)
    (hUV : MvPowerSeries.C d ∣ U - V) (m : ι →₀ ℕ) :
    MvPowerSeries.coeff m
      ((d : K)⁻¹ • (L.subst (U.map A.subtype) - L.subst (V.map A.subtype))) ∈ A := by
  have hU' : (U.map A.subtype).constantCoeff = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hU, map_zero]
  have hV' : (V.map A.subtype).constantCoeff = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hV, map_zero]
  rw [MvPowerSeries.coeff_smul, map_sub, PowerSeries.coeff_subst_eq_sum_range_degree hU',
    PowerSeries.coeff_subst_eq_sum_range_degree hV', ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply A.sum_mem
  intro n _
  simp only [smul_eq_mul, ← mul_sub_left_distrib, ← map_pow, ← map_sub, MvPowerSeries.coeff_map]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hL, zero_mul, mul_zero, zero_mem]
  have hq' : MvPowerSeries.C d ∣ (q : MvPowerSeries ι A) := by
    simpa only [map_natCast] using map_dvd (MvPowerSeries.C (σ := ι)) hq
  have hpow := pow_congruence_dvd (n := n) hq' hUV
  rw [← map_pow, MvPowerSeries.C_dvd_iff_dvd_coeff] at hpow
  obtain ⟨x, hx⟩ := hpow m
  rw [hx, map_mul, map_pow, pow_succ]
  convert A.mul_mem (hb ⟨n, Nat.pos_of_ne_zero hn⟩) x.property using 1
  rw [show A.subtype d = (d : K) from rfl, show A.subtype x = (x : K) from rfl]
  field_simp
  simp only [PNat.mk_coe, mul_left_comm, mul_comm (PowerSeries.coeff n L), mul_assoc]

end

/-- Paper: Complete Lemma III.1.2.3.5, p. 237. For integral series through the origin, congruence modulo
d implies the logarithms differ by d times an integral series in the same variables. -/
theorem log_congruence {d : R} {L : PowerSeries E} (h : LocalLogHypotheses s d L)
    {ι : Type*} [Finite ι] (U V : MvPowerSeries ι R) (hU : U.constantCoeff = 0) (hV : V.constantCoeff = 0)
    (hUV : U.map (Ideal.Quotient.mk (Ideal.span {d})) =
      V.map (Ideal.Quotient.mk (Ideal.span {d}))) :
    let incl := (w.adicCompletionIntegers H).subtype
    ∃ W : MvPowerSeries ι R,
      L.subst (U.map incl) - L.subst (V.map incl) = (d : E) • W.map incl := by
  dsimp only
  let A := (w.adicCompletionIntegers H).toSubring
  have hd : (d : E) ≠ 0 := fun he ↦ h.uniformizer.ne_zero (Subtype.ext he)
  have hdiv : MvPowerSeries.C d ∣ U - V := by
    rw [MvPowerSeries.C_dvd_iff_dvd_coeff]
    intro m
    rw [map_sub, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff m) hUV
  let D := (d : E)⁻¹ • (L.subst (U.map A.subtype) - L.subst (V.map A.subtype))
  have hD : ∀ m, MvPowerSeries.coeff m D ∈ A :=
    scaled_log_diff_integral A hd (norm_mem_uniformizer s h.uniformizer)
      h.constantCoeff h.bound hU hV hdiv
  refine ⟨D.toSubring A hD, ?_⟩
  have hmap : (D.toSubring A hD).map (w.adicCompletionIntegers H).subtype = D :=
    D.map_toSubring A hD
  rw [hmap, show D = (d : E)⁻¹ • _ from rfl, smul_smul, mul_inv_cancel₀ hd, one_smul]
  rfl

section

open MvPowerSeries in
private theorem frobenius_pow_dvd (s : LocalGround g v w) {d : R} (hd : Irreducible d)
    {ι : Type*} (U : MvPowerSeries ι R) :
    C d ∣ U ^ v.asIdeal.absNorm -
      expand v.asIdeal.absNorm (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v))
        (U.map s.tauInt.toRingHom) := by
  classical
  let k := IsLocalRing.ResidueField R
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨p, hp, f, hpprime, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  let : CharP (𝓞 F ⧸ v.asIdeal) p := hp
  let : Fact p.Prime := ⟨hpprime⟩
  have hq : v.asIdeal.absNorm = p ^ (f : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  have hv : (p : 𝓞 F) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, CharP.cast_eq_zero])
  have hz : (p : k) = 0 := by
    rw [← map_natCast (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff,
      ← span_irreducible_eq_maximal _ hd, Ideal.mem_span_singleton]
    exact nat_dvd_uniformizer s hd p hv
  let : CharP k p := (CharP.charP_iff_prime_eq_zero hpprime).mpr hz
  have ht : (IsLocalRing.residue R).comp s.tauInt.toRingHom =
      (iterateFrobenius k p f).comp (IsLocalRing.residue R) := by
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, ← hq]
    exact s.residue_pow a
  have he := map_iterateFrobenius_expand (p := p) hpprime.ne_zero
    (U.map (IsLocalRing.residue R)) (f : ℕ)
  have hq0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hex : expand v.asIdeal.absNorm hq0 =
      (expand (p ^ (f : ℕ)) (pow_ne_zero _ hpprime.ne_zero) :
        MvPowerSeries ι R →ₐ[R] MvPowerSeries ι R) := by
    congr 1
  have he' : (U ^ v.asIdeal.absNorm).map (IsLocalRing.residue R) =
      (expand v.asIdeal.absNorm hq0 (U.map s.tauInt.toRingHom)).map (IsLocalRing.residue R) := by
    rw [hex, hq, map_pow, ← he, map_expand, map_expand, map_map, map_map, ht]
  rw [C_dvd_iff_dvd_coeff]
  intro m
  rw [← Ideal.mem_span_singleton, span_irreducible_eq_maximal _ hd,
    ← IsLocalRing.residue_eq_zero_iff, map_sub, map_sub, sub_eq_zero]
  simpa only [coeff_map] using congrArg (coeff m) he'

private theorem twisted_log_bound (s : LocalGround g v w) {d : R} {L : PowerSeries E}
    (h : LocalLogHypotheses s d L) (n : ℕ+) :
    (d : E) ^ normMultiplicity v n * PowerSeries.coeff n (L.map s.tau.toRingHom) ∈ R := by
  have hi : Irreducible (s.tauInt d) := h.uniformizer.map s.tauInt.toMulEquiv
  have hdiv : s.tauInt d ∣ d := by
    rw [← Ideal.mem_span_singleton, span_irreducible_eq_maximal _ hi, IsLocalRing.mem_maximalIdeal]
    exact h.uniformizer.not_isUnit
  obtain ⟨u, hu⟩ := hdiv
  let a : R := ⟨(d : E) ^ normMultiplicity v n * PowerSeries.coeff n L, h.bound n⟩
  have ha : s.tau ((d : E) ^ normMultiplicity v n * PowerSeries.coeff n L) ∈ R :=
    s.tauInt_coe a ▸ (s.tauInt a).property
  rw [map_mul, map_pow, ← s.tauInt_coe] at ha
  rw [PowerSeries.coeff_map]
  have hu' : (d : E) = (s.tauInt d : E) * (u : E) := congrArg Subtype.val hu
  rw [hu', mul_pow, mul_right_comm]
  exact mul_mem ha (pow_mem u.property _)

open MvPowerSeries in
private theorem operator_log_subst_mem (s : LocalGround g v w) {d : R} {L : PowerSeries E}
    (h : LocalLogHypotheses s d L) {ι : Type*}
    (U : MvPowerSeries ι R) (hU : U.constantCoeff = 0) (m : ι →₀ ℕ) :
    coeff m (localOperator s ⟨d, h.uniformizer⟩
      (L.subst (U.map (w.adicCompletionIntegers H).subtype))) ∈ R := by
  let A := (w.adicCompletionIntegers H).toSubring
  let f := (w.adicCompletionIntegers H).subtype
  let q := v.asIdeal.absNorm
  have hq : q ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  let V := expand q hq (U.map s.tauInt.toRingHom)
  let Lτ := L.map s.tau.toRingHom
  have hV : V.constantCoeff = 0 := by
    dsimp only [V]
    rw [constantCoeff_expand, constantCoeff_map, hU, map_zero]
  have hUq : (U ^ q).constantCoeff = 0 := by rw [map_pow, hU, zero_pow hq]
  have hUf : (U.map f).constantCoeff = 0 := by rw [constantCoeff_map, hU, map_zero]
  have hUτ : ((U.map f).map s.tau.toRingHom).constantCoeff = 0 := by
    rw [constantCoeff_map, hUf, map_zero]
  have hmap : (U.map f).map s.tau.toRingHom = (U.map s.tauInt.toRingHom).map f := by
    apply MvPowerSeries.ext
    intro b
    simp only [coeff_map]
    exact (s.tauInt_coe _).symm
  have hLτ : Lτ.constantCoeff = 0 := by
    dsimp only [Lτ]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h.constantCoeff, map_zero]
  have hdiv : C d ∣ U ^ q - V := frobenius_pow_dvd s h.uniformizer U
  have hd : (d : E) ≠ 0 := fun he ↦ h.uniformizer.ne_zero (Subtype.ext he)
  have hdiff := scaled_log_diff_integral A hd (norm_mem_uniformizer s h.uniformizer)
    hLτ (twisted_log_bound s h) hUq hV hdiv m
  have hL (n : ℕ) : PowerSeries.coeff n (localOperator s ⟨d, h.uniformizer⟩ L) ∈ A :=
    h.equation n
  have hint := PowerSeries.coeff_subst_mem (A := A)
    (.of_constantCoeff_zero hUf) (fun b ↦ (coeff b U).property) hL m
  have hpow : (U.map f) ^ q = (U ^ q).map f := (map_pow (MvPowerSeries.map f) U q).symm
  have hexp : expand q hq ((U.map f).map s.tau.toRingHom) = V.map f := by
    dsimp only [V]
    rw [hmap, map_expand]
  have hSubst : localOperator s ⟨d, h.uniformizer⟩
      (L.subst (U.map f)) =
        (PowerSeries.subst (U.map f) (localOperator s ⟨d, h.uniformizer⟩ L)) +
          (d : E)⁻¹ • (Lτ.subst ((U ^ q).map f) - Lτ.subst (V.map f)) := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero hUf
    have hsτ := PowerSeries.HasSubst.of_constantCoeff_zero hUτ
    have ht : localOperator s ⟨d, h.uniformizer⟩ L =
        L - (d : E)⁻¹ • PowerSeries.expand q hq Lτ := rfl
    have he : expand q hq (Lτ.subst ((U.map f).map s.tau.toRingHom)) =
        Lτ.subst (expand q hq ((U.map f).map s.tau.toRingHom)) :=
      PowerSeries.expand_subst q hq hsτ Lτ
    have hd' (P : MvPowerSeries ι E) : localOperator s ⟨d, h.uniformizer⟩ P =
        P - (d : E)⁻¹ • expand q hq (P.map s.tau.toRingHom) := rfl
    rw [ht, PowerSeries.subst_sub hs, PowerSeries.subst_smul hs,
      PowerSeries.expand_apply, PowerSeries.subst_comp_subst_apply (.X_pow hq) hs,
      PowerSeries.subst_pow hs, PowerSeries.subst_X hs, hpow, hd',
      PowerSeries.map_subst hs, he, hexp, smul_sub]
    abel
  rw [hSubst, map_add]
  exact A.add_mem hint hdiff

open MvPowerSeries in
private theorem log_subst_coeff_difference {K : Type*} [Field K]
    {ι : Type*} {L : PowerSeries K} (hL : PowerSeries.coeff 1 L = 1)
    {U V : MvPowerSeries ι K} (hU : U.constantCoeff = 0) (hV : V.constantCoeff = 0)
    {n : ℕ} (hUV : (n : ℕ∞) ≤ (U - V).order) {m : ι →₀ ℕ} (hm : m.degree ≤ n) :
    coeff m (L.subst U - L.subst V) = coeff m (U - V) := by
  rw [PowerSeries.subst_def, PowerSeries.subst_def,
    coeff_subst_sub_subst_of_degree_le (L : MvPowerSeries Unit K)
      (fun _ ↦ hU) (fun _ ↦ hV) (fun _ ↦ hUV) hm]
  rw [Fintype.sum_unique]
  change PowerSeries.coeff 1 L • coeff m (U - V) = _
  rw [hL, one_smul]

open MvPowerSeries in
private theorem operator_subst_coeff_difference (s : LocalGround g v w) {d : R}
    (hd : Irreducible d) {ι : Type*} {L : PowerSeries E} (hL : PowerSeries.coeff 1 L = 1)
    {U V : MvPowerSeries ι E} (hU : U.constantCoeff = 0) (hV : V.constantCoeff = 0)
    {n : ℕ} (hn : 0 < n) (hUV : (n : ℕ∞) ≤ (U - V).order)
    {m : ι →₀ ℕ} (hm : m.degree = n) :
    coeff m (localOperator s ⟨d, hd⟩ (L.subst U)) -
        coeff m (localOperator s ⟨d, hd⟩ (L.subst V)) = coeff m (U - V) := by
  have horder : (n : ℕ∞) ≤ (L.subst U - L.subst V).order := by
    apply le_order
    intro b hb
    rw [log_subst_coeff_difference hL hU hV hUV (by exact_mod_cast hb.le)]
    exact coeff_of_lt_order (hb.trans_le hUV)
  have hq : 1 < v.asIdeal.absNorm := primeNorm_one_lt v
  have hq0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  let T (P : MvPowerSeries ι E) := expand v.asIdeal.absNorm hq0 (P.map s.tau.toRingHom)
  have hD (P : MvPowerSeries ι E) :
      localOperator s ⟨d, hd⟩ P = P - (d : E)⁻¹ • T P := rfl
  have hT (P Q : MvPowerSeries ι E) : T (P - Q) = T P - T Q := by
    dsimp only [T]
    simp only [map_sub]
  have hraise : (m.degree : ℕ∞) < (T (L.subst U - L.subst V)).order := by
    dsimp only [T]
    rw [order_expand, hm]
    have hl : n < v.asIdeal.absNorm * n := lt_mul_left hn hq
    have hl' : (n : ℕ∞) < v.asIdeal.absNorm • (n : ℕ∞) := by
      rw [nsmul_eq_mul]
      exact_mod_cast hl
    exact hl'.trans_le (nsmul_le_nsmul_right (horder.trans (le_order_map _)) _)
  simp only [hD]
  rw [← map_sub, sub_sub_sub_comm, ← smul_sub, ← hT, map_sub, log_subst_coeff_difference hL hU hV hUV hm.le,
    coeff_smul, coeff_of_lt_order hraise, mul_zero, sub_zero]

end

/-- Paper: Complete Lemma III.1.2.3.5, p. 237. If P passes through the origin and its functional equation
is integral, substitution in the compositional inverse of L has integral coefficients. -/
theorem inverseLog_integral {d : R} {L : PowerSeries E} (h : LocalLogHypotheses s d L)
    {ι : Type*} [Finite ι] (P : MvPowerSeries ι E) (hP : P.constantCoeff = 0)
    (hD : ∀ m, MvPowerSeries.coeff m (localOperator s ⟨d, h.uniformizer⟩ P) ∈ R) :
    ∀ m : ι →₀ ℕ, MvPowerSeries.coeff m
      ((L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst P) ∈ R := by
  classical
  let inv := L.substInvOfIsUnit (h.linear ▸ isUnit_one)
  let B := inv.subst P
  have hB : B.constantCoeff = 0 := by
    dsimp only [B, inv]
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hP,
      PowerSeries.constantCoeff_substInvOfIsUnit, map_zero]
  have hLB : L.subst B = P := by
    dsimp only [B, inv]
    rw [← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.substInvOfIsUnit _ _) (.of_constantCoeff_zero hP),
      PowerSeries.subst_substInvOfIsUnit_right _ h.constantCoeff, PowerSeries.subst_X
        (.of_constantCoeff_zero hP)]
  suffices hBint : ∀ m, MvPowerSeries.coeff m B ∈ R by exact hBint
  intro m
  induction hn : m.degree using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [(Finsupp.degree_eq_zero_iff m).mp hn, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hB]
      exact zero_mem _
    let A := (w.adicCompletionIntegers H).toSubring
    let V : MvPowerSeries ι E := fun b ↦ if b.degree < n then MvPowerSeries.coeff b B else 0
    have hV (b : ι →₀ ℕ) :
        MvPowerSeries.coeff b V = if b.degree < n then MvPowerSeries.coeff b B else 0 := rfl
    have hVint (b : ι →₀ ℕ) : MvPowerSeries.coeff b V ∈ A := by
      rw [hV]
      split_ifs with hb
      · exact ih _ hb b rfl
      · exact zero_mem _
    have hVzero : V.constantCoeff = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hV,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hB, ite_self]
    have horder : (n : ℕ∞) ≤ (B - V).order := by
      apply MvPowerSeries.le_order
      intro b hb
      have hb' : b.degree < n := by exact_mod_cast hb
      rw [map_sub, hV, ite_eq_left hb', sub_self]
    have hVmap : (V.toSubring A hVint).map (w.adicCompletionIntegers H).subtype = V :=
      V.map_toSubring A hVint
    have hVzero' : (V.toSubring A hVint).constantCoeff = 0 := by
      apply Subtype.ext
      show (w.adicCompletionIntegers H).subtype (V.toSubring A hVint).constantCoeff =
        (w.adicCompletionIntegers H).subtype 0
      rw [← MvPowerSeries.constantCoeff_map, hVmap, hVzero, map_zero]
    have hw := operator_log_subst_mem s h (V.toSubring A hVint) hVzero' m
    rw [hVmap] at hw
    have he := operator_subst_coeff_difference s h.uniformizer h.linear hB hVzero hnpos horder hn
    rw [hLB, map_sub, hV, hn, ite_eq_right (lt_irrefl _), sub_zero] at he
    rw [← he]
    exact sub_mem (hD m) hw

section

open MvPowerSeries in
private theorem log_diff_reflects_congruence {K : Type*} [Field K] (A : Subring K) {q : ℕ}
    {d : A} (hd : (d : K) ≠ 0) (hq : d ∣ (q : A)) {L : PowerSeries K}
    (hL : L.constantCoeff = 0) (hL₁ : PowerSeries.coeff 1 L = 1)
    (hb : ∀ n : ℕ+, (d : K) ^ multiplicity q (n : ℕ) * PowerSeries.coeff n L ∈ A)
    {ι : Type*} {U V : MvPowerSeries ι A} (hU : U.constantCoeff = 0) (hV : V.constantCoeff = 0)
    (hD : ∀ m, coeff m ((d : K)⁻¹ •
      (L.subst (U.map A.subtype) - L.subst (V.map A.subtype))) ∈ A) :
    C d ∣ U - V := by
  classical
  rw [C_dvd_iff_dvd_coeff]
  intro m
  induction hn : m.degree using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [(Finsupp.degree_eq_zero_iff m).mp hn, map_sub, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, hU, hV, sub_zero]
      exact dvd_zero _
    let cut (W : MvPowerSeries ι A) : MvPowerSeries ι A :=
      fun b ↦ if b.degree < n then coeff b W else 0
    have hcut (W : MvPowerSeries ι A) (b : ι →₀ ℕ) :
        coeff b (cut W) = if b.degree < n then coeff b W else 0 := rfl
    have hcut0 (W : MvPowerSeries ι A) (hW : W.constantCoeff = 0) :
        (cut W).constantCoeff = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hcut, coeff_zero_eq_constantCoeff_apply, hW, ite_self]
    have hdiv : C d ∣ cut U - cut V := by
      rw [C_dvd_iff_dvd_coeff]
      intro b
      rw [map_sub, hcut, hcut]
      split_ifs with hb'
      · simpa only [map_sub] using ih _ hb' b rfl
      · rw [sub_zero]
        exact dvd_zero _
    have ht := scaled_log_diff_integral A hd hq hL hb (hcut0 U hU) (hcut0 V hV) hdiv m
    have he (W : MvPowerSeries ι A) (hW : W.constantCoeff = 0) :
        coeff m (L.subst (W.map A.subtype) - L.subst ((cut W).map A.subtype)) =
          A.subtype (coeff m W) := by
      have ho : (n : ℕ∞) ≤ (W.map A.subtype - (cut W).map A.subtype).order := by
        apply le_order
        intro b hb'
        have hb'' : b.degree < n := by exact_mod_cast hb'
        rw [map_sub, coeff_map, coeff_map, hcut, ite_eq_left hb'', sub_self]
      rw [log_subst_coeff_difference hL₁
        (by rw [constantCoeff_map, hW, map_zero])
        (by rw [constantCoeff_map, hcut0 W hW, map_zero]) ho hn.le,
        map_sub, coeff_map, coeff_map, hcut, hn, ite_eq_right (lt_irrefl _), map_zero, sub_zero]
    have hh : (d : K)⁻¹ * A.subtype (coeff m (U - V)) ∈ A := by
      have h₁ := hD m
      rw [coeff_smul, map_sub] at h₁ ht
      have h₂ := A.sub_mem h₁ ht
      have hu := he U hU
      have hv := he V hV
      rw [map_sub] at hu hv
      rw [map_sub, map_sub]
      convert h₂ using 1
      linear_combination (d : K)⁻¹ * (-hu + hv)
    exact ⟨⟨_, hh⟩, Subtype.ext (by
      change A.subtype (coeff m (U - V)) = (d : K) * ((d : K)⁻¹ * _)
      rw [mul_inv_cancel_left₀ hd])⟩

private theorem localLogHypotheses_idealLog (s : LocalGround g v w) (c : CoherentGenerators g) :
    LocalLogHypotheses s (algebraMap (𝓞 H) R (c.pi v))
      ((idealLog c).map (algebraMap H E)) where
  uniformizer := primeGenerator_uniformizer c s.liesOver
  constantCoeff := by
    rw [PowerSeries.constantCoeff_map, idealLog_constantCoeff, map_zero]
  linear := by rw [PowerSeries.coeff_map, idealLog_linear, map_one]
  bound n := by
    rw [PowerSeries.coeff_map]
    exact idealLog_conjugate_bound c s.liesOver (1 : Gal(H/F)) n
  equation := localEquation_integral s c

private theorem localOperator_linear (s : LocalGround g v w) {d : R} {L : PowerSeries E}
    (h : LocalLogHypotheses s d L) :
    PowerSeries.coeff 1 (localOperator s ⟨d, h.uniformizer⟩ L) = 1 := by
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hD : localOperator s ⟨d, h.uniformizer⟩ L =
      L - (d : E)⁻¹ • PowerSeries.expand v.asIdeal.absNorm hq (L.map s.tau.toRingHom) := rfl
  have hnd : ¬v.asIdeal.absNorm ∣ 1 := fun hdiv ↦ (primeNorm_one_lt v).not_ge
    (Nat.le_of_dvd Nat.one_pos hdiv)
  rw [hD, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd,
    smul_zero, sub_zero, h.linear]

end

section

open MvPowerSeries

private theorem localOperator_add (s : LocalGround g v w) (d : {a : R // Irreducible a})
    {ι : Type*} (P Q : MvPowerSeries ι E) :
    localOperator s d (P + Q) = localOperator s d P + localOperator s d Q := by
  simp only [localOperator, map_add, smul_add]
  abel

private theorem localOperator_smul_fixed (s : LocalGround g v w) (d : {a : R // Irreducible a})
    {ι : Type*} (P : MvPowerSeries ι E) (b : E) (hb : s.tau b = b) :
    localOperator s d (b • P) = b • localOperator s d P := by
  have hb' : s.tau.toRingHom b = b := hb
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have he : expand v.asIdeal.absNorm hq (C b : MvPowerSeries ι E) = C b :=
    expand_C _ hq b
  simp only [localOperator, MvPowerSeries.smul_eq_C_mul, map_mul, map_C, he, hb']
  ring

private theorem localOperator_axis (s : LocalGround g v w) (d : {a : R // Irreducible a})
    {ι : Type*} (L : PowerSeries E) (i : ι) :
    localOperator s d (L.subst (X i : MvPowerSeries ι E)) =
      PowerSeries.subst (X i : MvPowerSeries ι E) (localOperator s d L) := by
  let q := v.asIdeal.absNorm
  have hq : q ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hx := PowerSeries.HasSubst.X (S := E) i
  have he : localOperator s d L = L - (d.val : E)⁻¹ •
      PowerSeries.expand q hq (L.map s.tau.toRingHom) := rfl
  have ht (P : MvPowerSeries ι E) : localOperator s d P = P -
      (d.val : E)⁻¹ • expand q hq (P.map s.tau.toRingHom) := rfl
  rw [he, PowerSeries.subst_sub hx, PowerSeries.subst_smul hx, ht, PowerSeries.map_subst hx,
    map_X, PowerSeries.expand_subst q hq hx, expand_X, PowerSeries.expand_apply,
    PowerSeries.subst_comp_subst_apply (.X_pow hq) hx, PowerSeries.subst_pow hx, PowerSeries.subst_X hx]

private theorem local_scalar_subst_integral (s : LocalGround g v w) {d : R} {L : PowerSeries E}
    (h : LocalLogHypotheses s d L) (b : R) (hb : s.tau (b : E) = b) (n : ℕ) :
    PowerSeries.coeff n
      ((L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst ((b : E) • L)) ∈ R := by
  have hp : (((b : E) • L : PowerSeries E) : MvPowerSeries Unit E).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, h.constantCoeff, smul_zero]
  have he (m : Unit →₀ ℕ) :
      coeff m (localOperator s ⟨d, h.uniformizer⟩ ((b : E) • L)) ∈ R := by
    rw [localOperator_smul_fixed s _ _ _ hb, coeff_smul, ← PowerSeries.coeff_def (n := m ()) rfl]
    exact mul_mem b.property (h.equation _)
  exact inverseLog_integral s h _ hp he (Finsupp.single () n)

private theorem globalSeries_lift {ι : Type*} (P : MvPowerSeries ι H)
    (hP : ∀ w : HeightOneSpectrum (𝓞 H), ∀ m,
      coeff m (P.map (algebraMap H (w.adicCompletion H))) ∈ w.adicCompletionIntegers H) :
    ∃ Q : MvPowerSeries ι (𝓞 H), Q.map (algebraMap (𝓞 H) H) = P := by
  have hf (m : ι →₀ ℕ) : ∃ a, algebraMap (𝓞 H) H a = coeff m P :=
    mem_integers_of_valuation_le_one H _ fun w ↦ by
      have h := hP w m
      rw [coeff_map, mem_adicCompletionIntegers, algebraMap_adicCompletion, Function.comp_apply,
        Algebra.algebraMap_self_apply, valuedAdicCompletion_eq_valuation'] at h
      exact h
  exact ⟨fun m ↦ (hf m).choose, MvPowerSeries.ext fun m ↦ (hf m).choose_spec⟩

private theorem groupSeries_lift (c : CoherentGenerators g) :
    ∃ Q : MvPowerSeries (Fin 2) (𝓞 H), Q.map (algebraMap (𝓞 H) H) = groupSeries c := by
  apply globalSeries_lift
  intro w m
  let v := w.under (𝓞 F)
  let s := (localGround_nonempty g (v := v) (w := w) ⟨rfl⟩).some
  let e := algebraMap H (w.adicCompletion H)
  let L := (idealLog c).map e
  have h := localLogHypotheses_idealLog s c
  let P : MvPowerSeries (Fin 2) (w.adicCompletion H) :=
    L.subst (X (0 : Fin 2)) + L.subst (X (1 : Fin 2))
  have hP : P.constantCoeff = 0 := by
    dsimp only [P]
    rw [map_add, PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X 0),
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X 1),
      h.constantCoeff, map_zero, zero_add]
  have he (b : Fin 2 →₀ ℕ) :
      coeff b (localOperator s ⟨_, h.uniformizer⟩ P) ∈ w.adicCompletionIntegers H := by
    dsimp only [P]
    rw [localOperator_add, localOperator_axis, localOperator_axis, map_add]
    let A := (w.adicCompletionIntegers H).toSubring
    have hl (n : ℕ) : PowerSeries.coeff n (localOperator s ⟨_, h.uniformizer⟩ L) ∈ A :=
      h.equation n
    have hx (i : Fin 2) (k : Fin 2 →₀ ℕ) : coeff k (X i) ∈ A := by
      rw [coeff_X]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    exact A.add_mem (PowerSeries.coeff_subst_mem (.X 0) (hx 0) hl b)
      (PowerSeries.coeff_subst_mem (.X 1) (hx 1) hl b)
  have hp' : constantCoeff ((idealLog c).subst (X 0 : MvPowerSeries (Fin 2) H) +
      (idealLog c).subst (X 1 : MvPowerSeries (Fin 2) H)) = 0 := by
    rw [map_add, PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X 0),
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X 1),
      idealLog_constantCoeff, map_zero, zero_add]
  have hmap : (groupSeries c).map e = (L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst P := by
    rw [groupSeries, PowerSeries.map_subst (.of_constantCoeff_zero hp'), PowerSeries.map_substInvOfIsUnit,
      map_add, PowerSeries.map_subst (.X 0), PowerSeries.map_subst (.X 1), map_X, map_X]
  rw [hmap]
  exact inverseLog_integral s h P hP he m

private theorem scalarSeries_lift (c : CoherentGenerators g) (a : 𝓞 F) :
    ∃ Q : PowerSeries (𝓞 H), Q.map (algebraMap (𝓞 H) H) = scalarSeries c a := by
  suffices hg : ∃ Q : MvPowerSeries Unit (𝓞 H),
      Q.map (algebraMap (𝓞 H) H) = scalarSeries c a by exact hg
  apply globalSeries_lift
  intro w m
  let v := w.under (𝓞 F)
  let s := (localGround_nonempty g (v := v) (w := w) ⟨rfl⟩).some
  let e := algebraMap H (w.adicCompletion H)
  let L := (idealLog c).map e
  let b := algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a)
  have h := localLogHypotheses_idealLog s c
  have hb : (b : w.adicCompletion H) = e (algebraMap (𝓞 F) H a) := by
    have he (x : 𝓞 H) : ((algebraMap (𝓞 H) (w.adicCompletionIntegers H) x :
        w.adicCompletionIntegers H) : w.adicCompletion H) = e (x : H) := rfl
    dsimp only [b]
    rw [he]
    exact congrArg e (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 H) H a).symm
  have hb' : s.tau (b : w.adicCompletion H) = b := by
    rw [hb]
    have ht := s.tau_extends (algebraMap (𝓞 F) H a)
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F H, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply (𝓞 F) F H] at ht
    exact ht
  have hp : ((algebraMap (𝓞 F) H a • idealLog c) : PowerSeries H).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
  have he : PowerSeries.map e (scalarSeries c a) =
      (L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst
        ((b : w.adicCompletion H) • L) := by
    have hm : PowerSeries.map e (scalarSeries c a) =
        PowerSeries.subst (PowerSeries.map e (algebraMap (𝓞 F) H a • idealLog c))
          (((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).map e) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' hp) _
    rw [hm, PowerSeries.map_substInvOfIsUnit, PowerSeries.map_smul_eq_smul_map, hb]
  change coeff m (PowerSeries.map e (scalarSeries c a)) ∈ _
  rw [he, ← PowerSeries.coeff_def (n := m ()) rfl]
  exact local_scalar_subst_integral s h b hb' _

private theorem mvSeries_map_injective {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}
    (f : A →+* B) (hf : Function.Injective f) : Function.Injective (MvPowerSeries.map (σ := ι) f) :=
  fun _ _ h ↦ MvPowerSeries.ext fun m ↦ hf (congrArg (coeff m) h)

private theorem formalGroupHom_lift {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) {G H : FormalGroup A}
    (u : FormalGroupHom (G.map f) (H.map f)) {P : PowerSeries A}
    (hP : P.map f = u.toPowerSeries) :
    ∃ z : FormalGroupHom G H, z.toPowerSeries.map f = u.toPowerSeries := by
  have hzero : P.constantCoeff = 0 :=
    hf (by rw [← PowerSeries.constantCoeff_map, hP, u.zero_constantCoeff, map_zero])
  have hhom : G.homDefect H P = 0 := mvSeries_map_injective f hf
    (by rw [FormalGroup.map_homDefect (F := G) (G := H) hzero f, hP, u.homDefect_toPowerSeries, map_zero])
  exact ⟨FormalGroupHom.ofHomDefectEqZero hzero hhom, by
    rw [FormalGroupHom.ofHomDefectEqZero_toPowerSeries, hP]⟩

private theorem formalModule_lift {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B] (f : A →ₐ[S] B) (hf : Function.Injective f)
    (G : FormalGroup A) (ρ : FormalModule S (G.map f.toRingHom))
    (hρ : ∀ a, ∃ P : PowerSeries A, P.map f.toRingHom = (ρ.act a).toPowerSeries) :
    ∃ μ : FormalModule S G, ∀ a,
      (μ.act a).toPowerSeries.map f.toRingHom = (ρ.act a).toPowerSeries := by
  have hr (a : S) : ∃ z : FormalGroupHom G G,
      z.toPowerSeries.map f.toRingHom = (ρ.act a).toPowerSeries := by
    obtain ⟨_, hP⟩ := hρ a
    exact formalGroupHom_lift f.toRingHom hf (ρ.act a) hP
  choose u hu using hr
  have hm (a : S) : (u a).map f.toRingHom = ρ.act a := by
    apply FormalGroupHom.ext
    rw [FormalGroupHom.map_toPowerSeries, hu]
  let μ : FormalModule S G :=
    { isComm := by
        let := ρ.isComm
        exact FormalGroup.isComm_of_map (f := f.toRingHom) hf
      act := u
      coeff_one_act := fun a ↦ hf (by
        have he := congrArg (PowerSeries.coeff 1) (hu a)
        rw [PowerSeries.coeff_map, ρ.coeff_one_act] at he
        exact he.trans (f.commutes a).symm)
      act_one := by
        apply FormalGroupHom.ext
        apply PowerSeries.map_injective f.toRingHom hf
        rw [hu, ρ.act_one, FormalGroupHom.id_toPowerSeries, FormalGroupHom.id_toPowerSeries,
          PowerSeries.map_X]
      act_mul := fun a b ↦ by
        apply FormalGroupHom.ext
        apply PowerSeries.map_injective f.toRingHom hf
        rw [← FormalGroupHom.map_toPowerSeries, ← FormalGroupHom.map_toPowerSeries,
          FormalGroupHom.map_comp, hm, hm, hm, ρ.act_mul]
      act_add := fun a b ↦ by
        apply mvSeries_map_injective f.toRingHom hf
        have hpair : MvPowerSeries.HasSubst ![(u a).toPowerSeries, (u b).toPowerSeries] :=
          MvPowerSeries.hasSubst_finTwo (u a).hasSubst (u b).hasSubst
        have hp : (fun i : Fin 2 ↦
            MvPowerSeries.map f.toRingHom (![(u a).toPowerSeries, (u b).toPowerSeries] i)) =
            ![(ρ.act a).toPowerSeries, (ρ.act b).toPowerSeries] := by
          funext i
          fin_cases i
          · exact hu a
          · exact hu b
        have hh : MvPowerSeries.map f.toRingHom (u (a + b)).toPowerSeries =
            (ρ.act (a + b)).toPowerSeries := hu (a + b)
        rw [hh, MvPowerSeries.map_subst hpair, hp, ρ.act_add, FormalGroup.map_toPowerSeries] }
  exact ⟨μ, hu⟩

private theorem conjugate_additive_action {S K : Type*} [CommRing S] [Field K] [Algebra S K]
    (φ : FormalCoordinate K) (a : S) :
    (((FormalModule.𝔾ₐ S K).conj (FormalGroup.smulIso φ⁻¹ FormalGroup.𝔾ₐ)).act a).toPowerSeries =
      φ⁻¹.toPowerSeries.subst (algebraMap S K a • φ.toPowerSeries) := by
  rw [FormalModule.conj_act, FormalGroupHom.comp_toPowerSeries, FormalGroupHom.comp_toPowerSeries,
    FormalGroup.smulIso_invHom_toPowerSeries, FormalGroup.smulIso_toHom_toPowerSeries,
    FormalModule.𝔾ₐ_act_toPowerSeries, inv_inv,
    PowerSeries.subst_smul φ.hasSubst, PowerSeries.subst_X φ.hasSubst]

private theorem groupSeries_eq_transport (c : CoherentGenerators g) :
    let φ : FormalCoordinate H := ⟨idealLog c, idealLog_constantCoeff c,
      (idealLog_linear c) ▸ isUnit_one⟩
    (φ⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup H)).toPowerSeries = groupSeries c := by
  intro φ
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := H) i
  have hpair := MvPowerSeries.hasSubst_finTwo (φ.hasSubst_subst (hX 0)) (φ.hasSubst_subst (hX 1))
  rw [FormalGroup.smul_toPowerSeries, inv_inv, FormalGroup.𝔾ₐ_toPowerSeries,
    MvPowerSeries.subst_add hpair, MvPowerSeries.subst_X hpair, MvPowerSeries.subst_X hpair,
    FormalCoordinate.toPowerSeries_inv]
  rfl

end

variable (c) in
/-- Paper: Complete Theorem III.1.2.3.2, p. 236. The group and scalar series descend together to a
one-dimensional commutative formal module over the ring of integers of the class field. -/
theorem globalRelativeFormalModule : Nonempty (IntegralModel c) := by
  let f := IsScalarTower.toAlgHom (𝓞 F) (𝓞 H) H
  have hf : Function.Injective f.toRingHom := RingOfIntegers.coe_injective
  let φ : FormalCoordinate H := ⟨idealLog c, idealLog_constantCoeff c,
    (idealLog_linear c) ▸ isUnit_one⟩
  let G := φ⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup H)
  have hG : G.toPowerSeries = groupSeries c := groupSeries_eq_transport c
  let ρ := (FormalModule.𝔾ₐ (𝓞 F) H).conj (FormalGroup.smulIso φ⁻¹ FormalGroup.𝔾ₐ)
  have hρ (a : 𝓞 F) : (ρ.act a).toPowerSeries = scalarSeries c a := by
    dsimp only [ρ]
    rw [conjugate_additive_action, FormalCoordinate.toPowerSeries_inv]
    rfl
  obtain ⟨Q, hQ⟩ := groupSeries_lift c
  have hQ' : Q.map f.toRingHom = G.toPowerSeries := hQ.trans hG.symm
  let G₀ := FormalGroup.ofMap f.toRingHom hf Q G hQ'
  have he : ∃ τ : FormalModule (𝓞 F) (G₀.map f.toRingHom),
      ∀ a, (τ.act a).toPowerSeries = scalarSeries c a := by
    dsimp only [G₀]
    rw [FormalGroup.map_ofMap]
    exact ⟨ρ, hρ⟩
  obtain ⟨τ, hτ⟩ := he
  obtain ⟨μ, hμ⟩ := formalModule_lift f hf G₀ τ fun a ↦ by
    rw [hτ]
    exact scalarSeries_lift c a
  exact ⟨⟨G₀, μ, by rw [FormalGroup.ofMap_toPowerSeries, hQ], fun a ↦ (hμ a).trans (hτ a)⟩⟩

section

private theorem conjugate_prime_associated (c : CoherentGenerators g) (σ : Gal(H/F)) :
    Associated (algebraMap (𝓞 H) R (c.pi v))
      (algebraMap (𝓞 H) R (RingOfIntegers.mapAlgEquiv σ (c.pi v))) := by
  have hspan := principalizer_span_conj (c := c) (primeIdeal v) σ
  rw [principalizer_prime] at hspan
  have hspan' := hspan.trans (c.generates v).symm
  exact ((Ideal.span_singleton_eq_span_singleton.mp hspan').symm).map (algebraMap (𝓞 H) R)

private theorem isogeny_lift (c : CoherentGenerators g) (I : (Ideal (𝓞 F))⁰) :
    ∃ P : PowerSeries (𝓞 H), P.map (algebraMap (𝓞 H) H) = isogenySeries c I := by
  suffices hg : ∃ P : MvPowerSeries Unit (𝓞 H),
      P.map (algebraMap (𝓞 H) H) = isogenySeries c I by exact hg
  apply globalSeries_lift
  intro w m
  let v := w.under (𝓞 F)
  let s := (localGround_nonempty g (v := v) (w := w) ⟨rfl⟩).some
  let e := algebraMap H (w.adicCompletion H)
  let σ := g.sigma I
  let L := (idealLog c).map e
  let N := ((idealLog c).map σ.toRingHom).map e
  let b := algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v)
  let d := algebraMap (𝓞 H) (w.adicCompletionIntegers H) (RingOfIntegers.mapAlgEquiv σ (c.pi v))
  let a := algebraMap (𝓞 H) (w.adicCompletionIntegers H) (idealPrincipalizer c I)
  let K := w.adicCompletion H
  have h := localLogHypotheses_idealLog s c
  have ha := conjugate_prime_associated (w := w) (v := v) c σ
  have hd : Irreducible d := ha.irreducible h.uniformizer
  obtain ⟨u, hu⟩ := ha
  have hu' : (d : K) = (b : K) * ((u : w.adicCompletionIntegers H) : K) :=
    (congrArg Subtype.val hu).symm
  have hn : LocalLogHypotheses s d N := {
    uniformizer := hd
    constantCoeff := by
      dsimp only [N]
      rw [PowerSeries.constantCoeff_map, twistedLog_zero, map_zero]
    linear := by
      dsimp only [N]
      rw [PowerSeries.coeff_map, idealLog_coeff_one, map_one]
    bound := fun n ↦ by
      change (d : K) ^ normMultiplicity v n * e (σ (PowerSeries.coeff n (idealLog c))) ∈ _
      rw [hu', mul_pow, mul_right_comm]
      exact mul_mem (idealLog_conjugate_bound c s.liesOver σ n) (pow_mem (u.val.property) _)
    equation := fun n ↦ by
      have he : (d : K) = e (σ (c.pi v : H)) := rfl
      rw [twistedLocalEquation s σ c ⟨d, hd⟩ he]
      exact primeToSum_integral s σ n }
  have hmul : s.tau (a : K) * (b : K) = (a : K) * (d : K) := by
    have haI := (idealPrincipalizer_mul c (primeIdeal v) I).symm.trans
      ((congrArg (idealPrincipalizer c) (mul_comm (primeIdeal v) I)).trans
        (idealPrincipalizer_mul c I (primeIdeal v)))
    rw [principalizer_prime] at haI
    have hh := congrArg (algebraMap (𝓞 H) K) haI
    rw [map_mul, map_mul] at hh
    rw [show s.tau (a : K) = e (g.sigma (primeIdeal v) (idealPrincipalizer c I : H)) from
      s.tau_extends _, mul_comm _ (b : K)]
    exact hh
  have hd0 : (d : K) ≠ 0 := fun hz ↦ hd.ne_zero (Subtype.ext hz)
  have hb0 : (b : K) ≠ 0 := fun hz ↦ h.uniformizer.ne_zero (Subtype.ext hz)
  have hratio : (d : K)⁻¹ * s.tau.toRingHom (a : K) = (a : K) * (b : K)⁻¹ := by
    change (d : K)⁻¹ * s.tau (a : K) = _
    field_simp
    exact hmul.trans (mul_comm _ _)
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hOp (z : {x : w.adicCompletionIntegers H // Irreducible x}) (P : PowerSeries K) :
      localOperator s z P = P - (z.val : K)⁻¹ •
        PowerSeries.expand v.asIdeal.absNorm hq (P.map s.tau.toRingHom) := rfl
  have hscale : localOperator s ⟨d, hd⟩ ((a : K) • L) =
      (a : K) • localOperator s ⟨b, h.uniformizer⟩ L := by
    rw [hOp, hOp, PowerSeries.map_smul_eq_smul_map,
      PowerSeries.expand_smul, smul_sub, smul_smul, smul_smul, hratio]
  have hD (m : Unit →₀ ℕ) : MvPowerSeries.coeff m (localOperator s ⟨d, hd⟩ ((a : K) • L)) ∈
      w.adicCompletionIntegers H := by
    rw [hscale, MvPowerSeries.coeff_smul, ← PowerSeries.coeff_def (n := m ()) rfl]
    exact mul_mem a.property (h.equation _)
  have hP : (((a : K) • L : PowerSeries K) : MvPowerSeries Unit K).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, h.constantCoeff, smul_zero]
  have hm : PowerSeries.map e (isogenySeries c I) =
      (N.substInvOfIsUnit (hn.linear ▸ isUnit_one)).subst ((a : K) • L) := by
    rw [isogenySeries]
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero' (isogeny_input_zero (c := c) I)
    have ht : PowerSeries.map e
        ((((idealLog c).map σ.toRingHom).substInvOfIsUnit ((idealLog_coeff_one c σ) ▸ isUnit_one)).subst
          ((idealPrincipalizer c I : H) • idealLog c)) =
        ((((idealLog c).map σ.toRingHom).substInvOfIsUnit ((idealLog_coeff_one c σ) ▸ isUnit_one)).map e).subst
          (PowerSeries.map e ((idealPrincipalizer c I : H) • idealLog c)) :=
      PowerSeries.map_subst hs _
    rw [ht, PowerSeries.map_substInvOfIsUnit, PowerSeries.map_smul_eq_smul_map]
    rfl
  change MvPowerSeries.coeff m (PowerSeries.map e (isogenySeries c I)) ∈ _
  rw [hm]
  exact inverseLog_integral s hn _ hP hD m

private theorem transported_additive_log {K : Type*} [Field K] [Algebra ℚ K]
    (φ : FormalCoordinate K) (hφ : PowerSeries.coeff 1 φ.toPowerSeries = 1) :
    (φ⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup K)).log = φ.toPowerSeries := by
  have hl : φ.linearCoeff = 1 := Units.ext (by rw [FormalCoordinate.val_linearCoeff, hφ]; rfl)
  rw [FormalGroup.log_smul, inv_inv, FormalGroup.log_𝔾ₐ, PowerSeries.subst_X φ.hasSubst,
    map_inv, hl, inv_one, Units.val_one, one_smul]

private theorem integral_ideal_hom (M : IntegralModel c) (I : (Ideal (𝓞 F))⁰) :
    ∃ u : M.action.Hom (M.action.map (RingOfIntegers.mapAlgEquiv (g.sigma I)).toAlgHom),
      u.toPowerSeries.map (algebraMap (𝓞 H) H) = isogenySeries c I := by
  let f := algebraMap (𝓞 H) H
  let σ := g.sigma I
  let σI := (RingOfIntegers.mapAlgEquiv σ).toAlgHom
  let G := M.law.map f
  let G' := (M.law.map (σI : 𝓞 H →+* 𝓞 H)).map f
  let φ : FormalCoordinate H := ⟨idealLog c, idealLog_constantCoeff c,
    (idealLog_linear c) ▸ isUnit_one⟩
  let ψ := FormalCoordinate.map σ.toRingHom φ
  have hG : G = φ⁻¹ • FormalGroup.𝔾ₐ := by
    apply FormalGroup.ext
    dsimp only [G]
    rw [FormalGroup.map_toPowerSeries, M.law_map, groupSeries_eq_transport c]
  have hG' : G' = G.map σ.toRingHom := by
    apply FormalGroup.ext
    dsimp only [G', G]
    simp only [FormalGroup.map_toPowerSeries]
    exact MvPowerSeries.ext fun n ↦ by simp only [MvPowerSeries.coeff_map]; rfl
  have hsource : G.log = idealLog c := by
    rw [hG, transported_additive_log φ (idealLog_linear c)]
  have htarget : G'.log = (idealLog c).map σ.toRingHom := by
    rw [hG', hG, FormalGroup.map_smul, map_inv, FormalGroup.map_𝔾ₐ]
    have hh : ψ.toPowerSeries = (idealLog c).map σ.toRingHom :=
      FormalCoordinate.toPowerSeries_map σ.toRingHom φ
    have hψ : PowerSeries.coeff 1 ψ.toPowerSeries = 1 := hh ▸ idealLog_coeff_one c σ
    exact (transported_additive_log ψ hψ).trans hh
  have hex : G'.exp = ((idealLog c).map σ.toRingHom).substInvOfIsUnit
      ((idealLog_coeff_one c σ) ▸ isUnit_one) := by
    symm
    apply G'.eq_exp_of_subst_log_eq_X (PowerSeries.HasSubst.substInvOfIsUnit _ _)
    rw [htarget, PowerSeries.subst_substInvOfIsUnit_right _ (twistedLog_zero σ)]
  let u := FormalGroupHom.ofCoeffOne G G' ((idealPrincipalizer c I : 𝓞 H) : H)
  have hu : u.toPowerSeries = isogenySeries c I := by
    dsimp only [u]
    rw [FormalGroupHom.ofCoeffOne_toPowerSeries, hsource, hex, isogenySeries]
  obtain ⟨P, hP⟩ := isogeny_lift c I
  obtain ⟨z, hz⟩ := formalGroupHom_lift f RingOfIntegers.coe_injective u (hP.trans hu.symm)
  refine ⟨{ toFormalGroupHom := z, comp_act := ?_ }, hz.trans hu⟩
  intro a
  have hinj : Function.Injective (fun z : FormalGroupHom M.law (M.law.map (σI : 𝓞 H →+* 𝓞 H)) ↦ z.map f) :=
    fun y z h ↦ FormalGroupHom.ext (PowerSeries.map_injective f RingOfIntegers.coe_injective (by
      simpa only [FormalGroupHom.map_toPowerSeries] using congrArg FormalGroupHom.toPowerSeries h))
  change z.comp (M.action.act a) = ((M.action.map σI).act a).comp z
  apply hinj
  dsimp only
  simp only [FormalGroupHom.map_comp]
  apply FormalGroupHom.coeff_one_injective
  simp only [FormalGroupHom.coeff_one_comp, FormalGroupHom.map_toPowerSeries,
    PowerSeries.coeff_map, FormalModule.coeff_one_act]
  exact mul_comm _ _

end

end Completion

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. The ideal series descends to an integral homomorphism of
formal modules with target conjugated by the ideal's Artin automorphism. -/
theorem IntegralModel.exists_idealHom (I : (Ideal (𝓞 F))⁰) :
    ∃ f : M.action.Hom (M.action.map (RingOfIntegers.mapAlgEquiv (g.sigma I)).toAlgHom),
      f.toPowerSeries.map (algebraMap (𝓞 H) H) = isogenySeries c I :=
  integral_ideal_hom M I

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. The integral ideal homomorphism in the chosen parameter. -/
@[expose] def IntegralModel.idealHom (I : (Ideal (𝓞 F))⁰) :
    M.action.Hom (M.action.map (RingOfIntegers.mapAlgEquiv (g.sigma I)).toAlgHom) :=
  (M.exists_idealHom I).choose

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. The generic fibre of the integral ideal homomorphism is (ADIII 1.3.1). -/
theorem IntegralModel.idealHom_map (I : (Ideal (𝓞 F))⁰) :
    (M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) H) = isogenySeries c I :=
  (M.exists_idealHom I).choose_spec

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. Composition over the integers along the Artin-twisted
target gives the homomorphism for the product. Interchanging I and J gives the other path. -/
theorem IntegralModel.idealHom_mul (I J : (Ideal (𝓞 F))⁰) :
    (M.idealHom (I * J)).toPowerSeries =
      ((M.idealHom J).toPowerSeries.map (RingOfIntegers.mapAlgEquiv (g.sigma I)).toRingHom).subst
        (M.idealHom I).toPowerSeries := by
  apply PowerSeries.map_injective _ (RingOfIntegers.coe_injective (K := H))
  have hm (P : PowerSeries (𝓞 H)) :
      PowerSeries.map (algebraMap (𝓞 H) H) (P.subst (M.idealHom I).toPowerSeries) =
      (P.map (algebraMap (𝓞 H) H)).subst
        ((M.idealHom I).toPowerSeries.map (algebraMap (𝓞 H) H)) :=
    PowerSeries.map_subst (.of_constantCoeff_zero' (M.idealHom I).zero_constantCoeff) _
  rw [M.idealHom_map, hm, integers_map_commute, M.idealHom_map, M.idealHom_map, isogeny_mul]

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. The linear term of the prime map is the chosen generator. -/
theorem IntegralModel.primeHom_linear (v : HeightOneSpectrum (𝓞 F)) :
    PowerSeries.coeff 1 (M.idealHom (primeIdeal v)).toPowerSeries = c.pi v := by
  apply RingOfIntegers.coe_injective (K := H)
  have h := congrArg (PowerSeries.coeff 1) (isogeny_log (c := c) (primeIdeal v))
  rw [PowerSeries.coeff_one_subst (isogeny_constantCoeff (c := c) _),
    idealLog_coeff_one, map_one, one_mul, PowerSeries.coeff_smul,
    idealLog_linear, smul_eq_mul, mul_one, principalizer_prime] at h
  rw [← PowerSeries.coeff_map (algebraMap (𝓞 H) H), M.idealHom_map]
  exact h

section Completion

open HeightOneSpectrum

variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "E" => w.adicCompletion H
local notation "R" => w.adicCompletionIntegers H
local notation "O" => v.adicCompletionIntegers F

variable (s : LocalGround g v w)

section

private theorem log_scalar_subst {K : Type*} [Field K] {L : PowerSeries K}
    (h0 : L.constantCoeff = 0) (h1 : IsUnit (PowerSeries.coeff 1 L)) (b : K) :
    L.subst ((L.substInvOfIsUnit h1).subst (b • L)) = b • L := by
  have hb : (b • L).constantCoeff = 0 := by
    rw [PowerSeries.constantCoeff_smul, h0, smul_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hb
  rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit _ _) hs,
    PowerSeries.subst_substInvOfIsUnit_right _ h0, PowerSeries.subst_X hs]

private theorem series_commute_by_log {K : Type*} [Field K] {L N P U V : PowerSeries K}
    (hN : N.constantCoeff = 0) (hN₁ : IsUnit (PowerSeries.coeff 1 N))
    (hP : PowerSeries.HasSubst P) (hU : PowerSeries.HasSubst U) (hV : PowerSeries.HasSubst V)
    {b t : K} (hp : N.subst P = b • L) (hu : L.subst U = t • L) (hv : N.subst V = t • N) :
    P.subst U = V.subst P := by
  refine log_subst_injective hN hN₁
    (by simpa only [PowerSeries.coe_substAlgHom hU] using hP.comp hU)
    (by simpa only [PowerSeries.coe_substAlgHom hP] using hV.comp hP) ?_
  rw [← PowerSeries.subst_comp_subst_apply hP hU, ← PowerSeries.subst_comp_subst_apply hV hP,
    hp, hv, PowerSeries.subst_smul hU, PowerSeries.subst_smul hP, hu, hp, smul_smul, smul_smul]
  rw [mul_comm b t]

private theorem LocalGround.tau_fix_base (s : LocalGround g v w) (a : O) :
    s.tau (s.intMap a : E) = s.intMap a := by
  have hd := v.denseRange_algebraMap_adicCompletionIntegers (K := F)
  have hc := continuous_subtypeVal.comp s.intMap_continuous
  refine congrFun (hd.equalizer (s.tau_continuous.comp hc) hc ?_) a
  funext a
  simp only [Function.comp_apply, s.intMap_extends]
  change s.tau (algebraMap (𝓞 H) E (algebraMap (𝓞 F) (𝓞 H) a)) = _
  have hf : algebraMap (𝓞 H) E (algebraMap (𝓞 F) (𝓞 H) a) =
      algebraMap H E (algebraMap F H (algebraMap (𝓞 F) F a)) := rfl
  rw [hf, s.tau_extends, AlgEquiv.commutes]
  rfl

private theorem completed_prime_log (M : IntegralModel c) (s : LocalGround g v w) :
    let f := (w.adicCompletionIntegers H).subtype
    let L := (idealLog c).map (algebraMap H E)
    let P := (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) R)
    (L.map s.tau.toRingHom).subst (P.map f) = (algebraMap (𝓞 H) E (c.pi v)) • L := by
  dsimp only
  let e := algebraMap H E
  have htwist : ((idealLog c).map (g.sigma (primeIdeal v)).toRingHom).map e =
      ((idealLog c).map e).map s.tau.toRingHom := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_map]
    exact (s.tau_extends _).symm
  have hP : ((M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) R)).map
      (w.adicCompletionIntegers H).subtype = (isogenySeries c (primeIdeal v)).map e := by
    rw [← M.idealHom_map]
    exact PowerSeries.ext fun n ↦ by simp only [PowerSeries.coeff_map]; rfl
  rw [hP, ← htwist]
  calc
    _ = PowerSeries.map e (((idealLog c).map (g.sigma (primeIdeal v)).toRingHom).subst
          (isogenySeries c (primeIdeal v))) :=
      (PowerSeries.map_subst (.of_constantCoeff_zero' (isogeny_constantCoeff (c := c) _)) _).symm
    _ = _ := by
      rw [isogeny_log, principalizer_prime, PowerSeries.map_smul_eq_smul_map]
      rfl

end

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. On the completed law the scalar action extends to the
integers of the base completion. The prime isogeny intertwines this action with its
Frobenius conjugate. Together with its linear term and reduction this gives the relative
Lubin–Tate Frobenius in the chosen parameter. -/
theorem IntegralModel.localFormalModule :
    letI := s.intMap.toAlgebra
    ∃ ρ : FormalModule O (M.law.map (algebraMap (𝓞 H) R)),
      (∀ a : 𝓞 F, (ρ.act (algebraMap (𝓞 F) O a)).toPowerSeries =
        (M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) R)) ∧
      (∀ a : O,
        let φ := (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) R)
        φ.subst (ρ.act a).toPowerSeries = ((ρ.act a).toPowerSeries.map s.tauInt.toRingHom).subst φ) := by
  let := s.intMap.toAlgebra
  let f := (w.adicCompletionIntegers H).subtype
  let : Algebra O E := (f.comp s.intMap).toAlgebra
  let k : R →ₐ[O] E := { toRingHom := f, commutes' := fun _ ↦ rfl }
  have hk : Function.Injective k.toRingHom := Subtype.val_injective
  let e := algebraMap H E
  let φ : FormalCoordinate H := ⟨idealLog c, idealLog_constantCoeff c,
    (idealLog_linear c) ▸ isUnit_one⟩
  let ψ := FormalCoordinate.map e φ
  let L := (idealLog c).map e
  let G := M.law.map (algebraMap (𝓞 H) R)
  have h := localLogHypotheses_idealLog s c
  have hG : G.map k.toRingHom = ψ⁻¹ • (FormalGroup.𝔾ₐ : FormalGroup E) := by
    rw [← map_inv, ← FormalGroup.map_𝔾ₐ e, ← FormalGroup.map_smul]
    apply FormalGroup.ext
    dsimp only [G]
    rw [FormalGroup.map_toPowerSeries, FormalGroup.map_toPowerSeries,
      FormalGroup.map_toPowerSeries, groupSeries_eq_transport c, ← M.law_map]
    exact MvPowerSeries.ext fun m ↦ by simp only [MvPowerSeries.coeff_map]; rfl
  let τ := (FormalModule.𝔾ₐ O E).conj (FormalGroup.smulIso ψ⁻¹ FormalGroup.𝔾ₐ)
  have hτ (a : O) : (τ.act a).toPowerSeries =
      (L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst ((s.intMap a : E) • L) := by
    dsimp only [τ]
    rw [conjugate_additive_action, FormalCoordinate.toPowerSeries_inv]
    have hψ : ψ.toPowerSeries = L := FormalCoordinate.toPowerSeries_map e φ
    rw [PowerSeries.substInvOfIsUnit_congr hψ _ (h.linear ▸ isUnit_one), hψ]
    rfl
  have he : ∃ τ' : FormalModule O (G.map k.toRingHom), ∀ a,
      (τ'.act a).toPowerSeries =
        (L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst ((s.intMap a : E) • L) := by
    rw [hG]
    exact ⟨τ, hτ⟩
  obtain ⟨τ', hτ'⟩ := he
  have hLift (a : O) : ∃ P : PowerSeries R, P.map k.toRingHom = (τ'.act a).toPowerSeries := by
    let A := (w.adicCompletionIntegers H).toSubring
    have hint (m : Unit →₀ ℕ) : MvPowerSeries.coeff m (τ'.act a).toPowerSeries ∈ A := by
      rw [← PowerSeries.coeff_def (n := m ()) rfl, hτ']
      exact local_scalar_subst_integral s h (s.intMap a) (s.tau_fix_base a) _
    exact ⟨_, MvPowerSeries.map_toSubring (τ'.act a).toPowerSeries A hint⟩
  obtain ⟨ρ, hρ⟩ := formalModule_lift k hk G τ' hLift
  have hρ' (a : O) : ((ρ.act a).toPowerSeries.map f) =
      (L.substInvOfIsUnit (h.linear ▸ isUnit_one)).subst ((s.intMap a : E) • L) :=
    (hρ a).trans (hτ' a)
  refine ⟨ρ, ?_, ?_⟩
  · intro a
    apply PowerSeries.map_injective f hk
    rw [hρ']
    have ha : (((M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) R)).map f) =
        (scalarSeries c a).map e := by
      rw [← M.action_map]
      exact PowerSeries.ext fun n ↦ by simp only [PowerSeries.coeff_map]; rfl
    rw [ha, scalarSeries]
    have hP : ((algebraMap (𝓞 F) H a • idealLog c) : PowerSeries H).constantCoeff = 0 := by
      rw [PowerSeries.constantCoeff_smul, idealLog_constantCoeff, smul_zero]
    have hm : PowerSeries.map e
        (((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).subst
          (algebraMap (𝓞 F) H a • idealLog c)) =
        PowerSeries.subst (PowerSeries.map e (algebraMap (𝓞 F) H a • idealLog c))
          (((idealLog c).substInvOfIsUnit ((idealLog_linear c) ▸ isUnit_one)).map e) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' hP) _
    rw [hm, PowerSeries.map_substInvOfIsUnit, PowerSeries.map_smul_eq_smul_map, s.intMap_extends]
    rfl
  · intro a
    let P := (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) R)
    let U := (ρ.act a).toPowerSeries
    let V := U.map s.tauInt.toRingHom
    have hP : P.constantCoeff = 0 := by
      dsimp only [P]
      rw [PowerSeries.constantCoeff_map, (M.idealHom _).zero_constantCoeff, map_zero]
    have hU : U.constantCoeff = 0 := (ρ.act a).zero_constantCoeff
    have hV : V.constantCoeff = 0 := by
      dsimp only [V]
      rw [PowerSeries.constantCoeff_map, hU, map_zero]
    have hm (S T : PowerSeries R) (hT : T.constantCoeff = 0) :
        PowerSeries.map f (S.subst T) = (S.map f).subst (T.map f) :=
      PowerSeries.map_subst (.of_constantCoeff_zero' hT) _
    have hv' : V.map f = (U.map f).map s.tau.toRingHom :=
      PowerSeries.ext fun n ↦ by simp only [V, PowerSeries.coeff_map]; exact s.tauInt_coe _
    have hu' : L.subst (U.map f) = (s.intMap a : E) • L := by
      rw [show U.map f = _ from hρ' a, log_scalar_subst h.constantCoeff]
    have hv'' : (L.map s.tau.toRingHom).subst (V.map f) =
        (s.intMap a : E) • L.map s.tau.toRingHom := by
      rw [hv']
      calc
        _ = PowerSeries.map s.tau.toRingHom (L.subst (U.map f)) :=
          (PowerSeries.map_subst (.of_constantCoeff_zero' (by rw
            [PowerSeries.constantCoeff_map, hU, map_zero])) _).symm
        _ = _ := by
          rw [hu', PowerSeries.map_smul_eq_smul_map]
          exact congrArg (· • L.map s.tau.toRingHom) (s.tau_fix_base a)
    have hLτ0 : (L.map s.tau.toRingHom).constantCoeff = 0 := by
      rw [PowerSeries.constantCoeff_map, h.constantCoeff, map_zero]
    have hLτ1 : PowerSeries.coeff 1 (L.map s.tau.toRingHom) = 1 := by
      rw [PowerSeries.coeff_map, h.linear, map_one]
    change P.subst U = V.subst P
    apply PowerSeries.map_injective f hk
    rw [hm _ _ hU, hm _ _ hP]
    have hz (S : PowerSeries R) (hS : S.constantCoeff = 0) :
        PowerSeries.HasSubst (S.map f) := .of_constantCoeff_zero' (by
          rw [PowerSeries.constantCoeff_map, hS, map_zero])
    exact series_commute_by_log hLτ0 (hLτ1 ▸ isUnit_one) (hz P hP) (hz U hU) (hz V hV)
      (completed_prime_log M s) hu' hv''

/-- Paper: Complete Theorem III.1.2.3.2, p. 236. At each prime of B above v the relative prime isogeny
reduces to the power of T indexed by the base residue cardinality. -/
theorem IntegralModel.primeHom_reduction (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) :
    (M.idealHom (primeIdeal v)).toPowerSeries.map (Ideal.Quotient.mk w.asIdeal) =
      PowerSeries.X ^ v.asIdeal.absNorm := by
  let s := (localGround_nonempty g hw).some
  let L := (idealLog c).map (algebraMap H (w.adicCompletion H))
  let Lτ := L.map s.tau.toRingHom
  let d := algebraMap (𝓞 H) (w.adicCompletionIntegers H) (c.pi v)
  let A := (w.adicCompletionIntegers H).toSubring
  let f := (w.adicCompletionIntegers H).subtype
  let U := (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) (w.adicCompletionIntegers H))
  let V := (@PowerSeries.X (w.adicCompletionIntegers H) _) ^ v.asIdeal.absNorm
  have h := localLogHypotheses_idealLog s c
  have hdi : Irreducible d := h.uniformizer
  have hd : (d : (w.adicCompletion H)) ≠ 0 := fun he ↦ h.uniformizer.ne_zero (Subtype.ext he)
  have hU : U.constantCoeff = 0 := by
    dsimp only [U]
    rw [PowerSeries.constantCoeff_map, (M.idealHom _).zero_constantCoeff, map_zero]
  have hq : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have hV : V.constantCoeff = 0 := by
    dsimp only [V]
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hq]
  have hLτ0 : Lτ.constantCoeff = 0 := by
    dsimp only [Lτ]
    rw [PowerSeries.constantCoeff_map, h.constantCoeff, map_zero]
  have hLτ1 : PowerSeries.coeff 1 Lτ = 1 := by
    dsimp only [Lτ]
    rw [PowerSeries.coeff_map, h.linear, map_one]
  have hlog : Lτ.subst (PowerSeries.map f U) = (d : w.adicCompletion H) • L :=
    completed_prime_log M s
  have hD : ∀ m, MvPowerSeries.coeff m ((d : (w.adicCompletion H))⁻¹ •
      (Lτ.subst (U.map A.subtype) - Lτ.subst (V.map A.subtype))) ∈ A := by
    have hVg : PowerSeries.map A.subtype V = PowerSeries.X ^ v.asIdeal.absNorm := by
      dsimp only [V]
      rw [map_pow, PowerSeries.map_X]
    have hE : (d : (w.adicCompletion H))⁻¹ • (Lτ.subst (U.map A.subtype) - Lτ.subst (V.map A.subtype)) =
        localOperator s ⟨d, h.uniformizer⟩ L := by
      rw [hVg, show Lτ.subst (U.map A.subtype) = (d : (w.adicCompletion H)) • L from hlog,
        ← PowerSeries.expand_apply _ hq, smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul]
      rfl
    intro m
    rw [hE, ← PowerSeries.coeff_def (n := m ()) rfl]
    exact h.equation _
  have hdiv := log_diff_reflects_congruence A hd (norm_mem_uniformizer s h.uniformizer)
    hLτ0 hLτ1 (twisted_log_bound s h) hU hV hD
  rw [MvPowerSeries.C_dvd_iff_dvd_coeff] at hdiv
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, ← PowerSeries.map_X (Ideal.Quotient.mk w.asIdeal),
    ← map_pow, PowerSeries.coeff_map, Ideal.Quotient.eq]
  have hn := hdiv (Finsupp.single () n)
  rw [map_sub, ← PowerSeries.coeff_def Finsupp.single_eq_same, ← Ideal.mem_span_singleton] at hn
  change PowerSeries.coeff n U - PowerSeries.coeff n V ∈
    (Ideal.span ({d} : Set (w.adicCompletionIntegers H))) at hn
  rw [span_irreducible_eq_maximal _ hdi] at hn
  have hmem : (algebraMap (𝓞 H) (w.adicCompletionIntegers H)
      (PowerSeries.coeff n (M.idealHom (primeIdeal v)).toPowerSeries -
        PowerSeries.coeff n (PowerSeries.X ^ v.asIdeal.absNorm))) ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) := by
    dsimp only [U, V] at hn
    rw [PowerSeries.coeff_map, ← PowerSeries.map_X (algebraMap (𝓞 H) (w.adicCompletionIntegers H)), ← map_pow,
      PowerSeries.coeff_map, ← map_sub] at hn
    exact hn
  exact (w.isUnit_algebraMap_adicCompletionIntegers_iff _).not.mp
    ((IsLocalRing.mem_maximalIdeal _).mp hmem) |> Classical.not_not.mp

/-- Paper: ADIII Example 1.2.1 and Lemmas 1.11–1.12, p. 5. At the rational prime 2 the positive
generators give an integral model and a nonconstant local logarithm satisfying all inverse
lemma hypotheses. The prime isogeny is 2T − T², the transformed logarithm has linear
coefficient one, and the two distinct integral inputs T and −T agree modulo the uniformizer. -/
theorem rationalLocalExample :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (v : HeightOneSpectrum (𝓞 ℚ))
      (s : LocalGround g v v) (M : IntegralModel c), (∀ u, c.pi u = (u.asIdeal.absNorm : 𝓞 ℚ)) ∧
      v.asIdeal.absNorm = 2 ∧
      (M.idealHom (primeIdeal v)).toPowerSeries =
        2 * PowerSeries.X - PowerSeries.X ^ 2 ∧
      let L := (idealLog c).map (algebraMap ℚ (v.adicCompletion ℚ))
      let d := algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (c.pi v)
      let T : PowerSeries (v.adicCompletionIntegers ℚ) := PowerSeries.X
      ∃ h : LocalLogHypotheses s d L,
        PowerSeries.coeff 1 (localOperator s ⟨d, h.uniformizer⟩ L) = 1 ∧
        T ≠ -T ∧ T.map (Ideal.Quotient.mk (Ideal.span {d})) =
          (-T).map (Ideal.Quotient.mk (Ideal.span {d})) := by
  obtain ⟨g, c, hpi, _, _, _, _, hgroup⟩ := rationalExample
  let p : Ideal (𝓞 ℚ) := Ideal.span {2}
  have hp : p.absNorm = 2 := by
    change (Ideal.span {((2 : ℕ) : 𝓞 ℚ)}).absNorm = 2
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hpprime : p.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hp ▸ Nat.prime_two)
  have hpne : p ≠ ⊥ := fun h ↦ (by decide : (0 : ℕ) ≠ 2) (by rwa [h, Ideal.absNorm_bot] at hp)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨p, hpprime, hpne⟩
  have hv : v.asIdeal.absNorm = 2 := hp
  have hπ : c.pi v = 2 := by rw [hpi, hv, Nat.cast_ofNat]
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  let s := (localGround_nonempty g hw).some
  let M := (globalRelativeFormalModule c).some
  have hσ : g.sigma (primeIdeal v) = 1 := by
    apply AlgEquiv.ext
    intro a
    have he := (g.sigma (primeIdeal v)).commutes a
    simpa only [Algebra.algebraMap_self_apply, AlgEquiv.one_apply] using he
  have htwist : (idealLog c).map (g.sigma (primeIdeal v)).toRingHom = idealLog c := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, hσ]
    rfl
  have hisog : isogenySeries c (primeIdeal v) = scalarSeries c 2 := by
    have hl : ((idealPrincipalizer c (primeIdeal v) : 𝓞 ℚ) : ℚ) =
        algebraMap (𝓞 ℚ) ℚ 2 := by rw [principalizer_prime, hπ]
    rw [isogenySeries, scalarSeries]
    dsimp only
    rw [hl]
    congr 1
    exact PowerSeries.substInvOfIsUnit_congr htwist _ _
  have hphi : (M.idealHom (primeIdeal v)).toPowerSeries =
      2 * PowerSeries.X - PowerSeries.X ^ 2 := by
    have htwo : (1 : 𝓞 ℚ) + 1 = 2 := one_add_one_eq_two
    apply PowerSeries.map_injective _ RingOfIntegers.coe_injective
    rw [M.idealHom_map, hisog, ← M.action_map, ← htwo, M.action.act_add,
      M.action.act_one, FormalGroupHom.id_toPowerSeries, map_sub, map_mul, map_pow,
      PowerSeries.map_X, map_ofNat]
    have hf : MvPowerSeries.HasSubst (![PowerSeries.X, PowerSeries.X] :
        Fin 2 → PowerSeries (𝓞 ℚ)) :=
      MvPowerSeries.hasSubst_finTwo PowerSeries.HasSubst.X' PowerSeries.HasSubst.X'
    have hm : PowerSeries.map (algebraMap (𝓞 ℚ) ℚ)
        (M.law.toPowerSeries.subst ![PowerSeries.X, PowerSeries.X]) =
        (M.law.toPowerSeries.map (algebraMap (𝓞 ℚ) ℚ)).subst
          ![PowerSeries.X, PowerSeries.X] := by
      rw [show PowerSeries.map (algebraMap (𝓞 ℚ) ℚ)
        (M.law.toPowerSeries.subst ![PowerSeries.X, PowerSeries.X]) =
        MvPowerSeries.map (algebraMap (𝓞 ℚ) ℚ)
          (M.law.toPowerSeries.subst ![PowerSeries.X, PowerSeries.X]) from rfl,
        MvPowerSeries.map_subst hf]
      congr 1
      funext j
      fin_cases j <;> exact PowerSeries.map_X _
    rw [hm, M.law_map, hgroup]
    have hf' : MvPowerSeries.HasSubst (![PowerSeries.X, PowerSeries.X] :
        Fin 2 → PowerSeries ℚ) :=
      MvPowerSeries.hasSubst_finTwo PowerSeries.HasSubst.X' PowerSeries.HasSubst.X'
    rw [MvPowerSeries.subst_sub hf', MvPowerSeries.subst_add hf', MvPowerSeries.subst_mul hf',
      MvPowerSeries.subst_X hf', MvPowerSeries.subst_X hf']
    change PowerSeries.X + PowerSeries.X - PowerSeries.X * PowerSeries.X = _
    rw [← pow_two, two_mul]
  let h := localLogHypotheses_idealLog s c
  refine ⟨g, c, v, s, M, hpi, hv, hphi, h, localOperator_linear s h, ?_, ?_⟩
  · intro he
    have hh := congrArg (PowerSeries.coeff 1) he
    simp only [PowerSeries.coeff_one_X, map_neg] at hh
    exact (show (2 : v.adicCompletionIntegers ℚ) ≠ 0 from two_ne_zero)
      (calc
        (2 : v.adicCompletionIntegers ℚ) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := congrArg (fun x : v.adicCompletionIntegers ℚ ↦ 1 + x) hh
        _ = 0 := add_neg_cancel _)
  · let d := algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (c.pi v)
    let f := Ideal.Quotient.mk (Ideal.span {d})
    have hd : f (2 : v.adicCompletionIntegers ℚ) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have he : d = 2 := by dsimp only [d]; rw [hπ, map_ofNat]
      exact he ▸ Ideal.mem_span_singleton_self d
    have h2 := congrArg (@PowerSeries.C (v.adicCompletionIntegers ℚ ⧸ Ideal.span {d}) _) hd
    rw [map_zero, map_ofNat, map_ofNat] at h2
    rw [PowerSeries.map_X, map_neg, PowerSeries.map_X, eq_neg_iff_add_eq_zero, ← two_mul,
      h2, zero_mul]

end Completion

end Masullo.ADIII
