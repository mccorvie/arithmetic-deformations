module

public import Masullo.PartIII.Chapter2.IdealAction.RayClassAction
public import Mathlib.NumberTheory.NumberField.AdeleRing
import Masullo.PartIII.Chapter2.IdealAction.IdelicFormula_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §6.3, pp. 23–25. The idelic ray subgroup U(I, S) and the ideal 𝔡(x, a) of an
idèle (Definition 6.11, (6.3.1)–(6.3.3)), the idelic kernel (Lemma 6.12, (6.3.4)), the
contribution of one place (Lemma 6.13, (6.3.5)), the product on principal idèles
(Lemma 6.14, (6.3.6)), and Example 6.3.1 (TeX lines 2114–2276). §§6.1–6.2 are in Sec6a and
Sec6b.

The idèle group 𝔸_F^× is Mathlib's `NumberField.IdeleGroup (𝓞 F) F`, the units of the adèle
ring with the units topology, and j_v is `IdeleGroup.ofAdicCompletion` or
`IdeleGroup.ofCompletion`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors


section IdelicLevel

variable {F : Type*} [Field F] [NumberField F]

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.2), p. 266. The normalized additive valuation v(y) ∈ ℤ of
y ∈ F_v, with v(π_v) = 1. Mathlib's valuation on F_v is multiplicative with value exp(−1) at
a uniformizer, whence the sign. The value at y = 0 is a totalization; the paper only
evaluates v on F_v^×. -/
@[expose] def adicOrd (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) : ℤ :=
  -WithZero.log (Valued.v y)

section AdicOrdHelpers

/-- `adicOrd` is additive on nonzero elements. -/
private theorem sec6_adicOrd_mul (v : HeightOneSpectrum (𝓞 F)) {x y : v.adicCompletion F}
    (hx : x ≠ 0) (hy : y ≠ 0) : adicOrd v (x * y) = adicOrd v x + adicOrd v y := by
  rw [adicOrd, adicOrd, adicOrd, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hy), neg_add]

/-- `adicOrd` changes sign under inversion. -/
private theorem sec6_adicOrd_inv (v : HeightOneSpectrum (𝓞 F)) {x : v.adicCompletion F}
    (hx : x ≠ 0) : adicOrd v x⁻¹ = -adicOrd v x := by
  have h := sec6_adicOrd_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, adicOrd, map_one, WithZero.log_one, neg_zero] at h
  omega

/-- On a nonzero integer, `adicOrd` is the exponent of `v` in the principal ideal. -/
private theorem sec6_adicOrd_int (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    adicOrd v (algebraMap F (v.adicCompletion F) (r : F)) =
      FractionalIdeal.count F v ((Ideal.span {r} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) v (r : F)
  rw [adicOrd]
  erw [h]
  rw [show ((r : F)) = algebraMap (𝓞 F) F r from rfl, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ hr, WithZero.log_exp, neg_neg,
    FractionalIdeal.count_coeIdeal]
  simpa using hr

end AdicOrdHelpers

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.2), p. 266. Sanity check of the normalization: on F^× the
valuation is the exponent of 𝔭_v in the principal ideal (a). -/
theorem adicOrd_algebraMap (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    adicOrd v (algebraMap F (v.adicCompletion F) a) =
      FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F a : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨n, d, hd, ha⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at ha
    exact a.ne_zero ha.symm
  have hne : ∀ r : 𝓞 F, r ≠ 0 → algebraMap F (v.adicCompletion F) (r : F) ≠ 0 := fun r hr ↦
    (map_ne_zero _).mpr (by exact_mod_cast hr)
  rw [coe_toPrincipalIdeal, ← ha, map_div₀, div_eq_mul_inv, sec6_adicOrd_mul v (hne n hn0)
    (inv_ne_zero (hne d hd0)), sec6_adicOrd_inv v (hne d hd0), sec6_adicOrd_int v hn0,
    sec6_adicOrd_int v hd0, div_eq_mul_inv, map_mul,
    ← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_mul, FractionalIdeal.count_inv,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
  all_goals simp [hn0, hd0]

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.1), p. 266. Membership of y ∈ F_v in the local factor
1 + 𝔭_v^{m_v} 𝒪_{F_v} at v ∣ I. -/
@[expose] def IsLevelPrincipalUnit (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) : Prop :=
  ∃ z : v.adicCompletionIntegers F, (z : v.adicCompletion F) = y ∧ z - 1 ∈ localLevelIdeal I v

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.1), p. 266. The real component x_τ ∈ ℝ of an idèle at a
real place τ, via the extension of the real embedding of τ to the completion. -/
@[expose] def idelicRealPart (τ : {τ : InfinitePlace F // τ.IsReal}) (x : IdeleGroup (𝓞 F) F) :
    ℝ :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal τ.property (x.val.1 τ.val)

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.1), p. 266. The local conditions defining U(I, S):
x_v ∈ 1 + 𝔭_v^{m_v}𝒪_{F_v} for v ∣ I, x_v ∈ 𝒪_{F_v}^× for finite v ∤ I, x_τ > 0 for τ ∈ S,
and no condition at the other archimedean places. -/
@[expose] def IsIdelicRayUnit (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (x : IdeleGroup (𝓞 F) F) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val → IsLevelPrincipalUnit I v (x.val.2 v)) ∧
  (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ I.val → Valued.v (x.val.2 v) = 1) ∧
  ∀ τ ∈ S, 0 < idelicRealPart τ x

section RayUnitHelpers

private theorem sec6_localLevelIdeal_eq (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    localLevelIdeal I v =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ multiplicity v.asIdeal I.val :=
  (Ideal.map_pow _ _ _).trans (by rw [HeightOneSpectrum.map_asIdeal_adicCompletionIntegers])

private theorem sec6_isLevelPrincipalUnit_iff (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) :
    IsLevelPrincipalUnit I v y ↔
      Valued.v (y - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ)) := by
  constructor
  · rintro ⟨z, rfl, hz⟩
    rw [sec6_localLevelIdeal_eq, HeightOneSpectrum.mem_maximalIdeal_pow_iff] at hz
    simpa using hz
  · intro h
    have hle : WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ)) ≤ 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    have hy : y ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      calc Valued.v y = Valued.v ((y - 1) + 1) := by rw [sub_add_cancel]
        _ ≤ max (Valued.v (y - 1)) (Valued.v (1 : v.adicCompletion F)) := Valuation.map_add _ _ _
        _ ≤ 1 := max_le (h.trans hle) (by rw [map_one])
    refine ⟨⟨y, hy⟩, rfl, ?_⟩
    rw [sec6_localLevelIdeal_eq, HeightOneSpectrum.mem_maximalIdeal_pow_iff]
    simpa using h

private theorem sec6_one_le_multiplicity (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val) :
    1 ≤ multiplicity v.asIdeal I.val :=
  (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (nonZeroDivisors.ne_zero I.property)).le_multiplicity_of_pow_dvd (by rwa [pow_one])

private theorem sec6_valued_eq_one (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    {y : v.adicCompletion F} (h : IsLevelPrincipalUnit I v y) : Valued.v y = 1 := by
  rw [sec6_isLevelPrincipalUnit_iff] at h
  have hlt : Valued.v (y - 1) < Valued.v (1 : v.adicCompletion F) := by
    rw [map_one]
    refine h.trans_lt ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := sec6_one_le_multiplicity I v hv
    omega
  rw [← sub_add_cancel y 1, Valuation.map_add_eq_of_lt_right _ hlt, map_one]

private theorem sec6_levelUnit_one (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    IsLevelPrincipalUnit I v 1 :=
  ⟨1, rfl, by rw [sub_self]; exact Ideal.zero_mem _⟩

private theorem sec6_levelUnit_mul (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) {y y' : v.adicCompletion F}
    (h : IsLevelPrincipalUnit I v y) (h' : IsLevelPrincipalUnit I v y') :
    IsLevelPrincipalUnit I v (y * y') := by
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨z', rfl, hz'⟩ := h'
  refine ⟨z * z', by push_cast; rfl, ?_⟩
  have : z * z' - 1 = z * (z' - 1) + (z - 1) := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hz') hz

private theorem sec6_levelUnit_inv (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    {y : v.adicCompletion F} (h : IsLevelPrincipalUnit I v y) :
    IsLevelPrincipalUnit I v y⁻¹ := by
  have h1 := sec6_valued_eq_one I v hv h
  rw [sec6_isLevelPrincipalUnit_iff] at h ⊢
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  have : y⁻¹ - 1 = -(y⁻¹ * (y - 1)) := by field_simp; ring
  rw [this, Valuation.map_neg, map_mul, map_inv₀, h1, inv_one, one_mul]
  exact h

private theorem sec6_fin_mul (x y : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (x * y).val.2 v = x.val.2 v * y.val.2 v := by
  rw [Units.val_mul, Prod.snd_mul]
  rfl

private theorem sec6_fin_inv (x : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (x⁻¹).val.2 v = (x.val.2 v)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← sec6_fin_mul, inv_mul_cancel]
  rfl

private theorem sec6_real_mul (x y : IdeleGroup (𝓞 F) F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ (x * y) = idelicRealPart τ x * idelicRealPart τ y := by
  rw [idelicRealPart, idelicRealPart, idelicRealPart, Units.val_mul, Prod.fst_mul, Pi.mul_apply,
    map_mul]

private theorem sec6_real_inv (x : IdeleGroup (𝓞 F) F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ x⁻¹ = (idelicRealPart τ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← sec6_real_mul, inv_mul_cancel, idelicRealPart, Units.val_one, Prod.fst_one, Pi.one_apply,
    map_one]

private theorem sec6_fin_inv_mul (x : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (x⁻¹).val.2 v * x.val.2 v = 1 := by
  rw [← sec6_fin_mul, inv_mul_cancel]
  rfl

end RayUnitHelpers

variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Definition III.2.4.3.1, p. 266. The unit idèle lies in U(I, S). -/
theorem isIdelicRayUnit_one : IsIdelicRayUnit I S 1 := by
  refine ⟨fun v _ ↦ sec6_levelUnit_one I v, fun v _ ↦ map_one _, fun τ _ ↦ ?_⟩
  rw [idelicRealPart, Units.val_one, Prod.fst_one, Pi.one_apply, map_one]
  exact one_pos

/-- Paper: Complete Definition III.2.4.3.1, p. 266. U(I, S) is closed under products. -/
theorem isIdelicRayUnit_mul {x y : IdeleGroup (𝓞 F) F} (hx : IsIdelicRayUnit I S x)
    (hy : IsIdelicRayUnit I S y) : IsIdelicRayUnit I S (x * y) := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [sec6_fin_mul]
    exact sec6_levelUnit_mul I v (hx.1 v hv) (hy.1 v hv)
  · rw [sec6_fin_mul, map_mul, hx.2.1 v hv, hy.2.1 v hv, one_mul]
  · rw [sec6_real_mul]
    exact mul_pos (hx.2.2 τ hτ) (hy.2.2 τ hτ)

/-- Paper: Complete Definition III.2.4.3.1, p. 266. U(I, S) is closed under inverses. -/
theorem isIdelicRayUnit_inv {x : IdeleGroup (𝓞 F) F} (hx : IsIdelicRayUnit I S x) :
    IsIdelicRayUnit I S x⁻¹ := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [sec6_fin_inv]
    exact sec6_levelUnit_inv I v hv (hx.1 v hv)
  · rw [sec6_fin_inv, map_inv₀, hx.2.1 v hv, inv_one]
  · rw [sec6_real_inv]
    exact inv_pos.mpr (hx.2.2 τ hτ)

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.1), p. 266. The subgroup U(I, S) = ∏_v U(I, S)_v of the
idèle group. -/
@[expose] def idelicRaySubgroup (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) : Subgroup (IdeleGroup (𝓞 F) F) where
  carrier := {x | IsIdelicRayUnit I S x}
  one_mem' := isIdelicRayUnit_one I S
  mul_mem' hx hy := isIdelicRayUnit_mul I S hx hy
  inv_mem' hx := isIdelicRayUnit_inv I S hx

/-- Paper: Complete Definition III.2.4.3.1, p. 266. Membership in U(I, S) is the conjunction of the local
conditions (6.3.1). -/
theorem mem_idelicRaySubgroup_iff (x : IdeleGroup (𝓞 F) F) :
    x ∈ idelicRaySubgroup I S ↔ IsIdelicRayUnit I S x :=
  Iff.rfl

section TopologyHelpers

/-- The finite adèles integral at every place form an open set. -/
private theorem sec6_fin_open : IsOpen {f : FiniteAdeleRing (𝓞 F) F |
    ∀ v : HeightOneSpectrum (𝓞 F), f v ∈ v.adicCompletionIntegers F} :=
  RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum (𝓞 F) ↦ v.adicCompletion F)
    (A := fun v ↦ (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (fun _ ↦ Valued.isOpen_valuationSubring _)

private theorem sec6_cont_fin : Continuous (fun x : IdeleGroup (𝓞 F) F ↦ x.val.2) :=
  continuous_snd.comp (Units.continuous_val (M := AdeleRing (𝓞 F) F))

private theorem sec6_cont_fin_inv : Continuous (fun x : IdeleGroup (𝓞 F) F ↦ (x⁻¹).val.2) :=
  continuous_snd.comp (Units.continuous_coe_inv (M := AdeleRing (𝓞 F) F))

private theorem sec6_cont_inf : Continuous (fun x : IdeleGroup (𝓞 F) F ↦ x.val.1) :=
  continuous_fst.comp (Units.continuous_val (M := AdeleRing (𝓞 F) F))

/-- A component that is integral together with its inverse is a unit. -/
private theorem sec6_valued_eq_one_of_mem (x : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F))
    (h1 : x.val.2 v ∈ v.adicCompletionIntegers F)
    (h2 : (x⁻¹).val.2 v ∈ v.adicCompletionIntegers F) : Valued.v (x.val.2 v) = 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at h1 h2
  have h := congrArg Valued.v (sec6_fin_inv_mul x v)
  rw [map_mul, map_one] at h
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := h.symm
    _ ≤ 1 * Valued.v (x.val.2 v) := mul_le_mul_left h2 _
    _ = _ := one_mul _

end TopologyHelpers

/-- Paper: Complete Definition III.2.4.3.1, p. 266. U(I, S) is open in the idèle group. -/
theorem idelicRaySubgroup_isOpen : IsOpen (idelicRaySubgroup I S : Set (IdeleGroup (𝓞 F) F)) := by
  let W : Set (IdeleGroup (𝓞 F) F) :=
    {x | ∀ v : HeightOneSpectrum (𝓞 F), x.val.2 v ∈ v.adicCompletionIntegers F} ∩
    {x | ∀ v : HeightOneSpectrum (𝓞 F), (x⁻¹).val.2 v ∈ v.adicCompletionIntegers F} ∩
    (⋂ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ I.val},
      {x | Valued.v (x.val.2 v - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ))}) ∩
    (⋂ τ ∈ S, {x | 0 < idelicRealPart τ x})
  have hWo : IsOpen W := by
    refine (((sec6_fin_open.preimage sec6_cont_fin).inter
      (sec6_fin_open.preimage sec6_cont_fin_inv)).inter ?_).inter ?_
    · exact (Ideal.finite_factors (nonZeroDivisors.ne_zero I.property)).isOpen_biInter fun v _ ↦
        (HeightOneSpectrum.isOpen_setOf_valued_le (K := F) (v := v) WithZero.exp_ne_zero).preimage
          (((RestrictedProduct.continuous_eval v).comp sec6_cont_fin).sub continuous_const)
    · exact S.toFinite.isOpen_biInter fun τ _ ↦ isOpen_lt continuous_const
        ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal τ.property).continuous.comp
          ((continuous_apply τ.val).comp sec6_cont_inf))
  have hmem : ∀ x : IdeleGroup (𝓞 F) F, x ∈ W ↔
      ((∀ v : HeightOneSpectrum (𝓞 F), x.val.2 v ∈ v.adicCompletionIntegers F) ∧
        (∀ v : HeightOneSpectrum (𝓞 F), (x⁻¹).val.2 v ∈ v.adicCompletionIntegers F)) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
        Valued.v (x.val.2 v - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ))) ∧
      ∀ τ ∈ S, 0 < idelicRealPart τ x := by
    intro x
    simp only [W, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  have h1 : (1 : IdeleGroup (𝓞 F) F) ∈ W := by
    rw [hmem, inv_one]
    exact ⟨⟨fun v ↦ (v.adicCompletionIntegers F).one_mem, fun v ↦ (v.adicCompletionIntegers F).one_mem⟩,
      fun v hv ↦ (sec6_isLevelPrincipalUnit_iff I v _).mp ((isIdelicRayUnit_one I S).1 v hv),
      (isIdelicRayUnit_one I S).2.2⟩
  have hWU : W ⊆ idelicRaySubgroup I S := by
    intro x hx
    rw [hmem] at hx
    exact ⟨fun v hv ↦ (sec6_isLevelPrincipalUnit_iff I v _).mpr (hx.2.1 v hv),
      fun v _ ↦ sec6_valued_eq_one_of_mem x v (hx.1.1 v) (hx.1.2 v), hx.2.2⟩
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hWo.mem_nhds h1) hWU)

/-- Paper: Complete Definition III.2.4.3.1, p. 266. The admissibility condition on a ∈ F^× for the idèle x:
x_v/a ∈ 1 + 𝔭_v^{m_v}𝒪_{F_v} for v ∣ I and x_τ/a > 0 for τ ∈ S. -/
@[expose] def IsIdelicAdmissible (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (x : IdeleGroup (𝓞 F) F) (a : Fˣ) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
    IsLevelPrincipalUnit I v (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹)) ∧
  ∀ τ ∈ S, 0 < idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property (a : F)

section ApproximationHelpers

/-- Every finite component of an idèle is nonzero. -/
private theorem sec6_fin_ne_zero (x : IdeleGroup (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    x.val.2 v ≠ 0 := fun h ↦ by
  have h1 := sec6_fin_inv_mul x v
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- An element with residue 1 is a level principal unit at every v ∣ I. -/
private theorem sec6_levelUnit_of_hsr {a : Fˣ} {s : S → SignTypeˣ}
    (h : HasSignedResidue I S a 1 s) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val) :
    IsLevelPrincipalUnit I v (algebraMap F (v.adicCompletion F) a) := by
  obtain ⟨⟨n, d, hd0, hdu, hn, hnb⟩, -⟩ := h
  exact (rayCongruence_iff_local I a).mp ⟨n, d, hd0, hdu, hn, by
    rw [← Ideal.Quotient.eq, hnb, Units.val_one, one_mul]⟩ ⟨v, hv⟩

/-- The sign of an element with signed residue (b, s) at τ ∈ S is s(τ). -/
private theorem sec6_sign_of_hsr {a : Fˣ} {b : (𝓞 F ⧸ I.val)ˣ} {s : S → SignTypeˣ}
    (h : HasSignedResidue I S a b s) (τ : S) :
    SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property (a : F)) = s τ := by
  rw [← h.2]
  rfl

/-- Every real component of an idèle is nonzero. -/
private theorem sec6_real_ne_zero (x : IdeleGroup (𝓞 F) F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ x ≠ 0 := fun h ↦ by
  have h1 := sec6_real_mul x x⁻¹ τ
  rw [mul_inv_cancel, h, zero_mul, idelicRealPart, Units.val_one, Prod.fst_one, Pi.one_apply,
    map_one] at h1
  exact one_ne_zero h1

/-- Two reals of the same sign have positive quotient. -/
private theorem sec6_div_pos_of_sign {p q : ℝ} (hq : q ≠ 0)
    (h : SignType.sign p = SignType.sign q) : 0 < p / q := by
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [sign_neg hq', sign_eq_neg_one_iff] at h
    exact div_pos_of_neg_of_neg h hq'
  · rw [sign_pos hq', sign_eq_one_iff] at h
    exact div_pos h hq'

/-- The image of an integer in F_v through F agrees with its image through 𝒪_F. -/
private theorem sec6_algebraMap_int (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    algebraMap F (v.adicCompletion F) (r : F) = algebraMap (𝓞 F) (v.adicCompletion F) r := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- A sufficiently good integral approximation r of y ≠ 0 gives a level principal unit y/r. -/
private theorem sec6_levelUnit_of_approx {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal ∣ I.val)
    {y : v.adicCompletion F} (hy : y ≠ 0) {r : v.adicCompletion F}
    (h : Valued.v (r - y) ≤
      WithZero.exp (-((multiplicity v.asIdeal I.val : ℤ) + adicOrd v y))) :
    r ≠ 0 ∧ IsLevelPrincipalUnit I v (y * r⁻¹) := by
  have hm := sec6_one_le_multiplicity I v hv
  have hvy : Valued.v y = WithZero.exp (-adicOrd v y) := by
    rw [adicOrd, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hy)]
  have hlt : Valued.v (r - y) < Valued.v y := by
    rw [hvy]
    refine h.trans_lt (WithZero.exp_lt_exp.mpr ?_)
    omega
  have hr : Valued.v r = Valued.v y := by
    rw [← sub_add_cancel r y, Valuation.map_add_eq_of_lt_right _ hlt]
  have hr0 : r ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, hvy] at hr
    exact WithZero.exp_ne_zero hr.symm
  refine ⟨hr0, ?_⟩
  have hu : IsLevelPrincipalUnit I v (r * y⁻¹) := by
    rw [sec6_isLevelPrincipalUnit_iff]
    have key : r * y⁻¹ - 1 = (r - y) * y⁻¹ := by field_simp
    rw [key, map_mul, map_inv₀, hvy, ← WithZero.exp_neg, neg_neg]
    calc Valued.v (r - y) * WithZero.exp (adicOrd v y)
        ≤ WithZero.exp (-((multiplicity v.asIdeal I.val : ℤ) + adicOrd v y)) *
          WithZero.exp (adicOrd v y) := mul_le_mul_left h _
      _ = WithZero.exp (-(multiplicity v.asIdeal I.val : ℤ)) := by
        rw [← WithZero.exp_add]
        congr 1
        ring
  have hinv := sec6_levelUnit_inv I v hv hu
  rwa [mul_inv, inv_inv, mul_comm] at hinv

/-- The finite part of weak approximation: some a₁ ∈ F^× has x_v/a₁ ∈ 1 + 𝔭_v^{m_v}𝒪_{F_v}
at every v ∣ I. -/
private theorem sec6_exists_levelApprox (x : IdeleGroup (𝓞 F) F) :
    ∃ a : Fˣ, ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      IsLevelPrincipalUnit I v (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹) := by
  classical
  by_cases hs : ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val
  swap
  · exact ⟨1, fun v hv ↦ (hs ⟨v, hv⟩).elim⟩
  have hfin := Ideal.finite_factors (nonZeroDivisors.ne_zero I.property)
  set T := hfin.toFinset
  have hT : ∀ v, v ∈ T ↔ v.asIdeal ∣ I.val := fun v ↦ by
    rw [Set.Finite.mem_toFinset]
    rfl
  obtain ⟨g, hgI, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (nonZeroDivisors.ne_zero I.property)
  set ι : ∀ v : HeightOneSpectrum (𝓞 F), 𝓞 F →+* v.adicCompletion F :=
    fun v ↦ algebraMap (𝓞 F) (v.adicCompletion F)
  set k : ℕ := ∑ v ∈ T, (WithZero.log (Valued.v (x.val.2 v))).toNat
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      Valued.v (ι v g) ≤ WithZero.exp (-1) := fun v hv ↦ by
    have h1 := (HeightOneSpectrum.mem_asIdeal_pow_iff_valued_algebraMap_le (K := F) (v := v)
      (r := g) (n := 1)).mp (by rw [pow_one]; exact Ideal.le_of_dvd hv hgI)
    exact_mod_cast h1
  have hx : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      Valued.v (x.val.2 v) ≤ WithZero.exp (k : ℤ) := fun v hv ↦ by
    have hx0 : Valued.v (x.val.2 v) ≠ 0 := (Valuation.ne_zero_iff _).mpr (sec6_fin_ne_zero x v)
    rw [← WithZero.exp_log hx0, WithZero.exp_le_exp]
    refine (Int.self_le_toNat _).trans ?_
    exact_mod_cast Finset.single_le_sum (f := fun v ↦
      (WithZero.log (Valued.v (x.val.2 v))).toNat) (fun _ _ ↦ Nat.zero_le _) ((hT v).mpr hv)
  set y : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F := fun v ↦ ι v g ^ k * x.val.2 v
  have hy0 : ∀ v, y v ≠ 0 := fun v ↦ mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _
    (FaithfulSMul.algebraMap_injective (𝓞 F) (v.adicCompletion F))).mpr hg0))
    (sec6_fin_ne_zero x v)
  have hy1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val → Valued.v (y v) ≤ 1 :=
    fun v hv ↦ by
    calc Valued.v (y v) = Valued.v (ι v g) ^ k * Valued.v (x.val.2 v) := by
          simp only [y, map_mul, map_pow]
      _ ≤ WithZero.exp (-1) ^ k * WithZero.exp (k : ℤ) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hg v hv) k) (hx v hv)
      _ = 1 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add, smul_neg, nsmul_one, neg_add_cancel,
          WithZero.exp_zero]
  have hord : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val → 0 ≤ adicOrd v (y v) :=
    fun v hv ↦ by
    have h1 := hy1 v hv
    have hy0' : Valued.v (y v) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hy0 v)
    rw [← WithZero.exp_log hy0', ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    rw [adicOrd]
    omega
  set N : HeightOneSpectrum (𝓞 F) → ℕ :=
    fun v ↦ multiplicity v.asIdeal I.val + (adicOrd v (y v)).toNat
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      ((N v : ℕ) : ℤ) = (multiplicity v.asIdeal I.val : ℤ) + adicOrd v (y v) := fun v hv ↦ by
    simp only [N, Nat.cast_add, Int.toNat_of_nonneg (hord v hv)]
  have hloc : ∀ v : HeightOneSpectrum (𝓞 F), ∃ r : 𝓞 F, v.asIdeal ∣ I.val →
      Valued.v (y v - ι v r) ≤ WithZero.exp (-((N v : ℕ) : ℤ)) := fun v ↦ by
    by_cases hv : v.asIdeal ∣ I.val
    · obtain ⟨r, hr⟩ := HeightOneSpectrum.exists_valued_sub_le (K := F) (v := v)
        ⟨y v, by rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hy1 v hv⟩ (N v)
      exact ⟨r, fun _ ↦ hr⟩
    · exact ⟨0, fun h ↦ (hv h).elim⟩
  choose R hR using hloc
  obtain ⟨r, hr⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T)
    (fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal) N
    (fun v _ ↦ Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (fun v _ w _ hvw h ↦ hvw (HeightOneSpectrum.ext h)) (fun v ↦ R v.val)
  have happ : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      ι v r ≠ 0 ∧ IsLevelPrincipalUnit I v (y v * (ι v r)⁻¹) := fun v hv ↦ by
    refine sec6_levelUnit_of_approx I hv (hy0 v) ?_
    rw [← hN v hv]
    have h1 := (HeightOneSpectrum.mem_asIdeal_pow_iff_valued_algebraMap_le (K := F) (v := v)
      (r := r - R v) (n := N v)).mp (hr v ((hT v).mpr hv))
    rw [map_sub] at h1
    have h2 := hR v hv
    rw [Valuation.map_sub_swap] at h2
    calc Valued.v (ι v r - y v) = Valued.v ((ι v r - ι v (R v)) + (ι v (R v) - y v)) := by
          rw [sub_add_sub_cancel]
      _ ≤ max (Valued.v (ι v r - ι v (R v))) (Valued.v (ι v (R v) - y v)) :=
          Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  obtain ⟨v₀, hv₀⟩ := hs
  have hr0 : r ≠ 0 := fun h0 ↦ (happ v₀ hv₀).1 (by rw [h0, map_zero])
  have hgF : (g : F) ≠ 0 := by exact_mod_cast hg0
  have hrF : (r : F) ≠ 0 := by exact_mod_cast hr0
  refine ⟨Units.mk0 ((r : F) / (g : F) ^ k) (div_ne_zero hrF (pow_ne_zero _ hgF)),
    fun v hv ↦ ?_⟩
  have key : x.val.2 v * algebraMap F (v.adicCompletion F)
      ((Units.mk0 ((r : F) / (g : F) ^ k) (div_ne_zero hrF (pow_ne_zero _ hgF)) : Fˣ) : F)⁻¹ =
      y v * (ι v r)⁻¹ := by
    rw [Units.val_mk0, inv_div, map_div₀, map_pow, sec6_algebraMap_int, sec6_algebraMap_int]
    simp only [y, ι]
    ring
  rw [key]
  exact (happ v hv).2

end ApproximationHelpers

/-- Paper: Complete Lemma III.2.4.3.2, proof, p. 266. By weak approximation every idèle has an admissible
a ∈ F^×. -/
theorem exists_isIdelicAdmissible (x : IdeleGroup (𝓞 F) F) : ∃ a : Fˣ, IsIdelicAdmissible I S x a := by
  obtain ⟨a₁, ha₁⟩ := sec6_exists_levelApprox I x
  have hq : ∀ τ : S, idelicRealPart τ.val x /
      InfinitePlace.embedding_of_isReal τ.val.property (a₁ : F) ≠ 0 := fun τ ↦
    div_ne_zero (sec6_real_ne_zero x τ.val) ((map_ne_zero _).mpr a₁.ne_zero)
  let s : S → SignTypeˣ := fun τ ↦ Units.mk0 (SignType.sign (idelicRealPart τ.val x /
      InfinitePlace.embedding_of_isReal τ.val.property (a₁ : F))) (sign_ne_zero.mpr (hq τ))
  obtain ⟨e, he⟩ := exists_hasSignedResidue I S 1 s
  refine ⟨a₁ * e, fun v hv ↦ ?_, fun τ hτ ↦ ?_⟩
  · have key : x.val.2 v * algebraMap F (v.adicCompletion F) ((a₁ * e : Fˣ) : F)⁻¹ =
        (x.val.2 v * algebraMap F (v.adicCompletion F) (a₁ : F)⁻¹) *
          (algebraMap F (v.adicCompletion F) (e : F))⁻¹ := by
      rw [Units.val_mul, mul_inv, map_mul, map_inv₀ _ (e : F), mul_assoc]
    rw [key]
    exact sec6_levelUnit_mul I v (ha₁ v hv)
      (sec6_levelUnit_inv I v hv (sec6_levelUnit_of_hsr I S he v hv))
  · have hs := sec6_sign_of_hsr I S he ⟨τ, hτ⟩
    have key : idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property
        ((a₁ * e : Fˣ) : F) =
        (idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property (a₁ : F)) /
          InfinitePlace.embedding_of_isReal τ.property (e : F) := by
      rw [Units.val_mul, map_mul, div_div]
    rw [key]
    exact sec6_div_pos_of_sign ((map_ne_zero _).mpr e.ne_zero) hs.symm

section IdelicIdealHelpers

private theorem sec6_eventually_adicOrd_idele (x : IdeleGroup (𝓞 F) F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, adicOrd v (x.val.2 v) = 0 := by
  filter_upwards [x.val.2.2, (x⁻¹).val.2.2] with v h1 h2
  rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers] at h1 h2
  have h := congrArg Valued.v (sec6_fin_inv_mul x v)
  rw [map_mul, map_one] at h
  have h3 : Valued.v (x.val.2 v) = 1 := by
    refine le_antisymm h1 ?_
    calc (1 : WithZero (Multiplicative ℤ)) = _ := h.symm
      _ ≤ 1 * Valued.v (x.val.2 v) := mul_le_mul_left h2 _
      _ = _ := one_mul _
  rw [adicOrd, h3, WithZero.log_one, neg_zero]

private theorem sec6_eventually_adicOrd_principal (a : Fˣ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      adicOrd v (algebraMap F (v.adicCompletion F) a) = 0 := by
  filter_upwards [FractionalIdeal.finite_factors (K := F)
    (toPrincipalIdeal (𝓞 F) F a : FractionalIdeal (𝓞 F)⁰ F)] with v hv
  rw [adicOrd_algebraMap, hv]

private theorem sec6_eq_of_count {J J' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.count F v (J' : FractionalIdeal (𝓞 F)⁰ F)) : J = J' := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F J.ne_zero,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F J'.ne_zero]
  exact finprod_congr fun v ↦ by rw [h v]

private theorem sec6_exists_count (e : HeightOneSpectrum (𝓞 F) → ℤ)
    (he : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, e v = 0) :
    ∃ J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∀ v, FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = e v := by
  have h0 : (∏ᶠ v : HeightOneSpectrum (𝓞 F), (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ e v) ≠ 0 :=
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero) fun v ↦
      zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)
  exact ⟨Units.mk0 _ h0, fun v ↦ FractionalIdeal.count_finprod F v e he⟩


private theorem sec6_isCoprime_primeIdeal (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val) :
    IsCoprime (primeIdeal v).val I.val := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  exact hv (Ideal.dvd_iff_le.mpr (le_sup_right.trans (v.isMaximal.eq_of_le h le_sup_left).ge))

/-- A subgroup containing every prime 𝔭_w with w ∤ I contains every fractional ideal with
exponent zero at the divisors of I. -/
private theorem sec6_mem_of_count' (K : Subgroup (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hK0 : ∀ w : HeightOneSpectrum (𝓞 F), ¬ w.asIdeal ∣ I.val →
      FractionalIdeal.mk0 F (primeIdeal w) ∈ K) {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJ : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = 0) :
    J ∈ K := by
  classical
  have hfin := FractionalIdeal.finite_factors (K := F) (J : FractionalIdeal (𝓞 F)⁰ F)
  have hs : ∀ w ∈ hfin.toFinset, ¬ w.asIdeal ∣ I.val := fun w hw hwI ↦
    (Set.Finite.mem_toFinset _).mp hw (hJ w hwI)
  have hK : (∏ w ∈ hfin.toFinset, FractionalIdeal.mk0 F (primeIdeal w) ^
      FractionalIdeal.count F w (J : FractionalIdeal (𝓞 F)⁰ F)) ∈ K :=
    Subgroup.prod_mem _ fun w hw ↦ zpow_mem (hK0 w (hs w hw)) _
  convert hK using 1
  refine sec6_eq_of_count fun v ↦ ?_
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0]
  rw [FractionalIdeal.count_prod]
  · simp only [FractionalIdeal.count_zpow]
    rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [show (((primeIdeal x : Ideal (𝓞 F))) : FractionalIdeal (𝓞 F)⁰ F) =
        (x.asIdeal : FractionalIdeal (𝓞 F)⁰ F) from rfl, FractionalIdeal.count_maximal, mul_ite,
        mul_one, mul_zero], Finset.sum_ite_eq']
    split_ifs with hv
    · rfl
    · by_contra hne
      exact hv ((Set.Finite.mem_toFinset _).mpr hne)
  · exact fun i _ ↦ zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr i.ne_bot)

private theorem sec6_mem_of_count {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJ : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = 0) :
    J ∈ idealsPrimeToLevel I :=
  sec6_mem_of_count' I (idealsPrimeToLevel I) (fun w hw ↦ Subgroup.subset_closure
    ⟨primeIdeal w, sec6_isCoprime_primeIdeal I w hw, rfl⟩) hJ

/-- Every fractional ideal prime to I has exponent zero at the divisors of I. -/
private theorem sec6_count_eq_zero_of_mem {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJ : J ∈ idealsPrimeToLevel I) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val) :
    FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
  induction hJ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, hac, rfl⟩ := hx
    have ha0 : a.val ≠ 0 := nonZeroDivisors.ne_zero a.property
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal F v ha0]
    by_contra h
    have hdvd : v.asIdeal ∣ a.val :=
      (Associates.count_ne_zero_iff_dvd ha0 v.irreducible).mp (by exact_mod_cast h)
    rw [Ideal.isCoprime_iff_sup_eq] at hac
    exact v.isPrime.ne_top (eq_top_iff.mpr (hac ▸ sup_le (Ideal.le_of_dvd hdvd)
      (Ideal.le_of_dvd hv)))
  | one => exact FractionalIdeal.count_one F v
  | mul x y _ _ hx hy =>
    rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), hx, hy,
      add_zero]
  | inv x _ hx =>
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, hx, neg_zero]

end IdelicIdealHelpers

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.2), p. 266. For an idèle x and a ∈ F^× there is a unique
fractional ideal prime to I with exponent v(x_v) − v(a) at every finite v ∤ I. Only finitely
many of these exponents are nonzero. -/
theorem idelicIdeal_existsUnique (x : IdeleGroup (𝓞 F) F) (a : Fˣ) :
    ∃! J : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
        FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = 0) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ I.val →
        FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) =
          adicOrd v (x.val.2 v) - adicOrd v (algebraMap F (v.adicCompletion F) a) := by
  classical
  let e : HeightOneSpectrum (𝓞 F) → ℤ := fun v ↦ if v.asIdeal ∣ I.val then 0 else
    adicOrd v (x.val.2 v) - adicOrd v (algebraMap F (v.adicCompletion F) a)
  have he : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, e v = 0 := by
    filter_upwards [sec6_eventually_adicOrd_idele x, sec6_eventually_adicOrd_principal a] with v h1 h2
    simp only [e, h1, h2, sub_zero, ite_self]
  obtain ⟨J, hJ⟩ := sec6_exists_count e he
  have key : ∀ J' : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ((∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
        FractionalIdeal.count F v (J' : FractionalIdeal (𝓞 F)⁰ F) = 0) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ I.val →
        FractionalIdeal.count F v (J' : FractionalIdeal (𝓞 F)⁰ F) =
          adicOrd v (x.val.2 v) - adicOrd v (algebraMap F (v.adicCompletion F) a)) ↔
      ∀ v, FractionalIdeal.count F v (J' : FractionalIdeal (𝓞 F)⁰ F) = e v := by
    intro J'
    constructor
    · rintro ⟨h1, h2⟩ v
      by_cases hv : v.asIdeal ∣ I.val
      · rw [h1 v hv]; simp only [e, hv, ↓reduceIte]
      · rw [h2 v hv]; simp only [e, hv, ↓reduceIte]
    · intro h
      exact ⟨fun v hv ↦ by simp only [h v, e, hv, ↓reduceIte],
        fun v hv ↦ by simp only [h v, e, hv, ↓reduceIte]⟩
  refine ⟨J, (key J).mpr hJ, fun J' hJ' ↦ sec6_eq_of_count fun v ↦ ?_⟩
  rw [(key J').mp hJ' v, hJ v]

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.2), p. 266. The fractional ideal
𝔡(x, a) = ∏_{v finite, v ∤ I} 𝔭_v^{v(x_v) − v(a)}. -/
@[expose] def idelicIdeal (I : (Ideal (𝓞 F))⁰) (x : IdeleGroup (𝓞 F) F) (a : Fˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Classical.choose (idelicIdeal_existsUnique I x a).exists

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.2), p. 266. The exponents of 𝔡(x, a): zero at the divisors
of I and v(x_v) − v(a) at every other finite place. -/
theorem idelicIdeal_count (x : IdeleGroup (𝓞 F) F) (a : Fˣ) :
    (∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      FractionalIdeal.count F v (idelicIdeal I x a : FractionalIdeal (𝓞 F)⁰ F) = 0) ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ I.val →
      FractionalIdeal.count F v (idelicIdeal I x a : FractionalIdeal (𝓞 F)⁰ F) =
        adicOrd v (x.val.2 v) - adicOrd v (algebraMap F (v.adicCompletion F) a) :=
  Classical.choose_spec (idelicIdeal_existsUnique I x a).exists

/-- Paper: Complete Definition III.2.4.3.1, p. 266. 𝔡(x, a) is prime to I. -/
theorem idelicIdeal_mem (x : IdeleGroup (𝓞 F) F) (a : Fˣ) : idelicIdeal I x a ∈ idealsPrimeToLevel I := by
  exact sec6_mem_of_count I (idelicIdeal_count I x a).1

/-- Paper: Complete Definition III.2.4.3.1, p. 266. 𝔡(x, a) as an element of 𝓘(I). -/
@[expose] def idelicIdealPrimeTo (I : (Ideal (𝓞 F))⁰) (x : IdeleGroup (𝓞 F) F) (a : Fˣ) : idealsPrimeToLevel I :=
  ⟨idelicIdeal I x a, idelicIdeal_mem I x a⟩

section IdelicDivHelpers

/-- For two admissible choices a, b at v ∣ I, the quotient a/b is a level principal unit. -/
private theorem sec6_levelUnit_div {x : IdeleGroup (𝓞 F) F} {a b : Fˣ}
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    (ha : IsLevelPrincipalUnit I v (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹))
    (hb : IsLevelPrincipalUnit I v (x.val.2 v * algebraMap F (v.adicCompletion F) (b : F)⁻¹)) :
    IsLevelPrincipalUnit I v (algebraMap F (v.adicCompletion F) ((a / b : Fˣ) : F)) := by
  have hx0 : x.val.2 v ≠ 0 := fun h ↦ by
    have h1 := sec6_fin_inv_mul x v
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have ha0 : algebraMap F (v.adicCompletion F) (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hb0 : algebraMap F (v.adicCompletion F) (b : F) ≠ 0 := (map_ne_zero _).mpr b.ne_zero
  have key : algebraMap F (v.adicCompletion F) ((a / b : Fˣ) : F) =
      (x.val.2 v * algebraMap F (v.adicCompletion F) (b : F)⁻¹) *
        (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹)⁻¹ := by
    rw [Units.val_div_eq_div_val, map_div₀, map_inv₀, map_inv₀]
    field_simp
  rw [key]
  exact sec6_levelUnit_mul I v hb (sec6_levelUnit_inv I v hv ha)

/-- `adicOrd` of a quotient of two elements of F^×. -/
private theorem sec6_adicOrd_div (v : HeightOneSpectrum (𝓞 F)) (a b : Fˣ) :
    adicOrd v (algebraMap F (v.adicCompletion F) ((a / b : Fˣ) : F)) =
      adicOrd v (algebraMap F (v.adicCompletion F) a) -
        adicOrd v (algebraMap F (v.adicCompletion F) b) := by
  have ha0 : algebraMap F (v.adicCompletion F) (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hb0 : algebraMap F (v.adicCompletion F) (b : F) ≠ 0 := (map_ne_zero _).mpr b.ne_zero
  rw [Units.val_div_eq_div_val, map_div₀, div_eq_mul_inv, sec6_adicOrd_mul v ha0 (inv_ne_zero hb0),
    sec6_adicOrd_inv v hb0, sub_eq_add_neg]

end IdelicDivHelpers

/-- Paper: Complete Lemma III.2.4.3.2, proof, p. 266. For two admissible choices a, b for the same idèle,
𝔡(x, b)/𝔡(x, a) = (a/b), and a/b is congruent to 1 mod I and positive at S. -/
theorem idelicIdeal_div (x : IdeleGroup (𝓞 F) F) (a b : Fˣ) (ha : IsIdelicAdmissible I S x a)
    (hb : IsIdelicAdmissible I S x b) :
    idelicIdeal I x b * (idelicIdeal I x a)⁻¹ = toPrincipalIdeal (𝓞 F) F (a / b) ∧
      IsRayPrincipal I S (toPrincipalIdeal (𝓞 F) F (a / b)) := by
  refine ⟨sec6_eq_of_count fun v ↦ ?_, ?_⟩
  · rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, ← adicOrd_algebraMap,
      sec6_adicOrd_div]
    by_cases hv : v.asIdeal ∣ I.val
    · rw [(idelicIdeal_count I x b).1 v hv, (idelicIdeal_count I x a).1 v hv]
      have hu := sec6_levelUnit_div I v hv (ha.1 v hv) (hb.1 v hv)
      have h0 : adicOrd v (algebraMap F (v.adicCompletion F) ((a / b : Fˣ) : F)) = 0 := by
        rw [adicOrd, sec6_valued_eq_one I v hv hu, WithZero.log_one, neg_zero]
      rw [sec6_adicOrd_div] at h0
      omega
    · rw [(idelicIdeal_count I x b).2 v hv, (idelicIdeal_count I x a).2 v hv]
      ring
  · refine ⟨a / b, rfl, fun τ hτ ↦ ?_, (rayCongruence_iff_local I (a / b)).mpr fun v ↦
      sec6_levelUnit_div I v.val v.property (ha.1 v.val v.property) (hb.1 v.val v.property)⟩
    have h1 := ha.2 τ hτ
    have h2 := hb.2 τ hτ
    have hr : idelicRealPart τ x ≠ 0 := fun h ↦ by
      rw [h, zero_div] at h1
      exact lt_irrefl _ h1
    have ha0 : InfinitePlace.embedding_of_isReal τ.property (a : F) ≠ 0 :=
      (map_ne_zero _).mpr a.ne_zero
    have hb0 : InfinitePlace.embedding_of_isReal τ.property (b : F) ≠ 0 :=
      (map_ne_zero _).mpr b.ne_zero
    have key : InfinitePlace.embedding_of_isReal τ.property ((a / b : Fˣ) : F) =
        (idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property (b : F)) /
          (idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property (a : F)) := by
      rw [Units.val_div_eq_div_val, map_div₀]
      field_simp
    rw [key]
    exact div_pos h2 h1

section IdelicMulHelpers

/-- Admissibility is multiplicative. -/
private theorem sec6_admissible_mul {x y : IdeleGroup (𝓞 F) F} {a b : Fˣ}
    (ha : IsIdelicAdmissible I S x a) (hb : IsIdelicAdmissible I S y b) :
    IsIdelicAdmissible I S (x * y) (a * b) := by
  refine ⟨fun v hv ↦ ?_, fun τ hτ ↦ ?_⟩
  · have key : (x * y).val.2 v * algebraMap F (v.adicCompletion F) ((a * b : Fˣ) : F)⁻¹ =
        (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹) *
          (y.val.2 v * algebraMap F (v.adicCompletion F) (b : F)⁻¹) := by
      rw [sec6_fin_mul, Units.val_mul, mul_inv, map_mul]
      ring
    rw [key]
    exact sec6_levelUnit_mul I v (ha.1 v hv) (hb.1 v hv)
  · have key : idelicRealPart τ (x * y) /
        InfinitePlace.embedding_of_isReal τ.property ((a * b : Fˣ) : F) =
        (idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property (a : F)) *
          (idelicRealPart τ y / InfinitePlace.embedding_of_isReal τ.property (b : F)) := by
      rw [sec6_real_mul, Units.val_mul, map_mul, mul_div_mul_comm]
    rw [key]
    exact mul_pos (ha.2 τ hτ) (hb.2 τ hτ)

/-- The ideal 𝔡 is multiplicative in the pair (x, a). -/
private theorem sec6_idelicIdeal_mul (x y : IdeleGroup (𝓞 F) F) (a b : Fˣ) :
    idelicIdeal I (x * y) (a * b) = idelicIdeal I x a * idelicIdeal I y b := by
  refine sec6_eq_of_count fun v ↦ ?_
  rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _)]
  by_cases hv : v.asIdeal ∣ I.val
  · rw [(idelicIdeal_count I (x * y) (a * b)).1 v hv, (idelicIdeal_count I x a).1 v hv,
      (idelicIdeal_count I y b).1 v hv, add_zero]
  · rw [(idelicIdeal_count I (x * y) (a * b)).2 v hv, (idelicIdeal_count I x a).2 v hv,
      (idelicIdeal_count I y b).2 v hv, sec6_fin_mul,
      sec6_adicOrd_mul v (sec6_fin_ne_zero x v) (sec6_fin_ne_zero y v), Units.val_mul, map_mul,
      sec6_adicOrd_mul v ((map_ne_zero _).mpr a.ne_zero) ((map_ne_zero _).mpr b.ne_zero)]
    ring

end IdelicMulHelpers

section IdeleComponents

/-- `adicOrd` vanishes at 1. -/
private theorem sec6_adicOrd_one (v : HeightOneSpectrum (𝓞 F)) : adicOrd v 1 = 0 := by
  rw [adicOrd, map_one, WithZero.log_one, neg_zero]

/-- The underlying adèle of j_v(z) at a finite place. -/
private theorem sec6_ofAdic_val (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val =
      (1, FiniteAdeleRing.ofAdicCompletion F v z) := by
  rw [← AdeleRing.ofAdicCompletion_apply]
  rfl

private theorem sec6_ofAdic_ne (v w : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ)
    (h : w ≠ v) : (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 w = 1 := by
  rw [sec6_ofAdic_val]
  classical
  exact Pi.mulSingle_eq_of_ne h _

private theorem sec6_ofAdic_same (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 v = z := by
  rw [sec6_ofAdic_val]
  classical
  exact Pi.mulSingle_eq_same _ _

private theorem sec6_ofAdic_real (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ)
    (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 := by
  rw [idelicRealPart, sec6_ofAdic_val]
  exact map_one _

/-- The underlying adèle of j_w(z) at an infinite place. -/
private theorem sec6_ofCompletion_val (w : InfinitePlace F) (z : (w.Completion)ˣ) :
    (IdeleGroup.ofCompletion (𝓞 F) F w z).val = (InfiniteAdeleRing.ofCompletion w z, 1) := by
  rw [← AdeleRing.ofCompletion_apply]
  rfl

private theorem sec6_ofCompletion_fin (w : InfinitePlace F) (z : (w.Completion)ˣ)
    (v : HeightOneSpectrum (𝓞 F)) : (IdeleGroup.ofCompletion (𝓞 F) F w z).val.2 v = 1 := by
  rw [sec6_ofCompletion_val]
  rfl

private theorem sec6_ofCompletion_ne (w w' : InfinitePlace F) (z : (w.Completion)ˣ)
    (h : w' ≠ w) : (IdeleGroup.ofCompletion (𝓞 F) F w z).val.1 w' = 1 := by
  rw [sec6_ofCompletion_val]
  classical
  exact (InfiniteAdeleRing.ofCompletion_apply w (z : w.Completion) w').trans
    (Pi.mulSingle_eq_of_ne h _)

private theorem sec6_ofCompletion_same (w : InfinitePlace F) (z : (w.Completion)ˣ) :
    (IdeleGroup.ofCompletion (𝓞 F) F w z).val.1 w = z := by
  rw [sec6_ofCompletion_val]
  classical
  exact (InfiniteAdeleRing.ofCompletion_apply w (z : w.Completion) w).trans
    (Pi.mulSingle_eq_same _ _)

/-- The finite components of a principal idèle. -/
private theorem sec6_unitEmbedding_fin (c : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    (IdeleGroup.unitEmbedding (𝓞 F) F c).val.2 v = algebraMap F (v.adicCompletion F) c :=
  rfl

/-- The real components of a principal idèle. -/
private theorem sec6_unitEmbedding_real (c : Fˣ) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ (IdeleGroup.unitEmbedding (𝓞 F) F c) =
      InfinitePlace.embedding_of_isReal τ.property (c : F) := by
  rw [idelicRealPart, show (IdeleGroup.unitEmbedding (𝓞 F) F c).val.1 τ.val =
    algebraMap F (InfiniteAdeleRing F) c τ.val from rfl, InfiniteAdeleRing.algebraMap_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  rfl

/-- 𝔡(x, a) is characterized by its exponents. -/
private theorem sec6_idelicIdeal_eq {x : IdeleGroup (𝓞 F) F} {a : Fˣ}
    {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (h1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) = 0)
    (h2 : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ I.val →
      FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) =
        adicOrd v (x.val.2 v) - adicOrd v (algebraMap F (v.adicCompletion F) a)) :
    idelicIdeal I x a = J :=
  (idelicIdeal_existsUnique I x a).unique (idelicIdeal_count I x a) ⟨h1, h2⟩

end IdeleComponents

section KernelHelpers

/-- At v ∣ I, admissibility forces v(x_v) = v(a). -/
private theorem sec6_adicOrd_eq_of_levelUnit {x : IdeleGroup (𝓞 F) F} {a : Fˣ}
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    (h : IsLevelPrincipalUnit I v (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹)) :
    adicOrd v (x.val.2 v) = adicOrd v (algebraMap F (v.adicCompletion F) a) := by
  have ha0 : algebraMap F (v.adicCompletion F) (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have h0 : adicOrd v (x.val.2 v * algebraMap F (v.adicCompletion F) (a : F)⁻¹) = 0 := by
    rw [adicOrd, sec6_valued_eq_one I v hv h, WithZero.log_one, neg_zero]
  rw [map_inv₀, sec6_adicOrd_mul v (sec6_fin_ne_zero x v) (inv_ne_zero ha0),
    sec6_adicOrd_inv v ha0] at h0
  omega

/-- A nonzero element with `adicOrd` zero is a unit. -/
private theorem sec6_valued_eq_one_of_adicOrd {v : HeightOneSpectrum (𝓞 F)}
    {y : v.adicCompletion F} (hy : y ≠ 0) (h : adicOrd v y = 0) : Valued.v y = 1 := by
  rw [adicOrd, neg_eq_zero] at h
  have hy' : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log hy', h, WithZero.exp_zero]

/-- The count of the principal ideal (a) is `adicOrd` of a. -/
private theorem sec6_count_principal (v : HeightOneSpectrum (𝓞 F)) (a : Fˣ) :
    FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F a : FractionalIdeal (𝓞 F)⁰ F) =
      adicOrd v (algebraMap F (v.adicCompletion F) a) :=
  (adicOrd_algebraMap v a).symm

end KernelHelpers

section ResidueHelpers

/-- Every unit of `SignType` is its own inverse. -/
private theorem sec6_signType_inv (u : SignTypeˣ) : u⁻¹ = u := by
  have key : ∀ t : SignType, t ≠ 0 → t * t = 1 := by decide
  exact inv_eq_of_mul_eq_one_left (Units.ext (key _ u.ne_zero))

/-- A level principal unit at v ∣ I has `adicOrd` zero. -/
private theorem sec6_adicOrd_eq_zero_of_levelUnit {v : HeightOneSpectrum (𝓞 F)}
    (hv : v.asIdeal ∣ I.val) {y : v.adicCompletion F} (h : IsLevelPrincipalUnit I v y) :
    adicOrd v y = 0 := by
  rw [adicOrd, sec6_valued_eq_one I v hv h, WithZero.log_one, neg_zero]

/-- If x is trivial at every finite place away from I and a is a unit at the divisors of I,
then 𝔡(x, a) = (a)⁻¹. -/
private theorem sec6_idelicIdeal_eq_inv {x : IdeleGroup (𝓞 F) F} {a : Fˣ}
    (hfin : ∀ u : HeightOneSpectrum (𝓞 F), ¬ u.asIdeal ∣ I.val → x.val.2 u = 1)
    (hI : ∀ u : HeightOneSpectrum (𝓞 F), u.asIdeal ∣ I.val →
      adicOrd u (algebraMap F (u.adicCompletion F) a) = 0) :
    idelicIdeal I x a = (toPrincipalIdeal (𝓞 F) F a)⁻¹ :=
  sec6_idelicIdeal_eq I (fun u hu ↦ by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, sec6_count_principal, hI u hu,
      neg_zero]) fun u hu ↦ by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, sec6_count_principal, hfin u hu,
      sec6_adicOrd_one, zero_sub]

end ResidueHelpers

section IntegerHelpers

/-- Integers map compatibly into the completion and its ring of integers. -/
private theorem sec6_coe_algebraMap (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletionIntegers F) :
      v.adicCompletion F) = algebraMap F (v.adicCompletion F) (r : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
    ValuationSubring.algebraMap_apply]

end IntegerHelpers

section ProductHelpers

open Classical in
/-- The finite components of ∏_{v ∈ T} j_v(b). -/
private theorem sec6_prod_ofAdic_fin (b : Fˣ) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (u : HeightOneSpectrum (𝓞 F)) :
    (∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)).val.2 u =
      if u ∈ T then algebraMap F (u.adicCompletion F) b else 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]; rfl
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, sec6_fin_mul, ih]
    by_cases huv : u = v
    · subst huv
      rw [sec6_ofAdic_same, ite_eq_right hv, ite_eq_left (Finset.mem_insert_self _ _), mul_one]
      rfl
    · rw [sec6_ofAdic_ne v u _ huv, one_mul]
      exact if_congr (by rw [Finset.mem_insert]; exact (or_iff_right huv).symm) rfl rfl

/-- The infinite components of ∏_{v ∈ T} j_v(b) are trivial. -/
private theorem sec6_prod_ofAdic_inf (b : Fˣ) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    (∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)).val.1 = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Units.val_mul, Prod.fst_mul, ih, sec6_ofAdic_val, mul_one]

/-- The finite components of ∏_w j_w(b) are trivial. -/
private theorem sec6_prod_ofCompletion_fin (b : Fˣ) (s : Finset (InfinitePlace F)) :
    (∏ w ∈ s, IdeleGroup.ofCompletion (𝓞 F) F w
        (Units.map (algebraMap F w.Completion).toMonoidHom b)).val.2 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Units.val_mul, Prod.snd_mul, ih, sec6_ofCompletion_val, mul_one]

open Classical in
/-- The infinite components of ∏_{w ∈ s} j_w(b). -/
private theorem sec6_prod_ofCompletion_inf (b : Fˣ) (s : Finset (InfinitePlace F))
    (w' : InfinitePlace F) :
    (∏ w ∈ s, IdeleGroup.ofCompletion (𝓞 F) F w
        (Units.map (algebraMap F w.Completion).toMonoidHom b)).val.1 w' =
      if w' ∈ s then algebraMap F w'.Completion b else 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]; rfl
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Units.val_mul, Prod.fst_mul, Pi.mul_apply, ih]
    by_cases hww : w' = w
    · subst hww
      rw [sec6_ofCompletion_same, ite_eq_right hw, ite_eq_left (Finset.mem_insert_self _ _), mul_one]
      rfl
    · rw [sec6_ofCompletion_ne w w' _ hww, one_mul]
      exact if_congr (by rw [Finset.mem_insert]; exact (or_iff_right hww).symm) rfl rfl

end ProductHelpers

end IdelicLevel

section IdelicAction

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (places : DivisionPlaces H I S)

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Lemma III.2.4.3.2, p. 266. The permutation Ψ_{𝔡(x,a)} of (III.2.4.3.3) is independent of the
admissible choice of a. -/
theorem formalIdealAction_idelicIdeal_indep (x : IdeleGroup (𝓞 F) F) (a b : Fˣ)
    (ha : IsIdelicAdmissible I S x a) (hb : IsIdelicAdmissible I S x b) :
    formalIdealAction M places (idelicIdealPrimeTo I x a) =
      formalIdealAction M places (idelicIdealPrimeTo I x b) := by
  obtain ⟨h1, h2⟩ := idelicIdeal_div I S x a b ha hb
  have hr : (idelicIdealPrimeTo I x a)⁻¹ * idelicIdealPrimeTo I x b ∈ rayPrincipalSubgroup I S := by
    rw [mem_rayPrincipalSubgroup_iff]
    have hc : (((idelicIdealPrimeTo I x a)⁻¹ * idelicIdealPrimeTo I x b :
        idealsPrimeToLevel I) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
        toPrincipalIdeal (𝓞 F) F (a / b) := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_comm]
      exact h1
    rw [hc]
    exact h2
  rw [← formalIdealAction_ker M places, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hr
  exact hr

/-- Paper: Complete Definition III.2.4.3.1 and Lemma III.2.4.3.2, (III.2.4.3.3), p. 266. The prescription
Ψ_{I,S}(x) = Ψ_{𝔡(x,a)}, for any admissible a, defines a homomorphism from the idèle group
to the permutations of 𝒯. -/
theorem idelicAction_existsUnique :
    ∃! ψ : IdeleGroup (𝓞 F) F →* Equiv.Perm (DivisionOrbit M places),
      ∀ (x : IdeleGroup (𝓞 F) F) (a : Fˣ), IsIdelicAdmissible I S x a →
        ψ x = formalIdealAction M places (idelicIdealPrimeTo I x a) := by
  choose adm hadm using exists_isIdelicAdmissible I S
  let ψ : IdeleGroup (𝓞 F) F →* Equiv.Perm (DivisionOrbit M places) :=
    MonoidHom.mk' (fun x ↦ formalIdealAction M places (idelicIdealPrimeTo I x (adm x)))
      fun x y ↦ by
        rw [formalIdealAction_idelicIdeal_indep M places (x * y) (adm (x * y)) (adm x * adm y)
          (hadm (x * y)) (sec6_admissible_mul I S (hadm x) (hadm y)), ← map_mul]
        congr 1
        exact Subtype.ext (sec6_idelicIdeal_mul I x y (adm x) (adm y))
  have hψ : ∀ (x : IdeleGroup (𝓞 F) F) (a : Fˣ), IsIdelicAdmissible I S x a →
      ψ x = formalIdealAction M places (idelicIdealPrimeTo I x a) := fun x a ha ↦
    formalIdealAction_idelicIdeal_indep M places x (adm x) a (hadm x) ha
  refine ⟨ψ, hψ, fun ψ' hψ' ↦ MonoidHom.ext fun x ↦ ?_⟩
  rw [hψ' x (adm x) (hadm x), hψ x (adm x) (hadm x)]

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.3), p. 266. The idelic action 𝚿_{I,S} on 𝒯. -/
@[expose] def idelicAction : IdeleGroup (𝓞 F) F →* Equiv.Perm (DivisionOrbit M places) :=
  Classical.choose (idelicAction_existsUnique M places).exists

/-- Paper: Complete Definition III.2.4.3.1, (III.2.4.3.3), p. 266. 𝚿_{I,S}(x) = Ψ_{𝔡(x,a)} for admissible a. -/
theorem idelicAction_apply (x : IdeleGroup (𝓞 F) F) (a : Fˣ) (h : IsIdelicAdmissible I S x a) :
    idelicAction M places x = formalIdealAction M places (idelicIdealPrimeTo I x a) :=
  Classical.choose_spec (idelicAction_existsUnique M places).exists x a h

section PrincipalActionHelper

/-- If 𝔡(x, a) = (a)⁻¹ for an admissible a with signed residue (b, s), then 𝚿(x) is the
inverse of the translation by (b, s). -/
private theorem sec6_action_of_hsr {x : IdeleGroup (𝓞 F) F} {a : Fˣ} {b : (𝓞 F ⧸ I.val)ˣ}
    {s : Signs} (ha : IsIdelicAdmissible I S x a) (h : HasSignedResidue I S a b s)
    (hd : idelicIdeal I x a = (toPrincipalIdeal (𝓞 F) F a)⁻¹) :
    idelicAction M places x = (residueOrbitAction M places (QuotientGroup.mk (b, s)))⁻¹ := by
  rw [idelicAction_apply M places x a ha]
  have hsub : idelicIdealPrimeTo I x a =
      (⟨_, h.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I)⁻¹ := Subtype.ext hd
  rw [hsub, map_inv, formalIdealAction_principal M places a b s h]

end PrincipalActionHelper

/-- Paper: Complete Lemma III.2.4.3.2, (III.2.4.3.4), p. 266. ker 𝚿_{I,S} = F^× U(I, S). -/
theorem idelicAction_ker :
    (idelicAction M places).ker =
      IdeleGroup.principalSubgroup (𝓞 F) F ⊔ idelicRaySubgroup I S := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ fun x hx ↦ ?_)
  · obtain ⟨a, ha⟩ := exists_isIdelicAdmissible I S x
    rw [MonoidHom.mem_ker, idelicAction_apply M places x a ha, ← MonoidHom.mem_ker,
      formalIdealAction_ker, mem_rayPrincipalSubgroup_iff] at hx
    obtain ⟨z, hz, hzS, hzI⟩ := hx
    have hzI' := (rayCongruence_iff_local I z).mp hzI
    have hcz : ∀ u : HeightOneSpectrum (𝓞 F), ¬ u.asIdeal ∣ I.val →
        adicOrd u (algebraMap F (u.adicCompletion F) z) =
          adicOrd u (x.val.2 u) - adicOrd u (algebraMap F (u.adicCompletion F) a) := by
      intro u hu
      rw [← sec6_count_principal, hz]
      exact (idelicIdeal_count I x a).2 u hu
    set y := IdeleGroup.unitEmbedding (𝓞 F) F (a * z)
    have hy : y⁻¹ * x ∈ idelicRaySubgroup I S := by
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun τ hτ ↦ ?_⟩
      · have key : (y⁻¹ * x).val.2 u =
            (x.val.2 u * algebraMap F (u.adicCompletion F) (a : F)⁻¹) *
              (algebraMap F (u.adicCompletion F) (z : F))⁻¹ := by
          rw [sec6_fin_mul, sec6_fin_inv, sec6_unitEmbedding_fin, Units.val_mul, map_mul, map_inv₀,
            mul_inv]
          ring
        rw [key]
        exact sec6_levelUnit_mul I u (ha.1 u hu) (sec6_levelUnit_inv I u hu (hzI' ⟨u, hu⟩))
      · have ha0 : algebraMap F (u.adicCompletion F) (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
        have hz0 : algebraMap F (u.adicCompletion F) (z : F) ≠ 0 := (map_ne_zero _).mpr z.ne_zero
        refine sec6_valued_eq_one_of_adicOrd (sec6_fin_ne_zero _ u) ?_
        rw [sec6_fin_mul, sec6_fin_inv, sec6_unitEmbedding_fin, Units.val_mul, map_mul,
          sec6_adicOrd_mul u (inv_ne_zero (mul_ne_zero ha0 hz0)) (sec6_fin_ne_zero x u),
          sec6_adicOrd_inv u (mul_ne_zero ha0 hz0), sec6_adicOrd_mul u ha0 hz0, hcz u hu]
        ring
      · have key : idelicRealPart τ (y⁻¹ * x) =
            (idelicRealPart τ x / InfinitePlace.embedding_of_isReal τ.property (a : F)) /
              InfinitePlace.embedding_of_isReal τ.property (z : F) := by
          rw [sec6_real_mul, sec6_real_inv, sec6_unitEmbedding_real, Units.val_mul, map_mul]
          ring
        rw [key]
        exact div_pos (ha.2 τ hτ) (hzS τ hτ)
    have hxy : x = y * (y⁻¹ * x) := by group
    rw [hxy]
    exact Subgroup.mul_mem_sup ⟨a * z, rfl⟩ hy
  · rintro _ ⟨c, rfl⟩
    have ha : IsIdelicAdmissible I S (IdeleGroup.unitEmbedding (𝓞 F) F c) c := by
      refine ⟨fun u _ ↦ ?_, fun τ _ ↦ ?_⟩
      · rw [sec6_unitEmbedding_fin, map_inv₀,
          mul_inv_cancel₀ ((map_ne_zero _).mpr c.ne_zero)]
        exact sec6_levelUnit_one I u
      · rw [sec6_unitEmbedding_real, div_self ((map_ne_zero _).mpr c.ne_zero)]
        exact one_pos
    rw [MonoidHom.mem_ker, idelicAction_apply M places _ c ha]
    have h1 : idelicIdealPrimeTo I (IdeleGroup.unitEmbedding (𝓞 F) F c) c = 1 :=
      Subtype.ext (sec6_idelicIdeal_eq I (fun u _ ↦ FractionalIdeal.count_one F u) fun u _ ↦ by
        rw [OneMemClass.coe_one, Units.val_one, FractionalIdeal.count_one,
          sec6_unitEmbedding_fin, sub_self])
    rw [h1, map_one]
  · have ha : IsIdelicAdmissible I S x 1 := by
      refine ⟨fun u hu ↦ ?_, fun τ hτ ↦ ?_⟩
      · rw [Units.val_one, inv_one, map_one, mul_one]
        exact hx.1 u hu
      · rw [Units.val_one, map_one, div_one]
        exact hx.2.2 τ hτ
    rw [MonoidHom.mem_ker, idelicAction_apply M places _ 1 ha]
    have h1 : idelicIdealPrimeTo I x 1 = 1 :=
      Subtype.ext (sec6_idelicIdeal_eq I (fun u _ ↦ FractionalIdeal.count_one F u) fun u hu ↦ by
        rw [OneMemClass.coe_one, Units.val_one, FractionalIdeal.count_one, Units.val_one, map_one,
          sec6_adicOrd_one, sub_zero, adicOrd, hx.2.1 u hu, WithZero.log_one, neg_zero])
    rw [h1, map_one]

/-- Paper: Complete Lemma III.2.4.3.2, p. 266. 𝚿_{I,S} is continuous for the discrete topology on the
finite permutation group. -/
theorem idelicAction_continuous :
    @Continuous (IdeleGroup (𝓞 F) F) (Equiv.Perm (DivisionOrbit M places)) _ ⊥
      (idelicAction M places) := by
  have hker : IsOpen ((idelicAction M places).ker : Set (IdeleGroup (𝓞 F) F)) := by
    refine Subgroup.isOpen_mono ?_ (idelicRaySubgroup_isOpen I S)
    rw [idelicAction_ker]
    exact le_sup_right
  refine continuous_def.mpr fun s _ ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have ho : IsOpen {y : IdeleGroup (𝓞 F) F | x⁻¹ * y ∈ (idelicAction M places).ker} :=
    hker.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (ho.mem_nhds (by simp)) fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hy
  rw [Set.mem_preimage, ← hy]
  exact hx

section AwayHelper

/-- The contribution of a finite place away from I (proof of `idelicAction_away`). -/
private theorem sec6_idelicAction_away (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
    (z : (v.adicCompletion F)ˣ) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) =
      formalIdealAction M places (primeToLevel I v hv) ^ adicOrd v (z : v.adicCompletion F) := by
  have hne : ∀ u : HeightOneSpectrum (𝓞 F), u.asIdeal ∣ I.val → u ≠ v := fun u hu huv ↦
    hv (huv ▸ hu)
  have ha : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) 1 := by
    refine ⟨fun u hu ↦ ?_, fun τ _ ↦ ?_⟩
    · rw [sec6_ofAdic_ne v u z (hne u hu), Units.val_one, inv_one, map_one, mul_one]
      exact sec6_levelUnit_one I u
    · rw [sec6_ofAdic_real, Units.val_one, map_one, div_one]
      exact one_pos
  rw [idelicAction_apply M places _ 1 ha, ← map_zpow]
  congr 1
  refine Subtype.ext (sec6_idelicIdeal_eq I (fun u hu ↦ ?_) fun u hu ↦ ?_)
  · rw [SubgroupClass.coe_zpow, primeToLevel_val, Units.val_zpow_eq_zpow_val,
      FractionalIdeal.coe_mk0, FractionalIdeal.count_zpow,
      show (((primeIdeal v : Ideal (𝓞 F))) : FractionalIdeal (𝓞 F)⁰ F) =
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) from rfl,
      FractionalIdeal.count_maximal_coprime F u (hne u hu).symm, mul_zero]
  · rw [SubgroupClass.coe_zpow, primeToLevel_val, Units.val_zpow_eq_zpow_val,
      FractionalIdeal.coe_mk0, FractionalIdeal.count_zpow,
      show (((primeIdeal v : Ideal (𝓞 F))) : FractionalIdeal (𝓞 F)⁰ F) =
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) from rfl, Units.val_one, map_one,
      sec6_adicOrd_one, sub_zero]
    by_cases huv : u = v
    · subst huv
      rw [FractionalIdeal.count_self, mul_one, sec6_ofAdic_same]
    · rw [FractionalIdeal.count_maximal_coprime F u (Ne.symm huv), mul_zero,
        sec6_ofAdic_ne v u z huv, sec6_adicOrd_one]

end AwayHelper

/-- Paper: Complete Lemma III.2.4.3.2, (III.2.4.3.4), p. 266. 𝔸_F^×/(F^× U(I, S)) ≃ Ψ(𝓘(I)), induced by 𝚿_{I,S}. -/
theorem idelicAction_quotientEquiv :
    ∃ e : (IdeleGroup (𝓞 F) F ⧸ (IdeleGroup.principalSubgroup (𝓞 F) F ⊔ idelicRaySubgroup I S)) ≃*
        (formalIdealAction M places).range,
      ∀ x : IdeleGroup (𝓞 F) F,
        (e (QuotientGroup.mk x) : Equiv.Perm (DivisionOrbit M places)) = idelicAction M places x := by
  have hrange : (idelicAction M places).range = (formalIdealAction M places).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, ha⟩ := exists_isIdelicAdmissible I S x
      exact ⟨idelicIdealPrimeTo I x a, (idelicAction_apply M places x a ha).symm⟩
    · rintro _ ⟨J, rfl⟩
      let K : Subgroup (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
        ((idelicAction M places).range.comap (formalIdealAction M places)).map
          (idealsPrimeToLevel I).subtype
      have hK : ∀ w : HeightOneSpectrum (𝓞 F), ¬ w.asIdeal ∣ I.val →
          FractionalIdeal.mk0 F (primeIdeal w) ∈ K := by
        intro w hw
        obtain ⟨z, hz⟩ := HeightOneSpectrum.exists_unit_valued_eq_exp F (v := w) (-1)
        refine ⟨primeToLevel I w hw, ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F w z, ?_⟩, rfl⟩
        rw [sec6_idelicAction_away M places w hw z, adicOrd, hz, WithZero.log_exp, neg_neg, zpow_one]
      obtain ⟨J', hJ', hJJ'⟩ :=
        sec6_mem_of_count' I K hK (sec6_count_eq_zero_of_mem I J.property)
      have hJ'J : J' = J := Subtype.ext hJJ'
      rw [← hJ'J]
      exact hJ'
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (idelicAction_ker M places).symm).trans
    ((QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr hrange)), fun x ↦ rfl⟩

/-- Paper: Complete Lemma III.2.4.3.3, p. 267. At a finite v ∤ I the contribution of z ∈ F_v^× is
Ψ_{𝔭_v}^{v(z)}. -/
theorem idelicAction_away (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
    (z : (v.adicCompletion F)ˣ) :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) =
      formalIdealAction M places (primeToLevel I v hv) ^ adicOrd v (z : v.adicCompletion F) :=
  sec6_idelicAction_away M places v hv z

/-- Paper: Complete Lemma III.2.4.3.3, p. 267. At v ∣ I the contribution of a unit z ∈ 𝒪_{F_v}^× acts by
[z⁻¹] on the v-division points and fixes the other division points and the signs. Here
[z⁻¹] is realized by a global x ∈ A with x ≡ z⁻¹ mod 𝔭_v^{m_v} and x ≡ 1 at the other
primes of I, so the contribution is translation by the class of (x̄, 1) in C_{I,S}. -/
theorem idelicAction_level_unit (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    (z : (v.adicCompletionIntegers F)ˣ) (x : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk I.val x))
    (hxv : algebraMap (𝓞 F) (v.adicCompletionIntegers F) x * z - 1 ∈ localLevelIdeal I v)
    (hxo : ∀ v' : HeightOneSpectrum (𝓞 F), v'.asIdeal ∣ I.val → v' ≠ v →
      algebraMap (𝓞 F) (v'.adicCompletionIntegers F) x - 1 ∈ localLevelIdeal I v') :
    idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).toMonoidHom z)) =
      residueOrbitAction M places (QuotientGroup.mk (hx.unit, 1)) := by
  set Z := Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).toMonoidHom z
  have hZ : (Z : v.adicCompletion F) = ((z : v.adicCompletionIntegers F) : v.adicCompletion F) :=
    rfl
  have hx0 : (x : F) ≠ 0 := by
    intro h0
    have hx0' : x = 0 := RingOfIntegers.coe_injective (h0.trans (map_zero _).symm)
    rw [hx0', map_zero, isUnit_zero_iff, ← map_zero (Ideal.Quotient.mk I.val), ← map_one
      (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, zero_sub, neg_mem_iff, ← Ideal.eq_top_iff_one]
      at hx
    exact v.isPrime.ne_top (eq_top_iff.mpr (hx ▸ Ideal.le_of_dvd hv))
  set X : Fˣ := Units.mk0 (x : F) hx0
  obtain ⟨a, h⟩ := exists_hasSignedResidue I S hx.unit⁻¹ 1
  have haX : ∀ u : HeightOneSpectrum (𝓞 F), u.asIdeal ∣ I.val →
      IsLevelPrincipalUnit I u (algebraMap F (u.adicCompletion F) ((a * X : Fˣ) : F)) := by
    obtain ⟨⟨n, d, hd0, hdu, hn, hnb⟩, -⟩ := h
    refine fun u hu ↦ (rayCongruence_iff_local I (a * X)).mp ⟨n * x, d, hd0, hdu, ?_, ?_⟩ ⟨u, hu⟩
    · rw [show ((n * x : 𝓞 F) : F) = (n : F) * (x : F) from rfl, hn, Units.val_mul,
        Units.val_mk0]
      ring
    · rw [← Ideal.Quotient.eq, map_mul, hnb]
      linear_combination (Ideal.Quotient.mk I.val d) * hx.val_inv_mul
  have hX : ∀ u : HeightOneSpectrum (𝓞 F), u.asIdeal ∣ I.val → u ≠ v →
      IsLevelPrincipalUnit I u (algebraMap F (u.adicCompletion F) (X : F)) := fun u hu huv ↦
    ⟨algebraMap (𝓞 F) (u.adicCompletionIntegers F) x, sec6_coe_algebraMap u x, hxo u hu huv⟩
  have hXZ : IsLevelPrincipalUnit I v
      (algebraMap F (v.adicCompletion F) (X : F) * (Z : v.adicCompletion F)) :=
    ⟨algebraMap (𝓞 F) (v.adicCompletionIntegers F) x * z, by
      rw [show ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) x * z :
          v.adicCompletionIntegers F) : v.adicCompletion F) =
          ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) x : v.adicCompletionIntegers F) :
            v.adicCompletion F) * ((z : v.adicCompletionIntegers F) : v.adicCompletion F) from rfl,
        sec6_coe_algebraMap, hZ]
      rfl, hxv⟩
  have hXne : ∀ u : HeightOneSpectrum (𝓞 F), algebraMap F (u.adicCompletion F) (X : F) ≠ 0 :=
    fun u ↦ (map_ne_zero _).mpr X.ne_zero
  have hane : ∀ u : HeightOneSpectrum (𝓞 F), algebraMap F (u.adicCompletion F) (a : F) ≠ 0 :=
    fun u ↦ (map_ne_zero _).mpr a.ne_zero
  have ha : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v Z) a := by
    refine ⟨fun u hu ↦ ?_, fun τ hτ ↦ ?_⟩
    · by_cases huv : u = v
      · subst huv
        have key : (IdeleGroup.ofAdicCompletion (𝓞 F) F u Z).val.2 u *
            algebraMap F (u.adicCompletion F) (a : F)⁻¹ =
            (algebraMap F (u.adicCompletion F) (X : F) * (Z : u.adicCompletion F)) *
              (algebraMap F (u.adicCompletion F) ((a * X : Fˣ) : F))⁻¹ := by
          rw [sec6_ofAdic_same, Units.val_mul, map_mul, map_inv₀]
          field_simp [hXne u, hane u]
        rw [key]
        exact sec6_levelUnit_mul I u hXZ (sec6_levelUnit_inv I u hu (haX u hu))
      · have key : (IdeleGroup.ofAdicCompletion (𝓞 F) F v Z).val.2 u *
            algebraMap F (u.adicCompletion F) (a : F)⁻¹ =
            algebraMap F (u.adicCompletion F) (X : F) *
              (algebraMap F (u.adicCompletion F) ((a * X : Fˣ) : F))⁻¹ := by
          rw [sec6_ofAdic_ne v u Z huv, Units.val_mul, map_mul, map_inv₀]
          field_simp [hXne u, hane u]
        rw [key]
        exact sec6_levelUnit_mul I u (hX u hu huv) (sec6_levelUnit_inv I u hu (haX u hu))
    · have hs := sec6_sign_of_hsr I S h ⟨τ, hτ⟩
      rw [Pi.one_apply, Units.val_one, sign_eq_one_iff] at hs
      rw [sec6_ofAdic_real]
      exact div_pos one_pos hs
  have hZ1 : Valued.v (Z : v.adicCompletion F) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp z.isUnit
  have hd := sec6_idelicIdeal_eq_inv I (x := IdeleGroup.ofAdicCompletion (𝓞 F) F v Z)
    (fun u hu ↦ sec6_ofAdic_ne v u Z fun huv ↦ hu (huv ▸ hv)) fun u hu ↦ by
      rw [← sec6_adicOrd_eq_of_levelUnit I u hu (ha.1 u hu)]
      by_cases huv : u = v
      · subst huv
        rw [sec6_ofAdic_same, adicOrd, hZ1, WithZero.log_one, neg_zero]
      · rw [sec6_ofAdic_ne v u Z huv, sec6_adicOrd_one]
  have hq : ((hx.unit⁻¹, 1) : (𝓞 F ⧸ I.val)ˣ × Signs)⁻¹ = (hx.unit, 1) := by
    rw [Prod.inv_mk, inv_inv, inv_one]
  rw [sec6_action_of_hsr M places ha h hd]
  conv_rhs => rw [← hq]
  exact (map_inv (residueOrbitAction M places) _).symm

/-- Paper: Complete Lemma III.2.4.3.3, proof, (III.2.4.3.6), p. 267. For arbitrary z ∈ F_v^× at v ∣ I and an
admissible a, 𝔡(j_v(z), a) = 𝔭_v^{v(z)} (a)⁻¹. -/
theorem idelicIdeal_level (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    (z : (v.adicCompletion F)ˣ) (a : Fˣ)
    (h : IsIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a) :
    idelicIdeal I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a =
      FractionalIdeal.mk0 F (primeIdeal v) ^ adicOrd v (z : v.adicCompletion F) *
        (toPrincipalIdeal (𝓞 F) F a)⁻¹ := by
  have hcount : ∀ u : HeightOneSpectrum (𝓞 F), FractionalIdeal.count F u
      ((FractionalIdeal.mk0 F (primeIdeal v) ^ adicOrd v (z : v.adicCompletion F) *
        (toPrincipalIdeal (𝓞 F) F a)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) =
      adicOrd v (z : v.adicCompletion F) *
          FractionalIdeal.count F u (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) -
        adicOrd u (algebraMap F (u.adicCompletion F) a) := by
    intro u
    rw [Units.val_mul, FractionalIdeal.count_mul F u (Units.ne_zero _) (Units.ne_zero _),
      Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0, FractionalIdeal.count_zpow,
      show (((primeIdeal v : Ideal (𝓞 F))) : FractionalIdeal (𝓞 F)⁰ F) =
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) from rfl, Units.val_inv_eq_inv_val,
      FractionalIdeal.count_inv, sec6_count_principal, ← sub_eq_add_neg]
  refine sec6_idelicIdeal_eq I (fun u hu ↦ ?_) fun u hu ↦ ?_
  · rw [hcount, ← sec6_adicOrd_eq_of_levelUnit I u hu (h.1 u hu)]
    by_cases huv : u = v
    · subst huv
      rw [FractionalIdeal.count_self, mul_one, sec6_ofAdic_same, sub_self]
    · rw [FractionalIdeal.count_maximal_coprime F u (Ne.symm huv), mul_zero,
        sec6_ofAdic_ne v u z huv, sec6_adicOrd_one, sub_self]
  · have huv : u ≠ v := fun huv ↦ hu (huv ▸ hv)
    rw [hcount, FractionalIdeal.count_maximal_coprime F u (Ne.symm huv), mul_zero,
      sec6_ofAdic_ne v u z huv, sec6_adicOrd_one]

/-- Paper: Complete Lemma III.2.4.3.3, proof, p. 267. At v ∣ I the contribution of z ∈ F_v^× takes the
component γ to γσ_v^{v(z)}. -/
theorem idelicAction_level_component (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal ∣ I.val)
    (z : (v.adicCompletion F)ˣ) (T : DivisionOrbit M places) :
    (idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) T).component =
      T.component * g.sigma (primeIdeal v) ^ adicOrd v (z : v.adicCompletion F) := by
  obtain ⟨a, ha⟩ := exists_isIdelicAdmissible I S (IdeleGroup.ofAdicCompletion (𝓞 F) F v z)
  rw [idelicAction_apply M places _ a ha, formalIdealAction_component]
  congr 1
  have hP : ClassGroup.mk F (toPrincipalIdeal (𝓞 F) F a) = 1 := by
    rw [ClassGroup.mk_eq_one_iff, coe_toPrincipalIdeal,
      FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ⟨⟨_, rfl⟩⟩
  rw [show (idelicIdealPrimeTo I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a).val =
      idelicIdeal I (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) a from rfl,
    idelicIdeal_level v hv z a ha, map_mul, map_zpow, map_inv, hP, inv_one, mul_one,
    ClassGroup.mk_mk0, map_zpow]
  rfl

/-- Paper: Complete Lemma III.2.4.3.3, p. 267. At a real τ ∈ S the contribution of z ∈ F_τ^× multiplies the
τ-component of the sign by sgn(z): it is translation by the class of (1, t), where t is
sgn(z) at τ and + elsewhere. -/
theorem idelicAction_real (τ : S) (z : (τ.val.val.Completion)ˣ) (t : Signs)
    (ht : (t τ : SignType) = SignType.sign
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal τ.val.property (z : τ.val.val.Completion)))
    (ht' : ∀ τ' : S, τ' ≠ τ → t τ' = 1) :
    idelicAction M places (IdeleGroup.ofCompletion (𝓞 F) F τ.val.val z) =
      residueOrbitAction M places (QuotientGroup.mk (1, t)) := by
  obtain ⟨a, h⟩ := exists_hasSignedResidue I S 1 t
  have hL := sec6_levelUnit_of_hsr I S h
  have ha : IsIdelicAdmissible I S (IdeleGroup.ofCompletion (𝓞 F) F τ.val.val z) a := by
    refine ⟨fun u hu ↦ ?_, fun τ' hτ' ↦ ?_⟩
    · rw [sec6_ofCompletion_fin, one_mul, map_inv₀]
      exact sec6_levelUnit_inv I u hu (hL u hu)
    · have ha0 : InfinitePlace.embedding_of_isReal τ'.property (a : F) ≠ 0 :=
        (map_ne_zero _).mpr a.ne_zero
      by_cases hτ'τ : τ' = τ.val
      · subst hτ'τ
        have hs := sec6_sign_of_hsr I S h τ
        rw [ht] at hs
        rw [idelicRealPart, sec6_ofCompletion_same]
        set p := InfinitePlace.Completion.extensionEmbeddingOfIsReal τ.val.property
          (z : τ.val.val.Completion)
        set q := InfinitePlace.embedding_of_isReal τ.val.property (a : F)
        rcases lt_or_gt_of_ne ha0 with hq | hq
        · rw [sign_neg hq, eq_comm, sign_eq_neg_one_iff] at hs
          exact div_pos_of_neg_of_neg hs hq
        · rw [sign_pos hq, eq_comm, sign_eq_one_iff] at hs
          exact div_pos hs hq
      · have hne : (⟨τ', hτ'⟩ : S) ≠ τ := fun h' ↦ hτ'τ (congrArg Subtype.val h')
        have hs := sec6_sign_of_hsr I S h ⟨τ', hτ'⟩
        rw [ht' _ hne, Units.val_one, sign_eq_one_iff] at hs
        rw [idelicRealPart, sec6_ofCompletion_ne τ.val.val τ'.val z
          (fun h' ↦ hτ'τ (Subtype.ext h')), map_one]
        exact div_pos one_pos hs
  have hd := sec6_idelicIdeal_eq_inv I (fun u _ ↦ sec6_ofCompletion_fin τ.val.val z u)
    fun u hu ↦ sec6_adicOrd_eq_zero_of_levelUnit I hu (hL u hu)
  have hq : ((1, t) : (𝓞 F ⧸ I.val)ˣ × Signs)⁻¹ = (1, t) := by
    rw [Prod.inv_mk, inv_one]
    congr 1
    funext τ'
    exact sec6_signType_inv (t τ')
  rw [sec6_action_of_hsr M places ha h hd]
  conv_rhs => rw [← hq]
  exact (map_inv (residueOrbitAction M places) _).symm

/-- Paper: Complete Lemma III.2.4.3.3, p. 267. The archimedean places outside S act trivially. -/
theorem idelicAction_infinite_other (w : InfinitePlace F) (hw : ∀ τ ∈ S, τ.val ≠ w)
    (z : w.Completionˣ) :
    idelicAction M places (IdeleGroup.ofCompletion (𝓞 F) F w z) = 1 := by
  have ha : IsIdelicAdmissible I S (IdeleGroup.ofCompletion (𝓞 F) F w z) 1 := by
    refine ⟨fun u _ ↦ ?_, fun τ hτ ↦ ?_⟩
    · rw [sec6_ofCompletion_fin, Units.val_one, inv_one, map_one, mul_one]
      exact sec6_levelUnit_one I u
    · rw [Units.val_one, map_one, div_one, idelicRealPart,
        sec6_ofCompletion_ne w τ.val z (hw τ hτ), map_one]
      exact one_pos
  rw [idelicAction_apply M places _ 1 ha]
  have h1 : idelicIdealPrimeTo I (IdeleGroup.ofCompletion (𝓞 F) F w z) 1 = 1 :=
    Subtype.ext (sec6_idelicIdeal_eq I (fun u _ ↦ FractionalIdeal.count_one F u) fun u _ ↦ by
      rw [OneMemClass.coe_one, Units.val_one, FractionalIdeal.count_one, sec6_ofCompletion_fin,
        Units.val_one, map_one, sub_self])
  rw [h1, map_one]

/-- Paper: Complete Lemma III.2.4.3.4, (III.2.4.3.7), p. 267. For c ∈ F^× (written `b` below, as `c` names the coherent family), ∏_v 𝚿_{I,S}(j_v(c)) = 1. Only the
primes of I, the places with v(c) ≠ 0, and the archimedean places can contribute; the
product is taken over any finite set T of finite places containing these together with all
archimedean places (the factors commute, being values of a homomorphism on an abelian
group). -/
theorem idelicAction_principal_product (b : Fˣ) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hTI : ∀ v, v.asIdeal ∣ I.val → v ∈ T)
    (hTc : ∀ v, adicOrd v (algebraMap F (v.adicCompletion F) b) ≠ 0 → v ∈ T) :
    (∀ v ∉ T, idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)) = 1) ∧
      T.noncommProd (fun v ↦ idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)))
          (fun _ _ _ _ _ ↦ (Commute.all _ _).map _) *
        Finset.univ.noncommProd (fun w : InfinitePlace F ↦ idelicAction M places
          (IdeleGroup.ofCompletion (𝓞 F) F w (Units.map (algebraMap F w.Completion).toMonoidHom b)))
          (fun _ _ _ _ _ ↦ (Commute.all _ _).map _) = 1 := by
  classical
  refine ⟨fun v hv ↦ ?_, ?_⟩
  · have hvI : ¬ v.asIdeal ∣ I.val := fun h ↦ hv (hTI v h)
    have h0 : adicOrd v (algebraMap F (v.adicCompletion F) b) = 0 := by
      by_contra h
      exact hv (hTc v h)
    rw [idelicAction_away M places v hvI]
    exact (congrArg _ h0).trans (zpow_zero _)
  · have e1 : T.noncommProd (fun v ↦ idelicAction M places (IdeleGroup.ofAdicCompletion (𝓞 F) F v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)))
          (fun _ _ _ _ _ ↦ (Commute.all _ _).map _) =
        idelicAction M places (T.prod fun v ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v
          (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)) := by
      rw [← Finset.noncommProd_eq_prod]
      exact (Finset.map_noncommProd _ _ _ _).symm
    have e2 : Finset.univ.noncommProd (fun w : InfinitePlace F ↦ idelicAction M places
          (IdeleGroup.ofCompletion (𝓞 F) F w (Units.map (algebraMap F w.Completion).toMonoidHom b)))
          (fun _ _ _ _ _ ↦ (Commute.all _ _).map _) =
        idelicAction M places (Finset.univ.prod fun w : InfinitePlace F ↦
          IdeleGroup.ofCompletion (𝓞 F) F w (Units.map (algebraMap F w.Completion).toMonoidHom b)) := by
      rw [← Finset.noncommProd_eq_prod]
      exact (Finset.map_noncommProd _ _ _ _).symm
    rw [e1, e2, ← map_mul]
    set y := T.prod (fun v ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom b)) *
      Finset.univ.prod (fun w : InfinitePlace F ↦ IdeleGroup.ofCompletion (𝓞 F) F w
        (Units.map (algebraMap F w.Completion).toMonoidHom b))
    have hy2 : ∀ u, y.val.2 u = if u ∈ T then algebraMap F (u.adicCompletion F) b else 1 := by
      intro u
      rw [sec6_fin_mul, sec6_prod_ofAdic_fin, sec6_prod_ofCompletion_fin]
      exact mul_one _
    have hy1 : y.val.1 = (IdeleGroup.unitEmbedding (𝓞 F) F b).val.1 := by
      funext w'
      rw [Units.val_mul, Prod.fst_mul, sec6_prod_ofAdic_inf, one_mul,
        sec6_prod_ofCompletion_inf, ite_eq_left (Finset.mem_univ _)]
      rfl
    have hr : (IdeleGroup.unitEmbedding (𝓞 F) F b)⁻¹ * y ∈ idelicRaySubgroup I S := by
      have hb0 : ∀ u : HeightOneSpectrum (𝓞 F), algebraMap F (u.adicCompletion F) (b : F) ≠ 0 :=
        fun u ↦ (map_ne_zero _).mpr b.ne_zero
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun τ hτ ↦ ?_⟩
      · rw [sec6_fin_mul, sec6_fin_inv, sec6_unitEmbedding_fin, hy2, ite_eq_left (hTI u hu),
          inv_mul_cancel₀ (hb0 u)]
        exact sec6_levelUnit_one I u
      · rw [sec6_fin_mul, sec6_fin_inv, sec6_unitEmbedding_fin, hy2]
        by_cases huT : u ∈ T
        · rw [ite_eq_left huT, inv_mul_cancel₀ (hb0 u), map_one]
        · have h0 : adicOrd u (algebraMap F (u.adicCompletion F) b) = 0 := by
            by_contra h
            exact huT (hTc u h)
          rw [ite_eq_right huT, mul_one, map_inv₀, sec6_valued_eq_one_of_adicOrd (hb0 u) h0, inv_one]
      · rw [sec6_real_mul, sec6_real_inv, show idelicRealPart τ y =
          idelicRealPart τ (IdeleGroup.unitEmbedding (𝓞 F) F b) by
            rw [idelicRealPart, idelicRealPart, hy1], inv_mul_cancel₀]
        · exact one_pos
        · rw [sec6_unitEmbedding_real]
          exact (map_ne_zero _).mpr b.ne_zero
    have hyr : y = IdeleGroup.unitEmbedding (𝓞 F) F b *
        ((IdeleGroup.unitEmbedding (𝓞 F) F b)⁻¹ * y) := by group
    rw [hyr, ← MonoidHom.mem_ker, idelicAction_ker]
    exact Subgroup.mul_mem_sup ⟨b, rfl⟩ hr

end IdelicAction

section RationalHelpers

/-- The units of `𝓞 ℚ` are `±1`. -/
private theorem sec6_ratUnits (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  let f := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (f e) with h | h
  · exact Or.inl (f.injective (h.trans (map_one f).symm))
  · refine Or.inr (f.injective (h.trans (Units.ext ?_)))
    simp [f]

/-- The real place of `ℚ`. -/
private def sec6_ratReal : {τ : InfinitePlace ℚ // τ.IsReal} :=
  ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩

/-- The prime `(3)` of `𝓞 ℚ`. -/
private theorem sec6_exists_prime_three :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} := by
  let J : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have : J.IsPrime := (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr Int.prime_three
  let e := Rat.ringOfIntegersEquiv.symm
  have hJ : Ideal.map e J = Ideal.span {(3 : 𝓞 ℚ)} := by
    change Ideal.map e (Ideal.span {(3 : ℤ)}) = _
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  have h3 : (3 : 𝓞 ℚ) ≠ 0 := fun h ↦ by
    have h' := congrArg Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_zero] at h'
    exact absurd h' (by decide)
  exact ⟨⟨Ideal.map e J, Ideal.map_isPrime_of_equiv (I := J) e, by
    rw [hJ]
    exact fun h ↦ h3 (Ideal.span_singleton_eq_bot.mp h)⟩, hJ⟩

/-- `3 ∤ 2` in `𝓞 ℚ`. -/
private theorem sec6_two_notMem_three : (2 : 𝓞 ℚ) ∉ Ideal.span {(3 : 𝓞 ℚ)} := by
  rw [Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd Rat.ringOfIntegersEquiv h
  rw [map_ofNat, map_ofNat] at h'
  exact absurd h' (by decide)

/-- An element of `𝓞 F` invertible modulo `v` maps to a unit of `𝒪_v`. -/
private theorem sec6_isUnit_algebraMap {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {y u : 𝓞 F} (h : u * y - 1 ∈ v.asIdeal) :
    IsUnit (algebraMap (𝓞 F) (v.adicCompletionIntegers F) y) := by
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hy
  have h1 := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) h
  rw [HeightOneSpectrum.map_asIdeal_adicCompletionIntegers, map_sub, map_mul, map_one] at h1
  have h2 := Ideal.sub_mem _ (Ideal.mul_mem_left _ (algebraMap (𝓞 F) _ u) hy) h1
  rw [sub_sub_cancel] at h2
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h2)

/-- At a prime whose square does not divide `I`, the multiplicity is at most one. -/
private theorem sec6_multiplicity_le_one {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (h : ¬ v.asIdeal ^ 2 ∣ I.val) :
    multiplicity v.asIdeal I.val ≤ 1 :=
  Nat.lt_succ_iff.mp (((FiniteMultiplicity.of_prime_left
    (Ideal.prime_of_isPrime v.ne_bot v.isPrime)
    (nonZeroDivisors.ne_zero I.property)).multiplicity_lt_iff_not_dvd).mpr h)

/-- At a prime of multiplicity at most one in `I`, every element of `v` lies in the local
level ideal. -/
private theorem sec6_mem_localLevelIdeal {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) (hm : multiplicity v.asIdeal I.val ≤ 1)
    {y : 𝓞 F} (hy : y ∈ v.asIdeal) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) y ∈ localLevelIdeal I v :=
  Ideal.mem_map_of_mem _ (Ideal.pow_le_pow_right hm (by rwa [pow_one]))

/-- Divisibility of integers in `𝓞 ℚ`. -/
private theorem sec6_ratDvd {a b : ℤ} : (b : 𝓞 ℚ) ∣ (a : 𝓞 ℚ) ↔ b ∣ a := by
  rw [← map_dvd_iff Rat.ringOfIntegersEquiv, map_intCast, map_intCast, Int.cast_id, Int.cast_id]

/-- Membership of integers in principal ideals of `𝓞 ℚ`. -/
private theorem sec6_ratMem {a b : ℤ} : (a : 𝓞 ℚ) ∈ Ideal.span {(b : 𝓞 ℚ)} ↔ b ∣ a := by
  rw [Ideal.mem_span_singleton, sec6_ratDvd]

/-- Divisibility of principal ideals of `𝓞 ℚ` generated by integers. -/
private theorem sec6_ratSpanDvd {a b : ℤ} :
    Ideal.span {(b : 𝓞 ℚ)} ∣ Ideal.span {(a : 𝓞 ℚ)} ↔ b ∣ a := by
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd, sec6_ratDvd]

/-- Congruence modulo `15` in `𝓞 ℚ`. -/
private theorem sec6_ratQuot {J : Ideal (𝓞 ℚ)} (hJ : J = Ideal.span {(15 : 𝓞 ℚ)}) (a b : ℤ) :
    Ideal.Quotient.mk J (a : 𝓞 ℚ) = Ideal.Quotient.mk J (b : 𝓞 ℚ) ↔ (15 : ℤ) ∣ a - b := by
  rw [Ideal.Quotient.eq, hJ, ← Int.cast_sub, show (15 : 𝓞 ℚ) = ((15 : ℤ) : 𝓞 ℚ) by norm_num,
    sec6_ratMem]

/-- An integer with an inverse modulo `15` is a unit of `𝓞 ℚ ⧸ (15)`. -/
private theorem sec6_ratIsUnit {J : Ideal (𝓞 ℚ)} (hJ : J = Ideal.span {(15 : 𝓞 ℚ)}) (a b : ℤ)
    (h : (15 : ℤ) ∣ a * b - 1) : IsUnit (Ideal.Quotient.mk J (a : 𝓞 ℚ)) :=
  IsUnit.of_mul_eq_one (Ideal.Quotient.mk J (b : 𝓞 ℚ)) (by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), ← Int.cast_mul, ← Int.cast_one (R := 𝓞 ℚ),
      sec6_ratQuot hJ]
    exact h)

/-- The primes of `𝓞 ℚ` dividing `(15)` are `(3)` and `(5)`. -/
private theorem sec6_ratPrime_of_dvd15 (v v₃ v₅ : HeightOneSpectrum (𝓞 ℚ))
    (h₃ : v₃.asIdeal = Ideal.span {(3 : 𝓞 ℚ)}) (h₅ : v₅.asIdeal = Ideal.span {(5 : 𝓞 ℚ)})
    (hv : v.asIdeal ∣ Ideal.span {(15 : 𝓞 ℚ)}) : v = v₃ ∨ v = v₅ := by
  rw [show (15 : 𝓞 ℚ) = 3 * 5 by norm_num, ← Ideal.span_singleton_mul_span_singleton, ← h₃,
    ← h₅] at hv
  rcases (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_or_dvd hv with h | h
  · rw [Ideal.dvd_iff_le] at h
    exact Or.inl (HeightOneSpectrum.ext (v₃.isMaximal.eq_of_le v.isPrime.ne_top h).symm)
  · rw [Ideal.dvd_iff_le] at h
    exact Or.inr (HeightOneSpectrum.ext (v₅.isMaximal.eq_of_le v.isPrime.ne_top h).symm)

end RationalHelpers

section RationalIdeles

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})

/-- Paper: Complete Definition III.2.4.3.1 and Lemma III.2.4.3.2, p. 266. Non-vacuity over ℚ with I = (3) and the
real place: for x = j_3(2) the element a = 2 is admissible, 𝔡(x, 2) = (2)⁻¹, x ∉ U(I, S),
the principal idèle −1 is not in U(I, S) (negative at ∞), and 𝚿_{I,S}(x) is nontrivial. -/
theorem rationalIdelicWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c) (I : (Ideal (𝓞 ℚ))⁰)
      (places : DivisionPlaces ℚ I (Set.univ : Set RealPlaces)) (v : HeightOneSpectrum (𝓞 ℚ)),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧ v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
      let two : ℚˣ := Units.mk0 2 two_ne_zero
      let x := IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v
        (Units.map (algebraMap ℚ (v.adicCompletion ℚ)).toMonoidHom two)
      IsIdelicAdmissible I Set.univ x two ∧
      idelicIdeal I x two = toPrincipalIdeal (𝓞 ℚ) ℚ two⁻¹ ∧
      x ∉ idelicRaySubgroup I Set.univ ∧
      IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ (-1) ∉ idelicRaySubgroup I Set.univ ∧
      idelicAction M places x ≠ 1 := by
  obtain ⟨g, c, M, I, places, hI, -, -, -⟩ := rationalThreeActionWitness
  obtain ⟨v, hv⟩ := sec6_exists_prime_three
  refine ⟨g, c, M, I, places, v, hI, hv, ?_⟩
  intro two x
  have hvI : v.asIdeal ∣ I.val := by rw [hv, hI]
  have huv : ∀ u : HeightOneSpectrum (𝓞 ℚ), u.asIdeal ∣ I.val → u = v := fun u hu ↦ by
    rw [hI, ← hv, Ideal.dvd_iff_le] at hu
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top hu).symm
  have htwo : ((two : ℚˣ) : ℚ) = ((2 : 𝓞 ℚ) : ℚ) := by
    rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, map_ofNat]
  have h20 : (2 : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ (v.adicCompletion ℚ)) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hxv : x.val.2 v = 2 := by
    rw [sec6_ofAdic_same]
    rw [Units.coe_map, show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    exact map_ofNat _ 2
  have hpos2 : 0 < InfinitePlace.embedding_of_isReal sec6_ratReal.property (two : ℚ) := by
    rw [Units.val_mk0, map_ofNat]
    exact two_pos
  have ha : IsIdelicAdmissible I Set.univ x two := by
    refine ⟨fun u hu ↦ ?_, fun τ _ ↦ ?_⟩
    · obtain rfl := huv u hu
      rw [hxv, Units.val_mk0, map_inv₀, map_ofNat, mul_inv_cancel₀ h20]
      exact sec6_levelUnit_one I u
    · have hτ : τ = sec6_ratReal := Subtype.ext (Subsingleton.elim _ _)
      subst hτ
      rw [sec6_ofAdic_real]
      exact div_pos one_pos hpos2
  have hd : idelicIdeal I x two = toPrincipalIdeal (𝓞 ℚ) ℚ two⁻¹ := by
    rw [map_inv]
    refine sec6_idelicIdeal_eq_inv I (fun u hu ↦ sec6_ofAdic_ne v u _ fun h ↦ hu (h ▸ hvI))
      fun u hu ↦ ?_
    obtain rfl := huv u hu
    have h1 := (HeightOneSpectrum.notMem_asIdeal_iff_valued_algebraMap_eq_one (K := ℚ)
      (v := u)).mp (by rw [hv]; exact sec6_two_notMem_three)
    rw [adicOrd, htwo, sec6_algebraMap_int]
    erw [h1]
    rw [WithZero.log_one, neg_zero]
  have hm := sec6_one_le_multiplicity I v hvI
  refine ⟨ha, hd, fun hx ↦ ?_, fun hx ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (sec6_isLevelPrincipalUnit_iff I v _).mp (hx.1 v hvI)
    rw [hxv, show (2 : v.adicCompletion ℚ) - 1 = 1 by norm_num, map_one, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at h1
    omega
  · have h1 := hx.2.2 sec6_ratReal (Set.mem_univ _)
    rw [sec6_unitEmbedding_real, Units.val_neg, Units.val_one, map_neg, map_one] at h1
    exact absurd h1 (by norm_num)
  · rw [idelicAction_apply M places x two ha, ← MonoidHom.mem_ker, formalIdealAction_ker,
      mem_rayPrincipalSubgroup_iff] at h
    have h2 := isRayPrincipal_inv I Set.univ h
    rw [show (idelicIdealPrimeTo I x two).val = idelicIdeal I x two from rfl, hd, map_inv,
      inv_inv] at h2
    obtain ⟨z, hz, hzpos, b, d, -, hdu, hb, hbd⟩ := h2
    rw [toPrincipalIdeal_eq_iff, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_eq_spanSingleton] at hz
    obtain ⟨u, hu⟩ := hz
    have hu' : algebraMap (𝓞 ℚ) ℚ (u : 𝓞 ℚ) * (z : ℚ) = 2 := by
      rw [← Algebra.smul_def, ← Units.smul_def, hu, Units.val_mk0]
    have hz2 : (z : ℚ) = 2 := by
      rcases sec6_ratUnits u with rfl | rfl
      · rwa [Units.val_one, map_one, one_mul] at hu'
      · exfalso
        rw [Units.val_neg, Units.val_one, map_neg, map_one, neg_one_mul] at hu'
        have hneg := hzpos sec6_ratReal (Set.mem_univ _)
        rw [show (z : ℚ) = -2 by linarith, map_neg, map_ofNat] at hneg
        norm_num at hneg
    have hcoe : ((2 * d : 𝓞 ℚ) : ℚ) = 2 * (d : ℚ) := by
      rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat]
    have hbd' : b = 2 * d := RingOfIntegers.coe_injective (hb.trans (by rw [hz2, ← hcoe]))
    rw [hbd', show (2 : 𝓞 ℚ) * d - d = d by ring] at hbd
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hbd, isUnit_zero_iff, ← map_zero
      (Ideal.Quotient.mk I.val), ← map_one (Ideal.Quotient.mk I.val), eq_comm,
      Ideal.Quotient.eq, sub_zero, ← Ideal.eq_top_iff_one] at hdu
    exact v.isPrime.ne_top (eq_top_iff.mpr (hdu ▸ Ideal.le_of_dvd hvI))

/-- Paper: Complete Example III.2.4.3.5, p. 267. Over ℚ with c = 2 and signed modulus 15 (I = (15), the
real place), label orbits by their residues modulo 3 and 5. At 2 the ideal (2) multiplies
by (2, 2), i.e. by the residue 2 mod 15; at 3 and at 5 the local unit 2 acts through its
inverse, by (2, 1) and (1, 3), i.e. by the residues 11 and 13 mod 15; the real sign of 2 is
positive. The product 2 · 11 · 13 ≡ 1 mod 15, as in (6.3.6). -/
theorem principalIdeleTwoAtFifteen {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(15 : 𝓞 ℚ)})
    (places : DivisionPlaces ℚ I (Set.univ : Set RealPlaces)) (v₂ v₃ v₅ : HeightOneSpectrum (𝓞 ℚ))
    (h₂ : v₂.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) (h₃ : v₃.asIdeal = Ideal.span {(3 : 𝓞 ℚ)})
    (h₅ : v₅.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) :
    let two : ℚˣ := Units.mk0 2 two_ne_zero
    let j := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ idelicAction M places
      (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v (Units.map (algebraMap ℚ (v.adicCompletion ℚ)).toMonoidHom two))
    ∃ b₂ b₃ b₅ : (𝓞 ℚ ⧸ I.val)ˣ,
      (b₂ : 𝓞 ℚ ⧸ I.val) = Ideal.Quotient.mk I.val 2 ∧
      (b₃ : 𝓞 ℚ ⧸ I.val) = Ideal.Quotient.mk I.val 11 ∧
      (b₅ : 𝓞 ℚ ⧸ I.val) = Ideal.Quotient.mk I.val 13 ∧
      j v₂ = residueOrbitAction M places (QuotientGroup.mk (b₂, 1)) ∧
      j v₃ = residueOrbitAction M places (QuotientGroup.mk (b₃, 1)) ∧
      j v₅ = residueOrbitAction M places (QuotientGroup.mk (b₅, 1)) ∧
      (∀ v, v ≠ v₂ → v ≠ v₃ → v ≠ v₅ → j v = 1) ∧
      (∀ w : InfinitePlace ℚ, idelicAction M places (IdeleGroup.ofCompletion (𝓞 ℚ) ℚ w
        (Units.map (algebraMap ℚ w.Completion).toMonoidHom two)) = 1) ∧
      j v₃ ≠ 1 ∧ b₂ * b₃ * b₅ = 1 := by
  intro two j
  have h2ne : (2 : 𝓞 ℚ) ≠ 0 := fun h ↦ by
    have h' := congrArg Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_zero] at h'
    exact absurd h' (by decide)
  have hdiv : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ∣ I.val → v = v₃ ∨ v = v₅ :=
    fun v hv ↦ sec6_ratPrime_of_dvd15 v v₃ v₅ h₃ h₅ (hI ▸ hv)
  have hv₂I : ¬ v₂.asIdeal ∣ I.val := by
    rw [h₂, hI, show (2 : 𝓞 ℚ) = ((2 : ℤ) : 𝓞 ℚ) by norm_num,
      show (15 : 𝓞 ℚ) = ((15 : ℤ) : 𝓞 ℚ) by norm_num, sec6_ratSpanDvd]
    norm_num
  have hv₃I : v₃.asIdeal ∣ I.val := by
    rw [h₃, hI, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact ⟨5, by norm_num⟩
  have hv₅I : v₅.asIdeal ∣ I.val := by
    rw [h₅, hI, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
    exact ⟨3, by norm_num⟩
  have hm₃ : multiplicity v₃.asIdeal I.val ≤ 1 := by
    refine sec6_multiplicity_le_one I v₃ ?_
    rw [h₃, hI, Ideal.span_singleton_pow, show (3 : 𝓞 ℚ) ^ 2 = ((9 : ℤ) : 𝓞 ℚ) by norm_num,
      show (15 : 𝓞 ℚ) = ((15 : ℤ) : 𝓞 ℚ) by norm_num, sec6_ratSpanDvd]
    norm_num
  have hm₅ : multiplicity v₅.asIdeal I.val ≤ 1 := by
    refine sec6_multiplicity_le_one I v₅ ?_
    rw [h₅, hI, Ideal.span_singleton_pow, show (5 : 𝓞 ℚ) ^ 2 = ((25 : ℤ) : 𝓞 ℚ) by norm_num,
      show (15 : 𝓞 ℚ) = ((15 : ℤ) : 𝓞 ℚ) by norm_num, sec6_ratSpanDvd]
    norm_num
  have hu2 : IsUnit (Ideal.Quotient.mk I.val (2 : 𝓞 ℚ)) := by
    simpa only [Int.cast_ofNat] using sec6_ratIsUnit hI 2 8 (by norm_num)
  have hu11 : IsUnit (Ideal.Quotient.mk I.val (11 : 𝓞 ℚ)) := by
    simpa only [Int.cast_ofNat] using sec6_ratIsUnit hI 11 11 (by norm_num)
  have hu13 : IsUnit (Ideal.Quotient.mk I.val (13 : 𝓞 ℚ)) := by
    simpa only [Int.cast_ofNat] using sec6_ratIsUnit hI 13 7 (by norm_num)
  have hval : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (f : ℚ →+* v.adicCompletion ℚ),
      ((Units.map f.toMonoidHom two : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) = 2 :=
    fun v f ↦ by
    rw [Units.coe_map, show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    exact map_ofNat f 2
  have hZ : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (f : ℚ →+* v.adicCompletion ℚ)
      (hz : IsUnit (algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) 2)),
      Units.map f.toMonoidHom two =
        Units.map (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).toMonoidHom
          hz.unit := fun v f hz ↦ by
    apply Units.ext
    rw [hval, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec, map_ofNat, map_ofNat]
  have hord : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      adicOrd v (2 : v.adicCompletion ℚ) =
        FractionalIdeal.count ℚ v ((v₂.asIdeal : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    fun v ↦ by
    have h := sec6_adicOrd_int v h2ne
    rw [RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat, ← h₂] at h
    exact h
  have hmem : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℤ) (n : ℤ), p ∣ n →
      v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} → (n : 𝓞 ℚ) ∈ v.asIdeal := fun v p n hpn hv ↦ by
    rw [hv, sec6_ratMem]
    exact hpn
  have hz3 : IsUnit (algebraMap (𝓞 ℚ) (v₃.adicCompletionIntegers ℚ) 2) :=
    sec6_isUnit_algebraMap v₃ (u := 2) (by
      rw [show (2 : 𝓞 ℚ) * 2 - 1 = ((3 : ℤ) : 𝓞 ℚ) by norm_num]
      exact hmem v₃ 3 3 dvd_rfl (by exact_mod_cast h₃))
  have hz5 : IsUnit (algebraMap (𝓞 ℚ) (v₅.adicCompletionIntegers ℚ) 2) :=
    sec6_isUnit_algebraMap v₅ (u := 3) (by
      rw [show (3 : 𝓞 ℚ) * 2 - 1 = ((5 : ℤ) : 𝓞 ℚ) by norm_num]
      exact hmem v₅ 5 5 dvd_rfl (by exact_mod_cast h₅))
  have hsub : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (y : 𝓞 ℚ),
      algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) y - 1 =
        algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) (y - 1) := fun v y ↦ by
    rw [map_sub, map_one]
  have hj3 : j v₃ = residueOrbitAction M places (QuotientGroup.mk (hu11.unit, 1)) := by
    dsimp only [j]
    rw [hZ v₃ _ hz3]
    refine idelicAction_level_unit M places v₃ hv₃I hz3.unit 11 hu11 ?_ ?_
    · rw [IsUnit.unit_spec, ← map_mul, hsub]
      refine sec6_mem_localLevelIdeal I v₃ hm₃ ?_
      rw [show (11 : 𝓞 ℚ) * 2 - 1 = ((21 : ℤ) : 𝓞 ℚ) by norm_num]
      exact hmem v₃ 3 21 (by norm_num) (by exact_mod_cast h₃)
    · intro v' hv' hne
      obtain rfl := (hdiv v' hv').resolve_left hne
      rw [← map_one (algebraMap (𝓞 ℚ) _), ← map_sub]
      refine sec6_mem_localLevelIdeal I v' hm₅ ?_
      rw [show (11 : 𝓞 ℚ) - 1 = ((10 : ℤ) : 𝓞 ℚ) by norm_num]
      exact hmem v' 5 10 (by norm_num) (by exact_mod_cast h₅)
  have hj5 : j v₅ = residueOrbitAction M places (QuotientGroup.mk (hu13.unit, 1)) := by
    dsimp only [j]
    rw [hZ v₅ _ hz5]
    refine idelicAction_level_unit M places v₅ hv₅I hz5.unit 13 hu13 ?_ ?_
    · rw [IsUnit.unit_spec, ← map_mul, hsub]
      refine sec6_mem_localLevelIdeal I v₅ hm₅ ?_
      rw [show (13 : 𝓞 ℚ) * 2 - 1 = ((25 : ℤ) : 𝓞 ℚ) by norm_num]
      exact hmem v₅ 5 25 (by norm_num) (by exact_mod_cast h₅)
    · intro v' hv' hne
      obtain rfl := (hdiv v' hv').resolve_right hne
      rw [← map_one (algebraMap (𝓞 ℚ) _), ← map_sub]
      refine sec6_mem_localLevelIdeal I v' hm₃ ?_
      rw [show (13 : 𝓞 ℚ) - 1 = ((12 : ℤ) : 𝓞 ℚ) by norm_num]
      exact hmem v' 3 12 (by norm_num) (by exact_mod_cast h₃)
  have hb2r : HasSignedResidue I Set.univ two hu2.unit 1 := by
    refine ⟨⟨2, 1, one_ne_zero, by rw [map_one]; exact isUnit_one, ?_, ?_⟩, ?_⟩
    · rw [show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _, RingOfIntegers.coe_eq_algebraMap,
        RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_one, mul_one]
    · rw [map_one, mul_one, IsUnit.unit_spec]
    · funext τ
      apply Units.ext
      show SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property ((two : ℚˣ) : ℚ)) = 1
      rw [show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _, map_ofNat]
      exact sign_pos two_pos
  have hP : primeToLevel I v₂ hv₂I = ⟨_, hb2r.mem_idealsPrimeToLevel⟩ := by
    apply Subtype.ext
    apply Units.ext
    rw [primeToLevel_val, FractionalIdeal.coe_mk0, coe_toPrincipalIdeal]
    show ((v₂.asIdeal : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = _
    rw [h₂, FractionalIdeal.coeIdeal_span_singleton,
      show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _, map_ofNat]
  refine ⟨hu2.unit, hu11.unit, hu13.unit, hu2.unit_spec, hu11.unit_spec, hu13.unit_spec, ?_, hj3,
    hj5, ?_, ?_, ?_, ?_⟩
  · dsimp only [j]
    rw [idelicAction_away M places v₂ hv₂I, hval, hord, FractionalIdeal.count_self, zpow_one, hP]
    exact formalIdealAction_principal M places two hu2.unit 1 hb2r
  · intro v hv2 hv3 hv5
    have hvI : ¬ v.asIdeal ∣ I.val := fun h ↦ (hdiv v h).elim hv3 hv5
    dsimp only [j]
    rw [idelicAction_away M places v hvI, hval, hord,
      FractionalIdeal.count_maximal_coprime ℚ v (Ne.symm hv2), zpow_zero]
  · intro w
    obtain rfl : w = sec6_ratReal.val := Subsingleton.elim _ _
    refine (idelicAction_real M places ⟨sec6_ratReal, Set.mem_univ _⟩ _ 1 ?_
      fun _ _ ↦ rfl).trans ?_
    · rw [Pi.one_apply, Units.val_one, Units.coe_map,
        show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, map_ofNat, map_ofNat, sign_pos two_pos]
    · rw [Prod.mk_one_one]
      exact map_one _
  · intro h
    rw [hj3] at h
    obtain ⟨T, -⟩ := DivisionOrbit.component_surjective M places 1
    obtain ⟨κ, -, huniq⟩ := residueOrbitAction_torsor M places T T rfl
    have e1 := huniq (QuotientGroup.mk (hu11.unit, 1)) (by beta_reduce; rw [h]; rfl)
    have e2 := huniq 1 (by
      beta_reduce
      rw [show residueOrbitAction M places 1 = 1 from map_one _]
      rfl)
    have he : (QuotientGroup.mk (hu11.unit, 1) : SignedResidueClass I Set.univ) =
      QuotientGroup.mk 1 := e1.trans e2.symm
    rw [signedResidueClass_eq_iff] at he
    obtain ⟨e, he⟩ := he
    have h1 := congrArg (fun p ↦ ((p.1 : (𝓞 ℚ ⧸ I.val)ˣ) : 𝓞 ℚ ⧸ I.val)) he
    simp only [Prod.fst_mul, Prod.fst_one, Units.val_mul, Units.val_one, signedUnitHom,
      MonoidHom.prod_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      IsUnit.unit_spec] at h1
    rcases sec6_ratUnits e with rfl | rfl
    · rw [Units.val_one, ← map_mul, show (1 : 𝓞 ℚ) * 11 = ((11 : ℤ) : 𝓞 ℚ) by norm_num,
        ← map_one (Ideal.Quotient.mk I.val), show (1 : 𝓞 ℚ) = ((1 : ℤ) : 𝓞 ℚ) by norm_num,
        sec6_ratQuot hI] at h1
      norm_num at h1
    · rw [Units.val_neg, Units.val_one, ← map_mul,
        show (-1 : 𝓞 ℚ) * 11 = ((-11 : ℤ) : 𝓞 ℚ) by norm_num,
        ← map_one (Ideal.Quotient.mk I.val), show (1 : 𝓞 ℚ) = ((1 : ℤ) : 𝓞 ℚ) by norm_num,
        sec6_ratQuot hI] at h1
      norm_num at h1
  · apply Units.ext
    rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec,
      Units.val_one, ← map_mul, ← map_mul, ← map_one (Ideal.Quotient.mk I.val),
      show (2 : 𝓞 ℚ) * 11 * 13 = ((286 : ℤ) : 𝓞 ℚ) by norm_num,
      show (1 : 𝓞 ℚ) = ((1 : ℤ) : 𝓞 ℚ) by norm_num, sec6_ratQuot hI]
    norm_num

end RationalIdeles

end Masullo.ADIII
