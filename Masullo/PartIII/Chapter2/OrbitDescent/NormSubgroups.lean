module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.InvariantOrders
import Masullo.PartIII.Chapter2.OrbitDescent.NormSubgroups_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §9.1, pp. 32–33 (TeX lines 3116–3166). The unsigned level (Definition 9.1,
(9.1.1)), the two norm subgroups at a prime power (Definition 9.2, (9.1.2)) and the equality of
the two local fields (Lemma 9.3), with the orbit fields of the global unit action on division
points that it compares (including the local orbit field M = T_m^{E_{𝔭^m}} of Definition 9.6,
which Lemma 9.3 identifies with the completion of the unsigned ray field for the integral
model). §9.2 is in Sec9b and §9.3 is in Sec9.

Encoding.
* The unsigned level is S = ∅: F_I, C_I and ρ_I are `realizationField ρ`,
  `SignedResidueClass I ∅` and a character ρ with `IsSignedRealization I ∅ g ρ`. The new datum
  of (9.1.1) is E_I = im(A^× → (A/I)^×) (`unitResidueImage`).
* As in Sec8a, the division points over L = H_w at level 𝔭^m are the L-algebra maps
  L ⊗_{𝒪_L} 𝒪_L⟦X⟧/dI → Ω into an algebraic closure Ω of L, for the division ideal dI. The
  orbit field T_m^{E} is the subfield of the division field T_m fixed by every σ ∈ Gal(Ω/L)
  acting on all points as a scalar [e] with e ∈ A^× (`unitOrbitField`). It is instantiated for
  the integral model (`localOrbitField`, Definition 9.6) and for an abstract relative
  Lubin–Tate datum of Sec8a (`RelativeLubinTateDatum.orbitField`, the local relative division
  orbit field of Lemma 9.3, whose relative parameter has norm η = ξ of the datum).
* The completion of the unsigned ray field F_{𝔭^m} at a prime above w is the compositum
  L · j(F_{𝔭^m}) inside Ω for an H-embedding j : H̄ → Ω (`completedRealizationField`), as in
  `localSymbol_realization`.
* Proposition 2.2 (`pr:principalizers`) is the result cited in the proof of Lemma 9.3. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

/-! ### §9.1 The unsigned level and the two norm subgroups -/

section Unsigned

variable {F : Type uF} [Field F] [NumberField F] (I : (Ideal (𝓞 F))⁰)

local notation "Res" => 𝓞 F ⧸ I.val
local notation "NoReal" => (∅ : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Definition III.2.7.1.1, (III.2.7.1.1), p. 277. The image E_I = im(A^× → (A/I)^×) of the global
units in the residue units. -/
@[expose] def unitResidueImage : Subgroup Resˣ :=
  (Units.map (Ideal.Quotient.mk I.val).toMonoidHom).range

/-- Paper: Complete Definition III.2.7.1.1, (III.2.7.1.1), p. 277. Membership in E_I: b is the residue of a global
unit. -/
theorem mem_unitResidueImage_iff (b : Resˣ) :
    b ∈ unitResidueImage I ↔ ∃ e : (𝓞 F)ˣ, Units.map (Ideal.Quotient.mk I.val).toMonoidHom e = b :=
  MonoidHom.mem_range

/-- Paper: Complete Definition III.2.7.1.1, (III.2.7.1.1), p. 277. At S = ∅ the subgroup (III.2.5.2.5) of residues of the
positive units is all of E_I, since there is no sign condition. -/
theorem positiveUnitResidues_empty : positiveUnitResidues I NoReal = unitResidueImage I := by
  have hker : (unitSignHom NoReal).ker = ⊤ :=
    MonoidHom.ker_eq_top_iff.mpr (MonoidHom.ext fun _ ↦ funext fun τ ↦
      ((Set.mem_empty_iff_false _).mp τ.2).elim)
  rw [positiveUnitResidues, hker, ← MonoidHom.range_eq_map]
  rfl

/-- Paper: Complete Definition III.2.7.1.1, (III.2.7.1.1), p. 277. The unsigned class group C_I = C_{I,∅} is
(A/I)^×/E_I: the projection to the residue component induces an isomorphism. -/
theorem signedResidueClass_empty_equiv :
    ∃ e : SignedResidueClass I NoReal ≃* Resˣ ⧸ unitResidueImage I,
      ∀ (b : Resˣ) (t : NoReal → SignTypeˣ), e (QuotientGroup.mk (b, t)) = QuotientGroup.mk b := by
  have hsub : Subsingleton (NoReal → SignTypeˣ) :=
    ⟨fun _ _ ↦ funext fun τ ↦ ((Set.mem_empty_iff_false _).mp τ.2).elim⟩
  let f : Resˣ × (NoReal → SignTypeˣ) →* Resˣ ⧸ unitResidueImage I :=
    (QuotientGroup.mk' (unitResidueImage I)).comp (MonoidHom.fst _ _)
  have hf : Function.Surjective f := fun y ↦ by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(b, 1), rfl⟩
  have hker : f.ker = (signedUnitHom I NoReal).range := by
    ext ⟨b, t⟩
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    change (QuotientGroup.mk b : Resˣ ⧸ unitResidueImage I) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, mem_unitResidueImage_iff]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, Prod.ext he (Subsingleton.elim _ _)⟩
    · rintro ⟨e, he⟩
      exact ⟨e, congrArg Prod.fst he⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf), fun b t ↦ rfl⟩

/-- A unit lifting an element of E_I (a chosen global unit with this residue). -/
@[expose] def unitResidueImage.lift (ε : unitResidueImage I) : (𝓞 F)ˣ :=
  Classical.choose (MonoidHom.mem_range.mp ε.2)

/-- The chosen lift of ε ∈ E_I has residue ε. -/
theorem unitResidueImage.lift_spec (ε : unitResidueImage I) :
    Units.map (Ideal.Quotient.mk I.val).toMonoidHom (unitResidueImage.lift I ε) = ε :=
  Classical.choose_spec (MonoidHom.mem_range.mp ε.2)

end Unsigned

section Sec9aRatHelpers

/-- The units of the integers of ℚ are ±1. -/
private theorem sec9a_rat_unit_eq (u : (𝓞 ℚ)ˣ) : u = 1 ∨ u = -1 := by
  let e := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (e u) with h | h
  · exact Or.inl (e.injective (h.trans (map_one e).symm))
  · have he : e (-1) = -1 := Units.ext Rat.ringOfIntegersEquiv.map_neg_one
    exact Or.inr (e.injective (h.trans he.symm))

/-- An integer of ℚ not divisible by 5 is not in the ideal (5). -/
private theorem sec9a_five_not_mem {n : 𝓞 ℚ} {k : ℤ} (hn : Rat.ringOfIntegersEquiv n = k)
    (hk : ¬ (5 : ℤ) ∣ k) : n ∉ Ideal.span {(5 : 𝓞 ℚ)} := by
  intro h
  have h5 := map_dvd Rat.ringOfIntegersEquiv (Ideal.mem_span_singleton.mp h)
  rw [map_ofNat, hn] at h5
  exact hk h5

end Sec9aRatHelpers

section UnsignedWitness

/-- Paper: Complete Definition III.2.7.1.1, p. 277. Non-vacuity and non-triviality of E_I: for F = ℚ and
I = (5), E_I = {±1} is neither trivial nor all of (ℤ/5)^×. -/
theorem unitResidueImage_rational_witness :
    ∃ I : (Ideal (𝓞 ℚ))⁰, I.val = Ideal.span {(5 : 𝓞 ℚ)} ∧
      unitResidueImage I ≠ ⊥ ∧ unitResidueImage I ≠ ⊤ := by
  classical
  let J := Ideal.span {(5 : 𝓞 ℚ)}
  have hJ : J ≠ ⊥ := fun h ↦ (OfNat.ofNat_ne_zero 5) (Ideal.span_singleton_eq_bot.mp h)
  let I : (Ideal (𝓞 ℚ))⁰ := ⟨J, (mem_nonZeroDivisors_iff_ne_zero).mpr hJ⟩
  let R := 𝓞 ℚ ⧸ J
  let e : R ≃+* ZMod 5 :=
    (Ideal.quotientEquiv J (Ideal.span {(5 : ℤ)}) Rat.ringOfIntegersEquiv
      (by rw [Ideal.map_span, Set.image_singleton, map_ofNat])).trans
      (Int.quotientSpanNatEquivZMod 5)
  let eu : Rˣ ≃* (ZMod 5)ˣ := Units.mapEquiv e.toMulEquiv
  have hneg : eu (Units.map (Ideal.Quotient.mk I.val).toMonoidHom (-1)) = -1 := by
    apply Units.ext
    change e (Ideal.Quotient.mk J (-1)) = ((-1 : (ZMod 5)ˣ) : ZMod 5)
    rw [map_neg, map_one, map_neg, map_one, Units.val_neg, Units.val_one]
  have hres : ∀ u : (𝓞 ℚ)ˣ, eu (Units.map (Ideal.Quotient.mk I.val).toMonoidHom u) = 1 ∨
      eu (Units.map (Ideal.Quotient.mk I.val).toMonoidHom u) = -1 := by
    intro u
    rcases sec9a_rat_unit_eq u with rfl | rfl
    · exact Or.inl (by rw [map_one, map_one])
    · exact Or.inr hneg
  refine ⟨I, rfl, ?_, ?_⟩
  · intro hbot
    have hmem : Units.map (Ideal.Quotient.mk I.val).toMonoidHom (-1) ∈ unitResidueImage I :=
      ⟨-1, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    rw [hmem, map_one] at hneg
    exact absurd hneg (by decide)
  · intro htop
    let two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    have hmem : eu.symm two ∈ unitResidueImage I := htop ▸ Subgroup.mem_top _
    obtain ⟨u, hu⟩ := (mem_unitResidueImage_iff I _).mp hmem
    have h := hres u
    rw [hu, MulEquiv.apply_symm_apply] at h
    exact absurd h (by decide)

end UnsignedWitness

section Sec9aNormHelpers

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- A global unit has valuation one in the completion. -/
private theorem sec9a_valued_unit (e : (𝓞 F)ˣ) :
    Valued.v (algebraMap F (v.adicCompletion F) ((e : 𝓞 F) : F)) = 1 := by
  have h : IsUnit (algebraMap (𝓞 F) (v.adicCompletionIntegers F) (e : 𝓞 F)) := e.isUnit.map _
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h

/-- An integer of the completion congruent to one modulo a positive power of the maximal ideal
is a unit. -/
private theorem sec9a_isUnit_principal {h : v.adicCompletionIntegers F} {m : ℕ} (hm : m ≠ 0)
    (hh : h - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ m) : IsUnit h := by
  by_contra hnu
  have hmem : h ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
    (IsLocalRing.mem_maximalIdeal h).mpr hnu
  have h1 : (1 : v.adicCompletionIntegers F) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    have := sub_mem hmem (Ideal.pow_le_self hm hh)
    rwa [sub_sub_cancel] at this
  exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal _).ne_top h1

/-- The image of the inverse of a global unit is the inverse of its image. -/
private theorem sec9a_algebraMap_unit_inv (e : (𝓞 F)ˣ) :
    algebraMap F (v.adicCompletion F) (((e⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) =
      (algebraMap F (v.adicCompletion F) ((e : 𝓞 F) : F))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one]

/-- The generating set of V_m is closed under products and inverses. -/
private theorem sec9a_generators_closed (m : ℕ+) (x : (v.adicCompletion F)ˣ)
    (hx : x ∈ Subgroup.closure {x : (v.adicCompletion F)ˣ |
      ∃ (e : (𝓞 F)ˣ) (h : v.adicCompletionIntegers F),
        (x : v.adicCompletion F) = algebraMap F (v.adicCompletion F) ((e : 𝓞 F) : F) *
          (h : v.adicCompletion F) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ (m : ℕ)}) :
    ∃ (e : (𝓞 F)ˣ) (h : v.adicCompletionIntegers F),
      (x : v.adicCompletion F) = algebraMap F (v.adicCompletion F) ((e : 𝓞 F) : F) *
        (h : v.adicCompletion F) ∧
      h - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ (m : ℕ) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one =>
    refine ⟨1, 1, ?_, ?_⟩
    · rw [Units.val_one, Units.val_one, OneMemClass.coe_one, mul_one,
        RingOfIntegers.coe_eq_algebraMap, map_one, map_one]
    · rw [sub_self]
      exact zero_mem _
  | mul x y _ _ hx hy =>
    obtain ⟨e₁, h₁, hx, hh₁⟩ := hx
    obtain ⟨e₂, h₂, hy, hh₂⟩ := hy
    refine ⟨e₁ * e₂, h₁ * h₂, ?_, ?_⟩
    · rw [Units.val_mul, hx, hy, Units.val_mul, RingOfIntegers.coe_eq_algebraMap,
        RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul,
        MulMemClass.coe_mul]
      ring
    · have : h₁ * h₂ - 1 = h₁ * (h₂ - 1) + (h₁ - 1) := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ hh₂) hh₁
  | inv x _ hx =>
    obtain ⟨e, h, hx, hh⟩ := hx
    obtain ⟨u, rfl⟩ := sec9a_isUnit_principal v m.ne_zero hh
    refine ⟨e⁻¹, ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F), ?_, ?_⟩
    · have hu : (((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) :
          v.adicCompletion F) = ((u : v.adicCompletionIntegers F) : v.adicCompletion F)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← MulMemClass.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          OneMemClass.coe_one]
      rw [Units.val_inv_eq_inv_val, hx, mul_inv, sec9a_algebraMap_unit_inv, hu]
    · have : ((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) - 1 =
          -((u⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) *
            ((u : v.adicCompletionIntegers F) - 1) := by
        rw [mul_sub, neg_mul, Units.inv_mul, mul_one]
        ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hh

/-- A principal unit has valuation one. -/
private theorem sec9a_valued_principal {h : v.adicCompletionIntegers F} {m : ℕ} (hm : m ≠ 0)
    (hh : h - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ m) :
    Valued.v (h : v.adicCompletion F) = 1 :=
  HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
    (sec9a_isUnit_principal v hm hh)

/-- Integers map compatibly into the completion and its ring of integers. -/
private theorem sec9a_coe_algebraMap (r : 𝓞 F) :
    ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletionIntegers F) :
      v.adicCompletion F) = algebraMap F (v.adicCompletion F) (r : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
    ValuationSubring.algebraMap_apply]

/-- The image of a global unit in the units of the completion. -/
private def sec9a_unitK (e : (𝓞 F)ˣ) : (v.adicCompletion F)ˣ :=
  Units.map ((algebraMap F (v.adicCompletion F)).toMonoidHom.comp
    (algebraMap (𝓞 F) F).toMonoidHom) e

private theorem sec9a_unitK_val (e : (𝓞 F)ˣ) :
    (sec9a_unitK v e : v.adicCompletion F) = algebraMap F (v.adicCompletion F) ((e : 𝓞 F) : F) :=
  rfl

end Sec9aNormHelpers

section NormSubgroups

variable {F : Type uF} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

/-- Paper: Complete Definition III.2.7.1.2, (III.2.7.1.2), p. 277. The subgroup V_m = A^×(1 + 𝔭_v^m 𝒪_{F_v}) of F_v^×,
generated by the products e h of a global unit e and a principal unit h ≡ 1 mod 𝔭_v^m. -/
@[expose] def unitCongruenceSubgroup (m : ℕ+) : Subgroup Kvˣ :=
  Subgroup.closure {x | ∃ (e : (𝓞 F)ˣ) (h : Ov),
    (x : Kv) = algebraMap F Kv ((e : 𝓞 F) : F) * (h : Kv) ∧
      h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ)}

/-- Paper: Complete Definition III.2.7.1.2, (III.2.7.1.2), p. 277. Every element of V_m is a product e h of a global
unit and a principal unit h ≡ 1 mod 𝔭_v^m (the generating set is already a subgroup). -/
theorem mem_unitCongruenceSubgroup_iff (m : ℕ+) (x : Kvˣ) :
    x ∈ unitCongruenceSubgroup v m ↔ ∃ (e : (𝓞 F)ˣ) (h : Ov),
      (x : Kv) = algebraMap F Kv ((e : 𝓞 F) : F) * (h : Kv) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ) :=
  ⟨sec9a_generators_closed v m x, fun h ↦ Subgroup.subset_closure h⟩

/-- Paper: Complete Definition III.2.7.1.2, (III.2.7.1.2), p. 277. The subgroup η^ℤ V_m of F_v^× generated by η and
V_m. -/
@[expose] def parameterNormSubgroup (η : Kvˣ) (m : ℕ+) : Subgroup Kvˣ :=
  Subgroup.zpowers η ⊔ unitCongruenceSubgroup v m

/-- Paper: Complete Definition III.2.7.1.2, (III.2.7.1.2), p. 277. Membership in η^ℤ V_m. -/
theorem mem_parameterNormSubgroup_iff (η : Kvˣ) (m : ℕ+) (x : Kvˣ) :
    x ∈ parameterNormSubgroup v η m ↔ ∃ (k : ℤ), ∃ y ∈ unitCongruenceSubgroup v m, x = η ^ k * y := by
  rw [parameterNormSubgroup, Subgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ⟨k, z, hz, rfl⟩
  · rintro ⟨k, y, hy, rfl⟩
    exact ⟨η ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩, y, hy, rfl⟩

/-- Paper: Complete Definition III.2.7.1.2, p. 277. a ∈ A is a global generator of 𝔭_v^{r_v}, where
r_v = `localDegree v` is the order of the ideal class of 𝔭_v. -/
@[expose] def IsPrimePowerGenerator (a : 𝓞 F) : Prop :=
  Ideal.span {a} = v.asIdeal ^ localDegree v

/-- Paper: Complete Definition III.2.7.1.2, p. 277. Non-vacuity of `IsPrimePowerGenerator`: since r_v is the
order of the class of 𝔭_v, the ideal 𝔭_v^{r_v} is principal. -/
theorem exists_isPrimePowerGenerator : ∃ a : 𝓞 F, IsPrimePowerGenerator v a := by
  have h : ClassGroup.mk0 (primeIdeal v ^ localDegree v) = 1 := by
    rw [map_pow, localDegree, pow_orderOf_eq_one]
  obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff (primeIdeal v ^ localDegree v).2).mp h
  refine ⟨a, ?_⟩
  rw [IsPrimePowerGenerator, ← Ideal.submodule_span_eq, ← ha, SubmonoidClass.coe_pow]
  rfl

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278. Two global generators of 𝔭_v^{r_v} differ by a global
unit. -/
theorem IsPrimePowerGenerator.exists_unit_mul {a a' : 𝓞 F} (ha : IsPrimePowerGenerator v a)
    (ha' : IsPrimePowerGenerator v a') : ∃ e : (𝓞 F)ˣ, a' = e * a := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (ha.trans ha'.symm)
  exact ⟨u, by rw [← hu, mul_comm]⟩

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278. A global generator of 𝔭_v^{r_v} has valuation r_v. -/
theorem IsPrimePowerGenerator.adicOrd {a : 𝓞 F} (ha : IsPrimePowerGenerator v a) :
    adicOrd v (algebraMap F Kv (a : F)) = localDegree v := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [IsPrimePowerGenerator, Ideal.span_singleton_eq_bot.mpr rfl] at ha
    exact pow_ne_zero _ v.ne_bot ha.symm
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha0
  have h := adicOrd_algebraMap v (Units.mk0 (a : F) haF)
  rw [Units.val_mk0] at h
  rw [h, coe_toPrincipalIdeal, Units.val_mk0, RingOfIntegers.coe_eq_algebraMap,
    ← FractionalIdeal.coeIdeal_span_singleton, ha, FractionalIdeal.coeIdeal_pow,
    FractionalIdeal.count_pow, FractionalIdeal.count_self, mul_one]

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278. The elements of V_m are units of 𝒪_{F_v}: they have
valuation zero. -/
theorem adicOrd_of_mem_unitCongruenceSubgroup (m : ℕ+) {x : Kvˣ}
    (hx : x ∈ unitCongruenceSubgroup v m) : adicOrd v (x : Kv) = 0 := by
  obtain ⟨e, h, hx, hh⟩ := (mem_unitCongruenceSubgroup_iff v m x).mp hx
  rw [adicOrd, hx, map_mul, sec9a_valued_unit, sec9a_valued_principal v m.ne_zero hh, mul_one,
    WithZero.log_one, neg_zero]

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278. The group-theoretic step: if η and a both have valuation
r_v, then in either subgroup the elements of valuation r_v form one coset of V_m, so
η^ℤ V_m = a^ℤ V_m exactly when η/a ∈ V_m. -/
theorem parameterNormSubgroup_eq_iff (η a : Kvˣ) (hη : adicOrd v (η : Kv) = localDegree v)
    (ha : adicOrd v (a : Kv) = localDegree v) (m : ℕ+) :
    parameterNormSubgroup v η m = parameterNormSubgroup v a m ↔
      η * a⁻¹ ∈ unitCongruenceSubgroup v m := by
  constructor
  · intro h
    have hη' : η ∈ parameterNormSubgroup v a m := by
      rw [← h]
      exact Subgroup.mem_sup_left (Subgroup.mem_zpowers η)
    obtain ⟨k, y, hy, rfl⟩ := (mem_parameterNormSubgroup_iff v a m _).mp hη'
    have hy0 := adicOrd_of_mem_unitCongruenceSubgroup v m hy
    have hr : (localDegree v : ℤ) ≠ 0 := by
      have : 0 < localDegree v := orderOf_pos _
      exact_mod_cast this.ne'
    have hva : Valued.v (a : Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
    have hvy : Valued.v (y : Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [adicOrd] at ha hy0
    rw [adicOrd, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
      WithZero.log_mul (zpow_ne_zero _ hva) hvy, WithZero.log_zpow, neg_add, hy0, add_zero,
      ← smul_neg, ha, smul_eq_mul] at hη
    have hk : k = 1 := Int.eq_one_of_mul_eq_self_left hr hη
    rw [hk, zpow_one, mul_comm, inv_mul_cancel_left]
    exact hy
  · intro h
    have h1 : η ∈ parameterNormSubgroup v a m := by
      have : η = a * (η * a⁻¹) := by rw [mul_comm η, mul_inv_cancel_left]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers a))
        (Subgroup.mem_sup_right h)
    have h2 : a ∈ parameterNormSubgroup v η m := by
      have : a = η * (η * a⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm a, mul_inv_cancel_left]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers η))
        (Subgroup.mem_sup_right (inv_mem h))
    refine le_antisymm (sup_le ((Subgroup.zpowers_le).mpr h1) le_sup_right)
      (sup_le ((Subgroup.zpowers_le).mpr h2) le_sup_right)

/-- Paper: Complete Lemma III.2.7.1.3, p. 278, second sentence. The condition η/a_v ∈ V_m does not depend on
the global generator a_v of 𝔭_v^{r_v}: another generator is a_v times a global unit, and
global units lie in V_m. -/
theorem mem_unitCongruenceSubgroup_generator_indep (m : ℕ+) (η : Kvˣ) {a a' : 𝓞 F}
    (ha : IsPrimePowerGenerator v a) (ha' : IsPrimePowerGenerator v a') (aK aK' : Kvˣ)
    (haK : (aK : Kv) = algebraMap F Kv (a : F)) (haK' : (aK' : Kv) = algebraMap F Kv (a' : F)) :
    η * aK⁻¹ ∈ unitCongruenceSubgroup v m ↔ η * aK'⁻¹ ∈ unitCongruenceSubgroup v m := by
  obtain ⟨e, he⟩ := ha.exists_unit_mul v ha'
  have hE : sec9a_unitK v e ∈ unitCongruenceSubgroup v m :=
    (mem_unitCongruenceSubgroup_iff v m _).mpr ⟨e, 1, by
      rw [sec9a_unitK_val, OneMemClass.coe_one, mul_one], by
      rw [sub_self]
      exact zero_mem _⟩
  have hK : aK' = sec9a_unitK v e * aK := by
    refine Units.ext ?_
    rw [Units.val_mul, sec9a_unitK_val, haK, haK', he, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul]
  have hmul : η * aK'⁻¹ = η * aK⁻¹ * (sec9a_unitK v e)⁻¹ := by
    rw [hK, mul_inv_rev, mul_assoc]
  rw [hmul]
  exact (Subgroup.mul_mem_cancel_right _ (inv_mem hE)).symm

end NormSubgroups

section NormSubgroupWitness

/-- Paper: Complete Definition III.2.7.1.2, p. 277. Non-vacuity and non-triviality of V_m: over F = ℚ at
v = (5) and m = 1, V_1 = ±(1 + 5ℤ_5) contains 6 but not 2. -/
theorem unitCongruenceSubgroup_rational_witness :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)} ∧
      ∃ x y : (v.adicCompletion ℚ)ˣ, (x : v.adicCompletion ℚ) = 6 ∧
        (y : v.adicCompletion ℚ) = 2 ∧
        x ∈ unitCongruenceSubgroup v 1 ∧ y ∉ unitCongruenceSubgroup v 1 := by
  classical
  let p : Ideal (𝓞 ℚ) := Ideal.span {5}
  have hp : p.absNorm = 5 := by
    change (Ideal.span {((5 : ℕ) : 𝓞 ℚ)}).absNorm = 5
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hpprime : p.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hp ▸ Nat.prime_five)
  have hpne : p ≠ ⊥ := fun h ↦ (by decide : (0 : ℕ) ≠ 5) (by rwa [h, Ideal.absNorm_bot] at hp)
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨p, hpprime, hpne⟩
  let K := v.adicCompletion ℚ
  let O := v.adicCompletionIntegers ℚ
  have hcoe := sec9a_coe_algebraMap v
  have h6 : (6 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 6]
    exact (map_ne_zero _).mpr (by norm_num)
  have h2 : (2 : K) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℚ K) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hmax : ∀ r : 𝓞 ℚ, algebraMap (𝓞 ℚ) O r ∈ IsLocalRing.maximalIdeal O ^ ((1 : ℕ+) : ℕ) ↔
      r ∈ Ideal.span {(5 : 𝓞 ℚ)} := fun r ↦ by
    rw [PNat.one_coe, pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      v.isUnit_algebraMap_adicCompletionIntegers_iff, not_not]
  refine ⟨v, rfl, Units.mk0 6 h6, Units.mk0 2 h2, rfl, rfl, ?_, ?_⟩
  · refine (mem_unitCongruenceSubgroup_iff v 1 _).mpr ⟨1, algebraMap (𝓞 ℚ) O 6, ?_, ?_⟩
    · rw [Units.val_mk0, hcoe]
      simp only [Units.val_one, map_one, map_ofNat, one_mul]
    · have h5 : algebraMap (𝓞 ℚ) O 6 - 1 = algebraMap (𝓞 ℚ) O 5 := by
        rw [← map_one (algebraMap (𝓞 ℚ) O), ← map_sub]
        norm_num
      rw [h5, hmax]
      exact Ideal.subset_span (Set.mem_singleton _)
  · intro hy
    obtain ⟨e, h, hy, hh⟩ := (mem_unitCongruenceSubgroup_iff v 1 _).mp hy
    rw [Units.val_mk0] at hy
    rcases sec9a_rat_unit_eq e with rfl | rfl
    · have hh2 : h = algebraMap (𝓞 ℚ) O 2 := by
        apply Subtype.ext
        rw [hcoe]
        simp only [Units.val_one, map_one, map_ofNat, one_mul] at hy ⊢
        exact hy.symm
      have h1 : h - 1 = algebraMap (𝓞 ℚ) O 1 := by
        rw [hh2, map_ofNat, map_one]
        norm_num
      rw [h1, hmax] at hh
      exact sec9a_five_not_mem (k := 1) (map_one _) (by decide) hh
    · have hh2 : h = algebraMap (𝓞 ℚ) O (-2) := by
        apply Subtype.ext
        rw [hcoe]
        simp only [Units.val_neg, Units.val_one, map_neg, map_one, map_ofNat,
          neg_one_mul] at hy ⊢
        rw [hy, neg_neg]
      have h1 : h - 1 = algebraMap (𝓞 ℚ) O (-3) := by
        rw [hh2, map_neg, map_neg, map_ofNat, map_ofNat]
        norm_num
      rw [h1, hmax] at hh
      exact sec9a_five_not_mem (k := -3) (by rw [map_neg, map_ofNat]) (by decide) hh

end NormSubgroupWitness

/-! ### Orbit fields of the global unit action on division points -/

section OrbitField

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {w : HeightOneSpectrum (𝓞 H)}
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H

/-- Paper: Complete Definition III.2.7.3.1 and Lemma III.2.7.1.3, pp. 278, 279 (as in (III.2.6.1.2)). The coordinate P(X) ∈ Ω
of a geometric point P of the division scheme Spec 𝒪_L⟦X⟧/dI. -/
@[expose] def pointCoord (dI : Ideal (PowerSeries Rw)) (P : (Lw ⊗[Rw] (PowerSeries Rw ⧸ dI)) →ₐ[Lw] Ω) : Ω :=
  P (1 ⊗ₜ Ideal.Quotient.mk dI PowerSeries.X)

/-- Paper: Complete Definition III.2.7.3.1 and Lemma III.2.7.1.3, pp. 278, 279 (as in (III.2.6.1.2)). The division field
L(G[dI](L̄)) generated over L by the coordinates of all geometric points. -/
@[expose] def divisionFieldOf (dI : Ideal (PowerSeries Rw)) : IntermediateField Lw Ω :=
  IntermediateField.adjoin Lw (Set.range (pointCoord Ω dI))

/-- Paper: Complete Definition III.2.7.3.1, p. 279. σ ∈ Gal(Ω/L) acts on every geometric point P as the scalar
[a] given by the series `scalar a`: σ(P(X)) = P([a](X)), the coordinate of [a]P. -/
@[expose] def ActsAsScalar (dI : Ideal (PowerSeries Rw)) (scalar : 𝓞 F → PowerSeries Rw) (σ : Ω ≃ₐ[Lw] Ω) (a : 𝓞 F) : Prop :=
  ∀ P : (Lw ⊗[Rw] (PowerSeries Rw ⧸ dI)) →ₐ[Lw] Ω,
    σ (pointCoord Ω dI P) = P (1 ⊗ₜ Ideal.Quotient.mk dI (scalar a))

/-- Paper: Complete Definition III.2.7.3.1, p. 279. The subgroup of Gal(Ω/L) generated by the automorphisms
acting on the points as a global unit scalar [e], e ∈ A^× (the image of E_{𝔭^m}). -/
@[expose] def unitScalarGroup (dI : Ideal (PowerSeries Rw)) (scalar : 𝓞 F → PowerSeries Rw) :
    Subgroup (Ω ≃ₐ[Lw] Ω) :=
  Subgroup.closure {σ | ∃ e : (𝓞 F)ˣ, ActsAsScalar Ω dI scalar σ (e : 𝓞 F)}

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The orbit field T^E: the elements of the division
field fixed by every automorphism acting on the points as a global unit scalar. -/
@[expose] def unitOrbitField (dI : Ideal (PowerSeries Rw)) (scalar : 𝓞 F → PowerSeries Rw) :
    IntermediateField Lw Ω :=
  divisionFieldOf Ω dI ⊓ IntermediateField.fixedField (unitScalarGroup Ω dI scalar)

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. Membership in T^E: z lies in the division field
and is fixed by every σ acting on the points as some [e], e ∈ A^×. -/
theorem mem_unitOrbitField_iff (dI : Ideal (PowerSeries Rw)) (scalar : 𝓞 F → PowerSeries Rw)
    (z : Ω) :
    z ∈ unitOrbitField Ω dI scalar ↔ z ∈ divisionFieldOf Ω dI ∧
      ∀ (σ : Ω ≃ₐ[Lw] Ω) (e : (𝓞 F)ˣ), ActsAsScalar Ω dI scalar σ (e : 𝓞 F) → σ z = z := by
  rw [unitOrbitField, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]
  refine and_congr_right fun _ ↦ ⟨fun h σ e he ↦ h σ (Subgroup.subset_closure ⟨e, he⟩),
    fun h σ hσ ↦ ?_⟩
  induction hσ using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨e, he⟩ := hσ
    exact h σ e he
  | one => rfl
  | mul σ τ _ _ hσ hτ => rw [AlgEquiv.mul_apply, hτ, hσ]
  | inv σ _ hσ =>
    conv_lhs => rw [← hσ]
    exact σ.symm_apply_apply z

/-- Paper: Complete Definition III.2.7.3.1, p. 279. The orbit field lies in the division field. -/
theorem unitOrbitField_le_divisionFieldOf (dI : Ideal (PowerSeries Rw))
    (scalar : 𝓞 F → PowerSeries Rw) : unitOrbitField Ω dI scalar ≤ divisionFieldOf Ω dI :=
  inf_le_left

end OrbitField

section RelativeOrbitField

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable [Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [Algebra (v.adicCompletionIntegers F) (w.adicCompletionIntegers H)]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "Ov" => v.adicCompletionIntegers F

/-- Paper: Complete Lemma III.2.7.1.3, p. 278 (with (III.2.6.1.2)). The 𝔭^m-division ideal (φ^{(m)}) of a relative
Lubin–Tate datum, the kernel of the m-fold relative Frobenius. -/
@[expose] def RelativeLubinTateDatum.divisionIdeal (D : RelativeLubinTateDatum v w) (m : ℕ+) :
    Ideal (PowerSeries Rw) :=
  Ideal.span {D.iterate m}

/-- Paper: Complete Lemma III.2.7.1.3, p. 278. The formal scalar [a] of a ∈ A on the datum, through A → 𝒪_K. -/
@[expose] def RelativeLubinTateDatum.unitScalar (D : RelativeLubinTateDatum v w) (a : 𝓞 F) :
    PowerSeries Rw :=
  (D.action.act (algebraMap (𝓞 F) Ov a)).toPowerSeries

/-- Paper: Complete Lemma III.2.7.1.3, p. 278. The local relative division orbit field: the subfield of the
division field T_m of the datum at level 𝔭^m fixed by the global unit scalars. The relative
parameter φ'(0) of the datum has norm η = `D.xi`. -/
@[expose] def RelativeLubinTateDatum.orbitField (D : RelativeLubinTateDatum v w) (m : ℕ+)
    (Ω : Type*) [Field Ω] [Algebra Lw Ω] : IntermediateField Lw Ω :=
  unitOrbitField Ω (D.divisionIdeal m) D.unitScalar

end RelativeOrbitField

section CompletedRayField

variable {H : Type uH} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))
variable {ΩH : Type*} [Field ΩH] [Algebra H ΩH]
variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω] [Algebra H Ω]

/-- Paper: Complete Lemma III.2.7.1.3, p. 278. The completion of the point field H̄^{ker ρ} at the prime above w
determined by an H-embedding j : H̄ → Ω: the compositum L · j(H̄^{ker ρ}) inside Ω. -/
@[expose] def completedRealizationField {G : Type*} [Group G] (j : ΩH →ₐ[H] Ω)
    (ρ : Gal(ΩH/H) →* G) : IntermediateField (w.adicCompletion H) Ω :=
  IntermediateField.adjoin (w.adicCompletion H) (j '' (realizationField ρ : Set ΩH))

end CompletedRayField

/-! ### Lemma 9.3 -/

section LocalNormGroup

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]
  [IsAlgClosure (w.adicCompletion H) Ω]

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278 (relative Lubin–Tate reciprocity (III.2.6.1.3) and
Definition 9.6). The norm subgroup of the local relative division orbit field is η^ℤ V_m with
η = `D.xi`: x ∈ K^× acts trivially on it under local reciprocity exactly when
x ∈ η^ℤ A^× (1 + 𝔭^m 𝒪_K). -/
theorem RelativeLubinTateDatum.orbitField_normGroup [Algebra Kv Lw] [Algebra Ov Rw]
    [Algebra Kv Ω] [IsScalarTower Kv Lw Ω] (D : RelativeLubinTateDatum v w) (m : ℕ+)
    (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω)) (hrec : IsLocalArtinMap v rec) (x : Kvˣ) :
    (∀ z ∈ D.orbitField m Ω, rec x z = z) ↔ x ∈ parameterNormSubgroup v D.xi m := by
  sorry

end LocalNormGroup

section LocalAgreement

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {ΩH : Type*} [Field ΩH] [Algebra H ΩH] [IsAlgClosure H ΩH]
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]
  [IsAlgClosure (w.adicCompletion H) Ω] [Algebra H Ω] [IsScalarTower H (w.adicCompletion H) Ω]

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H
local notation "NoReal" => (∅ : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278 ((III.2.6.3.1) at S = ∅). The norm subgroup of the completion of
the unsigned ray field F_{𝔭^m} at w is a_v^ℤ V_m for a global generator a_v of 𝔭_v^{r_v}:
x ∈ K^× acts trivially on L · j(F_{𝔭^m}) under local reciprocity exactly when
x ∈ a_v^ℤ A^× (1 + 𝔭^m 𝒪_K). -/
theorem completedRealizationField_normGroup [Algebra Kv Lw] [Algebra Kv Ω]
    [IsScalarTower Kv Lw Ω] (s : LocalGround g v w) (hKL : IsCompatibleCompletion v w s)
    (m : ℕ+) {ρ : Gal(ΩH/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) NoReal}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) NoReal g ρ) (j : ΩH →ₐ[H] Ω)
    {a : 𝓞 F} (ha : IsPrimePowerGenerator v a) (aK : Kvˣ)
    (haK : (aK : Kv) = algebraMap F Kv (a : F)) (rec : Kvˣ → (Ω ≃ₐ[Kv] Ω))
    (hrec : IsLocalArtinMap v rec) (x : Kvˣ) :
    (∀ z ∈ completedRealizationField w j ρ, rec x z = z) ↔ x ∈ parameterNormSubgroup v aK m := by
  sorry

/-- Paper: Complete Lemma III.2.7.1.3, p. 278. Equality of the two local fields: the local relative division
orbit field of a relative Lubin–Tate datum with η = `D.xi` agrees with the completion at w of
the unsigned ray field F_{𝔭^m} exactly when η/a_v ∈ V_m, for a global generator a_v of
𝔭_v^{r_v}. -/
theorem RelativeLubinTateDatum.orbitField_eq_completedRealizationField_iff [Algebra Kv Lw]
    [Algebra Ov Rw] [Algebra Kv Ω] [IsScalarTower Kv Lw Ω] (D : RelativeLubinTateDatum v w)
    (s : LocalGround g v w) (hKL : IsCompatibleCompletion v w s) (m : ℕ+)
    {ρ : Gal(ΩH/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) NoReal}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) NoReal g ρ) (j : ΩH →ₐ[H] Ω)
    {a : 𝓞 F} (ha : IsPrimePowerGenerator v a) (aK : Kvˣ)
    (haK : (aK : Kv) = algebraMap F Kv (a : F)) :
    D.orbitField m Ω = completedRealizationField w j ρ ↔
      D.xi * aK⁻¹ ∈ unitCongruenceSubgroup v m := by
  sorry

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278 (Proposition 2.2 and Lemma 2.3). For coherent
principalizers the condition holds simultaneously for all v and m: if the relative parameter
of the datum has the norm ξ_v of the coherent principalizer π_v (as for the integral model,
Lemma 2.3), the local relative division orbit field equals the completion of F_{𝔭^m}. -/
theorem RelativeLubinTateDatum.orbitField_eq_completedRealizationField_of_coherent
    [Algebra Kv Lw] [Algebra Ov Rw] [Algebra Kv Ω] [IsScalarTower Kv Lw Ω]
    (c : CoherentGenerators g) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (D : RelativeLubinTateDatum v w) (hD : (D.xi : Kv) = algebraMap F Kv (ξ : F))
    (s : LocalGround g v w) (hKL : IsCompatibleCompletion v w s) (m : ℕ+)
    {ρ : Gal(ΩH/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) NoReal}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) NoReal g ρ) (j : ΩH →ₐ[H] Ω) :
    D.orbitField m Ω = completedRealizationField w j ρ := by
  obtain ⟨ξ', hξ', hspan⟩ := normParameter_descends c v
  have hξeq : ξ = ξ' :=
    FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (hξ.trans hξ'.symm)
  have ha : IsPrimePowerGenerator v ξ := by
    rw [IsPrimePowerGenerator, hξeq, hspan, localDegree_eq_orderOf_sigma g v]
  exact (RelativeLubinTateDatum.orbitField_eq_completedRealizationField_iff Ω D s hKL m hρ j ha
    D.xi hD).mpr (by
      rw [mul_inv_cancel]
      exact one_mem _)

end LocalAgreement

/-! ### The local orbit field of the integral model -/

section ModelOrbitField

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m
local notation "Ipm" => primeIdeal v ^ (m : ℕ)

variable (w) in
/-- Paper: Complete Definition III.2.7.3.1, p. 279. The formal scalar [a] of the integral model over 𝒪_{H_w}. -/
@[expose] def IntegralModel.completedScalar (a : 𝓞 F) : PowerSeries Rw :=
  (M.action.act a).toPowerSeries.map (algebraMap (𝓞 H) Rw)

/-- Paper: Complete Definition III.2.7.3.1, (III.2.7.3.1), p. 279. The local orbit field M = T_m^{E_{𝔭^m}} of the
integral model: the subfield of the local division field T_m fixed by the global unit
scalars. -/
@[expose] def localOrbitField : IntermediateField Lw Ω :=
  unitOrbitField Ω (M.divisionIdeal s m) (M.completedScalar w)

/-- Paper: Complete Definition III.2.7.3.1, p. 279. The local division field T_m of Definition 8.2 is the
division field of the division ideal. -/
theorem localDivisionField_eq_divisionFieldOf :
    localDivisionField M s m Ω = divisionFieldOf Ω (M.divisionIdeal s m) :=
  rfl

/-- Paper: Complete Definition III.2.7.3.1, p. 279. M = T_m^{E_{𝔭^m}} ⊆ T_m. -/
theorem localOrbitField_le_localDivisionField :
    localOrbitField M s m Ω ≤ localDivisionField M s m Ω :=
  inf_le_left

end ModelOrbitField

/-! ### Lemma 9.3 for the integral model -/

section ModelAgreement

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable {ΩH : Type*} [Field ΩH] [Algebra H ΩH] [IsAlgClosure H ΩH]
variable (Ω : Type*) [Field Ω] [Algebra (w.adicCompletion H) Ω]
  [IsAlgClosure (w.adicCompletion H) Ω] [Algebra H Ω] [IsScalarTower H (w.adicCompletion H) Ω]

local notation "NoReal" => (∅ : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Lemma III.2.7.1.3, proof, p. 278 (Proposition 2.2 makes the condition hold simultaneously
for all v and m). For the integral model of a coherent family the local orbit field
M = T_m^{E_{𝔭^m}} of Definition 9.6 is the completion at w of the unsigned ray field F_{𝔭^m},
for every v, every w ∣ v and every m. -/
theorem localOrbitField_eq_completedRealizationField (s : LocalGround g v w) (m : ℕ+)
    {ρ : Gal(ΩH/H) →* SignedResidueClass (primeIdeal v ^ (m : ℕ)) NoReal}
    (hρ : IsSignedRealization (primeIdeal v ^ (m : ℕ)) NoReal g ρ) (j : ΩH →ₐ[H] Ω) :
    localOrbitField M s m Ω = completedRealizationField w j ρ := by
  sorry

end ModelAgreement

section OrbitFieldWitness

local notation "Kp" v => HeightOneSpectrum.adicCompletion ℚ v

/-- Paper: Complete Definition III.2.7.3.1, p. 279. Non-vacuity and non-triviality of `localOrbitField`: over
F = H = ℚ at v = (5) and m = 1, the orbit field ℚ_5(ζ₅)^{±1} = ℚ_5(ζ₅ + ζ₅⁻¹) is a proper
nontrivial subfield of T_1 = ℚ_5(ζ₅). -/
theorem localOrbitField_rational_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v v),
      v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)} ∧
      localOrbitField M s 1 (AlgebraicClosure (Kp v)) ≠ ⊥ ∧
      localOrbitField M s 1 (AlgebraicClosure (Kp v)) ≠ localDivisionField M s 1 (AlgebraicClosure (Kp v)) := by
  sorry

end OrbitFieldWitness

end Masullo.ADIII
