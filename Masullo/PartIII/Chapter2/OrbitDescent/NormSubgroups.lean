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

section OrbitNormHelpers

variable {F : Type*} {H : Type*} [Field F] [NumberField F] [Field H] [NumberField H]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

private theorem orbit_valuative [Algebra Kv Lw] (i : Ov →+* Rw)
    (hc : ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (i a : Lw))
    (hm : (IsLocalRing.maximalIdeal Ov).map i = IsLocalRing.maximalIdeal Rw) :
    ValuativeExtension Kv Lw := by
  have he : (Valued.v.comap (algebraMap Kv Lw)).IsEquiv Valued.v := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    rw [Valuation.comap_apply, ← HeightOneSpectrum.mem_adicCompletionIntegers,
      ← HeightOneSpectrum.mem_adicCompletionIntegers]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hc ⟨x, hx⟩]; exact (i ⟨x, hx⟩).property⟩
    by_contra hn
    obtain ⟨hy, hy'⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((ValuationSubring.inv_mem_nonunits_iff Ov).mpr (Or.inr hn))
    have hz := Ideal.mem_map_of_mem i hy'
    rw [hm] at hz
    have hx0 : x ≠ 0 := fun h ↦ hn (by rw [h]; exact zero_mem _)
    have hinv : i ⟨x⁻¹, hy⟩ * (⟨_, hx⟩ : Rw) = 1 := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, ← hc, OneMemClass.coe_one]
      exact (map_mul (algebraMap Kv Lw) x⁻¹ x).symm.trans
        (by rw [inv_mul_cancel₀ hx0, map_one])
    exact (IsLocalRing.mem_maximalIdeal _).mp hz ⟨⟨_, _, hinv, (mul_comm _ _).trans hinv⟩, rfl⟩
  exact ⟨fun {x y} ↦ he x y⟩

private theorem orbit_unramified [Algebra Kv Lw] [ValuativeExtension Kv Lw] (i : Ov →+* Rw)
    (hc : ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (i a : Lw))
    (hm : (IsLocalRing.maximalIdeal Ov).map i = IsLocalRing.maximalIdeal Rw) :
    TauCeti.IsUnramified Kv Lw := by
  let e := v.integerEquivAdicCompletionIntegers (K := F)
  let f := w.integerEquivAdicCompletionIntegers (K := H)
  let j := algebraMap (ValuativeRel.valuation Kv).integer (ValuativeRel.valuation Lw).integer
  have he : f.toRingHom.comp j = i.comp e.toRingHom := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact (w.coe_integerEquivAdicCompletionIntegers (j x)).trans
      ((congrArg (algebraMap Kv Lw) (v.coe_integerEquivAdicCompletionIntegers x).symm).trans
        (hc (e x)))
  apply (TauCeti.isUnramified_iff_map_maximalIdeal_eq Kv Lw).mpr
  have h := congrArg (fun p ↦ Ideal.map p (IsLocalRing.maximalIdeal
    (ValuativeRel.valuation Kv).integer)) he
  have he' : (IsLocalRing.maximalIdeal (ValuativeRel.valuation Kv).integer).map
      e.toRingHom = IsLocalRing.maximalIdeal Ov := IsLocalRing.map_ringEquiv_maximalIdeal e
  rw [← Ideal.map_map, ← Ideal.map_map, he', hm] at h
  apply (Ideal.relIsoOfBijective f.toRingHom f.bijective).symm.injective
  exact h.trans (IsLocalRing.map_ringEquiv_maximalIdeal f).symm

variable {Ω : Type*} [Field Ω] [Algebra (w.adicCompletion H) Ω]
  [Algebra (v.adicCompletion F) (w.adicCompletion H)] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω]

private theorem orbit_unit_fixes_base [IsAlgClosure Lw Ω] [FiniteDimensional Kv Lw]
    (i : Ov →+* Rw) (hc : ∀ a : Ov, algebraMap Kv Lw (a : Kv) = (i a : Lw))
    (hm : (IsLocalRing.maximalIdeal Ov).map i = IsLocalRing.maximalIdeal Rw)
    (T : IntermediateField Lw Ω) [FiniteDimensional Kv (T.restrictScalars Kv)]
    [IsAbelianGalois Kv (T.restrictScalars Kv)]
    {rec : Kvˣ → Gal(Ω/Kv)} (hr : IsLocalArtinMap v rec) (e : (𝓞 F)ˣ) (a : Lw) :
    rec (sec9a_unitK v e) (algebraMap Lw Ω a) = algebraMap Lw Ω a := by
  let := orbit_valuative i hc hm
  let := orbit_unramified i hc hm
  have hu : sec9a_unitK v e ∈ TauCeti.unitFiltration Kv 0 :=
    v.mem_unitFiltration_zero_adicCompletion_iff.mpr (sec9a_valued_unit v e)
  rw [← TauCeti.map_normUnits_unitFiltration Kv Lw 0] at hu
  obtain ⟨b, _, hb⟩ := hu
  obtain ⟨r, hr'⟩ := exists_isLocalArtinMap w (Ω := Ω)
  have hn : Units.map (Algebra.norm Kv : Lw →* Kv) b = sec9a_unitK v e :=
    (Units.ext (TauCeti.Algebra.coe_normUnits Kv b).symm).trans hb
  rw [← hn]
  exact (IsLocalArtinMap.norm_functorial (fun x ↦ by rw [hc]; exact (i x).property)
    hr hr' (T.restrictScalars Kv) b _ (T.algebraMap_mem a)).symm.trans ((r b).commutes a)

private theorem orbit_scalar_agrees (d : Ideal (PowerSeries Rw)) (f : 𝓞 F → PowerSeries Rw)
    (σ τ : Gal(Ω/Lw)) (a : 𝓞 F) (hs : ActsAsScalar Ω d f σ a) (ht : ActsAsScalar Ω d f τ a)
    (z : Ω) (hz : z ∈ divisionFieldOf Ω d) : σ z = τ z := by
  apply IntermediateField.adjoin_induction Lw (motive := fun z _ ↦ σ z = τ z) _ _ _ _ _ hz
  · rintro _ ⟨P, rfl⟩
    exact (hs P).trans (ht P).symm
  · exact fun a ↦ (σ.commutes a).trans (τ.commutes a).symm
  · intro x y _ _ hx hy
    rw [map_add, map_add, hx, hy]
  · intro x _ hx
    rw [map_inv₀, map_inv₀, hx]
  · intro x y _ _ hx hy
    rw [map_mul, map_mul, hx, hy]

private theorem orbit_fixes_iff (T : IntermediateField Kv Ω) [FiniteDimensional Kv T]
    [IsAbelianGalois Kv T] (E : Set Ω) (rec : Kvˣ → Gal(Ω/Kv)) (hr : IsLocalArtinMap v rec)
    (hE : ∀ z, z ∈ E ↔ z ∈ T ∧ ∀ e : (𝓞 F)ˣ, rec (sec9a_unitK v e) z = z) (x : Kvˣ) :
    (∀ z ∈ E, rec x z = z) ↔ ∃ e : (𝓞 F)ˣ, ∀ z ∈ T, rec (sec9a_unitK v e * x) z = z := by
  let r : Kvˣ →* Gal(T/Kv) := MonoidHom.mk' (fun y ↦ (rec y).restrictNormal T) (by
    intro a b
    apply AlgEquiv.ext
    intro z
    apply (algebraMap T Ω).injective
    rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
    exact (hr.2 T inferInstance inferInstance).1 a b z z.property)
  let u : (𝓞 F)ˣ →* Kvˣ := Units.map ((algebraMap F Kv).toMonoidHom.comp
    (algebraMap (𝓞 F) F).toMonoidHom)
  have hfix (y : Kvˣ) (z : T) : r y z = z ↔ rec y z = z := by
    rw [← (algebraMap T Ω).injective.eq_iff]
    exact (congrArg (· = (z : Ω)) ((rec y).restrictNormal_commutes T z)).to_iff
  have hker (y : Kvˣ) : (∀ z ∈ T, rec y z = z) ↔ r y = 1 := by
    refine ⟨fun h ↦ AlgEquiv.ext fun z ↦ (hfix y z).mpr (h z z.property), fun h z hz ↦ ?_⟩
    exact (hfix y ⟨z, hz⟩).mp (by rw [h]; rfl)
  constructor
  · intro h
    have hx : r x ∈ (r.comp u).range := by
      rw [← IntermediateField.fixingSubgroup_fixedField (r.comp u).range,
        IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      apply (hfix x z).mpr
      refine h z ((hE z).mpr ⟨z.property, fun e ↦ (hfix (u e) z).mp ?_⟩)
      rw [IntermediateField.mem_fixedField_iff] at hz
      exact hz (r (u e)) ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hx
    refine ⟨e⁻¹, (hker (u e⁻¹ * x)).mpr ?_⟩
    rw [map_mul, map_inv, map_inv, ← he, MonoidHom.comp_apply, inv_mul_cancel]
  · rintro ⟨e, he⟩ z hz
    obtain ⟨ht, hu⟩ := (hE z).mp hz
    apply (rec (sec9a_unitK v e)).injective
    rw [← (hr.2 T inferInstance inferInstance).1 _ _ z ht, he z ht, hu e]

private theorem orbit_norm_iff (d : Ideal (PowerSeries Rw)) (f : 𝓞 F → PowerSeries Rw)
    (m : ℕ+) (η : Kvˣ) (rec : Kvˣ → Gal(Ω/Kv)) (hr : IsLocalArtinMap v rec)
    (hfin : FiniteDimensional Kv ((divisionFieldOf Ω d).restrictScalars Kv))
    (hab : IsAbelianGalois Kv ((divisionFieldOf Ω d).restrictScalars Kv))
    (hker : ∀ x : Kvˣ, (∀ z ∈ divisionFieldOf Ω d, rec x z = z) ↔
      ∃ (k : ℤ) (h : Ov), (x : Kv) = (η : Kv) ^ k * (h : Kv) ∧
        h - 1 ∈ IsLocalRing.maximalIdeal Ov ^ (m : ℕ))
    (hact : ∀ e : (𝓞 F)ˣ, ∃ σ : Gal(Ω/Lw), (∀ z, σ z = rec (sec9a_unitK v e) z) ∧
      ActsAsScalar Ω d f σ (e⁻¹ : (𝓞 F)ˣ)) (x : Kvˣ) :
    (∀ z ∈ unitOrbitField Ω d f, rec x z = z) ↔ x ∈ parameterNormSubgroup v η m := by
  have hE (z : Ω) : z ∈ unitOrbitField Ω d f ↔ z ∈ divisionFieldOf Ω d ∧
      ∀ e : (𝓞 F)ˣ, rec (sec9a_unitK v e) z = z := by
    rw [mem_unitOrbitField_iff]
    refine and_congr_right fun hz ↦ ⟨fun h e ↦ ?_, fun h σ e hs ↦ ?_⟩
    · obtain ⟨σ, he, hs⟩ := hact e
      exact (he z).symm.trans (h σ e⁻¹ hs)
    · obtain ⟨τ, he, ht⟩ := hact e⁻¹
      rw [inv_inv] at ht
      exact (orbit_scalar_agrees d f σ τ e hs ht z hz).trans ((he z).trans (h e⁻¹))
  refine (orbit_fixes_iff ((divisionFieldOf Ω d).restrictScalars Kv)
    (unitOrbitField Ω d f) rec hr hE x).trans ?_
  rw [mem_parameterNormSubgroup_iff]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨k, h, heq, hh⟩ := (hker _).mp he
    refine ⟨k, (η ^ k)⁻¹ * x, (mem_unitCongruenceSubgroup_iff v m _).mpr
      ⟨e⁻¹, h, ?_, hh⟩, (mul_inv_cancel_left _ _).symm⟩
    rw [Units.val_mul, sec9a_unitK_val] at heq
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      sec9a_algebraMap_unit_inv, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ η.ne_zero),
      mul_left_comm, ← heq, inv_mul_cancel_left₀]
    exact (sec9a_unitK v e).ne_zero
  · rintro ⟨k, y, hy, rfl⟩
    obtain ⟨e, h, heq, hh⟩ := (mem_unitCongruenceSubgroup_iff v m y).mp hy
    refine ⟨e⁻¹, (hker _).mpr ⟨k, h, ?_, hh⟩⟩
    rw [Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, sec9a_unitK_val,
      sec9a_algebraMap_unit_inv, heq, mul_left_comm, inv_mul_cancel_left₀]
    exact (sec9a_unitK v e).ne_zero

end OrbitNormHelpers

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
  obtain ⟨hfin, hab, _, hker, hact⟩ := relativeLubinTate_reciprocity D m Ω rec hrec
  let := D.finite
  let T := divisionFieldOf Ω (D.divisionIdeal m)
  have : FiniteDimensional Kv (T.restrictScalars Kv) := hfin
  have : IsAbelianGalois Kv (T.restrictScalars Kv) := hab
  refine orbit_norm_iff (D.divisionIdeal m) D.unitScalar m D.xi rec hrec hfin hab hker ?_ x
  intro e
  let σ : Gal(Ω/Lw) := AlgEquiv.ofCommutes (rec (sec9a_unitK v e)).toRingEquiv
    (orbit_unit_fixes_base (algebraMap Ov Rw) D.compat D.unramified T hrec e)
  refine ⟨σ, fun _ ↦ rfl, fun P ↦ ?_⟩
  let b := Units.map (algebraMap (𝓞 F) Ov).toMonoidHom e
  refine hact b (algebraMap (𝓞 F) Ov (↑(e⁻¹ : (𝓞 F)ˣ))) ?_ P (σ.toAlgHom.comp P)
    (fun _ ↦ rfl)
  · have hb : (b : Ov) = algebraMap (𝓞 F) Ov e := rfl
    rw [hb, ← map_mul, Units.inv_mul, map_one, sub_self]
    exact zero_mem _

end LocalNormGroup

section RayCompletionHelpers

open TauCeti

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] {g : Ground F H} {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}

local notation "Kv" => v.adicCompletion F
local notation "Lw" => w.adicCompletion H
local notation "Ov" => v.adicCompletionIntegers F
local notation "NoReal" => (∅ : Set {τ : InfinitePlace F // τ.IsReal})

private theorem ray_ord (x : Kvˣ) :
    adicOrd v (x : Kv) = (normalizedValuation Kv x).toAdd := by
  rw [adicOrd, ← WithZero.log_inv, ← v.normalizedValuationWithZero_adicCompletion,
    normalizedValuationWithZero_coe]
  rfl

variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

/-- The integral congruence in the Artin normalization implies the valuation inequality
for Frobenius on a finite normal extension. -/
private theorem ray_frob {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra Kv L] [ValuativeExtension Kv L]
    [FiniteDimensional Kv L] [Algebra L Ω] [IsScalarTower Kv L Ω] [Normal Kv L]
    (σ : Gal(Ω/Kv)) (hσ : IsResidueFrobeniusPower v σ 1)
    (y : (ValuativeRel.valuation L).integer) :
    ValuativeRel.valuation L (σ.restrictNormal L (y : L) -
      (y : L) ^ v.asIdeal.absNorm) < 1 := by
  let := Algebra.compHom L (v.adicCompletionIntegers F).subtype
  have : IsScalarTower Ov Kv L := .of_algebraMap_eq fun _ ↦ rfl
  have hi (a : L) (ha : ValuativeRel.valuation L a ≤ 1) :
      IsLocalIntegral v (algebraMap L Ω a) := by
    have h := (v.valuation_integers_adicCompletionIntegers (K := F)
      |>.isIntegral_iff_valuation_le_one a).mpr ha
    rw [IsLocalIntegral, IsScalarTower.algebraMap_eq Kv L Ω, RingHom.comp_assoc]
    exact RingHom.IsIntegralElem.map h _
  have h := hσ _ (hi y y.property)
  simp only [zero_le_one, ↓reduceIte, Int.toNat_one, pow_one,
    ← σ.restrictNormal_commutes L, ← map_pow, ← map_sub] at h
  by_contra! hn
  have hn0 := (Valuation.ne_zero_iff _).mp (ne_of_gt (zero_lt_one.trans_le hn))
  exact h.2 _ (by rw [← map_mul, inv_mul_cancel₀ hn0, map_one])
    (hi _ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hn))

variable [Algebra (w.adicCompletion H) Ω] [A : Algebra (v.adicCompletion F) (w.adicCompletion H)]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω] [IsAlgClosure (w.adicCompletion H) Ω]

private theorem ray_completion_finite (s : LocalGround g v w) (hc : IsCompatibleCompletion v w s) :
    FiniteDimensional Kv Lw ∧ IsScalarTower F Kv Lw ∧ Module.finrank Kv Lw = localDegree v := by
  have := s.liesOver
  have he : algebraMap Kv Lw = HeightOneSpectrum.adicCompletionExtension F H v w := by
    apply IsLocalization.ringHom_ext Ov⁰
    refine RingHom.ext fun a ↦ ?_
    have hd := v.denseRange_algebraMap_adicCompletionIntegers (K := F)
    have h := (HeightOneSpectrum.continuous_adicCompletionExtension F H v w).comp
      (continuous_subtypeVal (p := fun t : Kv ↦ t ∈ Ov))
    refine (hc a).trans (congrFun (hd.equalizer
      (continuous_subtypeVal.comp s.intMap_continuous) h ?_) a)
    funext b
    simp only [Function.comp_apply, s.intMap_extends]
    exact (HeightOneSpectrum.adicCompletionExtension_algebraMap F H v w b).symm
  have ha : A =
      (HeightOneSpectrum.adicCompletionExtension F H v w).toAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun he)
  have hd := localDegree_eq_finrank s (HeightOneSpectrum.adicCompletionExtension F H v w)
    (HeightOneSpectrum.continuous_adicCompletionExtension F H v w)
    (HeightOneSpectrum.adicCompletionExtension_coe F H v w)
  have hdeg : Module.finrank Kv Lw = localDegree v := by rw [ha]; exact hd
  refine ⟨FiniteDimensional.of_finrank_pos (by rw [hdeg]; exact orderOf_pos _),
    IsScalarTower.of_algebraMap_eq fun a ↦ ?_, hdeg⟩
  rw [he]
  exact (HeightOneSpectrum.adicCompletionExtension_coe F H v w a).symm

open scoped IsMulCommutative in
private theorem ray_finite_abelian {K B : Type*} [Field K] [Field B]
    [Algebra K B] [IsGalois K B] (E : IntermediateField K B)
    {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    (r : Gal(B/K) →* G) (he : E.fixingSubgroup = r.ker) :
    FiniteDimensional K E ∧ IsAbelianGalois K E := by
  have : E.fixingSubgroup.FiniteIndex := he.symm ▸ Subgroup.finiteIndex_ker r
  have : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).mp (he.symm ▸ r.normal_ker)
  refine ⟨(InfiniteGalois.isOpen_iff_finite E).mp
    (E.fixingSubgroup.isOpen_of_isClosed_of_finiteIndex (InfiniteGalois.fixingSubgroup_isClosed E)),
    { is_comm.comm := ?_ }⟩
  intro a b
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective B a
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective B b
  rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
    E.restrictNormalHom_ker, he, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm
      (r σ) (r τ), mul_inv_cancel]

variable {ΩH : Type*} [Field ΩH] [Algebra H ΩH] [IsAlgClosure H ΩH]
  [Algebra H Ω] [IsScalarTower H (w.adicCompletion H) Ω]

/-- Restriction to the base completion and to the global ray field detects the action
on their compositum. Both restriction targets are finite abelian. -/
private theorem ray_completion_ab [FiniteDimensional Kv Lw] [IsAbelianGalois Kv Lw]
    [IsScalarTower F Kv Lw] {I : (Ideal (𝓞 F))⁰} {ρ : Gal(ΩH/H) →* SignedResidueClass I NoReal}
    (hρ : IsSignedRealization I NoReal g ρ) (j : ΩH →ₐ[H] Ω) :
    FiniteDimensional Kv ((completedRealizationField w j ρ).restrictScalars Kv) ∧
      IsAbelianGalois Kv ((completedRealizationField w j ρ).restrictScalars Kv) := by
  let := Algebra.compHom ΩH (algebraMap F H)
  have : IsScalarTower F H ΩH := .of_algebraMap_eq fun _ ↦ rfl
  have : IsAlgClosure F ΩH := IsAlgClosure.ofAlgebraic F H ΩH
  have : IsAlgClosure Kv Ω := IsAlgClosure.ofAlgebraic Kv Lw Ω
  let := Algebra.compHom Ω (algebraMap F H)
  have : IsScalarTower F H Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F Kv Ω := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply F H Ω, IsScalarTower.algebraMap_apply H Lw Ω,
      IsScalarTower.algebraMap_apply Kv Lw Ω, ← IsScalarTower.algebraMap_apply F Kv Lw,
      IsScalarTower.algebraMap_apply F H Lw]
  let R := (realizationField ρ).restrictScalars F
  have : FiniteDimensional F R := hρ.isSignedRayField.1
  have : IsAbelianGalois F R := hρ.isSignedRayField.2.1
  let f := (j.restrictScalars F).comp R.val
  let r := (AlgEquiv.restrictNormalHom Lw : Gal(Ω/Kv) →* Gal(Lw/Kv)).prod
    (f.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom F))
  refine ray_finite_abelian _ r ?_
  apply Subgroup.ext
  intro σ
  rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker, Prod.ext_iff]
  constructor
  · intro h
    exact ⟨AlgEquiv.ext fun a ↦ (algebraMap Lw Ω).injective
      (((σ.restrictNormal_commutes Lw a)).trans (h _ ((completedRealizationField w j ρ).algebraMap_mem a))),
      AlgEquiv.ext fun a ↦ f.injective ((f.restrictNormalHom_commutes (σ.restrictScalars F) a).trans
        (h _ (IntermediateField.subset_adjoin Lw _ ⟨a, a.property, rfl⟩)))⟩
  · rintro ⟨h₁, h₂⟩
    have hL : σ.restrictNormal Lw = 1 := h₁
    have hR : f.restrictNormalHom (σ.restrictScalars F) = 1 := h₂
    let τ : Gal(Ω/Lw) := AlgEquiv.ofCommutes σ.toRingEquiv fun a ↦
      (σ.restrictNormal_commutes Lw a).symm.trans (by rw [hL]; rfl)
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff Lw τ).mpr
    rintro _ ⟨a, ha, rfl⟩
    exact (f.restrictNormalHom_commutes (σ.restrictScalars F) ⟨a, ha⟩).symm.trans
      (by rw [hR]; rfl)

end RayCompletionHelpers

section ArtinDetection

open TauCeti IntermediateField

/- For E/K finite abelian, adjoin the unramified extension U/K of degree [E:K]!.
If σ acts by Frobenius on U, its fixed field in EU has degree at most [E:K] and
meets U trivially. Its residue degree therefore divides [U:K] and equals one.
A uniformizer norm from this fixed field has Artin symbol σ on E. -/

section

variable {K B : Type*} [Field K] [Field B] [Algebra K B]
  (E U : IntermediateField K B) [FiniteDimensional K E] [FiniteDimensional K U]
  [IsAbelianGalois K E] [IsAbelianGalois K U]

private theorem twist_finrank {L : Type*} [Field L] [Algebra K L] (R : IntermediateField K L) :
    Module.finrank K R * Module.finrank R L = Module.finrank K L :=
  Module.finrank_mul_finrank K R L

private theorem twist_degree (σ : Gal(B/K))
    (ho : orderOf (AlgEquiv.restrictNormalHom U σ) = Module.finrank K U) :
    let M := E ⊔ U
    let R := fixedField (Subgroup.zpowers (AlgEquiv.restrictNormalHom M σ))
    Module.finrank K (R.map M.val) ≤ Module.finrank K E := by
  let M := E ⊔ U
  let τ := AlgEquiv.restrictNormalHom M σ
  let R := fixedField (Subgroup.zpowers τ)
  have hd : Module.finrank K U ∣ orderOf τ := by
    rw [← ho, ← restrictNormalHom_inclusion (le_sup_right : U ≤ M)]
    exact orderOf_map_dvd _ _
  have hm : Module.finrank R M = orderOf τ :=
    (finrank_fixedField_eq_card _).trans (Nat.card_zpowers τ)
  have hb : Module.finrank K R * Module.finrank K U ≤ Module.finrank K E * Module.finrank K U :=
    calc
      _ ≤ Module.finrank K R * Module.finrank R M := Nat.mul_le_mul_left _ (by
        rw [hm]; exact Nat.le_of_dvd (orderOf_pos _) hd)
      _ = Module.finrank K M := twist_finrank R
      _ ≤ _ := finrank_sup_le E U
  exact (R.equivMap M.val).toLinearEquiv.finrank_eq.symm.trans_le
    (Nat.le_of_mul_le_mul_right hb Module.finrank_pos)

private theorem twist_disjoint (σ : Gal(B/K))
    (hgen : Subgroup.zpowers (AlgEquiv.restrictNormalHom U σ) = ⊤) :
    let M := E ⊔ U
    let R := fixedField (Subgroup.zpowers (AlgEquiv.restrictNormalHom M σ))
    R.map M.val ⊓ U ≤ ⊥ := by
  intro M R z hz
  obtain ⟨ha, hu⟩ := IntermediateField.mem_inf.mp hz
  obtain ⟨a, ha, ha'⟩ := R.mem_map.mp ha
  have hf : σ z = z := by
    rw [← ha']
    exact (AlgEquiv.restrictNormalHom_apply M σ a).symm.trans
      (congrArg Subtype.val ((mem_fixedField_iff _ _).mp ha _ (Subgroup.mem_zpowers _)))
  let y : U := ⟨z, hu⟩
  have hy : AlgEquiv.restrictNormalHom U σ y = y :=
    Subtype.ext ((AlgEquiv.restrictNormalHom_apply U σ y).trans hf)
  have ht : (⊤ : Subgroup Gal(U/K)) ≤ MulAction.stabilizer Gal(U/K) y := by
    rw [← hgen]
    exact Subgroup.zpowers_le.mpr hy
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).mpr
    (fun γ ↦ ht (Subgroup.mem_top γ))
  exact IntermediateField.mem_bot.mpr ⟨b, congrArg Subtype.val hb⟩

private theorem twist_restrict (σ τ : Gal(B/K))
    (hd : Module.finrank K E ∣ orderOf (AlgEquiv.restrictNormalHom U σ))
    (hu : AlgEquiv.restrictNormalHom U τ = AlgEquiv.restrictNormalHom U σ)
    (hfix : let M := E ⊔ U
            let R := fixedField (Subgroup.zpowers (AlgEquiv.restrictNormalHom M σ))
            ∀ z ∈ R.map M.val, τ z = z) :
    AlgEquiv.restrictNormalHom E τ = AlgEquiv.restrictNormalHom E σ := by
  let M := E ⊔ U
  have ht : AlgEquiv.restrictNormalHom M τ ∈ Subgroup.zpowers (AlgEquiv.restrictNormalHom M σ) := by
    rw [← fixingSubgroup_fixedField (Subgroup.zpowers _), IntermediateField.mem_fixingSubgroup_iff]
    exact fun a ha ↦ Subtype.ext ((AlgEquiv.restrictNormalHom_apply M τ a).trans
      (hfix _ ⟨a, ha, rfl⟩))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ht
  have hpow (L : IntermediateField K B) [Normal K L] (h : L ≤ M) :
      AlgEquiv.restrictNormalHom L σ ^ k = AlgEquiv.restrictNormalHom L τ := by
    rw [← restrictNormalHom_inclusion h σ, ← restrictNormalHom_inclusion h τ, ← map_zpow, hk]
  have hu' := (hpow U le_sup_right).trans hu
  have hd' : orderOf (AlgEquiv.restrictNormalHom E σ) ∣ Module.finrank K E := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard _
  have hd'' : (orderOf (AlgEquiv.restrictNormalHom E σ) : ℤ) ∣ k - 1 :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (hd'.trans hd))
      (orderOf_dvd_sub_iff_zpow_eq_zpow.mpr (hu'.trans (zpow_one _).symm))
  exact (hpow E le_sup_left).symm.trans
    (orderOf_dvd_sub_iff_zpow_eq_zpow.mp hd'' |>.trans (zpow_one _))

end

variable {F : Type*} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
local notation "Kv" => v.adicCompletion F
variable {Ω : Type*} [Field Ω] [Algebra (v.adicCompletion F) Ω]

private theorem twist_uniformizer {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec) (d : ℕ)
    (R : IntermediateField Kv Ω) [FiniteDimensional Kv R] [IsAbelianGalois Kv R]
    (hd : Module.finrank Kv R ≤ d)
    (hint : R ⊓ unramifiedExtension Kv Ω d.factorial ≤ ⊥) :
    ∃ x : Kvˣ, adicOrd v (x : Kv) = 1 ∧ ∀ z ∈ R, rec x z = z := by
  let := finiteIntermediateFieldValuativeRel Kv Ω R
  let := finiteIntermediateFieldTopology Kv Ω R
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv Ω R
  have := finiteIntermediateField_valuativeExtension Kv Ω R
  let f := inertiaDegree Kv R
  let V := unramifiedExtension Kv R f
  have hv : Module.finrank Kv V = f := finrank_unramifiedExtension_inertiaDegree Kv R
  have hfd : f ∣ d.factorial := by
    refine Nat.dvd_factorial (inertiaDegree_pos (K := Kv) (L := R)) ?_
    rw [← hv]
    exact (Nat.le_of_dvd Module.finrank_pos (Module.finrank_dvd_finrank_right Kv V R)).trans hd
  have hb : V.map R.val = ⊥ := by
    apply bot_unique
    refine le_trans (le_inf ?_ ((map_unramifiedExtension_le f R.val).trans
      (unramifiedExtension_le_of_dvd (Nat.factorial_ne_zero d) hfd))) hint
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hf : inertiaDegree Kv R = 1 := by
    exact hv.symm.trans ((V.equivMap R.val).toLinearEquiv.finrank_eq.trans (by
      rw [hb, IntermediateField.finrank_bot]))
  obtain ⟨π, hπ⟩ := normalizedValuation_surjective (K := R) (Multiplicative.ofAdd 1)
  let x := Algebra.normUnits Kv π
  have hn : (x : Kv) = Algebra.norm Kv (π : R) := TauCeti.Algebra.coe_normUnits Kv π
  have hn0 : Algebra.norm Kv (π : R) ≠ 0 := by rw [← hn]; exact x.ne_zero
  refine ⟨x, ?_, ?_⟩
  · rw [ray_ord, toAdd_normalizedValuation_norm, hf, hπ, toAdd_ofAdd,
      Nat.cast_one, mul_one]
  · rw [show x = Units.mk0 _ hn0 from Units.ext hn]
    exact (hr.2 R inferInstance inferInstance).2 π hn0

private theorem twist_frobenius {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec)
    (U : IntermediateField Kv Ω) [ValuativeRel U] [TopologicalSpace U]
    [IsNonarchimedeanLocalField U] [ValuativeExtension Kv U] [FiniteDimensional Kv U]
    [IsGalois Kv U] [IsUnramified Kv U] {π : Kvˣ} (hp : adicOrd v (π : Kv) = 1) :
    AlgEquiv.restrictNormalHom U (rec π) = frobeniusAlgEquiv (K := Kv) (L := U) := by
  refine eq_frobeniusAlgEquiv_of_valuation_sub_pow_lt_one _ fun y ↦ ?_
  rw [v.natCard_residueField_adicCompletion_eq_absNorm]
  exact ray_frob _ (hr.1 π hp) y

private theorem twist_lift {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec)
    (E : IntermediateField Kv Ω) [FiniteDimensional Kv E] [IsAbelianGalois Kv E]
    (U : IntermediateField Kv Ω) [FiniteDimensional Kv U] [IsAbelianGalois Kv U]
    (hU : U = unramifiedExtension Kv Ω (Module.finrank Kv E).factorial)
    (σ : Gal(Ω/Kv)) (hgen : Subgroup.zpowers (AlgEquiv.restrictNormalHom U σ) = ⊤)
    (ho : orderOf (AlgEquiv.restrictNormalHom U σ) = Module.finrank Kv U)
    (hdiv : Module.finrank Kv E ∣ Module.finrank Kv U)
    (hf : ∀ x : Kvˣ, adicOrd v (x : Kv) = 1 →
      AlgEquiv.restrictNormalHom U (rec x) = AlgEquiv.restrictNormalHom U σ) :
    ∃ x : Kvˣ, AlgEquiv.restrictNormalHom E (rec x) = AlgEquiv.restrictNormalHom E σ := by
  let M := E ⊔ U
  let R := fixedField (Subgroup.zpowers (AlgEquiv.restrictNormalHom M σ))
  have : FiniteDimensional Kv (R.map M.val) :=
    Module.Finite.equiv (R.equivMap M.val).toLinearEquiv
  have : IsAbelianGalois Kv (R.map M.val) :=
    IsAbelianGalois.of_algHom (R.equivMap M.val).symm.toAlgHom
  have hi : R.map M.val ⊓ unramifiedExtension Kv Ω (Module.finrank Kv E).factorial ≤ ⊥ := by
    rw [← hU]
    exact twist_disjoint E U σ hgen
  obtain ⟨x, hx, hfix⟩ := twist_uniformizer hr _ (R.map M.val) (twist_degree E U σ ho) hi
  exact ⟨x, twist_restrict E U σ (rec x) (by rw [ho]; exact hdiv) (hf x hx) hfix⟩

private theorem artin_hits [IsAlgClosure Kv Ω] {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec)
    (E : IntermediateField Kv Ω) [FiniteDimensional Kv E] [IsAbelianGalois Kv E]
    (τ : Gal(Ω/Kv)) :
    ∃ x : Kvˣ, AlgEquiv.restrictNormalHom E (rec x) = AlgEquiv.restrictNormalHom E τ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed Kv
  let U := unramifiedExtension Kv Ω (Module.finrank Kv E).factorial
  let := finiteIntermediateFieldValuativeRel Kv Ω U
  let := finiteIntermediateFieldTopology Kv Ω U
  have := finiteIntermediateField_isNonarchimedeanLocalField Kv Ω U
  have := finiteIntermediateField_valuativeExtension Kv Ω U
  have : IsUnramified Kv U := isUnramified_unramifiedExtension (K := Kv) (Ω := Ω)
    (f := (Module.finrank Kv E).factorial)
  have : IsAbelianGalois Kv U := IsAbelianGalois.of_isCyclic Kv U
  obtain ⟨π, hp⟩ := normalizedValuation_surjective (K := Kv) (Multiplicative.ofAdd 1)
  have hp' : adicOrd v (π : Kv) = 1 := by rw [ray_ord, hp]; rfl
  let φ := frobeniusAlgEquiv (K := Kv) (L := U)
  have hgen : Subgroup.zpowers φ = ⊤ := zpowers_frobeniusAlgEquiv (K := Kv) (L := U)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (show AlgEquiv.restrictNormalHom U τ ∈ Subgroup.zpowers φ from hgen.symm ▸ Subgroup.mem_top _)
  let σ := τ * (rec π) ^ (1 - k)
  have hσ : AlgEquiv.restrictNormalHom U σ = φ := by
    dsimp only [σ]
    rw [map_mul, map_zpow, twist_frobenius hr U hp', ← hk, ← zpow_add,
      show k + (1 - k) = 1 by omega, zpow_one]
  have hd : Module.finrank Kv E ∣ Module.finrank Kv U := by
    dsimp only [U]
    rw [finrank_unramifiedExtension (Nat.factorial_ne_zero _)]
    exact Nat.dvd_factorial Module.finrank_pos le_rfl
  obtain ⟨x, hx⟩ := twist_lift hr E U rfl σ (by rw [hσ]; exact hgen)
    (by
      rw [hσ]
      exact (orderOf_frobeniusAlgEquiv (K := Kv) (L := U)).trans
        (IsUnramified.inertiaDegree_eq_finrank (K := Kv) (L := U))) hd
    (fun y hy ↦ (twist_frobenius hr U hy).trans hσ.symm)
  let r : Kvˣ →* Gal(E/Kv) := MonoidHom.mk' (fun y ↦ AlgEquiv.restrictNormalHom E (rec y)) (by
    intro a b
    exact AlgEquiv.ext fun z ↦ Subtype.ext (by
      rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply,
        AlgEquiv.restrictNormalHom_apply]
      exact (hr.2 E inferInstance inferInstance).1 a b z z.property))
  have he : r x = AlgEquiv.restrictNormalHom E τ * r π ^ (1 - k) :=
    hx.trans (by dsimp only [σ]; rw [map_mul, map_zpow]; rfl)
  exact ⟨x / π ^ (1 - k), (map_div r x (π ^ (1 - k))).trans (by rw [map_zpow, he, mul_div_cancel_right])⟩

private theorem artin_detects [IsAlgClosure Kv Ω] {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec)
    (T R : IntermediateField Kv Ω) [FiniteDimensional Kv T] [IsAbelianGalois Kv T]
    [FiniteDimensional Kv R] [IsAbelianGalois Kv R] (E : IntermediateField Kv Ω) (hle : E ≤ T)
    (h : ∀ x : Kvˣ, (∀ z ∈ E, rec x z = z) ↔ (∀ z ∈ R, rec x z = z)) : E = R := by
  suffices he : E.fixingSubgroup = R.fixingSubgroup by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, he, InfiniteGalois.fixedField_fixingSubgroup]
  apply Subgroup.ext
  intro τ
  let M := T ⊔ R
  obtain ⟨x, hx⟩ := artin_hits hr M τ
  have he (z : Ω) (hz : z ∈ M) : rec x z = τ z :=
    (AlgEquiv.restrictNormalHom_apply M (rec x) ⟨z, hz⟩).symm.trans
      ((congrArg (fun f : Gal(M/Kv) ↦ (f ⟨z, hz⟩ : Ω)) hx).trans
        (AlgEquiv.restrictNormalHom_apply M τ ⟨z, hz⟩))
  have hE : E ≤ M := hle.trans le_sup_left
  have hR : R ≤ M := le_sup_right
  rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ht z hz ↦ (he z (hR hz)).symm.trans ((h x).mp
      (fun a ha ↦ (he a (hE ha)).trans (ht a ha)) z hz),
    fun ht z hz ↦ (he z (hE hz)).symm.trans ((h x).mpr
      (fun a ha ↦ (he a (hR ha)).trans (ht a ha)) z hz)⟩

end ArtinDetection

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

section UnsignedNormHelpers

open TauCeti Multiplicative

variable [Algebra (v.adicCompletion F) (w.adicCompletion H)] [Algebra (v.adicCompletion F) Ω]
  [IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω]

/-- On the unramified base a uniformizer acts by Frobenius. Comparing two
uniformizers removes the unit part of any element fixing the base. -/
private theorem ray_base_dvd [FiniteDimensional Kv Lw] [ValuativeExtension Kv Lw]
    [IsUnramified Kv Lw] [IsGalois Kv Lw]
    (T : IntermediateField Lw Ω) [FiniteDimensional Kv (T.restrictScalars Kv)]
    [IsAbelianGalois Kv (T.restrictScalars Kv)] {rec : Kvˣ → Gal(Ω/Kv)}
    (hr : IsLocalArtinMap v rec) (x : Kvˣ) (hx : ∀ z ∈ T, rec x z = z) :
    (inertiaDegree Kv Lw : ℤ) ∣ adicOrd v (x : Kv) := by
  let r : Kvˣ →* Gal(Lw/Kv) := MonoidHom.mk' (fun y ↦ (rec y).restrictNormal Lw) (by
    intro a b
    apply AlgEquiv.ext
    intro z
    apply (algebraMap Lw Ω).injective
    rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes]
    exact (hr.2 (T.restrictScalars Kv) inferInstance inferInstance).1 a b _ (T.algebraMap_mem z))
  have hx' : r x = 1 := AlgEquiv.ext fun a ↦ (algebraMap Lw Ω).injective
    (((rec x).restrictNormal_commutes Lw a).trans (hx _ (T.algebraMap_mem a)))
  let φ := frobeniusAlgEquiv (K := Kv) (L := Lw)
  have hf (y : Kvˣ) (hy : adicOrd v (y : Kv) = 1) : r y = φ := by
    refine eq_frobeniusAlgEquiv_of_valuation_sub_pow_lt_one _ fun a ↦ ?_
    rw [v.natCard_residueField_adicCompletion_eq_absNorm]
    exact ray_frob _ (hr.1 y hy) a
  obtain ⟨π, hp⟩ := normalizedValuation_surjective (K := Kv) (ofAdd 1)
  have hπ := hf π (by rw [ray_ord, hp]; rfl)
  let n := adicOrd v (x : Kv)
  have h := hf (π ^ (1 - n) * x) (by
    rw [ray_ord, map_mul, map_zpow, hp, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      smul_eq_mul, mul_one, ← ray_ord, sub_add_cancel])
  rw [map_mul, hx', mul_one, map_zpow, hπ, zpow_sub, zpow_one, mul_eq_left,
    inv_eq_one] at h
  rw [← orderOf_frobeniusAlgEquiv (K := Kv) (L := Lw)]
  exact orderOf_dvd_iff_zpow_eq_one.mpr h

local notation "Level" m => primeIdeal v ^ (m : ℕ)

/-- Lift the inverse unit through the prime-power completion isomorphism. The
unsigned class vanishes exactly when a global unit has the same residue. -/
private theorem ray_inverse_residue (m : ℕ+) (u : Ovˣ) :
    ∃ (b : (𝓞 F ⧸ (Level m).val)ˣ) (a : 𝓞 F),
      Ideal.Quotient.mk (Level m).val a = b ∧
      algebraMap (𝓞 F) Ov a * u - 1 ∈ localLevelIdeal (Level m) v ∧
      ∀ t : NoReal → SignTypeˣ,
        (QuotientGroup.mk (b, t) : SignedResidueClass (Level m) NoReal) = 1 ↔
          ∃ e : (𝓞 F)ˣ, algebraMap (𝓞 F) Ov e * u - 1 ∈
            IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
  let P := IsLocalRing.maximalIdeal Ov ^ (m : ℕ)
  let q := Ideal.Quotient.mk P
  let f : (𝓞 F ⧸ (Level m).val) ≃+* (Ov ⧸ P) :=
    RingEquiv.ofBijective _ (v.quotientMap_maximalIdeal_pow_bijective (K := F) m)
  let b := Units.map f.symm.toMonoidHom (Units.map q.toMonoidHom u⁻¹)
  have hb : f (b : 𝓞 F ⧸ (Level m).val) = q (↑(u⁻¹) : Ov) := f.apply_symm_apply _
  have he (a : 𝓞 F) : Ideal.Quotient.mk (Level m).val a = b ↔
      algebraMap (𝓞 F) Ov a * u - 1 ∈ P := by
    have hfa : f (Ideal.Quotient.mk (Level m).val a) = q (algebraMap (𝓞 F) Ov a) :=
      Ideal.quotientMap_mk (I := P) (f := algebraMap (𝓞 F) Ov)
        (H := (v.under_maximalIdeal_pow_adicCompletionIntegers (K := F) m).ge) (x := a)
    refine f.injective.eq_iff.symm.trans ?_
    rw [hfa, hb, ← Ideal.Quotient.eq, map_mul, map_one]
    dsimp only [q]
    constructor
    · intro h
      rw [h, ← map_mul, Units.inv_mul, map_one]
    · intro h
      have h' := congrArg (· * Ideal.Quotient.mk P (↑(u⁻¹) : Ov)) h
      rwa [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, one_mul] at h'
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b : 𝓞 F ⧸ (Level m).val)
  refine ⟨b, a, ha, ?_, fun t ↦ ?_⟩
  · rw [localLevelIdeal, SubmonoidClass.coe_pow, show (primeIdeal v).val = v.asIdeal from rfl,
      multiplicity_pow_self_of_prime v.prime, Ideal.map_pow,
      HeightOneSpectrum.map_asIdeal_adicCompletionIntegers]
    exact (he a).mp ha
  · refine (QuotientGroup.eq_one_iff (N := (signedUnitHom (Level m) NoReal).range)
      (b, t)).trans ?_
    constructor
    · rintro ⟨e, h⟩
      exact ⟨e, (he e).mp (congrArg Units.val (congrArg Prod.fst h))⟩
    · rintro ⟨e, h⟩
      exact ⟨e, Prod.ext (Units.ext ((he e).mpr h))
        (funext fun τ ↦ ((Set.mem_empty_iff_false _).mp τ.2).elim)⟩

/-- A local automorphism fixes the compositum precisely when its global
restriction is in the closed kernel of the character. -/
private theorem ray_fix_iff {G : Type*} [Group G] {ρ : Gal(ΩH/H) →* G}
    (hc : @Continuous _ _ _ ⊥ ρ) (j : ΩH →ₐ[H] Ω) (τ : Gal(Ω/Lw)) (σ : Gal(ΩH/H))
    (hσ : ∀ a, j (σ a) = τ (j a)) :
    (∀ z ∈ completedRealizationField w j ρ, τ z = z) ↔ ρ σ = 1 := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hopen : IsOpen (ρ.ker : Set Gal(ΩH/H)) := by
    convert hc.isOpen_preimage {1} (isOpen_discrete _) using 1
    exact Set.ext fun _ ↦ MonoidHom.mem_ker
  have hfix : (realizationField ρ).fixingSubgroup = ρ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField
      (⟨ρ.ker, Subgroup.isClosed_of_isOpen _ hopen⟩ : ClosedSubgroup Gal(ΩH/H))
  rw [← MonoidHom.mem_ker, ← hfix, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun h a ha ↦ j.injective ((hσ a).trans
      (h _ (IntermediateField.subset_adjoin Lw _ ⟨a, ha, rfl⟩)))
  · intro h
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff Lw τ).mpr
    rintro _ ⟨a, ha, rfl⟩
    exact (hσ a).symm.trans (congrArg j (h a ha))

private theorem ray_unit_iff (m : ℕ+) (y : Kvˣ) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = y) :
    (∃ e : (𝓞 F)ˣ, algebraMap (𝓞 F) Ov e * u - 1 ∈
      IsLocalRing.maximalIdeal Ov ^ (m : ℕ)) ↔ y ∈ unitCongruenceSubgroup v m := by
  rw [mem_unitCongruenceSubgroup_iff]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e⁻¹, algebraMap (𝓞 F) Ov e * u, ?_, he⟩
    rw [MulMemClass.coe_mul, sec9a_coe_algebraMap, sec9a_algebraMap_unit_inv, hu,
      inv_mul_cancel_left₀]
    exact (sec9a_unitK v e).ne_zero
  · rintro ⟨e, h, hy, hh⟩
    refine ⟨e⁻¹, ?_⟩
    have he : algebraMap (𝓞 F) Ov (↑(e⁻¹) : 𝓞 F) * u = h := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, sec9a_coe_algebraMap, sec9a_algebraMap_unit_inv, hu, hy,
        inv_mul_cancel_left₀]
      exact (sec9a_unitK v e).ne_zero
    rwa [he]

/-- Apply the local symbol formula with trivial complementary level and no signs. -/
private theorem ray_norm_symbol (s : LocalGround g v w) (hKL : IsCompatibleCompletion v w s)
    (m : ℕ+) {ρ : Gal(ΩH/H) →* SignedResidueClass (Level m) NoReal}
    (hρ : IsSignedRealization (Level m) NoReal g ρ) (j : ΩH →ₐ[H] Ω)
    (c : CoherentGenerators g) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ)
    (recL : Lwˣ → Gal(Ω/Lw)) (hr : IsLocalArtinMap w recL)
    (z : Lwˣ) (n : ℤ) (hn : adicOrd w (z : Lw) = n) (u : Ovˣ)
    (hu : ((u : Ov) : Kv) = Algebra.norm Kv (z : Lw) * algebraMap F Kv (ξ : F) ^ (-n)) :
    (∀ a ∈ completedRealizationField w j ρ, recL z a = a) ↔
      ∃ e : (𝓞 F)ˣ, algebraMap (𝓞 F) Ov e * u - 1 ∈
        IsLocalRing.maximalIdeal Ov ^ (m : ℕ) := by
  obtain ⟨b, a, ha, hb, he⟩ := ray_inverse_residue (v := v) m u
  let := j.toRingHom.toAlgebra
  have : IsScalarTower H ΩH Ω := IsScalarTower.of_algebraMap_eq fun r ↦ (j.commutes r).symm
  let σ := ((recL z).restrictScalars H).restrictNormal ΩH
  have hσ : ∀ y, j (σ y) = recL z (j y) :=
    ((recL z).restrictScalars H).restrictNormal_commutes ΩH
  have hJ : ¬ v.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).val :=
    fun h ↦ v.prime.not_isUnit (isUnit_iff_dvd_one.mpr h)
  have : Subsingleton (𝓞 F ⧸ (1 : (Ideal (𝓞 F))⁰).val) :=
    Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  rw [ray_fix_iff Ω hρ.1 j _ σ hσ, localSymbol_realization (c := c) (J := 1) s m Ω j hKL
    (mul_one _).symm hJ ξ hξ ξF hξF recL hr z n hn u hu b a ha hb
    (Subsingleton.elim _ _) hρ σ hσ]
  exact he _

/-- At valuation `r_v n` the element is a norm, and only its normalized unit
contributes to the unsigned symbol. -/
private theorem ray_at_order [FiniteDimensional Kv Lw] [ValuativeExtension Kv Lw]
    [IsUnramified Kv Lw] (hd : inertiaDegree Kv Lw = localDegree v)
    (s : LocalGround g v w) (hKL : IsCompatibleCompletion v w s)
    (m : ℕ+) {ρ : Gal(ΩH/H) →* SignedResidueClass (Level m) NoReal}
    (hρ : IsSignedRealization (Level m) NoReal g ρ) (j : ΩH →ₐ[H] Ω)
    [FiniteDimensional Kv ((completedRealizationField w j ρ).restrictScalars Kv)]
    [IsAbelianGalois Kv ((completedRealizationField w j ρ).restrictScalars Kv)]
    (c : CoherentGenerators g) (ξ : 𝓞 F)
    (hξ : algebraMap (𝓞 F) (𝓞 H) ξ = normParameter g v ⟨c.pi v, c.generates v⟩)
    (ξF : Fˣ) (hξF : (ξF : F) = ξ) (η : Kvˣ) (hη : (η : Kv) = algebraMap F Kv (ξ : F))
    {rec : Kvˣ → Gal(Ω/Kv)} (hr : IsLocalArtinMap v rec)
    (x : Kvˣ) (n : ℤ) (hn : adicOrd v (x : Kv) = localDegree v * n) :
    (∀ a ∈ completedRealizationField w j ρ, rec x a = a) ↔
      x * η ^ (-n) ∈ unitCongruenceSubgroup v m := by
  have hx : x ∈ normGroup Kv Lw := by
    rw [mem_normGroup_iff_dvd_normalizedValuation, hd, ← ray_ord]
    exact ⟨n, hn⟩
  obtain ⟨z, hz⟩ := mem_normGroup_iff.mp hx
  have hzn : adicOrd w (z : Lw) = n := by
    rw [← hz, adicOrd_norm s hKL _ z.ne_zero] at hn
    have hp : 0 < localDegree v := orderOf_pos _
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne') hn
  have hv : adicOrd v (η : Kv) = localDegree v := by
    rw [hη, adicOrd_normParameter c ξ hξ]
  let y := x * η ^ (-n)
  have hy : Valued.v (y : Kv) = 1 := by
    rw [← v.mem_unitFiltration_zero_adicCompletion_iff, mem_unitFiltration_zero,
      ← normalizedValuation_eq_one_iff]
    apply Multiplicative.toAdd.injective
    dsimp only [y]
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, ← ray_ord, ← ray_ord, hn, hv,
      smul_eq_mul, neg_mul, mul_comm n, add_neg_cancel, toAdd_one]
  let b : Ov := ⟨y, hy.le⟩
  have hb : IsUnit b := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hy
  have hu : ((hb.unit : Ov) : Kv) = (y : Kv) := rfl
  obtain ⟨r, hr'⟩ := exists_isLocalArtinMap w (Ω := Ω)
  have hu' : ((hb.unit : Ov) : Kv) = Algebra.norm Kv (z : Lw) * algebraMap F Kv (ξ : F) ^ (-n) := by
    dsimp only [y] at hu
    rw [hu, hz, ← hη, Units.val_mul, Units.val_zpow_eq_zpow_val]
  refine Iff.trans ?_ ((ray_norm_symbol Ω s hKL m hρ j c ξ hξ ξF hξF r hr' z n hzn
    hb.unit hu').trans (ray_unit_iff m y hb.unit hu))
  have he : Units.map (Algebra.norm Kv : Lw →* Kv) z = x := Units.ext hz
  have hf (a : Ω) (ha : a ∈ completedRealizationField w j ρ) : r z a = rec x a := by
    rw [IsLocalArtinMap.norm_functorial (fun b ↦ by rw [hKL]; exact (s.intMap b).property)
      hr hr' ((completedRealizationField w j ρ).restrictScalars Kv) z a ha, he]
  exact ⟨fun h a ha ↦ (hf a ha).trans (h a ha), fun h a ha ↦ (hf a ha).symm.trans (h a ha)⟩

end UnsignedNormHelpers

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
  obtain ⟨hf, ht, hd⟩ := ray_completion_finite s hKL
  let := orbit_valuative s.intMap hKL (maximalIdeal_map_intMap s)
  let := orbit_unramified s.intMap hKL (maximalIdeal_map_intMap s)
  have := TauCeti.IsUnramified.isGalois Kv Lw
  have : IsAbelianGalois Kv Lw := IsAbelianGalois.of_isCyclic Kv Lw
  obtain ⟨he, hab⟩ := ray_completion_ab (v := v) (w := w) hρ j
  have hd' : TauCeti.inertiaDegree Kv Lw = localDegree v :=
    TauCeti.IsUnramified.inertiaDegree_eq_finrank.trans hd
  obtain ⟨c⟩ := coherentGenerators_nonempty g
  obtain ⟨ξ, hξ, hspan⟩ := normParameter_descends c v
  have hg : IsPrimePowerGenerator v ξ := by
    rw [IsPrimePowerGenerator, hspan, localDegree_eq_orderOf_sigma g v]
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, Ideal.span_singleton_zero] at hspan
    exact pow_ne_zero _ v.ne_bot hspan.symm
  let ξF := Units.mk0 (ξ : F) (by exact_mod_cast hξ0)
  let η := Units.map (algebraMap F Kv).toMonoidHom ξF
  have hη : adicOrd v (η : Kv) = localDegree v := hg.adicOrd v
  have ha' : adicOrd v (aK : Kv) = localDegree v := by rw [haK]; exact ha.adicOrd v
  have hind := mem_unitCongruenceSubgroup_generator_indep v m η hg ha η aK rfl haK
  have heq := (parameterNormSubgroup_eq_iff v η aK hη ha' m).mpr
    (hind.mp (by rw [mul_inv_cancel]; exact one_mem _))
  rw [← heq, mem_parameterNormSubgroup_iff]
  have hunit := ray_at_order Ω hd' s hKL m hρ j c ξ hξ ξF rfl η rfl hrec x
  constructor
  · intro hx
    have hdvd := ray_base_dvd Ω (completedRealizationField w j ρ) hrec x hx
    rw [hd'] at hdvd
    obtain ⟨n, hn⟩ := hdvd
    refine ⟨n, _, (hunit n hn).mp hx, ?_⟩
    rw [zpow_neg, mul_comm x, mul_inv_cancel_left]
  · rintro ⟨n, y, hy, rfl⟩
    have hn : adicOrd v ((η ^ n * y : Kvˣ) : Kv) = localDegree v * n := by
      rw [ray_ord, map_mul, map_zpow, toAdd_mul, toAdd_zpow,
        ← ray_ord, ← ray_ord, hη, adicOrd_of_mem_unitCongruenceSubgroup v m hy, add_zero,
        smul_eq_mul, mul_comm]
    apply (hunit n hn).mpr
    rw [zpow_neg, mul_comm _ y, mul_inv_cancel_right]
    exact hy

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
  obtain ⟨hf, ht, _⟩ := ray_completion_finite s hKL
  have : IsAlgClosure Kv Ω := IsAlgClosure.ofAlgebraic Kv Lw Ω
  obtain ⟨rec, hr⟩ := exists_isLocalArtinMap v (Ω := Ω)
  have hπ : ((PowerSeries.coeff 1 D.frobHom.toPowerSeries : Rw) : Lw) ≠ 0 := by
    intro h
    have h' := D.frob_ord
    rw [h, adicOrd, map_zero, WithZero.log_zero, neg_zero] at h'
    exact zero_ne_one h'
  have hη : adicOrd v (D.xi : Kv) = localDegree v := by
    rw [D.xi_norm, adicOrd_norm s hKL _ hπ, D.frob_ord, mul_one]
  have ha' : adicOrd v (aK : Kv) = localDegree v := by
    rw [haK]
    exact ha.adicOrd v
  rw [← parameterNormSubgroup_eq_iff v _ _ hη ha']
  have h₁ := D.orbitField_normGroup Ω m rec hr
  have h₂ := completedRealizationField_normGroup Ω s hKL m hρ j ha aK haK rec hr
  constructor
  · intro h
    apply Subgroup.ext
    intro x
    rw [← h₁ x, ← h₂ x, h]
  · intro h
    let := orbit_valuative s.intMap hKL (maximalIdeal_map_intMap s)
    let := orbit_unramified s.intMap hKL (maximalIdeal_map_intMap s)
    have := TauCeti.IsUnramified.isGalois Kv Lw
    have : IsAbelianGalois Kv Lw := IsAbelianGalois.of_isCyclic Kv Lw
    obtain ⟨he, hab⟩ := ray_completion_ab (v := v) (w := w) hρ j
    let T := (divisionFieldOf Ω (D.divisionIdeal m)).restrictScalars Kv
    obtain ⟨hfin, ht', _⟩ := relativeLubinTate_reciprocity D m Ω rec hr
    have : FiniteDimensional Kv T := hfin
    have : IsAbelianGalois Kv T := ht'
    apply IntermediateField.restrictScalars_injective Kv
    have hle : (D.orbitField m Ω).restrictScalars Kv ≤ T :=
      (IntermediateField.restrictScalars_le_iff Kv).mpr
        (unitOrbitField_le_divisionFieldOf Ω (D.divisionIdeal m) D.unitScalar)
    refine artin_detects hr T _ _ hle fun x ↦ ?_
    exact (h₁ x).trans ((congrArg (x ∈ ·) h).to_iff.trans (h₂ x).symm)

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

section ModelDatum

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)

local notation "Kv" => v.adicCompletion F
local notation "L" => w.adicCompletion H
local notation "O" => v.adicCompletionIntegers F
local notation "Rw" => w.adicCompletionIntegers H

/-- The continuous field embedding used in computing the norm induces the given integer map. -/
private theorem orbit_model_compat (ι : Kv →+* L) (hι : Continuous ι)
    (hext : ∀ x : F, ι (algebraMap F Kv x) = algebraMap H L (algebraMap F H x)) :
    ∀ a : O, ι (a : Kv) = (s.intMap a : L) := by
  have hd := v.denseRange_algebraMap_adicCompletionIntegers (K := F)
  intro a
  refine congrFun (hd.equalizer (hι.comp (continuous_subtypeVal (p := (· ∈ O))))
    (continuous_subtypeVal.comp s.intMap_continuous) ?_) a
  funext a
  simp only [Function.comp_apply, s.intMap_extends]
  exact hext (a : F)

private theorem orbit_tau_fix (a : O) : s.tauInt (s.intMap a) = s.intMap a := by
  apply Subtype.ext
  rw [s.tauInt_coe]
  have hd := v.denseRange_algebraMap_adicCompletionIntegers (K := F)
  have hc := continuous_subtypeVal.comp s.intMap_continuous
  refine congrFun (hd.equalizer (s.tau_continuous.comp hc) hc ?_) a
  funext b
  simp only [Function.comp_apply, s.intMap_extends]
  exact (s.tau_extends (algebraMap F H (b : F))).trans
    (congrArg (algebraMap H L) ((g.sigma (primeIdeal v)).commutes _))

private theorem orbit_twist :
    (algebraMap (𝓞 H) Rw).comp (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom =
      s.tauInt.toRingHom.comp (algebraMap (𝓞 H) Rw) := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact (s.tau_extends (a : H)).symm.trans
    (s.tauInt_coe (algebraMap (𝓞 H) Rw a)).symm

/-- The completed prime homomorphism has target the Frobenius twist. -/
private theorem orbit_model_frob :
    ∃ φ : TauCeti.FormalGroupHom (M.law.map (algebraMap (𝓞 H) Rw))
        ((M.law.map (algebraMap (𝓞 H) Rw)).map s.tauInt.toRingHom),
      φ.toPowerSeries =
        (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw) := by
  have h : (M.law.map (RingOfIntegers.mapAlgEquiv
      (g.sigma (primeIdeal v))).toRingHom).map (algebraMap (𝓞 H) Rw) =
      (M.law.map (algebraMap (𝓞 H) Rw)).map s.tauInt.toRingHom := by
    rw [FormalGroup.map_comp, FormalGroup.map_comp, orbit_twist s]
  rw [← h]
  exact ⟨(M.idealHom (primeIdeal v)).toFormalGroupHom.map (algebraMap (𝓞 H) Rw),
    TauCeti.FormalGroupHom.map_toPowerSeries _ _⟩

private theorem orbit_model_iterate [Algebra Kv L] [Algebra O Rw]
    (D : RelativeLubinTateDatum v w) (hτ : D.tau = s.tauInt)
    (hφ : D.frobHom.toPowerSeries =
      (M.idealHom (primeIdeal v)).toPowerSeries.map (algebraMap (𝓞 H) Rw)) (m : ℕ+) :
    D.divisionIdeal m = M.divisionIdeal s m := by
  let f := algebraMap (𝓞 H) Rw
  have ht (P : PowerSeries (𝓞 H)) :
      (P.map f).map s.tauInt.toRingHom =
        (P.map (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom).map f := by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, ← orbit_twist s, PowerSeries.map_comp,
      RingHom.comp_apply]
  have hi (n : ℕ) : D.iterate (n + 1) =
      (M.idealHom (primeIdeal v ^ (n + 1))).toPowerSeries.map f := by
    induction n with
    | zero =>
      rw [Nat.zero_add, pow_one, D.iterate_succ, D.iterate_zero, PowerSeries.map_X,
        PowerSeries.subst_X D.frobHom.hasSubst, hφ]
    | succ n ih =>
      have hm (P : PowerSeries (𝓞 H)) :
          PowerSeries.map f (P.subst (M.idealHom (primeIdeal v)).toPowerSeries) =
          (P.map f).subst ((M.idealHom (primeIdeal v)).toPowerSeries.map f) :=
        PowerSeries.map_subst (M.idealHom (primeIdeal v)).toFormalGroupHom.hasSubst P
      rw [D.iterate_succ, ih, hφ, hτ, ht, pow_succ' (primeIdeal v) (n + 1), M.idealHom_mul, hm]
  rw [RelativeLubinTateDatum.divisionIdeal, IntegralModel.divisionIdeal,
    IntegralModel.divisionSeries]
  obtain ⟨_ | n, hn⟩ := m
  · exact (Nat.lt_irrefl 0 hn).elim
  · exact congrArg (fun P ↦ Ideal.span {P}) (hi n)

/-- Complete the integral model into a relative datum, preserving the division ideal and
the scalar series and identifying the parameter with the local norm. -/
private theorem orbit_model_datum [Algebra Kv L] [FiniteDimensional Kv L]
    (hc : IsCompatibleCompletion v w s) (m : ℕ+) :
    letI := s.intMap.toAlgebra
    ∃ D : RelativeLubinTateDatum v w,
      (D.xi : Kv) = Algebra.norm Kv (algebraMap H L (c.pi v : H)) ∧
      D.divisionIdeal m = M.divisionIdeal s m ∧ D.unitScalar = M.completedScalar w := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, hcomp⟩ := M.localFormalModule s
  obtain ⟨φ, hφ⟩ := orbit_model_frob M s
  have hlin : PowerSeries.coeff 1 φ.toPowerSeries = algebraMap (𝓞 H) Rw (c.pi v) := by
    rw [hφ, PowerSeries.coeff_map, M.primeHom_linear]
  have hπ := primeGenerator_uniformizer c s.liesOver
  have hne : algebraMap H L (c.pi v : H) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hv : Valued.v ((algebraMap (𝓞 H) Rw (c.pi v) : Rw) : L) = WithZero.exp (-1 : ℤ) :=
    w.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
  have hred := M.divisionSeries_reduction s 1
  rw [IntegralModel.divisionSeries, PNat.one_coe, pow_one, pow_one] at hred
  let D : RelativeLubinTateDatum v w := {
    finite := inferInstance
    compat := hc
    unramified := maximalIdeal_map_intMap s
    tau := s.tauInt
    tau_fix := orbit_tau_fix s
    tau_frob := s.residue_pow
    law := M.law.map (algebraMap (𝓞 H) Rw)
    action := ρ
    frobHom := φ
    frob_ord := by rw [adicOrd, hlin, hv, WithZero.log_exp, neg_neg]
    frob_reduction := by rw [hφ]; exact hred
    frob_intertwine := fun a ↦ by rw [hφ]; exact hcomp a
    xi := Units.mk0 _ ((Algebra.norm_ne_zero_iff (R := Kv)).mpr hne)
    xi_norm := by rw [Units.val_mk0, hlin, sec9a_coe_algebraMap] }
  exact ⟨D, rfl, orbit_model_iterate M s D rfl hφ m, funext hρ⟩

end ModelDatum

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
  obtain ⟨ξ, hξ, _⟩ := normParameter_descends c v
  obtain ⟨ι, hι, hext, hfin, hn⟩ := normParameter_localNorm c v w s.liesOver ξ hξ
  let := ι.toAlgebra
  let := s.intMap.toAlgebra
  let := Algebra.compHom Ω ι
  have : IsScalarTower (v.adicCompletion F) (w.adicCompletion H) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hc : IsCompatibleCompletion v w s := orbit_model_compat s ι hι hext
  obtain ⟨D, hD, hd, hf⟩ := orbit_model_datum M s hc m
  have he := RelativeLubinTateDatum.orbitField_eq_completedRealizationField_of_coherent
    Ω c ξ hξ D (hD.trans hn) s hc m hρ j
  rw [RelativeLubinTateDatum.orbitField, hd, hf] at he
  exact he

end ModelAgreement

section RationalOrbitHelpers

variable {v : HeightOneSpectrum (𝓞 ℚ)}
local notation "Kv" => v.adicCompletion ℚ
local notation "Ov" => v.adicCompletionIntegers ℚ

private theorem orbit_rat_exponent (η : Kvˣ) (hη : adicOrd v (η : Kv) = 1)
    (k : ℤ) (u : Kv) (hu : Valued.v u = 1) (h : Valued.v ((η : Kv) ^ k * u) = 1) :
    k = 0 := by
  have hη0 : Valued.v (η : Kv) ≠ 0 := (Valuation.ne_zero_iff _).mpr η.ne_zero
  rw [map_mul, hu, mul_one, map_zpow₀] at h
  have hk := congrArg (fun a ↦ -WithZero.log a) h
  rw [adicOrd] at hη
  rw [WithZero.log_zpow, ← smul_neg, hη, smul_eq_mul, mul_one,
    WithZero.log_one, neg_zero] at hk
  exact hk

private theorem orbit_rat_valued_two (hv : v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) :
    Valued.v (2 : Kv) = 1 := by
  have ht : IsUnit (algebraMap (𝓞 ℚ) Ov 2) := by
    rw [v.isUnit_algebraMap_adicCompletionIntegers_iff, hv]
    exact sec9a_five_not_mem (k := 2) (map_ofNat _ _) (by decide)
  have he := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp ht
  rw [sec9a_coe_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_ofNat, map_ofNat] at he
  exact he

variable [Algebra (v.adicCompletionIntegers ℚ) (v.adicCompletionIntegers ℚ)]
  (D : RelativeLubinTateDatum v v)
local notation "Ω" => AlgebraicClosure (v.adicCompletion ℚ)

private theorem orbit_rat_nontrivial (rec : Kvˣ → Gal(Ω/Kv)) (hr : IsLocalArtinMap v rec)
    (hη : adicOrd v (D.xi : Kv) = 1) (y : Kvˣ) (hval : Valued.v (y : Kv) = 1)
    (hy : y ∉ unitCongruenceSubgroup v 1) : D.orbitField 1 Ω ≠ ⊥ := by
  intro he
  have hf : ∀ z ∈ D.orbitField 1 Ω, rec y z = z := by
    rw [he]
    intro z hz
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact (rec y).commutes a
  obtain ⟨k, u, hu, h⟩ := (mem_parameterNormSubgroup_iff v D.xi 1 y).mp
    ((D.orbitField_normGroup Ω 1 rec hr y).mp hf)
  have hv : Valued.v (u : Kv) = 1 := by
    obtain ⟨e, b, hb, hb'⟩ := (mem_unitCongruenceSubgroup_iff v 1 u).mp hu
    rw [hb, map_mul, sec9a_valued_unit, sec9a_valued_principal v (PNat.ne_zero 1) hb', one_mul]
  rw [h, Units.val_mul, Units.val_zpow_eq_zpow_val] at hval
  rw [orbit_rat_exponent D.xi hη k u hv hval, zpow_zero, one_mul] at h
  exact hy (h.symm ▸ hu)

private theorem orbit_rat_proper (rec : Kvˣ → Gal(Ω/Kv)) (hr : IsLocalArtinMap v rec)
    (hη : adicOrd v (D.xi : Kv) = 1) (hv : v.asIdeal = Ideal.span {(5 : 𝓞 ℚ)}) :
    D.orbitField 1 Ω ≠ divisionFieldOf Ω (D.divisionIdeal 1) := by
  intro he
  let u := sec9a_unitK v (-1)
  have hu : u ∈ unitCongruenceSubgroup v 1 :=
    (mem_unitCongruenceSubgroup_iff v 1 u).mpr ⟨-1, 1, by
      rw [OneMemClass.coe_one, mul_one]; rfl, by rw [sub_self]; exact zero_mem _⟩
  have hf := (D.orbitField_normGroup Ω 1 rec hr u).mpr (Subgroup.mem_sup_right hu)
  rw [he] at hf
  obtain ⟨k, b, hb, hb'⟩ := ((relativeLubinTate_reciprocity D 1 Ω rec hr).2.2.2.1 u).mp hf
  have hu' : Valued.v (u : Kv) = 1 := sec9a_valued_unit v (-1)
  rw [hb] at hu'
  have hk := orbit_rat_exponent D.xi hη k b (sec9a_valued_principal v (PNat.ne_zero 1) hb') hu'
  rw [hk, zpow_zero, one_mul] at hb
  have hb1 : b = -1 := by
    apply Subtype.ext
    rw [← hb, NegMemClass.coe_neg, OneMemClass.coe_one]
    simp only [u, sec9a_unitK_val, Units.val_neg, Units.val_one, map_neg, map_one]
  have hb2 : b - 1 = algebraMap (𝓞 ℚ) Ov (-2) := by
    rw [hb1, map_neg, map_ofNat]
    norm_num
  rw [hb2, PNat.one_coe, pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    v.isUnit_algebraMap_adicCompletionIntegers_iff, hv, not_not] at hb'
  exact sec9a_five_not_mem (k := -2) (by rw [map_neg, map_ofNat]) (by decide) hb'

end RationalOrbitHelpers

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
  obtain ⟨v, hv, _, y, _, hy, _, hy'⟩ := unitCongruenceSubgroup_rational_witness
  obtain ⟨g, c, _⟩ := rationalExample
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨s⟩ := localGround_nonempty g hw
  obtain ⟨M⟩ := globalRelativeFormalModule c
  refine ⟨g, c, M, v, s, hv, ?_⟩
  have hc : IsCompatibleCompletion v v s :=
    orbit_model_compat s (RingHom.id _) continuous_id (fun _ ↦ rfl)
  let := s.intMap.toAlgebra
  obtain ⟨D, _, hd, hf⟩ := orbit_model_datum M s hc 1
  have hη : adicOrd v (D.xi : Kp v) = 1 := by
    rw [D.xi_norm, Algebra.norm_self, MonoidHom.id_apply]
    exact D.frob_ord
  obtain ⟨rec, hr⟩ := exists_isLocalArtinMap v (Ω := AlgebraicClosure (Kp v))
  have hval : Valued.v (y : Kp v) = 1 := by rw [hy]; exact orbit_rat_valued_two hv
  have h₁ := orbit_rat_nontrivial D rec hr hη y hval hy'
  have h₂ := orbit_rat_proper D rec hr hη hv
  rw [RelativeLubinTateDatum.orbitField, hd, hf] at h₁ h₂
  exact ⟨h₁, h₂⟩

end OrbitFieldWitness

end Masullo.ADIII
