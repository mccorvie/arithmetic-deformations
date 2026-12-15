module

public import Masullo.PartIII.Chapter2.IdealAction.IdelicFormula
import Masullo.PartIII.Chapter2.GaloisRealization.SignedReduction_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §§7.2–7.3, pp. 26–28: the algebraic part. The reduction C_{I,S} → C_{J,S} for
J ∣ I (Lemmas 7.7 and 7.11, proofs), the unit finite modulus of Definition 7.6 (7.2.3), the
group-theoretic isomorphisms behind Lemma 7.7 (7.2.4)–(7.2.5), the idelic formula (7.2.6),
the sign at a single real place (Definition 7.8, (7.2.7)) and the triviality criterion of
Lemma 7.9 (TeX lines 2543–2621, 2655–2685). The Galois-theoretic statements of §§7.1–7.2 are
in Sec7b and §7.3 is in Sec7. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section LevelHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- Paper: Complete Lemma III.2.5.3.2, proof, and Lemma III.2.5.3.3, proof, pp. 271, 272. If I ⊆ J then every ideal
prime to I is prime to J, so 𝓘(I) ⊆ 𝓘(J). -/
theorem idealsPrimeToLevel_mono {I J : (Ideal (𝓞 F))⁰} (h : I.val ≤ J.val) :
    idealsPrimeToLevel I ≤ idealsPrimeToLevel J := by
  refine Subgroup.closure_mono ?_
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  rw [Ideal.isCoprime_iff_sup_eq] at ha ⊢
  exact top_le_iff.mp (ha ▸ sup_le_sup_left h a.val)

variable (F) in
/-- Paper: Complete Definition III.2.5.2.2, (III.2.5.2.3), p. 270. The unit finite modulus (1), as a nonzero ideal
of A = 𝒪_F. -/
@[expose] def unitLevel : (Ideal (𝓞 F))⁰ := 1

/-- Paper: Complete Definition III.2.5.2.2, p. 270. The unit finite modulus is the whole ring A. -/
theorem unitLevel_val : (unitLevel F).val = ⊤ :=
  Ideal.one_eq_top

/-- Paper: Complete Lemma III.2.5.2.3, proof, p. 270. Every nonzero ideal I is contained in the unit
modulus, so C_{I,S} reduces to C_{(1),S}. -/
theorem le_unitLevel (I : (Ideal (𝓞 F))⁰) : I.val ≤ (unitLevel F).val := by
  rw [unitLevel_val]
  exact le_top

end LevelHelpers

section Reduction

variable {F : Type*} [Field F] [NumberField F]
variable (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Lemma III.2.5.2.3, proof, and Lemma III.2.5.3.2, proof, pp. 270, 271. For I ⊆ J the residue
reduction A/I → A/J together with the identity on signs, on representatives. -/
@[expose] def residueReductionHom (I J : (Ideal (𝓞 F))⁰) (h : I.val ≤ J.val) :
    (𝓞 F ⧸ I.val)ˣ × Signs →* (𝓞 F ⧸ J.val)ˣ × Signs :=
  (Units.map (Ideal.Quotient.factor h).toMonoidHom).prodMap (MonoidHom.id _)

/-- The reduction of representatives carries the diagonal image E_{I,S} into E_{J,S}:
the reduction of the residue of a unit is its residue modulo J. -/
theorem residueReductionHom_signedUnitHom (I J : (Ideal (𝓞 F))⁰) (h : I.val ≤ J.val)
    (e : (𝓞 F)ˣ) : residueReductionHom S I J h (signedUnitHom I S e) = signedUnitHom J S e := by
  refine Prod.ext (Units.ext ?_) rfl
  exact Ideal.Quotient.factor_mk h (e : 𝓞 F)

/-- The diagonal image at level I lies in the preimage of the diagonal image at level J. -/
theorem signedUnitHom_range_le_comap (I J : (Ideal (𝓞 F))⁰) (h : I.val ≤ J.val) :
    (signedUnitHom I S).range ≤ (signedUnitHom J S).range.comap (residueReductionHom S I J h) := by
  rintro _ ⟨e, rfl⟩
  exact ⟨e, (residueReductionHom_signedUnitHom S I J h e).symm⟩

/-- Paper: Complete Lemma III.2.5.2.3, proof, and Lemma III.2.5.3.2, proof, pp. 270, 271. For J ∣ I (that is,
I ⊆ J) the reduction C_{I,S} → C_{J,S}, [(a, t)] ↦ [(a mod J, t)]. At J = (1) it forgets
the residue. -/
@[expose] def signedResidueReduction (I J : (Ideal (𝓞 F))⁰) (h : I.val ≤ J.val) :
    SignedResidueClass I S →* SignedResidueClass J S :=
  QuotientGroup.map _ _ (residueReductionHom S I J h) (signedUnitHom_range_le_comap S I J h)

/-- Paper: Complete Lemma III.2.5.3.2, proof, p. 271. The reduction on representatives:
[(a, t)] ↦ [(a mod J, t)]. -/
theorem signedResidueReduction_mk (I J : (Ideal (𝓞 F))⁰) (h : I.val ≤ J.val)
    (x : (𝓞 F ⧸ I.val)ˣ × Signs) :
    signedResidueReduction S I J h (QuotientGroup.mk x) =
      QuotientGroup.mk (Units.map (Ideal.Quotient.factor h).toMonoidHom x.1, x.2) :=
  rfl

/-- Paper: Complete Lemma III.2.5.3.2, proof, p. 271. Reduction gives a surjection C_{I,S} ↠ C_{J,S}:
every unit modulo J lifts to a unit modulo I, keeping the same sign vector. -/
theorem signedResidueReduction_surjective (I J : (Ideal (𝓞 F))⁰) (h : I.val ≤ J.val) :
    Function.Surjective (signedResidueReduction S I J h) := by
  have : Finite (𝓞 F ⧸ I.val) := Ring.HasFiniteQuotients.finiteQuotient
    (by rw [Ne, ← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I.property)
  have hu := RingHom.surjective_units_map_of_surjective (Ideal.Quotient.factor h)
    (Ideal.Quotient.factor_surjective h)
  rintro ⟨b, s⟩
  obtain ⟨a, ha⟩ := hu b
  exact ⟨QuotientGroup.mk (a, s), by rw [signedResidueReduction_mk, ha]; rfl⟩

end Reduction

section UnitLevelHelpers

variable {F : Type*} [Field F] [NumberField F]
variable (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- A coordinate of the sign vector of a unit is + exactly when the unit is positive there. -/
private theorem sec7a_unitSignHom_apply_eq_one_iff (e : (𝓞 F)ˣ) (τ : S) :
    (modulusSigns S).comp (Units.map (algebraMap (𝓞 F) F).toMonoidHom) e τ = 1 ↔
      0 < InfinitePlace.embedding_of_isReal τ.val.property ((e : 𝓞 F) : F) := by
  rw [← Units.val_eq_one]
  exact sign_eq_one_iff

/-- At the unit level the residue ring is the zero ring. -/
private theorem sec7a_subsingleton_unitLevel : Subsingleton (𝓞 F ⧸ (unitLevel F).val) :=
  Ideal.Quotient.subsingleton_iff.mpr unitLevel_val

end UnitLevelHelpers

section UnitLevel

variable {F : Type*} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.4), p. 270. The sign vector sgn_S on the global units
E = A^×. -/
@[expose] def unitSignHom : (𝓞 F)ˣ →* Signs :=
  (modulusSigns S).comp (Units.map (algebraMap (𝓞 F) F).toMonoidHom)

/-- Paper: Complete Lemma III.2.5.2.3, p. 270. The sign component of the diagonal image of a unit is its
sign vector. -/
theorem signedUnitHom_snd (e : (𝓞 F)ˣ) : (signedUnitHom I S e).2 = unitSignHom S e :=
  rfl

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.5), p. 270. The subgroup {ē : e ∈ E, τ(e) > 0 for all τ ∈ S} of
U_I = (A/I)^×: residues of the global units whose sign vector on S is trivial. -/
@[expose] def positiveUnitResidues : Subgroup Resˣ :=
  (unitSignHom S).ker.map (Units.map (Ideal.Quotient.mk I.val).toMonoidHom)

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.5), p. 270. Membership in the subgroup of (III.2.5.2.5): b is the
residue of a global unit positive at every τ ∈ S. -/
theorem mem_positiveUnitResidues_iff (b : Resˣ) :
    b ∈ positiveUnitResidues I S ↔ ∃ e : (𝓞 F)ˣ,
      (∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property ((e : 𝓞 F) : F)) ∧
        Units.map (Ideal.Quotient.mk I.val).toMonoidHom e = b := by
  rw [positiveUnitResidues, Subgroup.mem_map]
  refine exists_congr fun e ↦ and_congr_left fun _ ↦ ?_
  rw [MonoidHom.mem_ker, funext_iff, Subtype.forall]
  exact forall₂_congr fun τ hτ ↦ sec7a_unitSignHom_apply_eq_one_iff S e ⟨τ, hτ⟩

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.4), p. 270. At unit finite modulus the residue component of
(7.1.1) is trivial: C_{(1),S} ≃ Σ_S / sgn_S(E), by [(b, s)] ↦ [s]. -/
theorem signedResidueClass_unitLevel_equiv :
    ∃ e : SignedResidueClass (unitLevel F) S ≃* (Signs ⧸ (unitSignHom S).range),
      ∀ (b : (𝓞 F ⧸ (unitLevel F).val)ˣ) (s : Signs),
        e (QuotientGroup.mk (b, s)) = QuotientGroup.mk s := by
  have := sec7a_subsingleton_unitLevel (F := F)
  let E : (𝓞 F ⧸ (unitLevel F).val)ˣ × Signs ≃* Signs :=
    { toFun := Prod.snd
      invFun := fun s ↦ (1, s)
      left_inv := fun p ↦ Prod.ext (Units.ext (Subsingleton.elim _ _)) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hE : (signedUnitHom (unitLevel F) S).range.map E.toMonoidHom = (unitSignHom S).range := by
    rw [MonoidHom.map_range]
    rfl
  exact ⟨QuotientGroup.congr _ _ E hE, fun b s ↦ rfl⟩

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.5), p. 270. The kernel of the reduction C_{I,S} → C_{(1),S}
which forgets the residue is U_I / {ē : e ∈ E, τ(e) > 0 for τ ∈ S}, by [(b, 1)] ↦ [b]. -/
theorem signedResidueReduction_unitLevel_ker_equiv :
    ∃ e : (signedResidueReduction S I (unitLevel F) (le_unitLevel I)).ker ≃*
        (Resˣ ⧸ positiveUnitResidues I S),
      ∀ (b : Resˣ) (hb : (QuotientGroup.mk (b, 1) : SignedResidueClass I S) ∈
          (signedResidueReduction S I (unitLevel F) (le_unitLevel I)).ker),
        e ⟨_, hb⟩ = QuotientGroup.mk b := by
  have := sec7a_subsingleton_unitLevel (F := F)
  let φ : Resˣ →* SignedResidueClass I S :=
    (QuotientGroup.mk' (signedUnitHom I S).range).comp (MonoidHom.inl _ _)
  have hφ : ∀ b, φ b = QuotientGroup.mk (b, 1) := fun _ ↦ rfl
  have hker : φ.ker = positiveUnitResidues I S := by
    ext b
    rw [MonoidHom.mem_ker, hφ, positiveUnitResidues, Subgroup.mem_map]
    refine (QuotientGroup.eq_one_iff (N := (signedUnitHom I S).range) (b, 1)).trans ?_
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, congrArg Prod.snd he, congrArg Prod.fst he⟩
    · rintro ⟨e, he2, he1⟩
      exact ⟨e, Prod.ext he1 he2⟩
  have hrange : φ.range = (signedResidueReduction S I (unitLevel F) (le_unitLevel I)).ker := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      rw [MonoidHom.mem_ker, hφ, signedResidueReduction_mk]
      exact (QuotientGroup.eq_one_iff (N := (signedUnitHom (unitLevel F) S).range) _).mpr
        ⟨1, Prod.ext (Subsingleton.elim _ _) (map_one _)⟩
    · intro y hy
      obtain ⟨⟨b, s⟩, rfl⟩ : ∃ x : Resˣ × Signs, (QuotientGroup.mk x : SignedResidueClass I S) = y :=
        QuotientGroup.mk_surjective y
      have hy' : signedResidueReduction S I (unitLevel F) (le_unitLevel I)
          (QuotientGroup.mk (b, s)) = 1 := hy
      rw [signedResidueReduction_mk] at hy'
      obtain ⟨e, he⟩ := (QuotientGroup.eq_one_iff (N := (signedUnitHom (unitLevel F) S).range) _).mp hy'
      refine ⟨(Units.map (Ideal.Quotient.mk I.val).toMonoidHom e)⁻¹ * b, ?_⟩
      rw [hφ]
      refine (signedResidueClass_eq_iff I S _ _).mpr ⟨e, Prod.ext ?_ ?_⟩
      · exact mul_inv_cancel_left _ _
      · have h2 : (signedUnitHom (unitLevel F) S e).2 = s := congrArg Prod.snd he
        exact (mul_one _).trans h2
  refine ⟨(MulEquiv.subgroupCongr hrange.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).symm.trans (QuotientGroup.quotientMulEquivOfEq hker)),
    fun b hb ↦ ?_⟩
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply,
    show (QuotientGroup.quotientKerEquivRange φ).symm (MulEquiv.subgroupCongr hrange.symm ⟨_, hb⟩) =
      QuotientGroup.mk b from (MulEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)]
  rfl

open Classical in
/-- Paper: Complete Definition III.2.5.2.4, (III.2.5.2.7), p. 271. For τ ∈ S the sign vector ε_τ ∈ Σ_S with
entry −1 at τ and 1 at every other place of S. -/
@[expose] def singleSign (τ : S) : Signs :=
  Pi.mulSingle τ (-1)

/-- Paper: Complete Definition III.2.5.2.4, (III.2.5.2.7), p. 271. (ε_τ)_τ = −1. -/
theorem singleSign_self (τ : S) : singleSign S τ τ = -1 := by
  classical
  exact Pi.mulSingle_eq_same τ (-1)

/-- Paper: Complete Definition III.2.5.2.4, (III.2.5.2.7), p. 271. (ε_τ)_ν = 1 for ν ≠ τ. -/
theorem singleSign_of_ne {τ ν : S} (h : ν ≠ τ) : singleSign S τ ν = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne h (-1)

/-- Paper: Complete Lemma III.2.5.2.5, p. 271. The class [(1, ε_τ)] in C_{I,S} is trivial precisely when a
global unit congruent to 1 mod I has the sign vector ε_τ. -/
theorem singleSign_class_eq_one_iff (τ : S) :
    (QuotientGroup.mk (1, singleSign S τ) : SignedResidueClass I S) = 1 ↔
      ∃ e : (𝓞 F)ˣ, (e : 𝓞 F) - 1 ∈ I.val ∧ unitSignHom S e = singleSign S τ := by
  refine (QuotientGroup.eq_one_iff (N := (signedUnitHom I S).range) _).trans ?_
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_, congrArg Prod.snd he⟩
    rw [← Ideal.Quotient.eq, map_one]
    exact congrArg (fun p ↦ (p.1 : Res)) he
  · rintro ⟨e, he1, he2⟩
    refine ⟨e, Prod.ext (Units.ext ?_) he2⟩
    exact (Ideal.Quotient.eq.mpr he1).trans (map_one _)

/-- Paper: Complete (III.2.5.2.6), p. 271. Since every sign is ±1, [(b⁻¹, s⁻¹)] = [(b⁻¹, s)] in
C_{I,S}. -/
theorem signedResidueClass_inv_sign (b : Resˣ) (s : Signs) :
    (QuotientGroup.mk (b⁻¹, s⁻¹) : SignedResidueClass I S) = QuotientGroup.mk (b⁻¹, s) := by
  have h : s⁻¹ = s := funext fun τ ↦ by
    have : ∀ u : SignTypeˣ, u⁻¹ = u := by decide
    exact this (s τ)
  rw [h]

end UnitLevel

section IdelicUnitsHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- The completed-integers image of an integer is its image in the completion. -/
private theorem sec7a_coe_algebraMap (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) r : v.adicCompletionIntegers F) :
      v.adicCompletion F) = algebraMap F (v.adicCompletion F) (r : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers,
    ValuationSubring.algebraMap_apply]

/-- An integer invertible modulo I lies outside every prime dividing I. -/
private theorem sec7a_not_mem_of_isUnit {I : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v.asIdeal ∣ I.val) {r : 𝓞 F} (h : IsUnit (Ideal.Quotient.mk I.val r)) :
    r ∉ v.asIdeal := by
  intro hr
  obtain ⟨u, hu⟩ := h
  obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : 𝓞 F ⧸ I.val)
  have h1 : Ideal.Quotient.mk I.val (r * m) = Ideal.Quotient.mk I.val 1 := by
    rw [map_mul, ← hu, hm, Units.mul_inv, map_one]
  have h2 : r * m - 1 ∈ v.asIdeal := Ideal.le_of_dvd hv (Ideal.Quotient.eq.mp h1)
  have h3 : (1 : 𝓞 F) ∈ v.asIdeal := by
    have h4 := sub_mem (v.asIdeal.mul_mem_right m hr) h2
    rwa [sub_sub_cancel] at h4
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h3)

/-- The image of an element of I lies in the local level ideal. -/
private theorem sec7a_mem_localLevelIdeal {I : (Ideal (𝓞 F))⁰} (v : HeightOneSpectrum (𝓞 F))
    {r : 𝓞 F} (hr : r ∈ I.val) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) r ∈ localLevelIdeal I v :=
  Ideal.mem_map_of_mem _ (Ideal.le_of_dvd (pow_multiplicity_dvd _ _) hr)

/-- Two reals with the same sign, the second nonzero, have positive quotient. -/
private theorem sec7a_div_pos_of_sign {p q : ℝ} (hq : q ≠ 0)
    (h : SignType.sign p = SignType.sign q) : 0 < p / q := by
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [sign_neg hq', sign_eq_neg_one_iff] at h
    exact div_pos_of_neg_of_neg h hq'
  · rw [sign_pos hq', sign_eq_one_iff] at h
    exact div_pos h hq'

/-- If y ≡ b' mod 𝔭_v^{m_v} and a = n/d with n ≡ b'd mod I, then y/a ∈ 1 + 𝔭_v^{m_v}. -/
private theorem sec7a_levelUnit {I : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v.asIdeal ∣ I.val) {a : Fˣ} {n d b' : 𝓞 F}
    (hn : IsUnit (Ideal.Quotient.mk I.val n)) (hnd : (n : F) = (a : F) * d)
    (hbd : b' * d - n ∈ I.val) {y : v.adicCompletion F} {z : v.adicCompletionIntegers F}
    (hz : (z : v.adicCompletion F) = y)
    (hzb : z - algebraMap (𝓞 F) (v.adicCompletionIntegers F) b' ∈ localLevelIdeal I v) :
    IsLevelPrincipalUnit I v (y * algebraMap F (v.adicCompletion F) (a : F)⁻¹) := by
  set N := algebraMap (𝓞 F) (v.adicCompletionIntegers F) n with hNdef
  set D := algebraMap (𝓞 F) (v.adicCompletionIntegers F) d with hDdef
  set B := algebraMap (𝓞 F) (v.adicCompletionIntegers F) b'
  have hN : IsUnit N := (HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff v n).mpr
    (sec7a_not_mem_of_isUnit hv hn)
  obtain ⟨Ninv, hNinv⟩ : ∃ Ninv, Ninv * N = 1 := ⟨↑hN.unit⁻¹, hN.val_inv_mul⟩
  have hBD : B * D - N ∈ localLevelIdeal I v := by
    have h := sec7a_mem_localLevelIdeal (I := I) v hbd
    rwa [map_sub, map_mul] at h
  have hc : ∀ p q : v.adicCompletionIntegers F,
      ((p * q : v.adicCompletionIntegers F) : v.adicCompletion F) = p * q := fun _ _ ↦ rfl
  refine ⟨z * D * Ninv, ?_, ?_⟩
  · have hNinv' : (Ninv : v.adicCompletion F) * (N : v.adicCompletion F) = 1 := by
      rw [← hc, hNinv]
      rfl
    rw [hNdef, sec7a_coe_algebraMap, hnd, map_mul] at hNinv'
    have h1 : ((D : v.adicCompletion F) * Ninv) * algebraMap F (v.adicCompletion F) (a : F) = 1 := by
      rw [hDdef, sec7a_coe_algebraMap]
      linear_combination hNinv'
    rw [hc, hc, hz, map_inv₀, ← eq_inv_of_mul_eq_one_left h1, mul_assoc]
  · have h : z * D * Ninv - 1 = Ninv * ((z - B) * D + (B * D - N)) := by
      linear_combination hNinv
    rw [h]
    exact Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_right _ _ hzb) hBD)

/-- If a = n/d with n, d invertible modulo I, then v(a) = 0 at every v ∣ I. -/
private theorem sec7a_adicOrd_eq_zero {I : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v.asIdeal ∣ I.val) {a : Fˣ} {n d : 𝓞 F} (hn : IsUnit (Ideal.Quotient.mk I.val n))
    (hd : IsUnit (Ideal.Quotient.mk I.val d)) (hnd : (n : F) = (a : F) * d) :
    adicOrd v (algebraMap F (v.adicCompletion F) a) = 0 := by
  have hval : ∀ r : 𝓞 F, IsUnit (Ideal.Quotient.mk I.val r) →
      Valued.v (algebraMap F (v.adicCompletion F) (r : F)) = 1 := fun r hr ↦ by
    rw [← sec7a_coe_algebraMap]
    exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
      ((HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff v r).mpr
        (sec7a_not_mem_of_isUnit hv hr))
  have h1 := hval n hn
  rw [hnd, map_mul, map_mul, hval d hd, mul_one] at h1
  rw [adicOrd, h1, WithZero.log_one, neg_zero]

end IdelicUnitsHelpers

section IdelicUnits

universe uF uH
variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
variable (places : DivisionPlaces H I S)

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete (III.2.5.2.6), p. 271. The idelic formula of §6.3 on an idèle x whose finite
components are all units, with residues b ∈ U_I at the primes of I (x_v ≡ b̃ mod 𝔭_v^{m_v}
for one lift b̃ ∈ A of b) and signs s ∈ Σ_S at S: it acts by the class
[(b⁻¹, s⁻¹)] of C_{I,S}. -/
theorem idelicAction_finiteUnit (x : IdeleGroup (𝓞 F) F)
    (hx : ∀ v : HeightOneSpectrum (𝓞 F), Valued.v (x.val.2 v) = 1) (b : Resˣ) (b' : 𝓞 F)
    (hb' : Ideal.Quotient.mk I.val b' = b)
    (hres : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I.val →
      ∃ z : v.adicCompletionIntegers F, (z : v.adicCompletion F) = x.val.2 v ∧
        z - algebraMap (𝓞 F) (v.adicCompletionIntegers F) b' ∈ localLevelIdeal I v)
    (s : Signs) (hs : ∀ τ : S, ((s τ : SignTypeˣ) : SignType) = SignType.sign (idelicRealPart τ.val x)) :
    idelicAction M places x = residueOrbitAction M places (QuotientGroup.mk (b⁻¹, s⁻¹)) := by
  obtain ⟨a, h⟩ := exists_hasSignedResidue I S b s
  obtain ⟨⟨n, d, -, hdu, hnd, hnb⟩, hsgn⟩ := id h
  have hnu : IsUnit (Ideal.Quotient.mk I.val n) := hnb ▸ b.isUnit.mul hdu
  have hbd : b' * d - n ∈ I.val := Ideal.Quotient.eq.mp (by rw [map_mul, hb', hnb])
  have ha : IsIdelicAdmissible I S x a := by
    refine ⟨fun v hv ↦ ?_, fun τ hτ ↦ ?_⟩
    · obtain ⟨z, hz, hzb⟩ := hres v hv
      exact sec7a_levelUnit hv hnu hnd hbd hz hzb
    · refine sec7a_div_pos_of_sign ((map_ne_zero _).mpr a.ne_zero) ?_
      exact (hs ⟨τ, hτ⟩).symm.trans (by rw [← hsgn]; rfl)
  have hd : idelicIdeal I x a = (toPrincipalIdeal (𝓞 F) F a)⁻¹ := by
    refine (idelicIdeal_existsUnique I x a).unique (idelicIdeal_count I x a)
      ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, ← adicOrd_algebraMap,
        sec7a_adicOrd_eq_zero hv hnu hdu hnd, neg_zero]
    · rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, ← adicOrd_algebraMap,
        show adicOrd v (x.val.2 v) = 0 by rw [adicOrd, hx v, WithZero.log_one, neg_zero],
        zero_sub]
  have hsub : idelicIdealPrimeTo I x a =
      (⟨_, h.mem_idealsPrimeToLevel⟩ : idealsPrimeToLevel I)⁻¹ := Subtype.ext hd
  rw [idelicAction_apply M places x a ha, hsub, map_inv,
    formalIdealAction_principal M places a b s h]
  exact (map_inv (residueOrbitAction M places) _).symm

end IdelicUnits

section WitnessHelpers

/-- The units of `𝓞 ℚ` are `±1`. -/
private theorem sec7a_ratUnits (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  let f := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (f e) with h | h
  · exact Or.inl (f.injective (h.trans (map_one f).symm))
  · refine Or.inr (f.injective (h.trans (Units.ext ?_)))
    simp [f]

/-- An integer prime to 3 does not lie in `(3) ⊆ 𝓞 ℚ`. -/
private theorem sec7a_ratNotMem {a : ℤ} (h : ¬ (3 : ℤ) ∣ a) :
    (a : 𝓞 ℚ) ∉ Ideal.span {(3 : 𝓞 ℚ)} := by
  rw [Ideal.mem_span_singleton]
  intro h'
  have h'' := map_dvd Rat.ringOfIntegersEquiv h'
  rw [map_ofNat, map_intCast, Int.cast_id] at h''
  exact h h''

/-- The underlying adèle of j_v(z) at a finite place. -/
private theorem sec7a_ofAdic_val {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val =
      (1, FiniteAdeleRing.ofAdicCompletion F v z) := by
  rw [← AdeleRing.ofAdicCompletion_apply]
  rfl

private theorem sec7a_ofAdic_ne {F : Type*} [Field F] [NumberField F]
    (v w : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ)
    (h : w ≠ v) : (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 w = 1 := by
  rw [sec7a_ofAdic_val]
  classical
  exact Pi.mulSingle_eq_of_ne h _

private theorem sec7a_ofAdic_same {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ) :
    (IdeleGroup.ofAdicCompletion (𝓞 F) F v z).val.2 v = z := by
  rw [sec7a_ofAdic_val]
  classical
  exact Pi.mulSingle_eq_same _ _

private theorem sec7a_ofAdic_real {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (z : (v.adicCompletion F)ˣ)
    (τ : {τ : InfinitePlace F // τ.IsReal}) :
    idelicRealPart τ (IdeleGroup.ofAdicCompletion (𝓞 F) F v z) = 1 := by
  rw [idelicRealPart, sec7a_ofAdic_val]
  exact map_one _

end WitnessHelpers

section Witnesses

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

/-- Paper: Complete Lemma III.2.5.2.3, (III.2.5.2.6), Definition III.2.5.2.4 and Lemma III.2.5.2.5, pp. 270, 271. Joint non-vacuity of
`idelicAction_finiteUnit` and nontriviality of `positiveUnitResidues`, `singleSign`, and
`signedResidueReduction` over ℚ with I = (3), the real place, and the finite-unit idèle
x = j₃(2). -/
theorem rationalThreeReductionAndIdelicWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c) (I : (Ideal (𝓞 ℚ))⁰)
      (places : DivisionPlaces ℚ I AllReal) (v₃ : HeightOneSpectrum (𝓞 ℚ)) (τ : AllReal)
      (b : (𝓞 ℚ ⧸ I.val)ˣ),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧ v₃.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
      positiveUnitResidues I AllReal ≠ ⊤ ∧
      (QuotientGroup.mk (1, singleSign AllReal τ) : SignedResidueClass I AllReal) ≠ 1 ∧
      signedResidueReduction AllReal I (unitLevel ℚ) (le_unitLevel I)
        (QuotientGroup.mk (1, singleSign AllReal τ)) = 1 ∧
      (b : 𝓞 ℚ ⧸ I.val) = Ideal.Quotient.mk I.val 2 ∧
      let two : ℚˣ := Units.mk0 2 two_ne_zero
      let x := IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₃
        (Units.map (algebraMap ℚ (v₃.adicCompletion ℚ)).toMonoidHom two)
      (∀ v : HeightOneSpectrum (𝓞 ℚ), Valued.v (x.val.2 v) = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ∣ I.val →
        ∃ z : v.adicCompletionIntegers ℚ, (z : v.adicCompletion ℚ) = x.val.2 v ∧
          z - algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ) 2 ∈ localLevelIdeal I v) ∧
      (∀ τ' : AllReal, (((1 : AllReal → SignTypeˣ) τ' : SignTypeˣ) : SignType) =
        SignType.sign (idelicRealPart τ'.val x)) ∧
      idelicAction M places x =
        residueOrbitAction M places (QuotientGroup.mk (b⁻¹, (1 : AllReal → SignTypeˣ)⁻¹)) ∧
      idelicAction M places x ≠ 1 := by
  obtain ⟨g, c, M, I, places, v, hI, hv, hrest⟩ := rationalIdelicWitness
  have hne := hrest.2.2.2.2
  let τ : AllReal := ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
  have hτ : ∀ τ' : AllReal, τ' = τ := fun τ' ↦ Subtype.ext (Subtype.ext (Subsingleton.elim _ _))
  have hvI : v.asIdeal ∣ I.val := by rw [hv, hI]
  have huv : ∀ u : HeightOneSpectrum (𝓞 ℚ), u.asIdeal ∣ I.val → u = v := fun u hu ↦ by
    rw [hI, ← hv, Ideal.dvd_iff_le] at hu
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top hu).symm
  have hmem : ∀ a : ℤ, ¬ (3 : ℤ) ∣ a → (a : 𝓞 ℚ) ∉ I.val := fun a ha ↦ hI ▸ sec7a_ratNotMem ha
  have h2u : IsUnit (Ideal.Quotient.mk I.val (2 : 𝓞 ℚ)) :=
    IsUnit.of_mul_eq_one (Ideal.Quotient.mk I.val 2) (by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I.val), Ideal.Quotient.eq, hI]
      exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩)
  have hneg : unitSignHom AllReal (-1 : (𝓞 ℚ)ˣ) = singleSign AllReal τ := by
    funext τ'
    obtain rfl := hτ τ'
    rw [singleSign_self]
    refine Units.ext ?_
    change SignType.sign (InfinitePlace.embedding_of_isReal _ (((-1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) : ℚ)) = _
    simp
  refine ⟨g, c, M, I, places, v, τ, h2u.unit, hI, hv, fun htop ↦ ?_, fun h1 ↦ ?_, ?_, rfl, ?_⟩
  · have hm : h2u.unit ∈ positiveUnitResidues I AllReal := htop ▸ Subgroup.mem_top _
    obtain ⟨e, he, he2⟩ := (mem_positiveUnitResidues_iff I AllReal _).mp hm
    rcases sec7a_ratUnits e with rfl | rfl
    · rw [map_one] at he2
      have h' := Ideal.Quotient.eq.mp ((congrArg Units.val he2).symm.trans (map_one _).symm)
      refine hmem 1 (by decide) ?_
      convert h' using 1
      norm_num
    · have h' := he τ.val (Set.mem_univ _)
      simp at h'
      exact absurd h' (by norm_num)
  · obtain ⟨e, he1, he2⟩ := (singleSign_class_eq_one_iff I AllReal τ).mp h1
    rcases sec7a_ratUnits e with rfl | rfl
    · rw [map_one] at he2
      have h' := congrFun he2 τ
      rw [singleSign_self] at h'
      exact absurd h' (by decide)
    · refine hmem (-2) (by decide) ?_
      convert he1 using 1
      push_cast
      ring
  · have := sec7a_subsingleton_unitLevel (F := ℚ)
    rw [signedResidueReduction_mk]
    exact (QuotientGroup.eq_one_iff (N := (signedUnitHom (unitLevel ℚ) AllReal).range) _).mpr
      ⟨-1, Prod.ext (Units.ext (Subsingleton.elim _ _)) hneg⟩
  · intro two x
    have hxv : x.val.2 v = 2 := by
      rw [sec7a_ofAdic_same, Units.coe_map, show ((two : ℚˣ) : ℚ) = 2 from Units.val_mk0 _,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
      exact map_ofNat _ 2
    have hc : ∀ w : HeightOneSpectrum (𝓞 ℚ),
        ((algebraMap (𝓞 ℚ) (w.adicCompletionIntegers ℚ) 2 : w.adicCompletionIntegers ℚ) :
          w.adicCompletion ℚ) = 2 := fun w ↦ by
      rw [map_ofNat]
      rfl
    have hval : ∀ w : HeightOneSpectrum (𝓞 ℚ), Valued.v (x.val.2 w) = 1 := fun w ↦ by
      by_cases hw : w = v
      · subst hw
        rw [hxv, ← hc]
        exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp
          ((HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff w 2).mpr
            (sec7a_not_mem_of_isUnit hvI h2u))
      · rw [sec7a_ofAdic_ne v w _ hw, map_one]
    have hres : ∀ w : HeightOneSpectrum (𝓞 ℚ), w.asIdeal ∣ I.val →
        ∃ z : w.adicCompletionIntegers ℚ, (z : w.adicCompletion ℚ) = x.val.2 w ∧
          z - algebraMap (𝓞 ℚ) (w.adicCompletionIntegers ℚ) 2 ∈ localLevelIdeal I w :=
      fun w hw ↦ by
        obtain rfl := huv w hw
        exact ⟨algebraMap (𝓞 ℚ) (w.adicCompletionIntegers ℚ) 2, by rw [hc, hxv], by
          rw [sub_self]
          exact zero_mem _⟩
    have hsign : ∀ τ' : AllReal, (((1 : AllReal → SignTypeˣ) τ' : SignTypeˣ) : SignType) =
        SignType.sign (idelicRealPart τ'.val x) := fun τ' ↦ by
      rw [Pi.one_apply, Units.val_one, sec7a_ofAdic_real, sign_one]
    exact ⟨hval, hres, hsign,
      idelicAction_finiteUnit M places x hval h2u.unit 2 h2u.unit_spec.symm hres 1 hsign, hne⟩

end Witnesses

end Masullo.ADIII
