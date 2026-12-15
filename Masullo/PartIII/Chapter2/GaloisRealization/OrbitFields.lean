module

public import Masullo.PartIII.Chapter2.GaloisRealization.GlobalCharacter
import Masullo.PartIII.Chapter2.GaloisRealization.OrbitFields_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §7.3, pp. 27–28. The signed division orbits 𝒮_{I,S} and their annihilators
(Definition 7.10, (7.3.1)–(7.3.2)), the fixed-annihilator strata (Lemma 7.11, (7.3.3)), the
field of an individual orbit and the generic algebra ∏_{J∣I} F_{J,S} (Lemma 7.12, (7.3.4)),
and Example 7.3.1 at level nine (TeX lines 2622–2728). §§7.1–7.2 are in Sec7a and Sec7b.

Encoding. The Galois set 𝒮_{I,S} with the action of Gal(H̄/H) through a realization ρ_{I,S}
corresponds, by finite étale descent, to the H-algebra of Galois-equivariant maps
𝒮_{I,S} → H̄ (`orbitFunctionAlgebra`); this is "the algebra of the generic signed orbit
scheme" of Lemma 7.12. The field F_{J,S} is the point field of a realization at level J. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section Orbits

variable {F : Type*} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.1), p. 271. The set of signed division orbits
𝒮_{I,S} = ((A/I) × Σ_S)/E, for the diagonal action e(x, s) = (ē x, sgn_S(e) s). -/
@[expose] def SignedOrbits : Type _ := Quotient (signedOrbitRel I S)

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.1), p. 271. The orbit [(x, s)] of a signed residue. -/
@[expose] def SignedOrbits.mk (x : Res × Signs) : SignedOrbits I S :=
  Quotient.mk _ x

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.1), p. 271. Every orbit has a representative. -/
theorem SignedOrbits.mk_surjective : Function.Surjective (SignedOrbits.mk I S) :=
  Quotient.mk_surjective

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.1), p. 271. Two signed residues have the same orbit exactly
when a single global unit multiplies the first into the second. -/
theorem SignedOrbits.mk_eq_mk_iff (x y : Res × Signs) :
    SignedOrbits.mk I S x = SignedOrbits.mk I S y ↔ ∃ e : (𝓞 F)ˣ,
      ((signedUnitHom I S e).1.val * x.1, (signedUnitHom I S e).2 * x.2) = y := by
  refine Quotient.eq.trans ?_
  exact signedOrbitRel_iff I S x y

/-- Paper: Complete Definition III.2.5.3.1, p. 271. 𝒮_{I,S} is a finite set. -/
theorem signedOrbits_finite : Finite (SignedOrbits I S) := by
  have : Finite (𝓞 F ⧸ I.val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero I.2)
  exact Quotient.finite _

section Translation

/-- Paper: Complete Definition III.2.5.3.1, p. 271. Multiplying both representatives by the same (a, t)
preserves the orbit relation. -/
theorem signedOrbitRel_mul (c : Resˣ × Signs) {x y : Res × Signs}
    (h : (signedOrbitRel I S).r x y) :
    (signedOrbitRel I S).r ((c.1 : Res) * x.1, c.2 * x.2) ((c.1 : Res) * y.1, c.2 * y.2) := by
  rw [signedOrbitRel_iff] at h ⊢
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)⟩

/-- Paper: Complete Definition III.2.5.3.1, p. 271. The translation [(x, s)] ↦ [(a x, t s)] of orbits by a
representative (a, t) ∈ U_I × Σ_S. -/
@[expose] def orbitTranslate (c : Resˣ × Signs) : SignedOrbits I S → SignedOrbits I S :=
  Quotient.map (fun x ↦ ((c.1 : Res) * x.1, c.2 * x.2)) fun _ _ h ↦ signedOrbitRel_mul I S c h

/-- Paper: Complete Definition III.2.5.3.1, p. 271. Translation on representatives. -/
theorem orbitTranslate_mk (c : Resˣ × Signs) (x : Res × Signs) :
    orbitTranslate I S c (SignedOrbits.mk I S x) =
      SignedOrbits.mk I S ((c.1 : Res) * x.1, c.2 * x.2) :=
  rfl

/-- Paper: Complete Definition III.2.5.3.1, p. 271. Translation by (1, 1) is the identity. -/
theorem orbitTranslate_one (q : SignedOrbits I S) : orbitTranslate I S 1 q = q := by
  obtain ⟨x, rfl⟩ := SignedOrbits.mk_surjective I S q
  rw [orbitTranslate_mk]
  simp only [Prod.fst_one, Units.val_one, one_mul, Prod.snd_one, Prod.mk.eta]

/-- Paper: Complete Definition III.2.5.3.1, p. 271. Translation is multiplicative in (a, t). -/
theorem orbitTranslate_mul (c d : Resˣ × Signs) (q : SignedOrbits I S) :
    orbitTranslate I S (c * d) q = orbitTranslate I S c (orbitTranslate I S d q) := by
  obtain ⟨x, rfl⟩ := SignedOrbits.mk_surjective I S q
  simp only [orbitTranslate_mk, Prod.fst_mul, Units.val_mul, Prod.snd_mul, mul_assoc]

/-- Paper: Complete Definition III.2.5.3.1, p. 271. The translation by (a, t) as a permutation of 𝒮_{I,S},
multiplicatively in (a, t). -/
@[expose] def orbitTranslatePerm : Resˣ × Signs →* Equiv.Perm (SignedOrbits I S) where
  toFun c :=
    { toFun := orbitTranslate I S c
      invFun := orbitTranslate I S c⁻¹
      left_inv := fun q ↦ by rw [← orbitTranslate_mul, inv_mul_cancel, orbitTranslate_one]
      right_inv := fun q ↦ by rw [← orbitTranslate_mul, mul_inv_cancel, orbitTranslate_one] }
  map_one' := Equiv.ext fun q ↦ orbitTranslate_one I S q
  map_mul' c d := Equiv.ext fun q ↦ orbitTranslate_mul I S c d q

/-- Paper: Complete Definition III.2.5.3.1, p. 271. The diagonal image E_{I,S} acts trivially on 𝒮_{I,S}. -/
theorem signedUnitHom_range_le_ker :
    (signedUnitHom I S).range ≤ (orbitTranslatePerm I S).ker := by
  rintro _ ⟨e, rfl⟩
  refine (MonoidHom.mem_ker).mpr (Equiv.ext fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := SignedOrbits.mk_surjective I S q
  exact (SignedOrbits.mk_eq_mk_iff I S x _).mpr ⟨e, rfl⟩ |>.symm

end Translation

/-- Paper: Complete Definition III.2.5.3.1, p. 271. The action of C_{I,S} on 𝒮_{I,S}: the class [(a, t)]
acts by [(x, s)] ↦ [(a x, t s)]. -/
@[expose] def signedOrbitAction : SignedResidueClass I S →* Equiv.Perm (SignedOrbits I S) :=
  QuotientGroup.lift _ (orbitTranslatePerm I S) (signedUnitHom_range_le_ker I S)

/-- Paper: Complete Definition III.2.5.3.1, p. 271. [(a, t)] · [(x, s)] = [(a x, t s)]. -/
theorem signedOrbitAction_mk (a : Resˣ) (t : Signs) (x : Res) (s : Signs) :
    signedOrbitAction I S (QuotientGroup.mk (a, t)) (SignedOrbits.mk I S (x, s)) =
      SignedOrbits.mk I S ((a : Res) * x, t * s) :=
  rfl

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.2), p. 271. The annihilator Ann_A(x) = {a ∈ A : a x = 0 in
A/I} of a residue x ∈ A/I. -/
@[expose] def residueAnnihilator (x : Res) : Ideal (𝓞 F) :=
  (Submodule.span (𝓞 F) {x}).annihilator

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.2), p. 271. a ∈ Ann_A(x) iff ā x = 0 in A/I. -/
theorem mem_residueAnnihilator_iff (x : Res) (a : 𝓞 F) :
    a ∈ residueAnnihilator I x ↔ Ideal.Quotient.mk I.val a * x = 0 := by
  rw [residueAnnihilator, Submodule.mem_annihilator_span_singleton, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq]

/-- Paper: Complete Definition III.2.5.3.1, p. 271. Multiplication by a unit of A/I preserves the
annihilator. -/
theorem residueAnnihilator_unit_mul (u : Resˣ) (x : Res) :
    residueAnnihilator I ((u : Res) * x) = residueAnnihilator I x := by
  ext a
  rw [mem_residueAnnihilator_iff, mem_residueAnnihilator_iff, mul_left_comm,
    Units.mul_right_eq_zero]

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.2), p. 271. I ⊆ Ann_A(x). -/
theorem le_residueAnnihilator (x : Res) : I.val ≤ residueAnnihilator I x := by
  intro a ha
  rw [mem_residueAnnihilator_iff, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]

/-- Paper: Complete Definition III.2.5.3.1, p. 271. Orbits of the global units preserve the annihilator. -/
theorem residueAnnihilator_of_rel {x y : Res × Signs} (h : (signedOrbitRel I S).r x y) :
    residueAnnihilator I x.1 = residueAnnihilator I y.1 := by
  obtain ⟨e, rfl⟩ := (signedOrbitRel_iff I S x y).mp h
  exact (residueAnnihilator_unit_mul I _ x.1).symm

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.2), p. 271. The annihilator J = Ann_A(x) of the orbit
represented by (x, s). -/
@[expose] def orbitAnnihilator : SignedOrbits I S → Ideal (𝓞 F) :=
  Quotient.lift (fun x ↦ residueAnnihilator I x.1) fun _ _ h ↦ residueAnnihilator_of_rel I S h

/-- Paper: Complete Definition III.2.5.3.1, (III.2.5.3.2), p. 271. The annihilator of [(x, s)] is Ann_A(x). -/
theorem orbitAnnihilator_mk (x : Res × Signs) :
    orbitAnnihilator I S (SignedOrbits.mk I S x) = residueAnnihilator I x.1 :=
  rfl

/-- Paper: Complete Definition III.2.5.3.1, p. 271. I ⊆ J for the annihilator J of every orbit. -/
theorem le_orbitAnnihilator (q : SignedOrbits I S) : I.val ≤ orbitAnnihilator I S q := by
  obtain ⟨x, rfl⟩ := SignedOrbits.mk_surjective I S q
  exact le_residueAnnihilator I x.1

/-- Paper: Complete Definition III.2.5.3.1, p. 271. A point is primitive (x generates the A-module A/I)
exactly when its annihilator is I itself. -/
theorem isPrimitiveResidue_iff_residueAnnihilator_eq (x : Res) :
    IsPrimitiveResidue I x ↔ residueAnnihilator I x = I.val := by
  have : Finite (𝓞 F ⧸ I.val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero I.2)
  rw [isPrimitiveResidue_iff]
  constructor
  · intro hx
    refine le_antisymm (fun a ha ↦ ?_) (le_residueAnnihilator I x)
    rw [mem_residueAnnihilator_iff, hx.mul_left_eq_zero] at ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp ha
  · intro h
    have hinj : Function.Injective (fun y : 𝓞 F ⧸ I.val ↦ y * x) := by
      intro y z hyz
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y - z)
      have hmem : a ∈ residueAnnihilator I x := by
        rw [mem_residueAnnihilator_iff, ha, sub_mul, sub_eq_zero]
        exact hyz
      rw [h, ← Ideal.Quotient.eq_zero_iff_mem, ha, sub_eq_zero] at hmem
      exact hmem
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hinj) 1
    exact IsUnit.of_mul_eq_one_right _ hy

section StratumHelpers

private theorem orbit_sup_mul_ann (ξ : 𝓞 F) :
    (I.val ⊔ Ideal.span {ξ}) * residueAnnihilator I (Ideal.Quotient.mk I.val ξ) = I.val := by
  set K := I.val ⊔ Ideal.span {ξ}
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.2
  obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : I.val ≤ K)
  have hle : K * residueAnnihilator I (Ideal.Quotient.mk I.val ξ) ≤ I.val := by
    rw [Ideal.mul_le]
    intro k hk a ha
    rw [mem_residueAnnihilator_iff] at ha
    obtain ⟨i, hi, r, hr, rfl⟩ := Submodule.mem_sup.mp hk
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    rw [add_mul]
    refine I.val.add_mem (I.val.mul_mem_right _ hi) ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, mul_assoc,
      mul_comm (Ideal.Quotient.mk _ ξ), ha, mul_zero]
  have hMle : M ≤ residueAnnihilator I (Ideal.Quotient.mk I.val ξ) := by
    intro m hm
    rw [mem_residueAnnihilator_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    have : ξ * m ∈ K * M :=
      Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self ξ)) hm
    rwa [← hM] at this
  exact le_antisymm hle (hM.le.trans (Ideal.mul_mono_right hMle))

private theorem orbit_exists_ann (J : (Ideal (𝓞 F))⁰) (hIJ : I.val ≤ J.val) :
    ∃ x : Res, residueAnnihilator I x = J.val := by
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.2
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hIJ
  have hK0 : K ≠ 0 := fun h ↦ hI0 (by rw [hK, h, mul_zero])
  have hIK : I.val ≤ K := by
    rw [hK]
    exact Ideal.mul_le_right
  obtain ⟨ξ, hξ⟩ := exists_sup_span_eq hIK hI0
  refine ⟨Ideal.Quotient.mk I.val ξ, mul_left_cancel₀ hK0 ?_⟩
  have := orbit_sup_mul_ann I ξ
  rw [hξ] at this
  rw [this, hK, mul_comm]

private theorem orbit_eq_mul_of_ann_eq (x y : Res)
    (h : residueAnnihilator I x = residueAnnihilator I y) : ∃ a : Res, y = a * x := by
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.2
  obtain ⟨ξ, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨η, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx := orbit_sup_mul_ann I ξ
  have hy := orbit_sup_mul_ann I η
  have hJ0 : residueAnnihilator I (Ideal.Quotient.mk I.val ξ) ≠ 0 := fun h0 ↦ hI0 (by
    rw [← hx, h0, mul_zero])
  have hK : I.val ⊔ Ideal.span {ξ} = I.val ⊔ Ideal.span {η} :=
    mul_right_cancel₀ hJ0 (hx.trans (h ▸ hy).symm)
  have hη : η ∈ I.val ⊔ Ideal.span {ξ} := hK ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self η)
  obtain ⟨i, hi, r, hr, rfl⟩ := Submodule.mem_sup.mp hη
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  refine ⟨Ideal.Quotient.mk I.val r, ?_⟩
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add, map_mul]


variable {I} in
/-- The A-linear map A/J → A/I, r ↦ r·x₀, for x₀ with annihilator J. -/
private def orbitScale (J : (Ideal (𝓞 F))⁰) (x₀ : (𝓞 F ⧸ I.val))
    (hx₀ : residueAnnihilator I x₀ = J.val)
    :
    𝓞 F ⧸ J.val →ₗ[𝓞 F] (𝓞 F ⧸ I.val) :=
  J.val.liftQ (LinearMap.toSpanSingleton (𝓞 F) (𝓞 F ⧸ I.val) x₀) (by
    intro a ha
    rw [← hx₀, mem_residueAnnihilator_iff] at ha
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ha])

section OrbitScale

variable {I} {J : (Ideal (𝓞 F))⁰} {x₀ : (𝓞 F ⧸ I.val)}

private theorem orbitScale_mk (hx₀ : residueAnnihilator I x₀ = J.val) (a : 𝓞 F) :
    orbitScale J x₀ hx₀ (Ideal.Quotient.mk J.val a) = Ideal.Quotient.mk I.val a * x₀ := by
  rw [orbitScale, ← Ideal.Quotient.mk_eq_mk, Submodule.liftQ_apply,
    LinearMap.toSpanSingleton_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]

private theorem orbitScale_mk_mul (hx₀ : residueAnnihilator I x₀ = J.val)
    (a : 𝓞 F) (r : 𝓞 F ⧸ J.val) :
    orbitScale J x₀ hx₀ (Ideal.Quotient.mk J.val a * r) =
      Ideal.Quotient.mk I.val a * orbitScale J x₀ hx₀ r := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_mul, orbitScale_mk, orbitScale_mk, map_mul, mul_assoc]

private theorem orbitScale_injective (hx₀ : residueAnnihilator I x₀ = J.val)
    : Function.Injective (orbitScale J x₀ hx₀) := by
  intro r r' h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r'
  rw [orbitScale_mk, orbitScale_mk, ← sub_eq_zero, ← sub_mul, ← map_sub,
    ← mem_residueAnnihilator_iff, hx₀, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
    sub_eq_zero] at h
  exact h

private theorem orbitScale_factor_mul (hx₀ : residueAnnihilator I x₀ = J.val)
    (hIJ : I.val ≤ J.val) (u : (𝓞 F ⧸ I.val)) (r : 𝓞 F ⧸ J.val) :
    orbitScale J x₀ hx₀ (Ideal.Quotient.factor hIJ u * r) = u * orbitScale J x₀ hx₀ r := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [Ideal.Quotient.factor_mk, orbitScale_mk_mul]

private theorem residueAnnihilator_orbitScale (hx₀ : residueAnnihilator I x₀ = J.val)
    (u : (𝓞 F ⧸ J.val)ˣ) :
    residueAnnihilator I (orbitScale J x₀ hx₀ u) = J.val := by
  ext a
  rw [mem_residueAnnihilator_iff, ← orbitScale_mk_mul, ← map_zero (orbitScale J x₀ hx₀),
    (orbitScale_injective hx₀).eq_iff, Units.mul_left_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

private theorem exists_orbitScale_eq (hx₀ : residueAnnihilator I x₀ = J.val)
    {y : (𝓞 F ⧸ I.val)} (hy : residueAnnihilator I y = J.val) :
    ∃ u : (𝓞 F ⧸ J.val)ˣ, orbitScale J x₀ hx₀ u = y := by
  obtain ⟨a, rfl⟩ := orbit_eq_mul_of_ann_eq I x₀ _ (hx₀.trans hy.symm)
  obtain ⟨b, hb⟩ := orbit_eq_mul_of_ann_eq I _ x₀ (hy.trans hx₀.symm)
  obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hunit : Ideal.Quotient.mk J.val β * Ideal.Quotient.mk J.val α = 1 := by
    rw [← sub_eq_zero, ← map_mul, ← map_one (Ideal.Quotient.mk J.val), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, ← hx₀, mem_residueAnnihilator_iff, map_sub, map_one,
      map_mul, sub_mul, one_mul, mul_assoc, ← hb, sub_self]
  refine ⟨(IsUnit.of_mul_eq_one_right _ hunit).unit, ?_⟩
  rw [IsUnit.unit_spec, orbitScale_mk]

end OrbitScale

section OrbitTorsor

variable {I} {J : (Ideal (𝓞 F))⁰} {x₀ : 𝓞 F ⧸ I.val}

private theorem signedUnitHom_fst_val_eq (K : (Ideal (𝓞 F))⁰) (e : (𝓞 F)ˣ) :
    ((signedUnitHom K S e).1 : 𝓞 F ⧸ K.val) = Ideal.Quotient.mk K.val e :=
  rfl

/-- The orbit [(u·x₀, s)] attached to a representative (u, s) at level J. -/
private def orbitTorsorRep (hx₀ : residueAnnihilator I x₀ = J.val)
    (d : (𝓞 F ⧸ J.val)ˣ × (S → SignTypeˣ)) :
    {q : SignedOrbits I S // orbitAnnihilator I S q = J.val} :=
  ⟨SignedOrbits.mk I S (orbitScale J x₀ hx₀ d.1, d.2), residueAnnihilator_orbitScale hx₀ d.1⟩

private theorem orbitTorsorRep_eq_iff (hx₀ : residueAnnihilator I x₀ = J.val)
    (d d' : (𝓞 F ⧸ J.val)ˣ × (S → SignTypeˣ)) :
    orbitTorsorRep S hx₀ d = orbitTorsorRep S hx₀ d' ↔
      (QuotientGroup.mk d : SignedResidueClass J S) = QuotientGroup.mk d' := by
  rw [Subtype.ext_iff, signedResidueClass_eq_iff]
  refine (SignedOrbits.mk_eq_mk_iff I S _ _).trans ?_
  refine exists_congr fun e ↦ ?_
  simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Units.ext_iff, Units.val_mul,
    signedUnitHom_fst_val_eq, signedUnitHom_snd]
  refine and_congr_left' ?_
  rw [← orbitScale_mk_mul hx₀, (orbitScale_injective hx₀).eq_iff]

/-- The map C_{J,S} → stratum, through any representative. -/
private def orbitTorsorFun (hx₀ : residueAnnihilator I x₀ = J.val) (c : SignedResidueClass J S) :
    {q : SignedOrbits I S // orbitAnnihilator I S q = J.val} :=
  orbitTorsorRep S hx₀ (QuotientGroup.mk_surjective (s := (signedUnitHom J S).range) c).choose

private theorem orbitTorsorFun_mk (hx₀ : residueAnnihilator I x₀ = J.val)
    (d : (𝓞 F ⧸ J.val)ˣ × (S → SignTypeˣ)) :
    orbitTorsorFun S hx₀ (QuotientGroup.mk d) = orbitTorsorRep S hx₀ d :=
  (orbitTorsorRep_eq_iff S hx₀ _ _).mpr
    (QuotientGroup.mk_surjective (s := (signedUnitHom J S).range) _).choose_spec

private theorem orbitTorsorFun_bijective (hx₀ : residueAnnihilator I x₀ = J.val)
    : Function.Bijective (orbitTorsorFun S hx₀) := by
  constructor
  · intro c c' h
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective (s := (signedUnitHom J S).range) c
    obtain ⟨d', rfl⟩ := QuotientGroup.mk_surjective (s := (signedUnitHom J S).range) c'
    rw [orbitTorsorFun_mk, orbitTorsorFun_mk] at h
    exact (orbitTorsorRep_eq_iff S hx₀ d d').mp h
  · rintro ⟨q, hq⟩
    obtain ⟨⟨y, s⟩, rfl⟩ := SignedOrbits.mk_surjective I S q
    obtain ⟨u, hu⟩ := exists_orbitScale_eq hx₀ (y := y) hq
    refine ⟨QuotientGroup.mk (u, s), ?_⟩
    rw [orbitTorsorFun_mk]
    exact Subtype.ext (congrArg (fun y ↦ SignedOrbits.mk I S (y, s)) hu)

private theorem orbitTorsorFun_mul (hx₀ : residueAnnihilator I x₀ = J.val)
    (hIJ : I.val ≤ J.val) (c : SignedResidueClass I S)
    (d : SignedResidueClass J S) :
    (orbitTorsorFun S hx₀ (signedResidueReduction S I J hIJ c * d)).val =
      signedOrbitAction I S c (orbitTorsorFun S hx₀ d).val := by
  obtain ⟨⟨a, t⟩, rfl⟩ : ∃ x, (QuotientGroup.mk x : SignedResidueClass I S) = c :=
    QuotientGroup.mk_surjective c
  obtain ⟨⟨u, s⟩, rfl⟩ : ∃ x, (QuotientGroup.mk x : SignedResidueClass J S) = d :=
    QuotientGroup.mk_surjective d
  refine (congrArg Subtype.val (orbitTorsorFun_mk S hx₀
    ((Units.map (Ideal.Quotient.factor hIJ).toMonoidHom a, t) * (u, s)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun z ↦ signedOrbitAction I S (QuotientGroup.mk (a, t)) z.val)
    (orbitTorsorFun_mk S hx₀ (u, s))).symm
  show SignedOrbits.mk I S (orbitScale J x₀ hx₀
      ((Units.map (Ideal.Quotient.factor hIJ).toMonoidHom a * u : (𝓞 F ⧸ J.val)ˣ) : 𝓞 F ⧸ J.val),
      t * s) = SignedOrbits.mk I S ((a : 𝓞 F ⧸ I.val) * orbitScale J x₀ hx₀ u, t * s)
  rw [Units.val_mul, Units.coe_map]
  exact congrArg (fun y ↦ SignedOrbits.mk I S (y, t * s)) (orbitScale_factor_mul hx₀ hIJ _ _)

end OrbitTorsor

end StratumHelpers

/-- Paper: Complete Lemma III.2.5.3.2, p. 271. For J ∣ I the stratum of 𝒮_{I,S} with annihilator J is a torsor
under C_{J,S}, compatibly with the action of C_{I,S} through the reduction C_{I,S} → C_{J,S}:
there is a bijection φ from C_{J,S} onto the stratum with φ(red(c) d) = c · φ(d). -/
theorem orbitStratum_torsor (J : (Ideal (𝓞 F))⁰) (hIJ : I.val ≤ J.val) :
    ∃ φ : SignedResidueClass J S ≃ {q : SignedOrbits I S // orbitAnnihilator I S q = J.val},
      ∀ (c : SignedResidueClass I S) (d : SignedResidueClass J S),
        (φ (signedResidueReduction S I J hIJ c * d)).val = signedOrbitAction I S c (φ d).val := by
  obtain ⟨x₀, hx₀⟩ := orbit_exists_ann I J hIJ
  exact ⟨Equiv.ofBijective _ (orbitTorsorFun_bijective S hx₀), orbitTorsorFun_mul S hx₀ hIJ⟩

/-- Paper: Complete Lemma III.2.5.3.2, (III.2.5.3.3), pp. 271, 272. The stabilizer in C_{I,S} of a point with annihilator
J is the kernel of the reduction C_{I,S} → C_{J,S}. -/
theorem orbitStratum_stabilizer (J : (Ideal (𝓞 F))⁰) (hIJ : I.val ≤ J.val) (q : SignedOrbits I S)
    (hq : orbitAnnihilator I S q = J.val) (c : SignedResidueClass I S) :
    signedOrbitAction I S c q = q ↔ signedResidueReduction S I J hIJ c = 1 := by
  obtain ⟨φ, hφ⟩ := orbitStratum_torsor I S J hIJ
  obtain ⟨d, hd⟩ := φ.surjective ⟨q, hq⟩
  have hq' : q = (φ d).val := by rw [hd]
  rw [hq', ← hφ, ← Subtype.ext_iff, φ.injective.eq_iff, mul_eq_right]

section OrbitTransitivity

private theorem orbitAnnihilator_mem (q : SignedOrbits I S) :
    orbitAnnihilator I S q ∈ (Ideal (𝓞 F))⁰ :=
  mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero I.2 (by
    have := le_orbitAnnihilator I S q
    rwa [h, Submodule.zero_eq_bot, le_bot_iff] at this)

private theorem orbitAnnihilator_signedOrbitAction (c : SignedResidueClass I S)
    (q : SignedOrbits I S) :
    orbitAnnihilator I S (signedOrbitAction I S c q) = orbitAnnihilator I S q := by
  obtain ⟨⟨a, t⟩, rfl⟩ : ∃ x, (QuotientGroup.mk x : SignedResidueClass I S) = c :=
    QuotientGroup.mk_surjective c
  obtain ⟨⟨y, s⟩, rfl⟩ := SignedOrbits.mk_surjective I S q
  rw [signedOrbitAction_mk, orbitAnnihilator_mk, orbitAnnihilator_mk]
  exact residueAnnihilator_unit_mul I a y

private theorem exists_signedOrbitAction_eq {q q' : SignedOrbits I S}
    (h : orbitAnnihilator I S q = orbitAnnihilator I S q') :
    ∃ c, signedOrbitAction I S c q' = q := by
  let J : (Ideal (𝓞 F))⁰ := ⟨orbitAnnihilator I S q', orbitAnnihilator_mem I S q'⟩
  obtain ⟨φ, hφ⟩ := orbitStratum_torsor I S J (le_orbitAnnihilator I S q')
  obtain ⟨d, hd⟩ := φ.surjective ⟨q, h⟩
  obtain ⟨d', hd'⟩ := φ.surjective ⟨q', rfl⟩
  obtain ⟨c, hc⟩ := signedResidueReduction_surjective S I J (le_orbitAnnihilator I S q') (d * d'⁻¹)
  refine ⟨c, ?_⟩
  have := hφ c d'
  rw [hc, inv_mul_cancel_right, hd, hd'] at this
  exact this.symm

private theorem eq_one_of_signedOrbitAction_fix {c : SignedResidueClass I S}
    (h : signedOrbitAction I S c (SignedOrbits.mk I S (1, 1)) = SignedOrbits.mk I S (1, 1)) :
    c = 1 := by
  obtain ⟨⟨a, t⟩, rfl⟩ : ∃ x, (QuotientGroup.mk x : SignedResidueClass I S) = c :=
    QuotientGroup.mk_surjective c
  rw [signedOrbitAction_mk, SignedOrbits.mk_eq_mk_iff] at h
  obtain ⟨e, he⟩ := h
  simp only [mul_one, Prod.mk.injEq] at he
  refine ((signedResidueClass_eq_iff I S (a, t) 1).mpr ⟨e, Prod.ext (Units.ext ?_) he.2⟩).trans
    (QuotientGroup.mk_one _)
  rw [Prod.fst_mul, Units.val_mul]
  exact he.1

private theorem signedOrbitAction_injective : Function.Injective (signedOrbitAction I S) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  refine eq_one_of_signedOrbitAction_fix I S ?_
  rw [hc, Equiv.Perm.one_apply]

end OrbitTransitivity

end Orbits

section OrbitFields

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Definition III.2.5.3.1, p. 271. The Galois action on 𝒮_{I,S} supplied by a character
ρ_{I,S} : Gal(H̄/H) → C_{I,S}: σ acts through ρ_{I,S}(σ). -/
@[expose] def orbitGaloisAction (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    Gal(Ω/H) →* Equiv.Perm (SignedOrbits I S) :=
  (signedOrbitAction I S).comp ρ

/-- Paper: Complete Definition III.2.5.3.1, p. 271. σ acts on 𝒮_{I,S} as ρ_{I,S}(σ). -/
theorem orbitGaloisAction_apply (ρ : Gal(Ω/H) →* SignedResidueClass I S) (σ : Gal(Ω/H)) :
    orbitGaloisAction I S ρ σ = signedOrbitAction I S (ρ σ) :=
  rfl

/-- Paper: Complete Lemma III.2.5.3.3, (III.2.5.3.4), p. 272. The algebra of the generic signed orbit scheme: by
finite étale descent, the H-algebra of maps f : 𝒮_{I,S} → H̄ with f(σ q) = σ(f(q)) for every
σ ∈ Gal(H̄/H). -/
@[expose] def orbitFunctionAlgebra (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    Subalgebra H (SignedOrbits I S → Ω) where
  carrier := {f | ∀ (σ : Gal(Ω/H)) (q : SignedOrbits I S), f (orbitGaloisAction I S ρ σ q) = σ (f q)}
  mul_mem' {f f'} hf hf' σ q := by
    simp only [Pi.mul_apply, hf σ q, hf' σ q, map_mul]
  add_mem' {f f'} hf hf' σ q := by
    simp only [Pi.add_apply, hf σ q, hf' σ q, map_add]
  algebraMap_mem' r σ q := by
    simp only [Pi.algebraMap_apply, AlgEquiv.commutes]

/-- Paper: Complete Lemma III.2.5.3.3, (III.2.5.3.4), p. 272. Membership in the generic orbit algebra is Galois
equivariance. -/
theorem mem_orbitFunctionAlgebra_iff (ρ : Gal(Ω/H) →* SignedResidueClass I S)
    (f : SignedOrbits I S → Ω) :
    f ∈ orbitFunctionAlgebra I S ρ ↔
      ∀ (σ : Gal(Ω/H)) (q : SignedOrbits I S), f (orbitGaloisAction I S ρ σ q) = σ (f q) :=
  Iff.rfl

variable {I S}

section GaloisHelpers

/-- The annihilator of an orbit, as an index J ∣ I. -/
private def orbitAnnIdx (q : SignedOrbits I S) : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val} :=
  ⟨⟨orbitAnnihilator I S q, orbitAnnihilator_mem I S q⟩, le_orbitAnnihilator I S q⟩

private theorem orbitAnnIdx_galois (ρ : Gal(Ω/H) →* SignedResidueClass I S) (σ : Gal(Ω/H))
    (q : SignedOrbits I S) : orbitAnnIdx (orbitGaloisAction I S ρ σ q) = orbitAnnIdx q :=
  Subtype.ext (Subtype.ext (orbitAnnihilator_signedOrbitAction I S _ q))

private theorem exists_galois_eq {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hsurj : Function.Surjective ρ) {q q' : SignedOrbits I S}
    (h : orbitAnnihilator I S q = orbitAnnihilator I S q') :
    ∃ σ, orbitGaloisAction I S ρ σ q' = q := by
  obtain ⟨c, hc⟩ := exists_signedOrbitAction_eq I S h
  obtain ⟨σ, rfl⟩ := hsurj c
  exact ⟨σ, hc⟩

section Extension

variable {ρ : Gal(Ω/H) →* SignedResidueClass I S}

private theorem orbitFunction_ext
    (hsurj : Function.Surjective ρ) (rep : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val} → SignedOrbits I S)
    (hrep : ∀ J, orbitAnnihilator I S (rep J) = J.val.val) {f f' : SignedOrbits I S → Ω}
    (hf : f ∈ orbitFunctionAlgebra I S ρ) (hf' : f' ∈ orbitFunctionAlgebra I S ρ)
    (h : ∀ J, f (rep J) = f' (rep J)) : f = f' := by
  funext q
  obtain ⟨σ, hσ⟩ := exists_galois_eq hsurj (q := q) (q' := rep (orbitAnnIdx q))
    (hrep (orbitAnnIdx q)).symm
  rw [← hσ, hf σ, hf' σ, h]

private theorem exists_orbitFunction
    (hsurj : Function.Surjective ρ) (rep : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val} → SignedOrbits I S)
    (hrep : ∀ J, orbitAnnihilator I S (rep J) = J.val.val)
    (Y : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val} → Ω)
    (hY : ∀ J σ, orbitGaloisAction I S ρ σ (rep J) = rep J → σ (Y J) = Y J) :
    ∃ f ∈ orbitFunctionAlgebra I S ρ, ∀ J, f (rep J) = Y J := by
  have hex : ∀ q, ∃ σ, orbitGaloisAction I S ρ σ (rep (orbitAnnIdx q)) = q := fun q ↦
    exists_galois_eq hsurj (hrep (orbitAnnIdx q)).symm
  choose σ hσ using hex
  -- the value is independent of the choice of σ
  have key : ∀ J (τ τ' : Gal(Ω/H)), orbitGaloisAction I S ρ τ (rep J) =
      orbitGaloisAction I S ρ τ' (rep J) → τ (Y J) = τ' (Y J) := by
    intro J τ τ' h
    have hfix : orbitGaloisAction I S ρ (τ⁻¹ * τ') (rep J) = rep J := by
      rw [map_mul, Equiv.Perm.mul_apply, ← h, ← Equiv.Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    have := hY J _ hfix
    rw [AlgEquiv.mul_apply] at this
    calc τ (Y J) = τ (τ⁻¹ (τ' (Y J))) := by rw [this]
      _ = τ' (Y J) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨fun q ↦ σ q (Y (orbitAnnIdx q)), fun τ q ↦ ?_, fun J ↦ ?_⟩
  · have hJ := orbitAnnIdx_galois ρ τ q
    have h1 := hσ (orbitGaloisAction I S ρ τ q)
    simp only [hJ] at h1 ⊢
    rw [← AlgEquiv.mul_apply]
    refine key _ _ _ ?_
    rw [h1, map_mul, Equiv.Perm.mul_apply, hσ q]
  · have hJ : orbitAnnIdx (rep J) = J := Subtype.ext (Subtype.ext (hrep J))
    have h1 := hσ (rep J)
    simp only [hJ] at h1 ⊢
    exact hY J _ h1

end Extension

private theorem realizationField_eq_of_isSignedRealization [IsAlgClosure H Ω] {g : Ground F H}
    {J : (Ideal (𝓞 F))⁰}
    {ρ₁ ρ₂ : Gal(Ω/H) →* SignedResidueClass J S} (h₁ : IsSignedRealization J S g ρ₁)
    (h₂ : IsSignedRealization J S g ρ₂) : realizationField ρ₁ = realizationField ρ₂ := by
  let _ : Algebra F Ω := ((algebraMap H Ω).comp (algebraMap F H)).toAlgebra
  have _ : IsScalarTower F H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsAlgebraic H Ω := IsAlgClosure.isAlgebraic
  have _ : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F H Ω
  have _ : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed H, inferInstance⟩
  exact IntermediateField.restrictScalars_injective F
    (h₁.restrictScalars_eq _ h₂.isSignedRayField)

end GaloisHelpers

/-- Paper: Complete Lemma III.2.5.3.3, p. 272. An orbit with annihilator J has field of definition F_{J,S}
over H: the fixed field of its stabilizer in Gal(H̄/H) is the point field of a realization at
level J. -/
theorem IsSignedRealization.orbit_fixedField_stabilizer [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    {J : (Ideal (𝓞 F))⁰} {ρJ : Gal(Ω/H) →* SignedResidueClass J S}
    (hρJ : IsSignedRealization J S g ρJ) (q : SignedOrbits I S)
    (hq : orbitAnnihilator I S q = J.val) :
    letI := MulAction.compHom (SignedOrbits I S) (orbitGaloisAction I S ρ)
    IntermediateField.fixedField (MulAction.stabilizer Gal(Ω/H) q) = realizationField ρJ := by
  let _ := MulAction.compHom (SignedOrbits I S) (orbitGaloisAction I S ρ)
  have hIJ : I.val ≤ J.val := hq ▸ le_orbitAnnihilator I S q
  have hstab : MulAction.stabilizer Gal(Ω/H) q =
      ((signedResidueReduction S I J hIJ).comp ρ).ker := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, MonoidHom.mem_ker, MonoidHom.comp_apply,
      ← orbitStratum_stabilizer I S J hIJ q hq]
    rfl
  rw [hstab, ← realizationField_def]
  exact realizationField_eq_of_isSignedRealization (hρ.reduction hIJ) hρJ

/-- Paper: Complete Lemma III.2.5.3.3, (III.2.5.3.4), p. 272. The algebra of the generic signed orbit scheme is
∏_{J∣I} F_{J,S}, with F_{J,S} the point field of the reduction of ρ_{I,S} to level J (a
realization at level J by `IsSignedRealization.reduction`). -/
theorem IsSignedRealization.orbitFunctionAlgebra_equiv [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    Nonempty (orbitFunctionAlgebra I S ρ ≃ₐ[H]
      ((J : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val}) →
        realizationField ((signedResidueReduction S I J.val J.property).comp ρ))) := by
  have hsurj := hρ.surjective
  have hex : ∀ J : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val},
      ∃ q : SignedOrbits I S, orbitAnnihilator I S q = J.val.val := fun J ↦ by
    obtain ⟨x, hx⟩ := orbit_exists_ann I J.val J.property
    exact ⟨SignedOrbits.mk I S (x, 1), hx⟩
  choose rep hrep using hex
  have hstab : ∀ J σ, orbitGaloisAction I S ρ σ (rep J) = rep J ↔
      σ ∈ ((signedResidueReduction S I J.val J.property).comp ρ).ker := fun J σ ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, orbitGaloisAction_apply]
    exact orbitStratum_stabilizer I S J.val J.property (rep J) (hrep J) (ρ σ)
  have hmem : ∀ (f : orbitFunctionAlgebra I S ρ) J, (f : SignedOrbits I S → Ω) (rep J) ∈
      realizationField ((signedResidueReduction S I J.val J.property).comp ρ) := by
    intro f J
    rw [realizationField_def, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    rw [← (mem_orbitFunctionAlgebra_iff I S ρ _).mp f.2 σ, (hstab J σ).mpr hσ]
  let Φ : orbitFunctionAlgebra I S ρ →ₐ[H] ((J : {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val}) →
      realizationField ((signedResidueReduction S I J.val J.property).comp ρ)) :=
    { toFun := fun f J ↦ ⟨(f : SignedOrbits I S → Ω) (rep J), hmem f J⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  refine ⟨AlgEquiv.ofBijective Φ ⟨fun f f' h ↦ ?_, fun y ↦ ?_⟩⟩
  · exact Subtype.ext (orbitFunction_ext hsurj rep hrep f.2 f'.2 fun J ↦
      congrArg Subtype.val (congrFun h J))
  · obtain ⟨f, hf, hfY⟩ := exists_orbitFunction hsurj rep hrep (fun J ↦ (y J : Ω)) fun J σ h ↦ by
      exact (IntermediateField.mem_fixedField_iff _ _).mp (y J).2 σ ((hstab J σ).mp h)
    exact ⟨⟨f, hf⟩, funext fun J ↦ Subtype.ext (hfY J)⟩

/-- Paper: Complete Lemma III.2.5.3.3, p. 272. The field of all geometric points of 𝒮_{I,S} is F_{I,S}: the
kernel of the Galois action on 𝒮_{I,S} has the same fixed field as ker ρ_{I,S}. -/
theorem IsSignedRealization.orbitKernel_fixedField [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    IntermediateField.fixedField (orbitGaloisAction I S ρ).ker = realizationField ρ := by
  have hker : (orbitGaloisAction I S ρ).ker = ρ.ker := by
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, orbitGaloisAction_apply,
      ← map_one (signedOrbitAction I S), (signedOrbitAction_injective I S).eq_iff]
  rw [hker, realizationField_def]

end OrbitFields

section LevelNine

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

section RationalHelpers

private def ratRealPlace : AllReal :=
  ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩

private theorem allReal_eq (τ τ' : AllReal) : τ = τ' :=
  Subtype.ext (Subtype.ext (Subsingleton.elim _ _))

private theorem signTypeUnits_cases (u : SignTypeˣ) : u = 1 ∨ u = -1 := by
  revert u; decide

private theorem ratUnits_cases (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  rcases Int.units_eq_one_or (Units.map Rat.ringOfIntegersEquiv.toMonoidHom e) with h | h
  · left
    refine Units.ext (Rat.ringOfIntegersEquiv.injective ?_)
    simpa using congrArg Units.val h
  · right
    refine Units.ext (Rat.ringOfIntegersEquiv.injective ?_)
    simpa using congrArg Units.val h

private theorem unitSignHom_neg_one_rat : unitSignHom AllReal (-1 : (𝓞 ℚ)ˣ) = -1 := by
  funext τ
  apply Units.ext
  simp [unitSignHom, modulusSigns]

private theorem ratDvd_iff (a b : 𝓞 ℚ) :
    a ∣ b ↔ Rat.ringOfIntegersEquiv a ∣ Rat.ringOfIntegersEquiv b :=
  (map_dvd_iff Rat.ringOfIntegersEquiv).symm

private theorem ratCyclotomic_ncard_primesOver_iff (m p : ℕ) [NeZero m] [Fact p.Prime]
    (hm : ¬ p ∣ m) (ζ : AlgebraicClosure ℚ)
    (hζ : IsPrimitiveRoot ζ m) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (IntermediateField.adjoin ℚ {ζ}))).ncard =
      Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) ↔ (p : ZMod m) = 1 := by
  set K := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {m} ℚ K
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have hp : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp Fact.out)
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hm,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hm, one_mul,
    IsGalois.card_aut_eq_finrank] at h
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [← orderOf_eq_one_iff]
  constructor
  · intro hc
    rw [hc] at h
    exact (Nat.mul_eq_left hpos.ne').mp h
  · intro ho
    rw [ho, mul_one] at h
    exact h

private theorem algebraMap_int_ratInt :
    algebraMap ℤ (𝓞 ℚ) = (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) :=
  Subsingleton.elim _ _

private theorem under_int_eq (I : Ideal (𝓞 ℚ)) : I.under ℤ = I.map Rat.ringOfIntegersEquiv := by
  rw [Ideal.under, algebraMap_int_ratInt]
  exact Ideal.comap_symm _

private theorem under_int_injective {I J : Ideal (𝓞 ℚ)} (h : I.under ℤ = J.under ℤ) : I = J := by
  rw [under_int_eq, under_int_eq] at h
  have := congrArg (Ideal.comap Rat.ringOfIntegersEquiv) h
  rwa [Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective,
    Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective] at this

private theorem under_int_span_natCast (p : ℕ) :
    (Ideal.span {(p : 𝓞 ℚ)}).under ℤ = Ideal.span {(p : ℤ)} := by
  rw [under_int_eq, Ideal.map_span, Set.image_singleton, map_natCast]

private theorem primesOver_ratInt {K : Type*} [Field K] [NumberField K] (v : Ideal (𝓞 ℚ)) (p : ℕ)
    (hv : v = Ideal.span {(p : 𝓞 ℚ)}) :
    v.primesOver (𝓞 K) = (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  ext Q
  simp only [Ideal.primesOver, Set.mem_ofPred_eq, Ideal.liesOver_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← under_int_span_natCast p, ← hv]
  constructor
  · intro h
    rw [h, Ideal.under_under]
  · intro h
    exact under_int_injective (h.trans (Ideal.under_under (A := ℤ) (B := 𝓞 ℚ) Q).symm)

private theorem exists_prime_gen (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  have hP : v.asIdeal.map Rat.ringOfIntegersEquiv = v.asIdeal.under ℤ := (under_int_eq _).symm
  have hprime : (v.asIdeal.map Rat.ringOfIntegersEquiv).IsPrime := hP ▸ inferInstance
  have hne : v.asIdeal.map Rat.ringOfIntegersEquiv ≠ ⊥ := fun h ↦ v.ne_bot (by
    have := congrArg (Ideal.comap Rat.ringOfIntegersEquiv) h
    rwa [Ideal.comap_map_of_bijective _ Rat.ringOfIntegersEquiv.bijective,
      Ideal.comap_bot_of_injective _ Rat.ringOfIntegersEquiv.injective] at this)
  obtain ⟨g, hg⟩ :=
    (IsPrincipalIdealRing.principal (v.asIdeal.map Rat.ringOfIntegersEquiv)).principal
  rw [Ideal.submodule_span_eq] at hg
  have hg0 : g ≠ 0 := fun h0 ↦ hne (by rw [hg, h0, Ideal.span_singleton_eq_bot])
  refine ⟨g.natAbs,
    Int.prime_iff_natAbs_prime.mp ((Ideal.span_singleton_prime hg0).mp (hg ▸ hprime)), ?_⟩
  apply under_int_injective
  rw [under_int_span_natCast, ← hP, hg, Int.span_natAbs]

private theorem rayGen_iff (p m : ℕ) (hp : 0 < p) (v J : Ideal (𝓞 ℚ))
    (hv : v = Ideal.span {(p : 𝓞 ℚ)})
    (hJ : J = Ideal.span {(m : 𝓞 ℚ)}) :
    (∃ a : 𝓞 ℚ, Ideal.span {a} = v ∧ a - 1 ∈ J ∧
        ∀ τ ∈ AllReal, 0 < InfinitePlace.embedding_of_isReal τ.property a) ↔
      (p : ZMod m) = 1 := by
  have hpos : ∀ (τ : RealPlaces) (a : 𝓞 ℚ),
      0 < InfinitePlace.embedding_of_isReal τ.property a ↔ 0 < Rat.ringOfIntegersEquiv a := by
    intro τ a
    have hc : ((a : ℚ)) = ((Rat.ringOfIntegersEquiv a : ℤ) : ℚ) := by
      rw [Rat.ringOfIntegersEquiv_apply_coe]
    rw [eq_ratCast, hc, Rat.cast_intCast, Int.cast_pos]
  have hmod : ∀ a : 𝓞 ℚ, a - 1 ∈ J ↔ (m : ℤ) ∣ Rat.ringOfIntegersEquiv a - 1 := by
    intro a
    rw [hJ, Ideal.mem_span_singleton, ratDvd_iff, map_sub, map_one, map_natCast]
  have hzmod : (p : ZMod m) = 1 ↔ (m : ℤ) ∣ (p : ℤ) - 1 := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one, Int.cast_natCast, eq_comm]
  rw [hzmod]
  constructor
  · rintro ⟨a, ha, ha1, hapos⟩
    have hτ := (hpos _ a).mp (hapos
      ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ (Set.mem_univ _))
    rw [hv, Ideal.span_singleton_eq_span_singleton] at ha
    have hassoc := ha.map Rat.ringOfIntegersEquiv
    rw [map_natCast, Int.associated_iff_natAbs, Int.natAbs_natCast] at hassoc
    have hea : Rat.ringOfIntegersEquiv a = p := by
      rw [← hassoc]; exact (Int.natAbs_of_nonneg hτ.le).symm
    rw [← hea]
    exact (hmod a).mp ha1
  · intro h
    refine ⟨p, hv.symm, (hmod _).mpr (by rwa [map_natCast]), fun τ _ ↦ (hpos τ _).mpr ?_⟩
    rw [map_natCast]
    exact_mod_cast hp


private theorem isSignedRayField_adjoin_primitive (m : ℕ) [NeZero m] (J : (Ideal (𝓞 ℚ))⁰)
    (hJ : J.val = Ideal.span {(m : 𝓞 ℚ)}) {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ m) :
    IsSignedRayField J AllReal (IntermediateField.adjoin ℚ {ζ}) := by
  have : IsCyclotomicExtension {m} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ _
  have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  refine ⟨inferInstance, IsCyclotomicExtension.isAbelianGalois {m} ℚ _, fun v hv ↦ ?_⟩
  obtain ⟨p, hp, hvp⟩ := exists_prime_gen v
  have : Fact p.Prime := ⟨hp⟩
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, hk⟩
    refine hv (Ideal.dvd_iff_le.mpr ?_)
    rw [hJ, hvp, Ideal.span_singleton_le_span_singleton]
    exact ⟨(k : 𝓞 ℚ), by rw [hk, Nat.cast_mul]⟩
  rw [primesOver_ratInt _ p hvp, ratCyclotomic_ncard_primesOver_iff m p hpm ζ hζ,
    rayGen_iff p m hp.pos _ _ hvp hJ]


end RationalHelpers

/-- Paper: Complete Example III.2.5.3.4, p. 272. Over ℚ with I = (9) and the real place, the unit −1 sends
(x, s) to (−x, −s), so each orbit [(x, s)] has the unique representative (s x, +1); there are
nine orbits. -/
theorem levelNine_orbit_rep (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(9 : 𝓞 ℚ)}) :
    (∀ q : SignedOrbits I AllReal, ∃! x : 𝓞 ℚ ⧸ I.val, SignedOrbits.mk I AllReal (x, 1) = q) ∧
      Nat.card (SignedOrbits I AllReal) = 9 := by
  have hrep : ∀ x y, SignedOrbits.mk I AllReal (x, 1) = SignedOrbits.mk I AllReal (y, 1) →
      x = y := by
    intro x y h
    obtain ⟨e, he⟩ := (SignedOrbits.mk_eq_mk_iff I AllReal _ _).mp h
    rcases ratUnits_cases e with rfl | rfl
    · simpa using congrArg Prod.fst he
    · exfalso
      have := congrFun (congrArg Prod.snd he) ratRealPlace
      rw [signedUnitHom_snd, unitSignHom_neg_one_rat] at this
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply, mul_one] at this
      exact absurd this (by decide)
  have hex : ∀ q, ∃ x, SignedOrbits.mk I AllReal (x, 1) = q := by
    intro q
    obtain ⟨⟨x, s⟩, rfl⟩ := SignedOrbits.mk_surjective I AllReal q
    rcases signTypeUnits_cases (s ratRealPlace) with h | h
    · have hs : s = 1 := funext fun τ ↦ allReal_eq τ ratRealPlace ▸ h
      exact ⟨x, by rw [hs]⟩
    · have hs : s = -1 := funext fun τ ↦ allReal_eq τ ratRealPlace ▸ h
      refine ⟨-x, (SignedOrbits.mk_eq_mk_iff I AllReal _ _).mpr ⟨-1, ?_⟩⟩
      rw [signedUnitHom_snd, unitSignHom_neg_one_rat, hs]
      simp [signedUnitHom]
  refine ⟨fun q ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hex q
    exact ⟨x, hx, fun y hy ↦ hrep y x (hy.trans hx.symm)⟩
  · rw [← Nat.card_eq_of_bijective _ ⟨fun x y h ↦ hrep x y h, hex⟩, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply, hI, ← Nat.cast_ofNat, Ideal.absNorm_span_natCast,
      RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- Paper: Complete Example III.2.5.3.4, p. 272. Over ℚ with I = (9): the residue 0 has annihilator (1), the
residues 3 and 6 have annihilator (3), and the six units have annihilator (9). -/
theorem levelNine_annihilators (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = Ideal.span {(9 : 𝓞 ℚ)}) :
    residueAnnihilator I 0 = ⊤ ∧
      residueAnnihilator I (Ideal.Quotient.mk I.val 3) = Ideal.span {(3 : 𝓞 ℚ)} ∧
      residueAnnihilator I (Ideal.Quotient.mk I.val 6) = Ideal.span {(3 : 𝓞 ℚ)} ∧
      ∀ x : 𝓞 ℚ ⧸ I.val, IsUnit x → residueAnnihilator I x = Ideal.span {(9 : 𝓞 ℚ)} := by
  refine ⟨eq_top_iff.mpr fun a _ ↦ by rw [mem_residueAnnihilator_iff, mul_zero], ?_, ?_, ?_⟩
  · ext a
    rw [mem_residueAnnihilator_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hI,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, ratDvd_iff, ratDvd_iff, map_mul]
    simp only [map_ofNat]
    omega
  · ext a
    rw [mem_residueAnnihilator_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hI,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, ratDvd_iff, ratDvd_iff, map_mul]
    simp only [map_ofNat]
    omega
  · intro x hx
    rw [← hI]
    exact (isPrimitiveResidue_iff_residueAnnihilator_eq I x).mp
      ((isPrimitiveResidue_iff I x).mpr hx)

/-- Paper: Complete Example III.2.5.3.4, p. 272. The three factors of (III.2.5.3.4) at level nine with the real
place are ℚ, ℚ(ζ₃) and ℚ(ζ₉): these fields have the split-prime characterization of the
signed ray class fields of moduli (1), (3) and (9) with the real place. -/
theorem levelNine_fields (J₁ J₃ J₉ : (Ideal (𝓞 ℚ))⁰) (h₁ : J₁.val = ⊤)
    (h₃ : J₃.val = Ideal.span {(3 : 𝓞 ℚ)}) (h₉ : J₉.val = Ideal.span {(9 : 𝓞 ℚ)}) :
    ∃ ζ₃ ζ₉ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ₃ 3 ∧ IsPrimitiveRoot ζ₉ 9 ∧
      IsSignedRayField J₁ AllReal (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ∧
      IsSignedRayField J₃ AllReal (IntermediateField.adjoin ℚ {ζ₃}) ∧
      IsSignedRayField J₉ AllReal (IntermediateField.adjoin ℚ {ζ₉}) := by
  obtain ⟨ζ₃, hζ₃⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 3
  obtain ⟨ζ₉, hζ₉⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 9
  refine ⟨ζ₃, ζ₉, hζ₃, hζ₉, ?_, isSignedRayField_adjoin_primitive 3 J₃ (by rw [h₃, Nat.cast_ofNat])
    hζ₃, isSignedRayField_adjoin_primitive 9 J₉ (by rw [h₉, Nat.cast_ofNat]) hζ₉⟩
  have h1 := isSignedRayField_adjoin_primitive 1 J₁
    (by rw [h₁, Nat.cast_one, Ideal.span_singleton_one])
    (IsPrimitiveRoot.one (M := AlgebraicClosure ℚ))
  rwa [IntermediateField.adjoin_simple_eq_bot_iff.mpr (one_mem _)] at h1

end LevelNine

section Witnesses

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

/-- Paper: Complete Definition III.2.5.3.1 and Lemma III.2.5.3.3, pp. 271, 272. Non-constant witness for the equivariant
function algebra `orbitFunctionAlgebra`: over ℚ with I = (3) and the real place, `[(1, ε_∞)]`
moves `[(1, 1)]` to `[(2, 1)]` within the primitive stratum, and `orbitFunctionAlgebra`
contains a non-constant, non-scalar function. -/
theorem orbitFunctionAlgebraWitness :
    ∃ (g : Ground ℚ ℚ) (I : (Ideal (𝓞 ℚ))⁰)
      (ρ : Gal(AlgebraicClosure ℚ/ℚ) →* SignedResidueClass I AllReal)
      (τ : AllReal) (f : SignedOrbits I AllReal → AlgebraicClosure ℚ),
      I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      IsSignedRealization I AllReal g ρ ∧
      let q₁ := SignedOrbits.mk I AllReal (1, 1)
      let q₂ := SignedOrbits.mk I AllReal (Ideal.Quotient.mk I.val 2, 1)
      orbitAnnihilator I AllReal q₁ = I.val ∧
      signedOrbitAction I AllReal (QuotientGroup.mk (1, singleSign AllReal τ)) q₁ = q₂ ∧
      q₁ ≠ q₂ ∧
      f ∈ orbitFunctionAlgebra I AllReal ρ ∧
      f q₁ ≠ f q₂ ∧
      f q₁ ∉ Set.range (algebraMap ℚ (AlgebraicClosure ℚ)) := by
  obtain ⟨g, -⟩ := rationalExample
  have h3 : Ideal.span {(3 : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ := mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h
    have := congrArg Rat.ringOfIntegersEquiv h
    rw [map_ofNat, map_zero] at this
    exact absurd this (by decide))
  let I : (Ideal (𝓞 ℚ))⁰ := ⟨_, h3⟩
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := AlgebraicClosure ℚ) I AllReal g
  let τ : AllReal := ratRealPlace
  let q₁ := SignedOrbits.mk I AllReal (1, 1)
  let q₂ := SignedOrbits.mk I AllReal (Ideal.Quotient.mk I.val 2, 1)
  have hann : orbitAnnihilator I AllReal q₁ = I.val :=
    (isPrimitiveResidue_iff_residueAnnihilator_eq I 1).mp
      ((isPrimitiveResidue_iff I 1).mpr isUnit_one)
  have hε : singleSign AllReal τ = -1 := by
    funext τ'
    rw [allReal_eq τ' τ, singleSign_self]
    rfl
  have hmk : ∀ a b : 𝓞 ℚ, Ideal.Quotient.mk I.val a = Ideal.Quotient.mk I.val b ↔
      (3 : ℤ) ∣ Rat.ringOfIntegersEquiv a - Rat.ringOfIntegersEquiv b := by
    intro a b
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ratDvd_iff, map_sub, map_ofNat]
  have hact : signedOrbitAction I AllReal (QuotientGroup.mk (1, singleSign AllReal τ)) q₁ = q₂ := by
    rw [signedOrbitAction_mk, SignedOrbits.mk_eq_mk_iff]
    refine ⟨-1, Prod.ext ?_ ?_⟩
    · show Ideal.Quotient.mk I.val ((-1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) * ((1 : (𝓞 ℚ ⧸ I.val)ˣ) * 1) =
        Ideal.Quotient.mk I.val 2
      rw [Units.val_one, mul_one, mul_one, Units.val_neg, Units.val_one, hmk]
      simp only [map_neg, map_one, map_ofNat]
      decide
    · rw [signedUnitHom_snd, unitSignHom_neg_one_rat, hε]
      simp
  have hne : q₁ ≠ q₂ := by
    intro h
    obtain ⟨e, he⟩ := (SignedOrbits.mk_eq_mk_iff I AllReal _ _).mp h
    rcases ratUnits_cases e with rfl | rfl
    · have h1 := congrArg Prod.fst he
      simp only [map_one, Prod.fst_one, Units.val_one, mul_one] at h1
      rw [← map_one (Ideal.Quotient.mk I.val), hmk] at h1
      simp only [map_one, map_ofNat] at h1
      exact absurd h1 (by decide)
    · have := congrFun (congrArg Prod.snd he) ratRealPlace
      rw [signedUnitHom_snd, unitSignHom_neg_one_rat] at this
      simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply, mul_one] at this
      exact absurd this (by decide)
  have hsurj := hρ.surjective
  obtain ⟨σε, hσε⟩ := hsurj (QuotientGroup.mk (1, singleSign AllReal τ))
  have hσε_ker : σε ∉ ρ.ker := fun h ↦ hne (by
    rw [MonoidHom.mem_ker, hσε] at h
    rw [← hact, h, map_one, Equiv.Perm.one_apply])
  have hcl : IsClosed (ρ.ker : Set Gal(AlgebraicClosure ℚ/ℚ)) := by
    let _ : TopologicalSpace (SignedResidueClass I AllReal) := ⊥
    have _ : DiscreteTopology (SignedResidueClass I AllReal) := ⟨rfl⟩
    have hc : Continuous ρ := hρ.1
    rw [MonoidHom.coe_ker]
    exact (isClosed_discrete {1}).preimage hc
  obtain ⟨y, hyL, hσy⟩ : ∃ y ∈ realizationField ρ, σε y ≠ y := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hσε_ker
    have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨ρ.ker, hcl⟩ : ClosedSubgroup _)
    change σε ∈ (⟨ρ.ker, hcl⟩ : ClosedSubgroup _).toSubgroup
    rw [← hfix]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hcon
  have hex : ∀ J : {J : (Ideal (𝓞 ℚ))⁰ // I.val ≤ J.val},
      ∃ q : SignedOrbits I AllReal, orbitAnnihilator I AllReal q = J.val.val := fun J ↦ by
    obtain ⟨x, hx⟩ := orbit_exists_ann I J.val J.property
    exact ⟨SignedOrbits.mk I AllReal (x, 1), hx⟩
  choose rep₀ hrep₀ using hex
  classical
  let rep : {J : (Ideal (𝓞 ℚ))⁰ // I.val ≤ J.val} → SignedOrbits I AllReal :=
    fun J ↦ if J.val.val = I.val then q₁ else rep₀ J
  have hrep : ∀ J, orbitAnnihilator I AllReal (rep J) = J.val.val := fun J ↦ by
    by_cases h : J.val.val = I.val
    · simp only [rep, h, ↓reduceIte]
      exact hann
    · simp only [rep, h, ↓reduceIte]
      exact hrep₀ J
  let Y : {J : (Ideal (𝓞 ℚ))⁰ // I.val ≤ J.val} → AlgebraicClosure ℚ :=
    fun J ↦ if J.val.val = I.val then y else 0
  have hY : ∀ J σ, orbitGaloisAction I AllReal ρ σ (rep J) = rep J → σ (Y J) = Y J := by
    intro J σ h
    by_cases hJ : J.val.val = I.val
    · simp only [rep, Y, hJ, ↓reduceIte] at h ⊢
      rw [orbitGaloisAction_apply] at h
      have h1 : ρ σ = 1 := eq_one_of_signedOrbitAction_fix I AllReal h
      exact (IntermediateField.mem_fixedField_iff _ _).mp hyL σ (MonoidHom.mem_ker.mpr h1)
    · simp only [Y, hJ, ↓reduceIte, map_zero]
  obtain ⟨f, hf, hfrep⟩ := exists_orbitFunction hsurj rep hrep Y hY
  have hf1 : f q₁ = y := by
    have := hfrep ⟨I, le_rfl⟩
    simpa only [rep, Y, ↓reduceIte] using this
  have hf2 : f q₂ = σε y := by
    rw [← hact, ← hσε, ← orbitGaloisAction_apply,
      (mem_orbitFunctionAlgebra_iff I AllReal ρ f).mp hf, hf1]
  refine ⟨g, I, ρ, τ, f, rfl, hρ, ?_⟩
  refine ⟨hann, hact, hne, hf, ?_, ?_⟩
  · rw [hf1, hf2]
    exact fun h ↦ hσy h.symm
  · rintro ⟨r, hr⟩
    rw [hf1] at hr
    exact hσy (by rw [← hr, AlgEquiv.commutes])

end Witnesses

end Masullo.ADIII
