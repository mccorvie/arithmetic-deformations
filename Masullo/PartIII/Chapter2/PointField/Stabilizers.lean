module

public import Masullo.PartIII.Chapter2.PrimePowerDivision
public import Mathlib.Basic.Sign.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import Masullo.PartIII.Chapter2.PointField.Stabilizers_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §§4.1–4.2, pp. 17–18. Signed residues, the ray field in a fixed
closure, and the two fixed-field calculations used in the point-field theorem. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

section Modulus

variable {F : Type*} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

local notation "Res" => 𝓞 F ⧸ I.val
local notation "Signs" => S → SignTypeˣ

/-- Paper: Complete Definition III.2.2.1.1, p. 257. At each selected real embedding take the
sign of the same nonzero field element. The units of SignType are ±1. -/
@[expose] def modulusSigns : Fˣ →* Signs :=
  MonoidHom.pi fun τ ↦ Units.map (signHom.toMonoidHom.comp (InfinitePlace.embedding_of_isReal τ.val.property).toMonoidHom)

/-- Paper: Complete Definition III.2.2.1.1, p. 257. The image of this single homomorphism is
E_{I,S}. Its two coordinates use the same global unit. -/
@[expose] def signedUnitHom : (𝓞 F)ˣ →* Resˣ × Signs :=
  (Units.map (Ideal.Quotient.mk I.val).toMonoidHom).prod
    ((modulusSigns S).comp (Units.map (algebraMap (𝓞 F) F).toMonoidHom))

/-- Paper: Complete Definition III.2.2.1.1, p. 257. The signed residue class group C_{I,S}
is the quotient of the product by the diagonal unit image in (4.1.1). -/
@[expose] def SignedResidueClass := (Resˣ × Signs) ⧸ (signedUnitHom I S).range

noncomputable instance instCommGroupSignedResidueClass : CommGroup (SignedResidueClass I S) :=
  inferInstanceAs (CommGroup ((Resˣ × Signs) ⧸ (signedUnitHom I S).range))

/-- Paper: Complete Definition III.2.2.1.1, p. 257. Two representatives define the same class
precisely when a single global unit multiplies the first into the second. -/
theorem signedResidueClass_eq_iff (x y : Resˣ × Signs) :
    (QuotientGroup.mk x : SignedResidueClass I S) = QuotientGroup.mk y ↔
      ∃ e : (𝓞 F)ˣ, signedUnitHom I S e * x = y := by
  refine Iff.trans
    (QuotientGroup.mk'_eq_mk' (N := (signedUnitHom I S).range) (x := x) (y := y)) ?_
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, he⟩
    exact ⟨e, (mul_comm _ _).trans he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, ⟨e, rfl⟩, (mul_comm _ _).trans he⟩

/-- Paper: Complete Definition III.2.2.1.1, p. 257. At finite modulus (1) the residue unit
group is a singleton, for any choice of infinite part. -/
theorem unitIdeal_residue_card (F : Type*) [Field F] [NumberField F] :
    Nat.card (𝓞 F ⧸ (1 : Ideal (𝓞 F)))ˣ = 1 := by
  have : Subsingleton (𝓞 F ⧸ (1 : Ideal (𝓞 F))) :=
    Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  exact Nat.card_unique

/-- Paper: Complete Definition III.2.2.1.1, p. 257. Interface for the ray class field in a fixed
closure. Among finite abelian extensions, its completely split primes away
from I are exactly the ray-principal primes. Complete splitting is counted
in the full ring of integers. This is the split-prime characterization used
in §7. -/
@[expose] def IsSignedRayField {Ω : Type*} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (K : IntermediateField F Ω) : Prop :=
  FiniteDimensional F K ∧ IsAbelianGalois F K ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ I.val →
      ((v.asIdeal.primesOver (𝓞 K)).ncard = Module.finrank F K ↔
        ∃ a : 𝓞 F, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ I.val ∧ ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a)

/-- Paper: Complete Definition III.2.2.1.2, p. 257. A primitive residue generates the full
residue module, including when the residue ring is the zero ring. -/
def IsPrimitiveResidue (x : Res) : Prop := Submodule.span (𝓞 F) {x} = ⊤

/-- Paper: Complete Definition III.2.2.1.2, p. 257. The generators of A/I are precisely its
units, including at I = (1). -/
theorem isPrimitiveResidue_iff (x : Res) : IsPrimitiveResidue I x ↔ IsUnit x := by
  rw [IsPrimitiveResidue, Submodule.span_singleton_eq_top_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 1
    rw [Algebra.smul_def] at ha
    exact IsUnit.of_mul_eq_one_right _ ha
  · intro hx y
    obtain ⟨z, hz⟩ := hx.exists_left_inv
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y * z)
    refine ⟨a, ?_⟩
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ha, mul_assoc, hz, mul_one]

/-- Paper: Complete Definition III.2.2.1.2, p. 257. The orbit relation on all signed residues
uses diagonal multiplication. This includes the imprimitive strata. -/
def signedOrbitRel : Setoid (Res × Signs) :=
  letI := MulAction.compHom Res ((MonoidHom.fst _ _).comp (signedUnitHom I S))
  letI := MulAction.compHom (S → SignTypeˣ) ((MonoidHom.snd _ _).comp (signedUnitHom I S))
  MulAction.orbitRel (𝓞 F)ˣ (Res × Signs)

/-- Paper: Complete Definition III.2.2.1.2, p. 257. A single unit acts on both coordinates of
a representative of the coarse orbit. -/
theorem signedOrbitRel_iff (x y : Res × Signs) :
    (signedOrbitRel I S).r x y ↔ ∃ e : (𝓞 F)ˣ,
      ((signedUnitHom I S e).1.val * x.1, (signedUnitHom I S e).2 * x.2) = y := by
  let := MulAction.compHom Res ((MonoidHom.fst _ _).comp (signedUnitHom I S))
  let := MulAction.compHom Signs ((MonoidHom.snd _ _).comp (signedUnitHom I S))
  refine Iff.trans (Setoid.comm' (s := signedOrbitRel I S)) ?_
  exact MulAction.mem_orbit_iff

/-- Paper: Complete Definition III.2.2.1.2, p. 257. The signed residue classes identify with
the primitive stratum of the orbit set, by forgetting that a residue is a unit. -/
theorem signedResidueClass_primitive :
    let prim := {q : Quotient (signedOrbitRel I S) //
      ∃ (x : Res) (t : Signs), IsPrimitiveResidue I x ∧ Quotient.mk _ (x, t) = q}
    ∃ e : SignedResidueClass I S ≃ prim, ∀ (a : Resˣ) (t : Signs),
      (e (QuotientGroup.mk (a, t))).val = Quotient.mk _ (a.val, t) := by
  let prim := {q : Quotient (signedOrbitRel I S) //
    ∃ (x : Res) (t : Signs), IsPrimitiveResidue I x ∧ Quotient.mk _ (x, t) = q}
  let repr : Resˣ × Signs → prim := fun x ↦
    ⟨Quotient.mk _ (x.1.val, x.2), x.1.val, x.2,
      (isPrimitiveResidue_iff I _).mpr x.1.isUnit, rfl⟩
  have respects : ∀ x y, (QuotientGroup.mk x : SignedResidueClass I S) = QuotientGroup.mk y ↔
      repr x = repr y := by
    intro x y
    rw [signedResidueClass_eq_iff, Subtype.ext_iff, Quotient.eq, signedOrbitRel_iff]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, congrArg (fun z : Resˣ × Signs ↦ (z.1.val, z.2)) he⟩
    · rintro ⟨e, he⟩
      have hs := congrArg Prod.snd he
      exact ⟨e, Prod.ext (Units.ext (congrArg Prod.fst he)) hs⟩
  let f : SignedResidueClass I S → prim := Quotient.lift repr
    (fun x y h ↦ (respects x y).mp (Quotient.sound h))
  have hf : Function.Bijective f := by
    constructor
    · intro q q'
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q'
      exact (respects x y).mpr
    · rintro ⟨q, x, t, hx, hq⟩
      obtain ⟨a, rfl⟩ := (isPrimitiveResidue_iff I x).mp hx
      exact ⟨QuotientGroup.mk (a, t), Subtype.ext hq⟩
  exact ⟨Equiv.ofBijective f hf, fun _ _ ↦ rfl⟩

/-- Paper: Complete Definition III.2.2.1.2, p. 257. For an action on an affine algebra the
coarse orbit scheme is the spectrum of its subalgebra of invariant functions. -/
@[expose] def affineCoarseOrbit (B C G : Type*) [CommRing B] [CommRing C] [Algebra B C]
    [Group G] [MulSemiringAction G C] [SMulCommClass G B C] : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (FixedPoints.subalgebra B C G))

section

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "RealPart" => (Set.univ : Set RealPlaces)
local notation "threeIdeal" => Ideal.span {(3 : 𝓞 ℚ)}

private theorem rat_integer_embedding (τ : RealPlaces) (a : 𝓞 ℚ) :
    InfinitePlace.embedding_of_isReal τ.property a = (Rat.ringOfIntegersEquiv a : ℝ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, ← Rat.ringOfIntegersEquiv_apply_coe, map_intCast]

private theorem rat_three_congr (a : 𝓞 ℚ) :
    a - 1 ∈ threeIdeal ↔ (Rat.ringOfIntegersEquiv a : ZMod 3) = 1 := by
  rw [Ideal.mem_span_singleton, ← map_dvd_iff Rat.ringOfIntegersEquiv, map_sub, map_one, map_ofNat]
  simpa only [Nat.cast_ofNat, Int.cast_one, eq_comm] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (Rat.ringOfIntegersEquiv a) 3).symm

private theorem rat_three_principal_iff (p : ℕ) (hp : 0 < p) :
    (∃ a : 𝓞 ℚ, Ideal.span {a} = Ideal.span {(p : 𝓞 ℚ)} ∧ a - 1 ∈ threeIdeal ∧
      ∀ τ ∈ RealPart, 0 < InfinitePlace.embedding_of_isReal τ.property a) ↔ (p : ZMod 3) = 1 := by
  let real : RealPlaces := ⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩
  constructor
  · rintro ⟨a, ha, hcongr, hpos⟩
    have hz := hpos real (Set.mem_univ real)
    rw [rat_integer_embedding] at hz
    have hz' : 0 ≤ Rat.ringOfIntegersEquiv a := le_of_lt (Int.cast_pos.mp hz)
    have habs : (Rat.ringOfIntegersEquiv a).natAbs = p := by
      have h := Int.associated_iff_natAbs.mp
        ((Ideal.span_singleton_eq_span_singleton.mp ha).map Rat.ringOfIntegersEquiv.toMonoidHom)
      change (Rat.ringOfIntegersEquiv a).natAbs =
        (Rat.ringOfIntegersEquiv (p : 𝓞 ℚ)).natAbs at h
      rwa [map_natCast, Int.natAbs_natCast] at h
    have he : Rat.ringOfIntegersEquiv a = (p : ℤ) := by
      rw [← habs, Int.natAbs_of_nonneg hz']
    simpa only [he, Int.cast_natCast] using (rat_three_congr a).mp hcongr
  · intro h
    refine ⟨p, rfl, (rat_three_congr _).mpr ?_, fun τ _ ↦ ?_⟩
    · simpa only [map_natCast, Int.cast_natCast] using h
    · rw [rat_integer_embedding, map_natCast, Int.cast_natCast]
      exact Nat.cast_pos.mpr hp

private theorem cyclotomic_three_split_iff (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (p : ℕ) [Fact (Nat.Prime p)] (hp : ¬ p ∣ 3) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K ↔ (p : ZMod 3) = 1 := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hp
  have hd := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hp
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [he, hd, one_mul, IsGalois.card_aut_eq_finrank] at hcount
  refine ⟨fun h ↦ orderOf_eq_one_iff.mp ?_, fun h ↦ ?_⟩
  · have hpos : 0 < ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
      rw [h]
      exact Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (hcount.trans (h.symm.trans (mul_one _).symm))
  · rwa [h, orderOf_one, mul_one] at hcount

private theorem cyclotomic_three_isSignedRayField {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosure ℚ Ω] (I : (Ideal (𝓞 ℚ))⁰) (hI : I.val = threeIdeal)
    (K : IntermediateField ℚ Ω) [hK : @IsCyclotomicExtension {3} ℚ K _ _ K.algebra'] :
    IsSignedRayField I RealPart K := by
  let : Algebra ℚ K := K.algebra'
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  have hAb : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {3} ℚ K
  have hfin : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {3} ℚ K
  refine ⟨hfin, hAb, fun v hvI ↦ ?_⟩
  let f := algebraMap ℤ (𝓞 ℚ)
  have hf : f = Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
  have hsurj : Function.Surjective f := hf ▸ Rat.ringOfIntegersEquiv.symm.surjective
  let J := v.asIdeal.comap f
  have hmap : J.map f = v.asIdeal := Ideal.map_comap_of_surjective f hsurj v.asIdeal
  have hJ : J.IsPrime := Ideal.IsPrime.comap f
  have hne : J ≠ ⊥ := by
    intro h
    exact v.ne_bot (by rw [← hmap, h, Ideal.map_bot])
  obtain ⟨p, hp, hpJ⟩ := (Ideal.isPrime_int_iff.mp hJ).resolve_left hne
  have hv : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    rw [← hmap, hpJ, Ideal.map_span, Set.image_singleton, map_natCast]
  have hn : ¬ p ∣ 3 := by
    intro h
    apply hvI
    rw [hI, hv, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
    exact Nat.castRingHom (𝓞 ℚ) |>.map_dvd h
  have hprimes : J.primesOver (𝓞 K) = v.asIdeal.primesOver (𝓞 K) := by
    ext P
    refine and_congr_right fun _ ↦ ?_
    rw [Ideal.liesOver_iff, Ideal.liesOver_iff]
    change J = P.comap (algebraMap ℤ (𝓞 K)) ↔
      v.asIdeal = P.comap (algebraMap (𝓞 ℚ) (𝓞 K))
    rw [IsScalarTower.algebraMap_eq ℤ (𝓞 ℚ) (𝓞 K), ← Ideal.comap_comap]
    exact (Ideal.comap_injective_of_surjective f hsurj).eq_iff
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have halg : (K.algebra' : Algebra ℚ K) = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : @IsCyclotomicExtension {3} ℚ K _ _ DivisionRing.toRatAlgebra := halg ▸ hK
  have hsplit := cyclotomic_three_split_iff K p hn
  rw [← hpJ, hprimes] at hsplit
  have hrank : @Module.finrank ℚ K _ _ K.algebra'.toModule =
      @Module.finrank ℚ K _ _ DivisionRing.toRatAlgebra.toModule := by rw [halg]
  rw [← hrank] at hsplit
  exact hsplit.trans (by rw [hv, hI, rat_three_principal_iff p hp.pos])

private theorem signedUnitHom_neg_one {F : Type*} [Field F] [NumberField F]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    signedUnitHom I S (-1) = (-1, fun _ ↦ -1) := by
  apply Prod.ext
  · apply Units.ext
    change Ideal.Quotient.mk I.val (-1) = -1
    rw [map_neg, map_one]
  · funext τ
    apply Units.ext
    change SignType.sign (InfinitePlace.embedding_of_isReal τ.val.property
      (algebraMap (𝓞 F) F (-1))) = -1
    rw [map_neg, map_one, map_neg, map_one]
    exact sign_neg neg_one_lt_zero

private theorem rat_unit_eq_one_or_neg_one (u : (𝓞 ℚ)ˣ) : u = 1 ∨ u = -1 := by
  let e := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (e u) with h | h
  · exact Or.inl (e.injective (h.trans (map_one e).symm))
  · have he : e (-1) = -1 := Units.ext Rat.ringOfIntegersEquiv.map_neg_one
    exact Or.inr (e.injective (h.trans he.symm))

private theorem rat_three_signedResidueClass_card (I : (Ideal (𝓞 ℚ))⁰)
    (e : (𝓞 ℚ ⧸ I.val) ≃+* ZMod 3) (τ : RealPart) :
    Nat.card (SignedResidueClass I RealPart) = 2 := by
  classical
  let : Unique RealPart := ⟨⟨τ⟩, fun _ ↦ Subsingleton.elim _ τ⟩
  have hneg := signedUnitHom_neg_one I RealPart
  have hdiag : Function.Injective (signedUnitHom I RealPart) := by
    intro a b h
    rcases rat_unit_eq_one_or_neg_one a with rfl | rfl <;>
      rcases rat_unit_eq_one_or_neg_one b with rfl | rfl
    · rfl
    · have he := congrArg (fun z ↦ z.2 τ) h.symm
      exact ((by decide : (-1 : SignTypeˣ) ≠ 1)
        (by simpa only [map_one, hneg, Prod.snd_one, Pi.one_apply] using he)).elim
    · have he := congrArg (fun z ↦ z.2 τ) h
      exact ((by decide : (-1 : SignTypeˣ) ≠ 1)
        (by simpa only [map_one, hneg, Prod.snd_one, Pi.one_apply] using he)).elim
    · rfl
  have hres : Nat.card (𝓞 ℚ ⧸ I.val)ˣ = 2 := by
    rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv, Nat.card_eq_fintype_card]
    decide
  have hsign : Nat.card (RealPart → SignTypeˣ) = 2 := by
    rw [Nat.card_congr (Equiv.funUnique RealPart SignTypeˣ), Nat.card_eq_fintype_card]
    decide
  let eu := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  have hrange : Nat.card (signedUnitHom I RealPart).range = 2 := calc
    _ = Nat.card ℤˣ := Nat.card_congr ((Equiv.ofInjective _ hdiag).symm.trans eu.toEquiv)
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (signedUnitHom I RealPart).range
  rw [Nat.card_prod, hres, hsign, hrange] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h.symm

end

/-- Paper: Complete Definitions III.2.2.1.1–III.2.2.1.2, p. 257. At level three over the rationals the
two sign choices above residue one give different primitive classes. The
orbit of (1,+) contains (−1,−), while zero is imprimitive. The quadratic
cyclotomic field realizes the same signed modulus in the algebraic closure. -/
theorem signedThreeWitness :
    ∃ I : (Ideal (𝓞 ℚ))⁰, I.val = Ideal.span {(3 : 𝓞 ℚ)} ∧
      let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
      let minus : S → SignTypeˣ := fun _ ↦ -1
      (∃ e : (𝓞 ℚ)ˣ, signedUnitHom I S e = (-1, minus)) ∧
      IsPrimitiveResidue I 1 ∧ ¬ IsPrimitiveResidue I 0 ∧
      ¬ (signedOrbitRel I S).r (1, 1) (1, minus) ∧
      Nat.card (SignedResidueClass I S) = 2 ∧
      ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 3 ∧
        let K := IntermediateField.adjoin ℚ {ζ}
        IsSignedRayField I S K ∧ Nonempty (affineCoarseOrbit ℚ K Gal(K/ℚ)) := by
  classical
  let J := Ideal.span {(3 : 𝓞 ℚ)}
  have hJ : J ≠ ⊥ := fun h ↦ (OfNat.ofNat_ne_zero 3) (Ideal.span_singleton_eq_bot.mp h)
  let I : (Ideal (𝓞 ℚ))⁰ := ⟨J, (mem_nonZeroDivisors_iff_ne_zero).mpr hJ⟩
  let S : Set {τ : InfinitePlace ℚ // τ.IsReal} := Set.univ
  let minus : S → SignTypeˣ := fun _ ↦ -1
  let R := 𝓞 ℚ ⧸ J
  let e : R ≃+* ZMod 3 :=
    (Ideal.quotientEquiv J (Ideal.span {(3 : ℤ)}) Rat.ringOfIntegersEquiv
      (by rw [Ideal.map_span, Set.image_singleton, map_ofNat])).trans
      (Int.quotientSpanNatEquivZMod 3)
  have hne : (-1 : Rˣ) ≠ 1 := by
    intro h
    have he : (-1 : ZMod 3) = 1 := by
      simpa only [Units.val_neg, Units.val_one, map_neg, map_one] using
        congrArg (fun x : Rˣ ↦ e x.val) h
    exact (by decide : (-1 : ZMod 3) ≠ 1) he
  have hneg : signedUnitHom I S (-1) = (-1, minus) := signedUnitHom_neg_one I S
  let τ : S := ⟨⟨Rat.infinitePlace, IsTotallyReal.isReal _⟩, Set.mem_univ _⟩
  have hminus : minus ≠ 1 := by
    intro h
    exact (by decide : (-1 : SignTypeˣ) ≠ 1) (congrFun h τ)
  have : Nontrivial R := e.symm.injective.nontrivial
  refine ⟨I, rfl, ⟨-1, hneg⟩, (isPrimitiveResidue_iff I 1).mpr isUnit_one,
    (isPrimitiveResidue_iff I 0).not.mpr not_isUnit_zero, ?_,
    rat_three_signedResidueClass_card I e τ, ?_⟩
  · rw [signedOrbitRel_iff]
    rintro ⟨u, hu⟩
    rcases rat_unit_eq_one_or_neg_one u with rfl | rfl
    · exact hminus (by simpa only [map_one, Prod.snd_one, mul_one] using (congrArg Prod.snd hu).symm)
    · have hm := congrArg Prod.fst hu
      change ((signedUnitHom I S (-1)).1 : R) * 1 = 1 at hm
      rw [hneg, mul_one] at hm
      exact hne (Units.ext hm)
  · let E := AlgebraicClosure ℚ
    obtain ⟨ζ, hζ⟩ :=
      IsCyclotomicExtension.exists_isPrimitiveRoot E E (Set.mem_singleton 3) (by decide)
    let K := IntermediateField.adjoin ℚ ({ζ} : Set E)
    have : @IsCyclotomicExtension {3} ℚ K _ _ K.algebra' :=
      hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    exact ⟨ζ, hζ, cyclotomic_three_isSignedRayField I rfl K,
      PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance⟩

end Modulus

section Points

variable {H : Type*} [Field H]
variable {A : Type*} [CommRing A] [Algebra H A]
variable {Ω : Type*} [Field Ω] [Algebra H Ω]

/-- Paper: Complete Definition III.2.2.1.2, p. 257. The intermediate field generated by the
values of all regular functions at one geometric point of a finite affine scheme. -/
@[expose] def pointField (P : A →ₐ[H] Ω) : IntermediateField H Ω :=
  IntermediateField.adjoin H (Set.range P)

variable (H A Ω) in
/-- Paper: Complete Definition III.2.2.1.2, p. 257. The compositum inside the same closure of
the coordinate fields of all geometric points, as in (4.1.2). -/
@[expose] def allPointField : IntermediateField H Ω :=
  ⨆ P : A →ₐ[H] Ω, pointField P

/-- Paper: Complete Definition III.2.2.1.2, p. 257. The values of functions on an integral
model already generate the point field of its generic fibre. -/
theorem integralModel_pointField [NumberField H] [IsAlgClosure H Ω] {B : Type*} [CommRing B] [Algebra (𝓞 H) B]
    [Module.Finite (𝓞 H) B] (P : (H ⊗[𝓞 H] B) →ₐ[H] Ω) :
    pointField P = IntermediateField.adjoin H (Set.range fun b : B ↦ P (1 ⊗ₜ[𝓞 H] b)) := by
  let values := Set.range fun b : B ↦ P (1 ⊗ₜ[𝓞 H] b)
  let K := IntermediateField.adjoin H values
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    have h : P x ∈ K := by
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        have ht : a ⊗ₜ[𝓞 H] b =
            algebraMap H (H ⊗[𝓞 H] B) a * (1 ⊗ₜ[𝓞 H] b) := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.algebraMap_self_apply, mul_one, one_mul]
        rw [ht, map_mul, P.commutes]
        exact K.mul_mem (K.algebraMap_mem a) (IntermediateField.subset_adjoin H values ⟨b, rfl⟩)
      | add x y hx hy => rw [map_add]; exact K.add_mem hx hy
    exact h
  · rintro _ ⟨b, rfl⟩
    exact IntermediateField.subset_adjoin H _ ⟨1 ⊗ₜ[𝓞 H] b, rfl⟩

/-- Paper: Complete Lemma III.2.2.2.2, p. 258. The action of an automorphism on a geometric
point of Spec A is postcomposition on its coordinate homomorphism. -/
@[expose] def pointPermutation (A : Type*) [CommRing A] [Algebra H A] :
    Gal(Ω/H) →* Equiv.Perm (A →ₐ[H] Ω) where
  toFun σ := (AlgEquiv.refl : A ≃ₐ[H] A).arrowCongr σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

section

private theorem pointPermutation_eq_iff (σ : Gal(Ω/H)) (P : A →ₐ[H] Ω) :
    pointPermutation A σ P = P ↔ ∀ a, σ (P a) = P a :=
  AlgHom.ext_iff

private theorem pointPermutation_eq_iff_mem_fixingSubgroup
    (σ : Gal(Ω/H)) (P : A →ₐ[H] Ω) :
    pointPermutation A σ P = P ↔ σ ∈ (pointField P).fixingSubgroup := by
  rw [pointPermutation_eq_iff, IntermediateField.mem_fixingSubgroup_iff, pointField]
  refine (Set.forall_mem_range (p := fun x ↦ σ x = x)).symm.trans ?_
  exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff H σ).symm

end

/-- Paper: Complete Lemma III.2.2.2.2, p. 258. The point stabilizer has fixed field H(P). -/
theorem pointStabilizer_fixedField [NumberField H] [Module.Finite H A] [IsAlgClosure H Ω]
    (P : A →ₐ[H] Ω) :
    letI := MulAction.compHom (A →ₐ[H] Ω) (pointPermutation A (H := H) (Ω := Ω))
    IntermediateField.fixedField (MulAction.stabilizer Gal(Ω/H) P) = pointField P := by
  let action := MulAction.compHom (A →ₐ[H] Ω) (pointPermutation A (H := H) (Ω := Ω))
  have heq : (@MulAction.stabilizer Gal(Ω/H) (A →ₐ[H] Ω) _ action P) =
      (pointField P).fixingSubgroup :=
    Subgroup.ext fun σ ↦ pointPermutation_eq_iff_mem_fixingSubgroup σ P
  rw [heq, InfiniteGalois.fixedField_fixingSubgroup]

/-- Paper: Complete Lemma III.2.2.2.2, p. 258. The kernel of the permutation action has fixed
field the compositum of every point field. -/
theorem pointKernel_fixedField [NumberField H] [Module.Finite H A] [IsAlgClosure H Ω] :
    IntermediateField.fixedField (pointPermutation A (Ω := Ω) (H := H)).ker =
      allPointField H A Ω := by
  have heq : (pointPermutation A (Ω := Ω) (H := H)).ker =
      (allPointField H A Ω).fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, Equiv.ext_iff]
    change (∀ P, pointPermutation A σ P = P) ↔ σ ∈ (allPointField H A Ω).fixingSubgroup
    simp only [pointPermutation_eq_iff_mem_fixingSubgroup, allPointField,
      ← Subgroup.zpowers_le, ← IntermediateField.le_fixedField_iff_le_fixingSubgroup, iSup_le_iff]
  rw [heq, InfiniteGalois.fixedField_fixingSubgroup]

section

private theorem prodPoint_mem_of_normal (K : IntermediateField H Ω) [Normal H K]
    (R : H × K →ₐ[H] Ω) (x : H × K) : R x ∈ K := by
  rcases x with ⟨a, b⟩
  have hz : R (1, 0) * R (0, 1) = 0 := by
    rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul, ← Prod.zero_eq_mk, map_zero]
  have hsum : R (1, 0) + R (0, 1) = 1 := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ← Prod.one_eq_mk, map_one]
  rcases mul_eq_zero.mp hz with hleft | hright
  · have hright : R (0, 1) = 1 := by simpa only [hleft, zero_add] using hsum
    let f : K →ₐ[H] Ω :=
      { toFun := fun k ↦ R (0, k)
        map_zero' := R.map_zero
        map_one' := hright
        map_add' := fun a b ↦ by rw [← map_add, Prod.mk_add_mk, zero_add]
        map_mul' := fun a b ↦ by rw [← map_mul, Prod.mk_mul_mk, zero_mul]
        commutes' := fun a ↦ by
          have he : (0, algebraMap H K a) = (0, 1) * algebraMap H (H × K) a := by
            rw [Prod.algebraMap_apply, Prod.mk_mul_mk, zero_mul, one_mul]
          rw [he, map_mul, hright, one_mul, R.commutes] }
    have hx : R (0, b) = R (a, b) := by
      rw [show (0, b) = (0, 1) * (a, b) by rw [Prod.mk_mul_mk, zero_mul, one_mul],
        map_mul, hright, one_mul]
    have hf := f.restrictNormal_commutes K b
    rw [Algebra.algebraMap_self_apply] at hf
    rw [← hx, ← show f b = R (0, b) from rfl, ← hf]
    exact (f.restrictNormal K b).property
  · have hleft : R (1, 0) = 1 := by simpa only [hright, add_zero] using hsum
    have hx : R (a, b) = R ((1, 0) * (a, b)) := by rw [map_mul, hleft, one_mul]
    have he : (1, 0) * (a, b) = (1, 0) * algebraMap H (H × K) a := by
      simp only [Prod.algebraMap_apply, Prod.mk_mul_mk, one_mul, zero_mul, Algebra.algebraMap_self_apply]
    rw [hx, he, map_mul, hleft, one_mul, R.commutes]
    exact K.algebraMap_mem _

end

/-- Paper: Complete Definition III.2.2.1.2 and Lemma III.2.2.2.2, pp. 257, 258. For the disjoint union of
Spec ℚ and Spec ℚ(i), a rational point has field ℚ while the compositum
also sees i. Complex conjugation moves a point on the quadratic component. -/
theorem distinctPointFieldsWitness :
    ∃ i : AlgebraicClosure ℚ, i ^ 2 = -1 ∧
      let K := IntermediateField.adjoin ℚ {i}
      let A := ℚ × K
      ∃ (P Q : A →ₐ[ℚ] AlgebraicClosure ℚ) (σ : Gal(AlgebraicClosure ℚ/ℚ)),
        pointField P = ⊥ ∧ pointField Q = K ∧ allPointField ℚ A (AlgebraicClosure ℚ) = K ∧
        K ≠ ⊥ ∧ pointPermutation A σ P = P ∧ pointPermutation A σ Q ≠ Q := by
  classical
  let E := AlgebraicClosure ℚ
  obtain ⟨i, hroot⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot E E (Set.mem_singleton 4) (by decide)
  have hi : i ^ 2 = -1 := by
    have hs : (i ^ 2) ^ 2 = (1 : E) ^ 2 := by
      rw [← pow_mul, one_pow]
      exact hroot.pow_eq_one
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left
      (fun h ↦ (by decide : ¬ (4 : ℕ) ∣ 2) (hroot.dvd_of_pow_eq_one 2 h))
  let K := IntermediateField.adjoin ℚ ({i} : Set E)
  let A := ℚ × K
  have : IsCyclotomicExtension {4} ℚ K := hroot.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  have hik : i ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton i)
  have hin : i ∉ (⊥ : IntermediateField ℚ E) := by
    intro h
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp h
    have ha' : a ^ 2 = -1 := (algebraMap ℚ E).injective (by
      rw [map_pow, ha, hi, map_neg, map_one])
    linarith [sq_nonneg a]
  have hm : ∃ σ : Gal(E/ℚ), σ i ≠ i := by
    by_contra! h
    exact hin ((InfiniteGalois.mem_bot_iff_fixed i).mpr h)
  obtain ⟨σ, hσ⟩ := hm
  let P : A →ₐ[ℚ] E := (Algebra.ofId ℚ E).comp (AlgHom.fst ℚ ℚ K)
  let Q : A →ₐ[ℚ] E := K.val.comp (AlgHom.snd ℚ ℚ K)
  have hP : pointField P = ⊥ :=
    IntermediateField.adjoin_eq_bot_iff.mpr fun _ ⟨x, hx⟩ ↦
      IntermediateField.mem_bot.mpr ⟨x.1, hx⟩
  have hQ : pointField Q = K := by
    rw [pointField]
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
    · rintro _ ⟨y, rfl⟩
      exact y.2.property
    · intro x hx
      exact IntermediateField.subset_adjoin ℚ (Set.range Q) ⟨(0, ⟨x, hx⟩), rfl⟩
  refine ⟨i, hi, P, Q, σ, hP, hQ, ?_, fun h ↦ hin (h ▸ hik), ?_, ?_⟩
  · rw [allPointField]
    refine le_antisymm (iSup_le fun R ↦ ?_) ?_
    · rw [pointField]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact prodPoint_mem_of_normal K R x
    · exact (le_of_eq hQ.symm).trans (le_iSup (fun R : A →ₐ[ℚ] E ↦ pointField R) Q)
  · exact (pointPermutation_eq_iff σ P).mpr fun x ↦ σ.commutes x.1
  · exact fun h ↦ hσ ((pointPermutation_eq_iff σ Q).mp h (0, ⟨i, hik⟩))

end Points

end Masullo.ADIII
