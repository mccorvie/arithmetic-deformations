module

public import Masullo.PartIII.Chapter2.IdealAction.RayClassAction
public import Mathlib.GroupTheory.Congruence.Basic
import Masullo.PartIII.Chapter3.BorgerDeSmit.FormalLambda_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §11.2, p. 42 (TeX lines 4149–4204, `sub:borger-de-smit`). The Deligne–Ribet monoid
and the periodic locus at a signed modulus (Definition 11.22), the operations `ψ_𝔞` on `B⟦T⟧`
(Definition 11.23) and their `Λ_A`-structure (Lemma 11.24). The rest of §11.2 is in Sec11
(Definition 11.25 – Proposition 11.27) and Sec11f (§§11.2.1–11.2.2).

Conventions.
* `𝔣 = I ∏_{τ ∈ S} τ` is the pair `(I, S)` with `I : (Ideal (𝓞 F))⁰` and `S` a set of real places.
* The Deligne–Ribet monoid `DR(𝔣)` is defined by the description of its classes given in the
  proof of Proposition 11.27 (citing [Borger–de Smit, (4.1.6)–(4.1.8)]).
* A `Λ_A`-structure is formalized on affine schemes `Spec R` only, as a monoid homomorphism
  `𝔞 ↦ ψ_𝔞` from the nonzero integral ideals to the `A`-algebra endomorphisms; the periodic locus
  `Y(𝔣)` is the closed subscheme cut out by `periodicIdeal`.

Standing hypotheses: `g : Ground F H`, `c : CoherentGenerators g` and an integral model
`M : IntegralModel c` (Theorem 1.9) for the operations on `B⟦T⟧`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

/-! ### The Deligne–Ribet monoid -/

section DeligneRibetHelpers

variable {F : Type*} [Field F] [NumberField F]

/-- The gcd `D = 𝔞 + I` with its cofactors `I = D J`, `𝔞 = D 𝔞'`. -/
private theorem sec11e_exists_gcd (I a : (Ideal (𝓞 F))⁰) :
    ∃ D J a' : (Ideal (𝓞 F))⁰, D.val = a.val ⊔ I.val ∧ I = D * J ∧ a = D * a' := by
  have hI0 : I.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have ha0 : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.2
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : I.val ≤ a.val ⊔ I.val)
  obtain ⟨a', ha'⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : a.val ≤ a.val ⊔ I.val)
  have hD0 : a.val ⊔ I.val ≠ 0 := by
    intro h
    rw [h, zero_mul] at hJ
    exact hI0 hJ
  have hJ0 : J ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hJ
    exact hI0 hJ
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact ha0 ha'
  exact ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hD0⟩, ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩,
    ⟨a', mem_nonZeroDivisors_iff_ne_zero.mpr ha'0⟩, rfl, Subtype.ext hJ, Subtype.ext ha'⟩

/-- Ray-principality passes to a modulus dividing the given one. -/
private theorem sec11e_isRayPrincipal_mono {J J' : (Ideal (𝓞 F))⁰}
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (h : J.val ≤ J'.val)
    {x : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hx : IsRayPrincipal J S x) : IsRayPrincipal J' S x := by
  obtain ⟨z, hz, hS, b, d, hd0, hdu, hb, hbd⟩ := hx
  refine ⟨z, hz, hS, b, d, hd0, ?_, hb, h hbd⟩
  have hu := hdu.map (Ideal.Quotient.factor h)
  rwa [Ideal.Quotient.factor_mk] at hu

/-- Multiplying by a fixed ideal preserves the gcd with `I`, in any commutative ring. -/
private theorem sec11e_sup_mul {R : Type*} [CommRing R] {a b : Ideal R} (c : Ideal R)
    {I : Ideal R} (h : a ⊔ I = b ⊔ I) : a * c ⊔ I = b * c ⊔ I := by
  have key : ∀ a b : Ideal R, a ⊔ I = b ⊔ I → a * c ⊔ I ≤ b * c ⊔ I := by
    intro a b h
    refine sup_le ?_ le_sup_right
    calc a * c ≤ (a ⊔ I) * c := Ideal.mul_mono_left le_sup_left
      _ = b * c ⊔ I * c := by rw [h, Ideal.sup_mul]
      _ ≤ b * c ⊔ I := sup_le_sup_left Ideal.mul_le_left _
  exact le_antisymm (key a b h) (key b a h.symm)

/-- If `D J = D'' J''` and `D ∣ D''` then `J'' ∣ J`. -/
private theorem sec11e_cofactor_le {D J D'' J'' : Ideal (𝓞 F)} (hD : D ≠ 0)
    (h : D * J = D'' * J'') (hle : D'' ≤ D) : J ≤ J'' := by
  obtain ⟨K, rfl⟩ := Ideal.dvd_iff_le.mpr hle
  rw [mul_assoc] at h
  rw [mul_left_cancel₀ hD h]
  exact Ideal.mul_le_left (I := J'') (J := K) |> fun h ↦ (mul_comm K J'') ▸ h

end DeligneRibetHelpers

section DeligneRibet

variable {F : Type*} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Definition III.3.2.2.1 and proof of Proposition III.3.2.2.6, pp. 294, 296 (ADIII TeX lines 4162–4174,
4266–4277). The relation defining the Deligne–Ribet monoid `DR(𝔣)` of the signed modulus
`𝔣 = I ∏_{τ ∈ S} τ` on nonzero integral ideals: `𝔞 ~ 𝔟` when `D = gcd(𝔞, I) = gcd(𝔟, I)`
(in a Dedekind domain the gcd is `⊔`, the lesser valuation at each prime) and, writing
`I = D J`, `𝔞 = D 𝔞'`, `𝔟 = D 𝔟'`, the ideals `𝔞'`, `𝔟'` (prime to `J`) have the same class in
`Cl_{J,S}(F)`, i.e. `𝔞' 𝔟'⁻¹` is ray-principal for `(J, S)`.
Deviation: the paper cites `DR(𝔣)` from [Borger–de Smit, (4.1.6)–(4.1.8)]; we take as definition
the description of its classes that the proof of Proposition 11.27 attributes to that source. -/
@[expose] def DeligneRibetRel (a b : (Ideal (𝓞 F))⁰) : Prop :=
  ∃ D J a' b' : (Ideal (𝓞 F))⁰, D.val = a.val ⊔ I.val ∧ D.val = b.val ⊔ I.val ∧
    I = D * J ∧ a = D * a' ∧ b = D * b' ∧
    IsRayPrincipal J S (FractionalIdeal.mk0 F a' / FractionalIdeal.mk0 F b')

section DeligneRibetRelHelpers

/-- The Deligne–Ribet relation without the cofactors of `𝔞`, `𝔟`: these cancel in the quotient
`𝔞' 𝔟'⁻¹ = 𝔞 𝔟⁻¹`. -/
private theorem sec11e_rel_iff (a b : (Ideal (𝓞 F))⁰) :
    DeligneRibetRel I S a b ↔ ∃ D J : (Ideal (𝓞 F))⁰, D.val = a.val ⊔ I.val ∧
      D.val = b.val ⊔ I.val ∧ I = D * J ∧
      IsRayPrincipal J S (FractionalIdeal.mk0 F a / FractionalIdeal.mk0 F b) := by
  constructor
  · rintro ⟨D, J, a', b', hDa, hDb, hI, rfl, rfl, hr⟩
    refine ⟨D, J, hDa, hDb, hI, ?_⟩
    rwa [map_mul, map_mul, mul_div_mul_left_eq_div]
  · rintro ⟨D, J, hDa, hDb, hI, hr⟩
    obtain ⟨D₁, -, a', hD₁, -, ha'⟩ := sec11e_exists_gcd I a
    obtain ⟨D₂, -, b', hD₂, -, hb'⟩ := sec11e_exists_gcd I b
    obtain rfl : D₁ = D := Subtype.ext (hD₁.trans hDa.symm)
    obtain rfl : D₂ = D₁ := Subtype.ext (hD₂.trans hDb.symm)
    refine ⟨D₂, J, a', b', hDa, hDb, hI, ha', hb', ?_⟩
    rwa [ha', hb', map_mul, map_mul, mul_div_mul_left_eq_div] at hr

/-- In the reduced form of the relation the pair `(D, J)` is determined by `𝔞`. -/
private theorem sec11e_cofactor_unique {D J D' J' : (Ideal (𝓞 F))⁰} (hD : D.val = D'.val)
    (hI : I = D * J) (hI' : I = D' * J') : J = J' := by
  obtain rfl : D = D' := Subtype.ext hD
  have h : D.val * J.val = D.val * J'.val := congrArg Subtype.val (hI.symm.trans hI')
  exact Subtype.ext (mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp D.2) h)

end DeligneRibetRelHelpers

/-- Paper: Complete Definition III.3.2.2.1, p. 294. The Deligne–Ribet relation is an equivalence relation. -/
theorem deligneRibetRel_equivalence : Equivalence (DeligneRibetRel I S) := by
  refine ⟨fun a ↦ ?_, fun {a b} h ↦ ?_, fun {a b e} h h' ↦ ?_⟩
  · obtain ⟨D, J, -, hD, hI, -⟩ := sec11e_exists_gcd I a
    refine (sec11e_rel_iff I S a a).mpr ⟨D, J, hD, hD, hI, ?_⟩
    rw [div_self']
    exact isRayPrincipal_one J S
  · obtain ⟨D, J, hDa, hDb, hI, hr⟩ := (sec11e_rel_iff I S a b).mp h
    refine (sec11e_rel_iff I S b a).mpr ⟨D, J, hDb, hDa, hI, ?_⟩
    rw [← inv_div]
    exact isRayPrincipal_inv J S hr
  · obtain ⟨D, J, hDa, hDb, hI, hr⟩ := (sec11e_rel_iff I S a b).mp h
    obtain ⟨D', J', hDb', hDe', hI', hr'⟩ := (sec11e_rel_iff I S b e).mp h'
    have hDD : D.val = D'.val := hDb.trans hDb'.symm
    obtain rfl : J = J' := sec11e_cofactor_unique I hDD hI hI'
    refine (sec11e_rel_iff I S a e).mpr ⟨D, J, hDa, hDD.trans hDe', hI, ?_⟩
    rw [← div_mul_div_cancel (FractionalIdeal.mk0 F a) (FractionalIdeal.mk0 F b)
      (FractionalIdeal.mk0 F e)]
    exact isRayPrincipal_mul J S hr hr'

/-- Paper: Complete Definition III.3.2.2.1, p. 294. The Deligne–Ribet relation is compatible with
multiplication of integral ideals, so `DR(𝔣)` is a monoid. -/
theorem deligneRibetRel_mul {a b a' b' : (Ideal (𝓞 F))⁰} (h : DeligneRibetRel I S a b)
    (h' : DeligneRibetRel I S a' b') : DeligneRibetRel I S (a * a') (b * b') := by
  obtain ⟨D, J, hDa, hDb, hI, hr⟩ := (sec11e_rel_iff I S a b).mp h
  obtain ⟨D', J', hDa', hDb', hI', hr'⟩ := (sec11e_rel_iff I S a' b').mp h'
  obtain ⟨E, K, -, hE, hK, -⟩ := sec11e_exists_gcd I (a * a')
  have hE' : E.val = (b * b').val ⊔ I.val := by
    rw [hE, Submonoid.coe_mul, Submonoid.coe_mul,
      sec11e_sup_mul a'.val (hDa.symm.trans hDb), mul_comm b.val, mul_comm b.val,
      sec11e_sup_mul b.val (hDa'.symm.trans hDb')]
  have hD0 : D.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D.2
  have hD'0 : D'.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D'.2
  have hIK : I.val = E.val * K.val := congrArg Subtype.val hK
  have hJK : J.val ≤ K.val := by
    refine sec11e_cofactor_le hD0 ((congrArg Subtype.val hI).symm.trans hIK) ?_
    rw [hE, hDa, Submonoid.coe_mul]
    exact sup_le_sup_right Ideal.mul_le_left _
  have hJ'K : J'.val ≤ K.val := by
    refine sec11e_cofactor_le hD'0 ((congrArg Subtype.val hI').symm.trans hIK) ?_
    rw [hE, hDa', Submonoid.coe_mul]
    exact sup_le_sup_right Ideal.mul_le_right _
  refine (sec11e_rel_iff I S (a * a') (b * b')).mpr ⟨E, K, hE, hE', hK, ?_⟩
  rw [map_mul, map_mul, ← div_mul_div_comm]
  exact isRayPrincipal_mul K S (sec11e_isRayPrincipal_mono S hJK hr)
    (sec11e_isRayPrincipal_mono S hJ'K hr')

/-- Paper: Complete Definition III.3.2.2.1, p. 294. The Deligne–Ribet congruence on the monoid of nonzero
integral ideals. -/
@[expose] def deligneRibetCon : Con (Ideal (𝓞 F))⁰ where
  r := DeligneRibetRel I S
  iseqv := deligneRibetRel_equivalence I S
  mul' := deligneRibetRel_mul I S

/-- Paper: Complete Definition III.3.2.2.1, p. 294, (III.3.2.2.2). The Deligne–Ribet monoid `DR(𝔣)`: nonzero
integral ideals modulo the Deligne–Ribet relation. -/
def DeligneRibet : Type _ := (deligneRibetCon I S).Quotient

/-- Paper: Complete Definition III.3.2.2.1, p. 294. `DR(𝔣)` is a commutative monoid under ideal
multiplication. -/
instance instCommMonoidDeligneRibetSec11 : CommMonoid (DeligneRibet I S) :=
  inferInstanceAs (CommMonoid (deligneRibetCon I S).Quotient)

/-- Paper: Complete Definition III.3.2.2.1, p. 294. The class `[𝔞] ∈ DR(𝔣)` of a nonzero integral ideal. -/
def DeligneRibet.mk : (Ideal (𝓞 F))⁰ →* DeligneRibet I S :=
  (deligneRibetCon I S).mk'

/-- Paper: Complete Definition III.3.2.2.1, p. 294. Every element of `DR(𝔣)` is the class of an integral
ideal. -/
theorem DeligneRibet.mk_surjective : Function.Surjective (DeligneRibet.mk I S) :=
  (deligneRibetCon I S).mk'_surjective

/-- Paper: Complete Definition III.3.2.2.1, p. 294. Characterizing lemma: `[𝔞] = [𝔟]` in `DR(𝔣)` exactly
when `𝔞` and `𝔟` are Deligne–Ribet related. -/
theorem DeligneRibet.mk_eq_mk_iff (a b : (Ideal (𝓞 F))⁰) :
    DeligneRibet.mk I S a = DeligneRibet.mk I S b ↔ DeligneRibetRel I S a b :=
  (deligneRibetCon I S).eq

section RationalDeligneRibetHelpers

/-- The ideals of `𝓞 ℚ` generated by natural numbers have the expected norm. -/
private theorem sec11e_rat_absNorm_span_natCast (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  have e : 𝓞 ℚ ≃ₗ[ℤ] ℤ := AddEquiv.toIntLinearEquiv Rat.ringOfIntegersEquiv.toAddEquiv
  rw [Ideal.absNorm_span_natCast, LinearEquiv.finrank_eq e, Module.finrank_self, pow_one]

/-- Every ideal of `𝓞 ℚ` is generated by its norm. -/
private theorem sec11e_rat_ideal_eq_span (a : Ideal (𝓞 ℚ)) :
    a = Ideal.span {(Ideal.absNorm a : 𝓞 ℚ)} := by
  have : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal a
  have hkx : x = ((Rat.ringOfIntegersEquiv x).natAbs : 𝓞 ℚ) ∨
      x = -((Rat.ringOfIntegersEquiv x).natAbs : 𝓞 ℚ) := by
    rcases Int.natAbs_eq (Rat.ringOfIntegersEquiv x) with h | h
    · left
      apply Rat.ringOfIntegersEquiv.injective
      rw [map_natCast]
      exact h
    · right
      apply Rat.ringOfIntegersEquiv.injective
      rw [map_neg, map_natCast]
      exact h
  have hI : a = Ideal.span {((Rat.ringOfIntegersEquiv x).natAbs : 𝓞 ℚ)} := by
    rw [hx]
    rcases hkx with h | h
    · exact congrArg (fun y ↦ Ideal.span {y}) h
    · exact (congrArg (fun y ↦ Ideal.span {y}) h).trans (Ideal.span_singleton_neg _)
  have hN : Ideal.absNorm a = (Rat.ringOfIntegersEquiv x).natAbs := by
    rw [hI, sec11e_rat_absNorm_span_natCast]
  rw [hN]
  exact hI

/-- The units of `𝓞 ℚ` are `±1`. -/
private theorem sec11e_rat_unit_cases (e : (𝓞 ℚ)ˣ) : e = 1 ∨ e = -1 := by
  let f := Units.mapEquiv Rat.ringOfIntegersEquiv.toMulEquiv
  rcases Int.units_eq_one_or (f e) with h | h
  · exact Or.inl (f.injective (h.trans (map_one f).symm))
  · exact Or.inr (f.injective (h.trans (Units.ext Rat.ringOfIntegersEquiv.map_neg_one).symm))

/-- Over `ℚ` with the real place, `(m)/(k)` is ray-principal modulo `N` as soon as `k` is a
unit modulo `N` and `m ≡ k`. -/
private theorem sec11e_rat_ray_of_congr (N a b : (Ideal (𝓞 ℚ))⁰) (m k : ℕ) (hk : k ≠ 0)
    (ha : a.val = Ideal.span {(m : 𝓞 ℚ)}) (hb : b.val = Ideal.span {(k : 𝓞 ℚ)}) (hm : m ≠ 0)
    (hu : IsUnit (Ideal.Quotient.mk N.val (k : 𝓞 ℚ))) (hmk : (m : 𝓞 ℚ) - (k : 𝓞 ℚ) ∈ N.val) :
    IsRayPrincipal N Set.univ (FractionalIdeal.mk0 ℚ a / FractionalIdeal.mk0 ℚ b) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨Units.mk0 ((m : ℚ) / (k : ℚ)) (div_ne_zero hm0 hk0), ?_, fun τ _ ↦ ?_, (m : 𝓞 ℚ),
    (k : 𝓞 ℚ), Nat.cast_ne_zero.mpr hk, hu, ?_, hmk⟩
  · rw [eq_div_iff_mul_eq']
    apply Units.ext
    rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
      ha, hb, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰), Units.val_mk0,
      map_natCast (algebraMap (𝓞 ℚ) ℚ), map_natCast (algebraMap (𝓞 ℚ) ℚ), div_mul_cancel₀ _ hk0]
  · rw [Units.val_mk0, eq_ratCast (InfinitePlace.embedding_of_isReal τ.property)]
    exact Rat.cast_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)))
  · rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
      map_natCast, map_natCast, div_mul_cancel₀ _ hk0]

/-- Over `ℚ` with the real place, ray-principality of `(m)/(k)` modulo `N` gives integers
`b ≡ d` modulo `N` with `d` a unit modulo `N` and `b k = m d`. -/
private theorem sec11e_rat_congr_of_ray (N a b : (Ideal (𝓞 ℚ))⁰) (m k : ℕ) (hk : k ≠ 0)
    (ha : a.val = Ideal.span {(m : 𝓞 ℚ)}) (hb : b.val = Ideal.span {(k : 𝓞 ℚ)})
    (hr : IsRayPrincipal N Set.univ (FractionalIdeal.mk0 ℚ a / FractionalIdeal.mk0 ℚ b)) :
    ∃ b' d : 𝓞 ℚ, IsUnit (Ideal.Quotient.mk N.val d) ∧ b' * (k : 𝓞 ℚ) = (m : 𝓞 ℚ) * d ∧
      b' - d ∈ N.val := by
  obtain ⟨z, hz, hpos, b', d, -, hdu, hb', hbd⟩ := hr
  rw [eq_div_iff_mul_eq'] at hz
  have hz' := congrArg Units.val hz
  rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
    ha, hb, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
    ← map_mul (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰), map_natCast (algebraMap (𝓞 ℚ) ℚ),
    map_natCast (algebraMap (𝓞 ℚ) ℚ)] at hz'
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hz'
  have hzpos : (0 : ℚ) < z := by
    have h := hpos ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ trivial
    rw [eq_ratCast (InfinitePlace.embedding_of_isReal Rat.isReal_infinitePlace)] at h
    exact Rat.cast_pos.mp h
  have hzk : (z : ℚ) * (k : ℚ) = (m : ℚ) := by
    rcases sec11e_rat_unit_cases u with rfl | rfl
    · rwa [one_smul] at hu
    · exfalso
      rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hu
      have h1 : (0 : ℚ) < z * k := mul_pos hzpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
      have h2 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      linarith
  refine ⟨b', d, hdu, ?_, hbd⟩
  apply RingOfIntegers.coe_injective (K := ℚ)
  have hb'' : algebraMap (𝓞 ℚ) ℚ b' = (z : ℚ) * algebraMap (𝓞 ℚ) ℚ d := hb'
  rw [map_mul, map_mul, map_natCast, map_natCast, hb'']
  linear_combination (algebraMap (𝓞 ℚ) ℚ d) * hzk

/-- Over `ℚ` with `I = (3)` and the real place, the Deligne–Ribet class of `𝔞` is the residue
of `N𝔞` modulo `3`. -/
private theorem sec11e_rat_three_rel_iff (N : (Ideal (𝓞 ℚ))⁰)
    (hN : N.val = Ideal.span {(3 : 𝓞 ℚ)}) (a b : (Ideal (𝓞 ℚ))⁰) :
    DeligneRibetRel N Set.univ a b ↔
      Ideal.Quotient.mk N.val (Ideal.absNorm a.val : 𝓞 ℚ) =
        Ideal.Quotient.mk N.val (Ideal.absNorm b.val : 𝓞 ℚ) := by
  have h3 : (3 : 𝓞 ℚ) = ((3 : ℕ) : 𝓞 ℚ) := by norm_num
  have habs : Ideal.absNorm N.val = 3 := by rw [hN, h3, sec11e_rat_absNorm_span_natCast]
  have hprime : N.val.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [habs]; exact Nat.prime_three)
  have hmax : N.val.IsMaximal := hprime.isMaximal (mem_nonZeroDivisors_iff_ne_zero.mp N.2)
  let := Ideal.Quotient.field N.val
  have ha := sec11e_rat_ideal_eq_span a.val
  have hb := sec11e_rat_ideal_eq_span b.val
  have ha0 : Ideal.absNorm a.val ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors a
  have hb0 : Ideal.absNorm b.val ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors b
  have hle : ∀ e : (Ideal (𝓞 ℚ))⁰,
      Ideal.Quotient.mk N.val (Ideal.absNorm e.val : 𝓞 ℚ) = 0 ↔ e.val ≤ N.val := by
    intro e
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      rw [sec11e_rat_ideal_eq_span e.val]
      exact (Ideal.span_singleton_le_iff_mem _).mpr h
    · intro h
      exact h (Ideal.absNorm_mem e.val)
  have hsup : ∀ e : (Ideal (𝓞 ℚ))⁰,
      Ideal.Quotient.mk N.val (Ideal.absNorm e.val : 𝓞 ℚ) ≠ 0 → e.val ⊔ N.val = ⊤ := by
    intro e he
    by_contra htop
    have h := hmax.eq_of_le htop le_sup_right
    exact he ((hle e).mpr (le_sup_left.trans_eq h.symm))
  constructor
  · intro hrel
    obtain ⟨D, J, hDa, hDb, hIJ, hr⟩ := (sec11e_rel_iff N Set.univ a b).mp hrel
    by_cases h0 : Ideal.Quotient.mk N.val (Ideal.absNorm a.val : 𝓞 ℚ) = 0
    · have hDN : D.val = N.val := hDa.trans (sup_eq_right.mpr ((hle a).mp h0))
      rw [h0, (hle b).mpr (sup_eq_right.mp (hDb.symm.trans hDN))]
    · have hDtop : D.val = ⊤ := hDa.trans (hsup a h0)
      have hJ : J = N := by
        have h := congrArg Subtype.val hIJ
        rw [Submonoid.coe_mul, hDtop, Ideal.top_mul] at h
        exact Subtype.ext h.symm
      rw [hJ] at hr
      obtain ⟨b', d, hdu, hbk, hbd⟩ := sec11e_rat_congr_of_ray N a b _ _ hb0 ha hb hr
      have e1 : Ideal.Quotient.mk N.val b' = Ideal.Quotient.mk N.val d :=
        Ideal.Quotient.eq.mpr hbd
      have e2 := congrArg (Ideal.Quotient.mk N.val) hbk
      rw [map_mul, map_mul, e1] at e2
      exact (hdu.mul_left_cancel (e2.trans (mul_comm _ _))).symm
  · intro h
    by_cases h0 : Ideal.Quotient.mk N.val (Ideal.absNorm a.val : 𝓞 ℚ) = 0
    · have h0' : Ideal.Quotient.mk N.val (Ideal.absNorm b.val : 𝓞 ℚ) = 0 := h.symm.trans h0
      have hone : ((1 : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ)) = ⊤ := by
        rw [OneMemClass.coe_one, Ideal.one_eq_top]
      have : Subsingleton (𝓞 ℚ ⧸ ((1 : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ))) :=
        Ideal.Quotient.subsingleton_iff.mpr hone
      refine (sec11e_rel_iff N Set.univ a b).mpr ⟨N, 1, (sup_eq_right.mpr ((hle a).mp h0)).symm,
        (sup_eq_right.mpr ((hle b).mp h0')).symm, (mul_one N).symm, ?_⟩
      exact sec11e_rat_ray_of_congr 1 a b _ _ hb0 ha hb ha0 (isUnit_of_subsingleton _)
        (hone ▸ Submodule.mem_top)
    · have h0' : Ideal.Quotient.mk N.val (Ideal.absNorm b.val : 𝓞 ℚ) ≠ 0 :=
        fun hb' ↦ h0 (h.trans hb')
      have hone : ((1 : (Ideal (𝓞 ℚ))⁰) : Ideal (𝓞 ℚ)) = ⊤ := by
        rw [OneMemClass.coe_one, Ideal.one_eq_top]
      refine (sec11e_rel_iff N Set.univ a b).mpr ⟨1, N, hone.trans (hsup a h0).symm,
        hone.trans (hsup b h0').symm, (one_mul N).symm, ?_⟩
      exact sec11e_rat_ray_of_congr N a b _ _ hb0 ha hb ha0 (isUnit_iff_ne_zero.mpr h0')
        (Ideal.Quotient.eq.mp h)

/-- Every residue class modulo an ideal of `𝓞 ℚ` containing `3` is the norm of an ideal. -/
private theorem sec11e_rat_three_surjective (N : (Ideal (𝓞 ℚ))⁰)
    (hN : N.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    Function.Surjective fun a : (Ideal (𝓞 ℚ))⁰ ↦
      Ideal.Quotient.mk N.val (Ideal.absNorm a.val : 𝓞 ℚ) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ : ∃ t : ℤ, Rat.ringOfIntegersEquiv x = t := ⟨_, rfl⟩
  have hpos : 0 < t + 3 * (|t| + 1) := by
    have h1 := neg_abs_le t
    have h2 := abs_nonneg t
    linarith
  have hcast : ((t + 3 * (|t| + 1)).toNat : ℤ) = t + 3 * (|t| + 1) := Int.toNat_of_nonneg hpos.le
  have hn0 : (t + 3 * (|t| + 1)).toNat ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hcast
    linarith
  have hmem : (((t + 3 * (|t| + 1)).toNat : ℕ) : 𝓞 ℚ) - x ∈ N.val := by
    rw [hN, Ideal.mem_span_singleton']
    refine ⟨((|t| + 1 : ℤ) : 𝓞 ℚ), ?_⟩
    apply Rat.ringOfIntegersEquiv.injective
    rw [map_mul, map_sub, map_intCast, map_ofNat, map_natCast, hcast, ht, Int.cast_id]
    ring
  have hne : Ideal.span {(((t + 3 * (|t| + 1)).toNat : ℕ) : 𝓞 ℚ)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hn0
  refine ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩, ?_⟩
  change Ideal.Quotient.mk N.val
    ((Ideal.absNorm (Ideal.span {(((t + 3 * (|t| + 1)).toNat : ℕ) : 𝓞 ℚ)}) : ℕ) : 𝓞 ℚ) = _
  rw [sec11e_rat_absNorm_span_natCast]
  exact Ideal.Quotient.eq.mpr hmem

end RationalDeligneRibetHelpers

/-- Paper: Complete Definition III.3.2.2.1, p. 294. Non-vacuity witness: over `ℚ` with `I = (3)` and the real
place, `DR(𝔣) = Cl_{(3),∞} ⊔ Cl_{(1),∞}` has `2 + 1 = 3` elements. -/
theorem deligneRibet_rational_three_card (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(3 : 𝓞 ℚ)}) :
    Nat.card (DeligneRibet I Set.univ) = 3 := by
  have h3 : (3 : 𝓞 ℚ) = ((3 : ℕ) : 𝓞 ℚ) := by norm_num
  have habs : Ideal.absNorm I.val = 3 := by rw [hI, h3, sec11e_rat_absNorm_span_natCast]
  have hφ := sec11e_rat_three_surjective I hI
  have hmk := DeligneRibet.mk_surjective I Set.univ
  have hcard : Nat.card (DeligneRibet I Set.univ) = Nat.card (𝓞 ℚ ⧸ I.val) := by
    refine Nat.card_eq_of_bijective (fun y ↦ Ideal.Quotient.mk I.val
      (Ideal.absNorm (Function.surjInv hmk y).val : 𝓞 ℚ)) ⟨?_, ?_⟩
    · intro y y' h
      have h' := (DeligneRibet.mk_eq_mk_iff I Set.univ _ _).mpr
        ((sec11e_rat_three_rel_iff I hI _ _).mpr h)
      rwa [Function.surjInv_eq hmk, Function.surjInv_eq hmk] at h'
    · intro z
      obtain ⟨a, rfl⟩ := hφ z
      exact ⟨DeligneRibet.mk I Set.univ a, (sec11e_rat_three_rel_iff I hI _ _).mp
        ((DeligneRibet.mk_eq_mk_iff I Set.univ _ _).mp (Function.surjInv_eq hmk _))⟩
  rw [hcard, ← Ideal.absNorm_eq_natCard, habs]

end DeligneRibet

/-! ### `Λ_A`-structures and periodic loci -/

section LambdaStructures

variable (F : Type*) [Field F] [NumberField F]

/-- Paper: Complete Definition III.3.2.2.1, p. 294. A `Λ_A`-structure on an `A`-algebra `R` (`A = 𝓞 F`):
commuting `A`-algebra endomorphisms `ψ_𝔞` lifting the `N𝔭`-power Frobenius at every finite
prime `𝔭`, i.e. `ψ_𝔭(x) ≡ x^{N𝔭} mod 𝔭R`. The commuting family is recorded through the
operations `ψ_𝔞` it induces on all nonzero integral ideals, which are those indexing (11.2.1).
Deviation: only affine schemes `Y = Spec R` are treated; a commuting family indexed by the primes
is the same as a monoid homomorphism on the free commutative monoid of nonzero integral ideals,
so `psi` records it as such (composition is the multiplication of `R →ₐ[A] R`). -/
structure LambdaAStructure (R : Type*) [CommRing R] [Algebra (𝓞 F) R] where
  /-- The operation `ψ_𝔞` attached to a nonzero integral ideal. -/
  psi : (Ideal (𝓞 F))⁰ →* (R →ₐ[𝓞 F] R)
  /-- At a prime `𝔭`, `ψ_𝔭` lifts the `N𝔭`-power Frobenius modulo `𝔭R`. -/
  frobenius (v : HeightOneSpectrum (𝓞 F)) (x : R) :
    psi (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal ∈ v.asIdeal.map (algebraMap (𝓞 F) R)

variable {F} {R : Type*} [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete Definition III.3.2.2.1, p. 294. The operations commute. -/
theorem LambdaAStructure.psi_comm (L : LambdaAStructure F R) (a b : (Ideal (𝓞 F))⁰) (x : R) :
    L.psi a (L.psi b x) = L.psi b (L.psi a x) := by
  rw [← AlgHom.mul_apply, ← map_mul, mul_comm, map_mul, AlgHom.mul_apply]

variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Definition III.3.2.2.1, p. 294, (III.3.2.2.2). The ideal of the `𝔣`-periodic locus of
`Y = Spec R`: the common equalizer `Y(𝔣) = ⋂_{[𝔞] = [𝔟] in DR(𝔣)} Eq(ψ_𝔞, ψ_𝔟)` over integral
ideals is the closed subscheme `Spec (R ⧸ periodicIdeal I S L)`, cut out by all
`ψ_𝔞(x) - ψ_𝔟(x)` with `[𝔞] = [𝔟]`.
Deviation: affine `Y` only. -/
@[expose] def periodicIdeal (L : LambdaAStructure F R) : Ideal R :=
  Ideal.span {y | ∃ a b : (Ideal (𝓞 F))⁰, DeligneRibet.mk I S a = DeligneRibet.mk I S b ∧
    ∃ x : R, y = L.psi a x - L.psi b x}

/-- Paper: Complete Definition III.3.2.2.1, p. 294. Characterizing lemma: the periodic ideal is contained in
an ideal `K` exactly when `ψ_𝔞 ≡ ψ_𝔟 mod K` whenever `[𝔞] = [𝔟]` in `DR(𝔣)`. -/
theorem periodicIdeal_le_iff (L : LambdaAStructure F R) (K : Ideal R) :
    periodicIdeal I S L ≤ K ↔ ∀ a b : (Ideal (𝓞 F))⁰,
      DeligneRibet.mk I S a = DeligneRibet.mk I S b → ∀ x : R, L.psi a x - L.psi b x ∈ K := by
  rw [periodicIdeal, Ideal.span_le]
  constructor
  · intro h a b hab x
    exact h ⟨a, b, hab, x, rfl⟩
  · rintro h y ⟨a, b, hab, x, rfl⟩
    exact h a b hab x

/-- Paper: Complete Definition III.3.2.2.1, p. 294. The differences `ψ_𝔞(x) - ψ_𝔟(x)` with `[𝔞] = [𝔟]` vanish on
the periodic locus. -/
theorem psi_sub_mem_periodicIdeal (L : LambdaAStructure F R) {a b : (Ideal (𝓞 F))⁰}
    (hab : DeligneRibet.mk I S a = DeligneRibet.mk I S b) (x : R) :
    L.psi a x - L.psi b x ∈ periodicIdeal I S L :=
  Ideal.subset_span ⟨a, b, hab, x, rfl⟩

variable (F) in
/-- Paper: Complete Definition III.3.2.2.1, p. 294. Non-vacuity witness: the identity operations are a
`Λ_A`-structure on `A` itself, since `x^{N𝔭} ≡ x` modulo `𝔭`. -/
theorem lambdaAStructure_base_nonempty : Nonempty (LambdaAStructure F (𝓞 F)) := by
  refine ⟨⟨1, fun v x ↦ ?_⟩⟩
  rw [Algebra.algebraMap_self, Ideal.map_id]
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, MonoidHom.one_apply, AlgHom.one_apply,
    Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

section PolynomialLambdaHelpers

/-- On `A[X]` the substitution `X ↦ X^{N𝔭}` lifts the `N𝔭`-power Frobenius modulo `𝔭`. -/
private theorem sec11e_expand_frobenius (v : HeightOneSpectrum (𝓞 F)) (f : Polynomial (𝓞 F)) :
    Polynomial.expand (𝓞 F) (Ideal.absNorm v.asIdeal) f - f ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (algebraMap (𝓞 F) (Polynomial (𝓞 F))) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  rw [Polynomial.algebraMap_eq, Ideal.mem_map_C_iff]
  intro n
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Polynomial.coeff_map, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_expand, Ideal.absNorm_eq_natCard,
    Nat.card_eq_fintype_card, FiniteField.Polynomial.expand_card, sub_self, Polynomial.coeff_zero]

/-- The operations `ψ_𝔞(f)(X) = f(X^{N𝔞})` form a `Λ_A`-structure on `A[X]`. -/
private theorem sec11e_exists_expandLambda :
    ∃ L : LambdaAStructure F (Polynomial (𝓞 F)), ∀ (a : (Ideal (𝓞 F))⁰) (x : Polynomial (𝓞 F)),
      L.psi a x = Polynomial.expand (𝓞 F) (Ideal.absNorm a.val) x := by
  refine ⟨⟨⟨⟨fun a ↦ Polynomial.expand (𝓞 F) (Ideal.absNorm a.val), ?_⟩, ?_⟩, ?_⟩,
    fun _ _ ↦ rfl⟩
  · apply AlgHom.ext
    intro x
    rw [OneMemClass.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Polynomial.expand_one,
      AlgHom.one_apply]
  · intro a b
    apply AlgHom.ext
    intro x
    change Polynomial.expand (𝓞 F) (Ideal.absNorm (a * b).val) x =
      Polynomial.expand (𝓞 F) (Ideal.absNorm a.val) (Polynomial.expand (𝓞 F) (Ideal.absNorm b.val) x)
    rw [Submonoid.coe_mul, map_mul, Polynomial.expand_mul]
  · intro v x
    exact sec11e_expand_frobenius v x

/-- Over `ℚ`, `[(n+1)] = [(1)]` in `DR((n)∞)`. -/
private theorem sec11e_rational_succ_rel (n : ℕ) (I a : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(n : 𝓞 ℚ)}) (ha : a.val = Ideal.span {((n + 1 : ℕ) : 𝓞 ℚ)}) :
    DeligneRibetRel I Set.univ a 1 := by
  have htop : a.val ⊔ I.val = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : ((n + 1 : ℕ) : 𝓞 ℚ) ∈ a.val ⊔ I.val :=
      Ideal.mem_sup_left (ha ▸ Ideal.mem_span_singleton_self _)
    have h2 : (n : 𝓞 ℚ) ∈ a.val ⊔ I.val :=
      Ideal.mem_sup_right (hI ▸ Ideal.mem_span_singleton_self _)
    have h := Ideal.sub_mem _ h1 h2
    rwa [Nat.cast_add, Nat.cast_one, add_sub_cancel_left] at h
  refine (sec11e_rel_iff I Set.univ a 1).mpr ⟨1, I, ?_, ?_, (one_mul I).symm, ?_⟩
  · rw [htop, OneMemClass.coe_one, Ideal.one_eq_top]
  · rw [OneMemClass.coe_one, Ideal.one_eq_top, top_sup_eq]
  · have hz : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    refine ⟨Units.mk0 _ hz, ?_, fun τ _ ↦ ?_, ((n + 1 : ℕ) : 𝓞 ℚ), 1, one_ne_zero, ?_, ?_, ?_⟩
    · rw [map_one, div_one, toPrincipalIdeal_eq_iff, FractionalIdeal.coe_mk0, ha,
        FractionalIdeal.coeIdeal_span_singleton, Units.val_mk0,
        map_natCast (algebraMap (𝓞 ℚ) ℚ)]
    · rw [Units.val_mk0, map_natCast]
      exact Nat.cast_pos.mpr (Nat.succ_pos n)
    · rw [map_one]
      exact isUnit_one
    · rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
        map_natCast, map_one, mul_one]
    · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hI]
      exact Ideal.mem_span_singleton_self _

end PolynomialLambdaHelpers

/-- Paper: Complete Definition III.3.2.2.1, p. 294. Nontriviality witness: on `𝓞_ℚ[X]` the operations
`ψ_(a)(X) = X^{|a|}` form a `Λ_ℤ`-structure. For `I = (n)` with the real place, `[(n+1)] = [(1)]`
in `DR(𝔣)`, so `X^{n+1} - X` vanishes on the periodic locus, which is nonempty (`X ↦ 0`). -/
theorem rationalPolynomialLambdaWitness :
    ∃ L : LambdaAStructure ℚ (Polynomial (𝓞 ℚ)),
      (∀ a : (Ideal (𝓞 ℚ))⁰, L.psi a Polynomial.X = Polynomial.X ^ Ideal.absNorm a.val) ∧
      ∀ (n : ℕ) (I : (Ideal (𝓞 ℚ))⁰), 0 < n → I.val = Ideal.span {(n : 𝓞 ℚ)} →
        Polynomial.X ^ (n + 1) - Polynomial.X ∈ periodicIdeal I Set.univ L ∧
          periodicIdeal I Set.univ L ≠ ⊤ := by
  obtain ⟨L, hL⟩ := sec11e_exists_expandLambda (F := ℚ)
  refine ⟨L, fun a ↦ ?_, fun n I hn hI ↦ ⟨?_, ?_⟩⟩
  · rw [hL, Polynomial.expand_X]
  · have hne : Ideal.span {((n + 1 : ℕ) : 𝓞 ℚ)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hrel := sec11e_rational_succ_rel n I ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩
      (by rw [hI]) rfl
    have h := psi_sub_mem_periodicIdeal I Set.univ L
      ((DeligneRibet.mk_eq_mk_iff I Set.univ _ _).mpr hrel) Polynomial.X
    rwa [hL, hL, Polynomial.expand_X, Polynomial.expand_X, sec11e_rat_absNorm_span_natCast,
      OneMemClass.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, pow_one] at h
  · intro htop
    have hle : periodicIdeal I Set.univ L ≤
        RingHom.ker (Polynomial.evalRingHom (0 : 𝓞 ℚ)) := by
      rw [periodicIdeal_le_iff]
      intro a b _ x
      rw [RingHom.mem_ker, map_sub, hL, hL, Polynomial.coe_evalRingHom, Polynomial.expand_eval,
        Polynomial.expand_eval, zero_pow (Ideal.absNorm_ne_zero_of_nonZeroDivisors a),
        zero_pow (Ideal.absNorm_ne_zero_of_nonZeroDivisors b), sub_self]
    have h1 : (1 : Polynomial (𝓞 ℚ)) ∈ periodicIdeal I Set.univ L := by
      rw [htop]
      exact Submodule.mem_top
    have h0 := hle h1
    rw [RingHom.mem_ker, map_one] at h0
    exact one_ne_zero h0

end LambdaStructures

/-! ### The operations on the ring of the formal module -/

section FormalAdamsHelpers

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- The integral ideal isogeny of the unit ideal is the identity series `T`. -/
private theorem sec11e_idealHom_unit : (M.idealHom 1).toPowerSeries = PowerSeries.X := by
  apply PowerSeries.map_injective (algebraMap (𝓞 H) H) (RingOfIntegers.coe_injective (K := H))
  rw [M.idealHom_map, PowerSeries.map_X, isogenySeries]
  have hσ : g.sigma 1 = 1 := by simp only [Ground.sigma, map_one]
  have hπ : idealPrincipalizer c 1 = 1 := by
    have h := primePairProduct_eq c 1 [] (by simp only [List.map_nil, List.prod_nil])
    exact (congrArg Prod.fst h).symm
  rw [hπ, show ((1 : 𝓞 H) : H) = 1 from rfl, one_smul]
  have hm : (idealLog c).map (g.sigma 1).toRingHom = idealLog c := by
    rw [hσ]
    exact congrFun (show (PowerSeries.map (RingHom.id H) : PowerSeries H → PowerSeries H) = id
      from PowerSeries.map_id) _
  have hsubst (B : PowerSeries H) (hB : B = idealLog c) (hU : IsUnit (PowerSeries.coeff 1 B)) :
      (B.substInvOfIsUnit hU).subst (idealLog c) = PowerSeries.X := by
    subst B
    exact PowerSeries.subst_substInvOfIsUnit_left _ (idealLog_constantCoeff c) hU
  exact hsubst _ hm ((idealLog_coeff_one c (g.sigma 1)) ▸ isUnit_one)

/-- Conjugating the coefficients by `σ_{(1)} = 1` does nothing. -/
private theorem sec11e_map_sigma_one (f : PowerSeries (𝓞 H)) :
    f.map (RingOfIntegers.mapAlgEquiv (g.sigma 1)).toRingHom = f := by
  have hσ : g.sigma 1 = 1 := by simp only [Ground.sigma, map_one]
  rw [hσ]
  ext n
  rw [PowerSeries.coeff_map]
  rfl

/-- Conjugating the coefficients by `σ_{𝔞𝔟}` is conjugating by `σ_𝔟` and then by `σ_𝔞`. -/
private theorem sec11e_map_sigma_mul (a b : (Ideal (𝓞 F))⁰) (f : PowerSeries (𝓞 H)) :
    f.map (RingOfIntegers.mapAlgEquiv (g.sigma (a * b))).toRingHom =
      (f.map (RingOfIntegers.mapAlgEquiv (g.sigma b)).toRingHom).map
        (RingOfIntegers.mapAlgEquiv (g.sigma a)).toRingHom := by
  have hσ : g.sigma (a * b) = g.sigma a * g.sigma b := by simp only [Ground.sigma, map_mul]
  rw [hσ]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  rfl

/-- Since `H/F` is unramified, an element lying in every prime of `B` above `𝔭` lies in `𝔭B`. -/
private theorem sec11e_mem_map_of_forall_liesOver (g : Ground F H) (v : HeightOneSpectrum (𝓞 F))
    (x : 𝓞 H)
    (hx : ∀ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver v.asIdeal → x ∈ w.asIdeal) :
    x ∈ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  have hm : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot v.ne_bot
  obtain ⟨Y, hY⟩ := Ideal.dvd_iff_le.mpr
    (le_sup_right : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤
      Ideal.span {x} ⊔ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)))
  by_cases hYtop : Y = ⊤
  · rw [hYtop, Ideal.mul_top] at hY
    rw [hY]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
  · exfalso
    obtain ⟨m, hmax, hYm⟩ := Ideal.exists_le_maximal Y hYtop
    have hPY : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤ Y :=
      Ideal.le_of_dvd ⟨_, hY.trans (mul_comm _ _)⟩
    have hPm : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤ m := hPY.trans hYm
    have hm0 : m ≠ ⊥ := fun h ↦ hm (le_bot_iff.mp (h ▸ hPm))
    let w : HeightOneSpectrum (𝓞 H) := ⟨m, hmax.isPrime, hm0⟩
    have hw : w.asIdeal.LiesOver v.asIdeal :=
      ⟨v.isMaximal.eq_of_le (Ideal.comap_ne_top _ hmax.ne_top) (Ideal.map_le_iff_le_comap.mp hPm)⟩
    have hXm : Ideal.span {x} ⊔ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤ m :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hx w hw)) hPm
    have hsq : m ^ 2 ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
      have h : m ^ 2 ∣ (Ideal.span {x} ⊔ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) * Y := by
        rw [sq]
        exact mul_dvd_mul (Ideal.dvd_iff_le.mpr hXm) (Ideal.dvd_iff_le.mpr hYm)
      exact h.trans (dvd_of_eq hY.symm)
    let := hw
    let := g.unramified w
    have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal hm
    rw [Ideal.ramificationIdx_eq_one] at he
    have hfin : FiniteMultiplicity m (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) :=
      FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hm0 hmax.isPrime) hm
    have h2 : 2 ≤ multiplicity m (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) :=
      hfin.le_multiplicity_of_pow_dvd hsq
    have he' : multiplicity m (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))) = 1 := he.symm
    omega

end FormalAdamsHelpers

section FormalAdams

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Definition III.3.2.2.2, p. 295, (III.3.2.2.3). The operation on `B⟦T⟧` (`B = 𝓞 H`, regarded as
an `A`-algebra) attached to a nonzero integral ideal `𝔞`: `ψ_𝔞(f)(T) = f^{σ_𝔞}(Φ_𝔞(T))`, where
`f^{σ_𝔞}` applies the Artin automorphism `σ_𝔞` to the coefficients and `Φ_𝔞` is the integral
ideal isogeny of Theorem 1.9. -/
@[expose] def formalAdams (a : (Ideal (𝓞 F))⁰) :
    PowerSeries (𝓞 H) →ₐ[𝓞 F] PowerSeries (𝓞 H) :=
  ((PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero'
      (M.idealHom a).zero_constantCoeff)).restrictScalars (𝓞 F)).comp
    (PowerSeries.mapAlgHom (RingOfIntegers.mapAlgEquiv (g.sigma a)).toAlgHom)

/-- Paper: Complete Definition III.3.2.2.2, p. 295, (III.3.2.2.3). Characterizing lemma:
`ψ_𝔞(f) = f^{σ_𝔞} ∘ Φ_𝔞`. -/
theorem formalAdams_apply (a : (Ideal (𝓞 F))⁰) (f : PowerSeries (𝓞 H)) :
    formalAdams M a f = PowerSeries.subst (M.idealHom a).toPowerSeries
      (f.map (RingOfIntegers.mapAlgEquiv (g.sigma a)).toRingHom) := by
  rw [formalAdams, AlgHom.comp_apply, AlgHom.restrictScalars_apply, PowerSeries.coe_substAlgHom]
  rfl

/-- Paper: Complete Lemma III.3.2.2.3, p. 295. The unit ideal acts as the identity (`σ_{(1)} = 1`,
`Φ_{(1)}(T) = T`). -/
theorem formalAdams_one : formalAdams M 1 = 1 := by
  apply AlgHom.ext
  intro f
  rw [formalAdams_apply, sec11e_idealHom_unit, sec11e_map_sigma_one, AlgHom.one_apply]
  exact PowerSeries.X_subst f

/-- Paper: Complete Lemma III.3.2.2.3, p. 295. The operations compose by ideal multiplication:
`ψ_𝔞 ψ_𝔟 = ψ_{𝔞𝔟}`, from the twisted composition formula of Theorem 1.9. -/
theorem formalAdams_mul (a b : (Ideal (𝓞 F))⁰) :
    formalAdams M (a * b) = formalAdams M a * formalAdams M b := by
  apply AlgHom.ext
  intro f
  have ha : PowerSeries.HasSubst (M.idealHom a).toPowerSeries :=
    .of_constantCoeff_zero' (M.idealHom a).zero_constantCoeff
  have hb : PowerSeries.HasSubst (M.idealHom b).toPowerSeries :=
    .of_constantCoeff_zero' (M.idealHom b).zero_constantCoeff
  have hb' : PowerSeries.HasSubst ((M.idealHom b).toPowerSeries.map
      (RingOfIntegers.mapAlgEquiv (g.sigma a)).toRingHom) :=
    .of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (M.idealHom b).zero_constantCoeff,
        map_zero])
  have hm : PowerSeries.map (RingOfIntegers.mapAlgEquiv (g.sigma a)).toRingHom
        (PowerSeries.subst (M.idealHom b).toPowerSeries
          (f.map (RingOfIntegers.mapAlgEquiv (g.sigma b)).toRingHom)) =
      PowerSeries.subst ((M.idealHom b).toPowerSeries.map
          (RingOfIntegers.mapAlgEquiv (g.sigma a)).toRingHom)
        ((f.map (RingOfIntegers.mapAlgEquiv (g.sigma b)).toRingHom).map
          (RingOfIntegers.mapAlgEquiv (g.sigma a)).toRingHom) :=
    PowerSeries.map_subst hb _
  rw [AlgHom.mul_apply, formalAdams_apply, formalAdams_apply, formalAdams_apply, M.idealHom_mul,
    hm, PowerSeries.subst_comp_subst_apply hb' ha, sec11e_map_sigma_mul]

section FormalAdamsFrobeniusHelpers

/-- Modulo a prime `𝔓` of `B` above `𝔭`, `ψ_𝔭(f) = f^{N𝔭}`: the Artin automorphism reduces to
the `N𝔭`-power Frobenius and `Φ_𝔭` reduces to `T^{N𝔭}` (Theorem 1.9). -/
private theorem sec11e_frobenius_residue (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal.LiesOver v.asIdeal) (f : PowerSeries (𝓞 H)) :
    PowerSeries.map (Ideal.Quotient.mk w.asIdeal)
      (formalAdams M (primeIdeal v) f - f ^ Ideal.absNorm v.asIdeal) = 0 := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Field (𝓞 H ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have hvw : v.asIdeal ≤ Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) w.asIdeal := hw.over.le
  have hchar : CharP (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) := ringChar.charP _
  obtain ⟨n, hp, hcard⟩ := FiniteField.card (𝓞 F ⧸ v.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal))
  have hcharw : CharP (𝓞 H ⧸ w.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) :=
    charP_of_injective_ringHom
      (Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 H)) hvw).injective _
  have hexp : ExpChar (𝓞 H ⧸ w.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) := ExpChar.prime hp
  have hq : Ideal.absNorm v.asIdeal = ringChar (𝓞 F ⧸ v.asIdeal) ^ (n : ℕ) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard]
  have hΦ : PowerSeries.HasSubst (M.idealHom (primeIdeal v)).toPowerSeries :=
    .of_constantCoeff_zero' (M.idealHom _).zero_constantCoeff
  have hsub : PowerSeries.map (Ideal.Quotient.mk w.asIdeal)
        (PowerSeries.subst (M.idealHom (primeIdeal v)).toPowerSeries
          (f.map (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom)) =
      PowerSeries.subst ((M.idealHom (primeIdeal v)).toPowerSeries.map
          (Ideal.Quotient.mk w.asIdeal))
        ((f.map (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom).map
          (Ideal.Quotient.mk w.asIdeal)) :=
    PowerSeries.map_subst hΦ _
  have hcoef : (f.map (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v))).toRingHom).map
        (Ideal.Quotient.mk w.asIdeal) =
      (f.map (Ideal.Quotient.mk w.asIdeal)).map
        (iterateFrobenius (𝓞 H ⧸ w.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) n) := by
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
      PowerSeries.coeff_map, iterateFrobenius_def, ← hq, ← map_pow, Ideal.Quotient.eq]
    have h := g.arithmetic v w hw (PowerSeries.coeff k f)
    rwa [← hw.over, ← Ideal.absNorm_eq_natCard] at h
  have hq0 : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)
  have key : ∀ (q : ℕ) (hq0 : q ≠ 0), q = ringChar (𝓞 F ⧸ v.asIdeal) ^ (n : ℕ) →
      PowerSeries.map (iterateFrobenius (𝓞 H ⧸ w.asIdeal) (ringChar (𝓞 F ⧸ v.asIdeal)) n)
        (PowerSeries.expand q hq0 (f.map (Ideal.Quotient.mk w.asIdeal))) =
      f.map (Ideal.Quotient.mk w.asIdeal) ^ q := by
    rintro q hq0 rfl
    exact PowerSeries.map_iterateFrobenius_expand _ hp.ne_zero _ n
  rw [map_sub, map_pow, formalAdams_apply, hsub, M.primeHom_reduction v w hw, hcoef,
    ← PowerSeries.expand_apply _ hq0, ← PowerSeries.map_expand, sub_eq_zero]
  exact key _ hq0 hq

end FormalAdamsFrobeniusHelpers

/-- Paper: Complete Lemma III.3.2.2.3, p. 295. At a prime `𝔭` with `q = N𝔭`, `ψ_𝔭(f) ≡ f^q mod 𝔭B⟦T⟧`. -/
theorem formalAdams_frobenius (v : HeightOneSpectrum (𝓞 F)) (f : PowerSeries (𝓞 H)) :
    formalAdams M (primeIdeal v) f - f ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (algebraMap (𝓞 F) (PowerSeries (𝓞 H))) := by
  have hmap : v.asIdeal.map (algebraMap (𝓞 F) (PowerSeries (𝓞 H))) =
      (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H))).map (MvPowerSeries.C (σ := Unit) (R := 𝓞 H)) := by
    rw [Ideal.map_map]
    exact congrArg (fun φ ↦ Ideal.map φ v.asIdeal)
      (RingHom.ext fun a ↦ MvPowerSeries.algebraMap_apply)
  rw [hmap]
  refine (MvPowerSeries.mem_map_C_iff_of_fg (IsNoetherian.noetherian _)).mpr fun m ↦ ?_
  refine sec11e_mem_map_of_forall_liesOver g v _ fun w hw ↦ ?_
  have h := congrArg (MvPowerSeries.coeff m) (sec11e_frobenius_residue M v w hw f)
  rw [map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

/-- Paper: Complete Lemma III.3.2.2.3, p. 295. The operations (III.3.2.2.3) give a `Λ_A`-structure on `B⟦T⟧`. -/
@[expose] def formalLambdaStructure : LambdaAStructure F (PowerSeries (𝓞 H)) where
  psi :=
    { toFun := formalAdams M
      map_one' := formalAdams_one M
      map_mul' := formalAdams_mul M }
  frobenius := formalAdams_frobenius M

/-- Paper: Complete Lemma III.3.2.2.3, p. 295. The operations of `formalLambdaStructure` are (III.3.2.2.3). -/
theorem formalLambdaStructure_psi (a : (Ideal (𝓞 F))⁰) :
    (formalLambdaStructure M).psi a = formalAdams M a :=
  rfl

/-- Paper: Complete Definition III.3.2.2.2, p. 295, (III.3.2.2.3). Evaluation witness that `formalAdams` is
nontrivial: on the rational integral model of `rationalLocalExample` (Sec1), at the prime
`𝔭 = (2)` (`σ_𝔭 = 1` on `ℚ`, `Φ_𝔭(T) = 2T - T^2`), `ψ_𝔭(T) = 2T - T^2 ≠ T`. -/
theorem formalAdams_rationalWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)), v.asIdeal.absNorm = 2 ∧
      formalAdams M (primeIdeal v) PowerSeries.X = 2 * PowerSeries.X - PowerSeries.X ^ 2 := by
  obtain ⟨g, c, v, -, M, -, hv, hΦ, -⟩ := rationalLocalExample
  refine ⟨g, c, M, v, hv, ?_⟩
  rw [formalAdams_apply, PowerSeries.map_X, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' (M.idealHom _).zero_constantCoeff), hΦ]

end FormalAdams

end Masullo.ADIII
