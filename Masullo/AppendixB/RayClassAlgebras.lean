module

public import Masullo.AppendixB.FullLambdaSchemes
public import Masullo.PartIII.Chapter2.PointField.Stabilizers
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.AppendixB.RayClassAlgebras_Imports

/-! Complete, Appendix B, §B.1.2, p. 601. Signed ray fields, the Deligne–Ribet action,
and the generic and integral ray class algebras. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### Section B.1.2: Maximal integral `Λ_A`-orders and integral ray class algebras `R(𝔣)` -/

section RayClassAlgebras

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Nonzero integral ideals dividing a given nonzero
ideal `I`. -/
@[expose] def IdealDivisor {F : Type u} [Field F] [NumberField F] (I : (Ideal (𝓞 F))⁰) : Type u :=
  { D : (Ideal (𝓞 F))⁰ // D.val ∣ I.val }

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Every nonzero ideal of `𝓞_F` has only finitely many
divisors. -/
theorem idealDivisor_finite {F : Type u} [Field F] [NumberField F] (I : (Ideal (𝓞 F))⁰) :
    Finite (IdealDivisor I) := by
  let _ := UniqueFactorizationMonoid.fintypeSubtypeDvd I.val (nonZeroDivisors.ne_zero I.property)
  let f : IdealDivisor I → { D : Ideal (𝓞 F) // D ∣ I.val } := fun D ↦ ⟨D.val.val, D.property⟩
  exact Finite.of_injective f fun D E h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.val) h))

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Existence and uniqueness of the cofactor `I / D`
for `D ∣ I` in the Dedekind domain `𝓞_F`. -/
theorem existsUnique_idealDiv {F : Type u} [Field F] [NumberField F]
    (I D : (Ideal (𝓞 F))⁰) (hD : D.val ∣ I.val) :
    ∃! J : (Ideal (𝓞 F))⁰, D * J = I := by
  have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  obtain ⟨J, hJ⟩ := hD
  have hJ0 : J ≠ 0 := fun h ↦ hI0 (by rw [hJ, h, mul_zero])
  refine ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Subtype.ext hJ.symm, fun K hK ↦ ?_⟩
  exact Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero D.property)
    ((congrArg Subtype.val hK).trans hJ))

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. The cofactor `I / D` of a divisor `D ∣ I`. -/
@[expose] def idealDiv {F : Type u} [Field F] [NumberField F]
    (I D : (Ideal (𝓞 F))⁰) (hD : D.val ∣ I.val) : (Ideal (𝓞 F))⁰ :=
  (existsUnique_idealDiv I D hD).exists.choose

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Characterizing lemma: `D * (I / D) = I`. -/
theorem mul_idealDiv {F : Type u} [Field F] [NumberField F]
    (I D : (Ideal (𝓞 F))⁰) (hD : D.val ∣ I.val) :
    D * idealDiv I D hD = I :=
  (existsUnique_idealDiv I D hD).exists.choose_spec

/-- Paper: Complete B.1.2, pp. 601–602. An `A`-subalgebra `O` of an `F`-algebra `E` equipped with
commuting `F`-algebra endomorphisms `ψ_𝔞` is an integral `Λ_A`-subring when every element of `O`
is integral over `A` and `ψ` restricts to a `Λ_A`-structure (`LambdaAStructure F O`) on `O`. -/
@[expose] def IsIntegralLambdaSubring {E : Type u} [CommRing E] [Algebra F E]
    [Algebra (𝓞 F) E] [IsScalarTower (𝓞 F) F E]
    (ψ : (Ideal (𝓞 F))⁰ →* (E →ₐ[F] E)) (O : Subalgebra (𝓞 F) E) : Prop :=
  (∀ x ∈ O, IsIntegral (𝓞 F) x) ∧
    ∃ L : LambdaAStructure F O, ∀ (a : (Ideal (𝓞 F))⁰) (x : O), (L.psi a x : E) = ψ a x.val

/-- Paper: Complete B.1.2, pp. 601, 605. An `A`-subalgebra `O` of `(E, ψ)` is the maximal
integral `Λ_A`-order in `E` if it is an integral `Λ_A`-subring spanning `E` over `F` and
containing every integral `Λ_A`-subring of `(E, ψ)`. -/
@[expose] def IsMaximalIntegralLambdaOrder {E : Type u} [CommRing E] [Algebra F E]
    [Algebra (𝓞 F) E] [IsScalarTower (𝓞 F) F E]
    (ψ : (Ideal (𝓞 F))⁰ →* (E →ₐ[F] E)) (O : Subalgebra (𝓞 F) E) : Prop :=
  IsIntegralLambdaSubring F ψ O ∧
    Submodule.span F (O : Set E) = ⊤ ∧
    ∀ O' : Subalgebra (𝓞 F) E, IsIntegralLambdaSubring F ψ O' → O' ≤ O

/-- Paper: Complete B.1.2, p. 601. For every modulus `(I, S)` of a number field `F` and algebraic
closure `Ω`, there is a unique intermediate field `F(𝔣) ≤ Ω` satisfying `IsSignedRayField I S`.
This is the signed ray field characterization from Part III. -/
theorem existsUnique_isSignedRayField (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃! K : IntermediateField F Ω, IsSignedRayField I S K :=
  Masullo.ADIII.signedRayField_existsUnique F Ω I S

/-- Paper: Complete B.1.2, p. 601. The ray class field `F(𝔣) = F_{I, S}` inside `Ω`. -/
@[expose] def rayClassField (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IntermediateField F Ω :=
  (existsUnique_isSignedRayField F Ω I S).exists.choose

/-- Paper: Complete B.1.2, p. 601. Characterizing lemma: `rayClassField F Ω I S` satisfies
`IsSignedRayField I S`. -/
theorem rayClassField_spec (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IsSignedRayField I S (rayClassField F Ω I S) :=
  (existsUnique_isSignedRayField F Ω I S).exists.choose_spec

/-- Paper: Complete B.1.2, p. 601 and B.2.1, (B.2.1.2), p. 603. By Artin reciprocity, the degree
`[F(𝔣) : F]` equals the ray class number `#Cl_𝔣(F)`. -/
theorem rayClassField_finrank_eq_card (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Module.finrank F (rayClassField F Ω I S) = Nat.card (RayClassGroup I S) := by
  have hK := rayClassField_spec F Ω I S
  have : FiniteDimensional F (rayClassField F Ω I S) := hK.1
  have : IsAbelianGalois F (rayClassField F Ω I S) := hK.2.1
  obtain ⟨art, -, hsurj, hker⟩ := exists_isRayArtinMap (rayClassField F Ω I S) hK
  rw [← IsGalois.card_aut_eq_finrank]
  refine (Nat.card_congr ?_).symm
  exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective art hsurj)).toEquiv

section RayClassRepresentatives

variable {F : Type u} [Field F] [NumberField F]
variable (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Finiteness from the residue and sign sequence, independently of Artin reciprocity. -/
private theorem finite_rayClassGroup : Finite (RayClassGroup I S) := by
  have : Finite (𝓞 F ⧸ I.val) := Ring.HasFiniteQuotients.finiteQuotient
    (by rw [Ne, ← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I.property)
  have : Finite (rayForget I S).ker := by
    rw [← rayDelta_range]
    exact Finite.of_surjective _ (rayDelta I S).rangeRestrict_surjective
  have : Finite (RayClassGroup I S ⧸ (rayForget I S).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (rayForget I S))
  exact Finite.of_subgroup_quotient (rayForget I S).ker

private def coprimeClass (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) : RayClassGroup I S :=
  RayClassGroup.mk I S ⟨FractionalIdeal.mk0 F a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩

private theorem coprimeClass_one : coprimeClass I S 1 isCoprime_one_left = 1 :=
  (congrArg (RayClassGroup.mk I S) (Subtype.ext (map_one (FractionalIdeal.mk0 F)))).trans
    (map_one _)

private theorem coprimeClass_mul {a b : (Ideal (𝓞 F))⁰}
    (ha : IsCoprime a.val I.val) (hb : IsCoprime b.val I.val) :
    coprimeClass I S (a * b) (ha.mul_left hb) = coprimeClass I S a ha * coprimeClass I S b hb := by
  rw [coprimeClass, coprimeClass, coprimeClass, ← map_mul]
  exact congrArg _ (Subtype.ext (map_mul (FractionalIdeal.mk0 F) a b))

/-- The integral representatives generate the group. Finiteness realizes inverses by powers. -/
private theorem exists_coprimeClass (x : RayClassGroup I S) :
    ∃ (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val), coprimeClass I S a ha = x := by
  have : Finite (RayClassGroup I S) := finite_rayClassGroup I S
  obtain ⟨⟨J, hJ⟩, rfl⟩ := RayClassGroup.mk_surjective I S x
  induction hJ using Subgroup.closure_induction with
  | mem J h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a, ha, rfl⟩
  | one =>
    exact ⟨1, isCoprime_one_left, (coprimeClass_one I S).trans (map_one (RayClassGroup.mk I S)).symm⟩
  | mul J K hJ hK ihJ ihK =>
    obtain ⟨a, ha, ea⟩ := ihJ
    obtain ⟨b, hb, eb⟩ := ihK
    refine ⟨a * b, ha.mul_left hb, ?_⟩
    rw [coprimeClass_mul I S ha hb, ea, eb, ← map_mul]
    rfl
  | inv J hJ ih =>
    obtain ⟨a, ha, ea⟩ := ih
    let y := coprimeClass I S a ha
    let n := orderOf y - 1
    have hy : y ^ n = y⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos y), pow_orderOf_eq_one]
    refine ⟨a ^ n, ha.pow_left, Eq.trans ?_ (hy.trans ?_)⟩
    · dsimp only [y, coprimeClass]
      rw [← map_pow (RayClassGroup.mk I S)]
      exact congrArg _ (Subtype.ext (map_pow (FractionalIdeal.mk0 F) a n))
    · dsimp only [y]
      rw [ea, ← map_inv]
      rfl

private theorem dr_same_gcd {a b : (Ideal (𝓞 F))⁰}
    (h : DeligneRibet.mk I S a = DeligneRibet.mk I S b) : a.val ⊔ I.val = b.val ⊔ I.val := by
  obtain ⟨_, _, _, _, ha, hb, -⟩ := (DeligneRibet.mk_eq_mk_iff I S a b).mp h
  exact ha.symm.trans hb

variable {I} {D J : (Ideal (𝓞 F))⁰}

private theorem dr_factor_gcd (hI : D * J = I) {a : (Ideal (𝓞 F))⁰} :
    IsCoprime a.val J.val ↔ D.val = (D * a).val ⊔ I.val := by
  rw [Ideal.isCoprime_iff_sup_eq, ← hI, Submonoid.coe_mul, Submonoid.coe_mul, ← Ideal.mul_sup]
  exact ⟨fun h ↦ by rw [h, Ideal.mul_top], fun h ↦
    mul_left_cancel₀ (nonZeroDivisors.ne_zero D.property) (h.symm.trans (Ideal.mul_top _).symm)⟩

/-- At a fixed gcd, the relation is exactly equality of the classes of the cofactors. -/
private theorem dr_factor_eq_iff (hI : D * J = I) {a b : (Ideal (𝓞 F))⁰}
    (ha : IsCoprime a.val J.val) (hb : IsCoprime b.val J.val) :
    DeligneRibet.mk I S (D * a) = DeligneRibet.mk I S (D * b) ↔
      coprimeClass J S a ha = coprimeClass J S b hb := by
  rw [DeligneRibet.mk_eq_mk_iff, coprimeClass, coprimeClass, ← div_eq_one, ← map_div,
    RayClassGroup.mk_eq_one_iff]
  constructor
  · rintro ⟨E, K, c, d, hE, -, hK, hc, hd, hr⟩
    have e : E = D := Subtype.ext (hE.trans ((dr_factor_gcd hI).mp ha).symm)
    subst E
    have ek := mul_left_cancel (hK.symm.trans hI.symm)
    have ec := mul_left_cancel hc
    have ed := mul_left_cancel hd
    subst K c d
    exact hr
  · exact fun h ↦ ⟨D, J, a, b, (dr_factor_gcd hI).mp ha, (dr_factor_gcd hI).mp hb,
      hI.symm, rfl, rfl, h⟩

private theorem exists_drFiber (hI : D * J = I) :
    ∃ f : RayClassGroup J S → DeligneRibet I S, Function.Injective f ∧
      ∀ (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val J.val),
        f (coprimeClass J S a ha) = DeligneRibet.mk I S (D * a) := by
  choose a ha ea using exists_coprimeClass J S
  refine ⟨fun x ↦ DeligneRibet.mk I S (D * a x), fun x y h ↦ ?_, fun b hb ↦ ?_⟩
  · exact (ea x).symm.trans (((dr_factor_eq_iff S hI (ha x) (ha y)).mp h).trans (ea y))
  · exact (dr_factor_eq_iff S hI (ha _) hb).mpr (ea _)

end RayClassRepresentatives

/-- Paper: Complete B.1.2, p. 601. The group of units of the Deligne–Ribet monoid `DR(𝔣)` is
canonically isomorphic to the ray class group `Cl_𝔣(F)`, identifying the class of an integral
ideal `𝔞` prime to `I` in `Cl_𝔣(F)` with `[𝔞] ∈ DR(𝔣)ˣ`. -/
theorem exists_rayClassGroupEquivDeligneRibetUnits
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ e : RayClassGroup I S ≃* (DeligneRibet I S)ˣ,
      ∀ (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val),
        (e (RayClassGroup.mk I S ⟨FractionalIdeal.mk0 F a,
          Subgroup.subset_closure ⟨a, ha, rfl⟩⟩) : DeligneRibet I S) = DeligneRibet.mk I S a := by
  obtain ⟨f, hf, h⟩ := exists_drFiber S (one_mul I)
  have hmk (a : (Ideal (𝓞 F))⁰) (ha : IsCoprime a.val I.val) :
      f (coprimeClass I S a ha) = DeligneRibet.mk I S a := (h a ha).trans (by rw [one_mul])
  let g : RayClassGroup I S →* DeligneRibet I S :=
    { toFun := f
      map_one' := by rw [← coprimeClass_one I S, hmk, map_one]
      map_mul' := by
        intro x y
        obtain ⟨a, ha, rfl⟩ := exists_coprimeClass I S x
        obtain ⟨b, hb, rfl⟩ := exists_coprimeClass I S y
        rw [← coprimeClass_mul, hmk, hmk, hmk, map_mul] }
  have hbij : Function.Bijective g.toHomUnits := by
    refine ⟨fun _ _ e ↦ hf (congrArg Units.val e), fun u ↦ ?_⟩
    obtain ⟨a, ea⟩ := DeligneRibet.mk_surjective I S u.val
    obtain ⟨b, eb⟩ := DeligneRibet.mk_surjective I S (↑u⁻¹)
    have he : DeligneRibet.mk I S (a * b) = DeligneRibet.mk I S 1 := by
      rw [map_mul, ea, eb, Units.mul_inv, map_one]
    have hab : IsCoprime (a.val * b.val) I.val :=
      Ideal.isCoprime_iff_sup_eq.mpr ((dr_same_gcd I S he).trans
        (isCoprime_one_left : IsCoprime (1 : Ideal (𝓞 F)) I.val).sup_eq)
    exact ⟨_, Units.ext ((hmk a hab.of_mul_left_left).trans ea)⟩
  exact ⟨MulEquiv.ofBijective g.toHomUnits hbij, hmk⟩

section RayFieldRamification

variable {K L F E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Field E] [NumberField E]

/-- The splitting test, stated independently of an ambient algebraic closure. -/
private def signedGenerator (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal})
    (p : Ideal (𝓞 K)) : Prop :=
  ∃ a : 𝓞 K, Ideal.span {a} = p ∧ a - 1 ∈ I.val ∧
    ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a

private def rayLaw (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) (L : Type*) [Field L] [Algebra K L] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ I.val →
    ((v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L ↔ signedGenerator I S v.asIdeal) ∧
    ∀ (Q : Ideal (𝓞 L)) (_hQ : Q.IsPrime), Q.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 K) Q

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields in
/-- Tau Ceti constructs its class fields over number fields in universe zero. -/
private theorem small_rayLaw {k : Type} [Field k] [NumberField k] (I : (Ideal (𝓞 k))⁰)
    (S : Set {τ : InfinitePlace k // τ.IsReal}) :
    ∃ (l : Type) (_ : Field l) (_ : NumberField l) (_ : Algebra k l),
      IsAbelianGalois k l ∧ rayLaw I S l := by
  classical
  let m : Modulus k := ⟨I.val, nonZeroDivisors.ne_zero I.property, S.toFinite.toFinset⟩
  refine ⟨TauCeti.ClassFieldTheory.rayClassField m, inferInstance, inferInstance, inferInstance,
    inferInstance, fun v hv ↦ ?_⟩
  let p : integralIdealsPrimeTo m := ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨v.ne_bot, (primeIdeal_isCoprime_of_not_dvd v hv).sup_eq⟩)⟩
  have hp : p.val.IsMaximal := v.isMaximal
  have hm := isAdmissibleModulus_rayClassField m
  refine ⟨?_, fun Q hQ hQv ↦ hm.isUnramifiedAt_of_integralIdealsPrimeTo p Q⟩
  refine (ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one hm p).trans ?_
  rw [← rayClassArtinEquiv_apply, map_eq_one_iff _ (rayClassArtinEquiv m).injective,
    idealClass_eq_one_iff_exists_generator]
  have hmS (w) : w ∈ m.infinitePart ↔ w ∈ S := Set.Finite.mem_toFinset _
  simp only [hmS]
  exact ⟨fun ⟨a, ha, hs, e⟩ ↦ ⟨a, e.symm, ha, hs⟩, fun ⟨a, e, ha, hs⟩ ↦ ⟨a, ha, hs, e.symm⟩⟩

private theorem comap_ne_bot {R T : Type*} [CommRing R] [CommRing T] (f : R ≃+* T)
    {P : Ideal T} (hP : P ≠ ⊥) : P.comap f ≠ ⊥ := by
  intro h
  apply hP
  rw [← Ideal.map_comap_of_surjective f f.surjective P, h, Ideal.map_bot]

private def pullReal (f : K ≃+* F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    {τ : InfinitePlace K // τ.IsReal} :=
  ⟨τ.val.comap (f : K →+* F), (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩

private theorem signedGenerator_comap (f : K ≃+* F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (p : Ideal (𝓞 F)) :
    signedGenerator ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
      mem_nonZeroDivisors_of_ne_zero (comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
      (pullReal f '' S) (p.comap (RingOfIntegers.mapRingEquiv f)) ↔ signedGenerator I S p := by
  let e := RingOfIntegers.mapRingEquiv f
  have span (a : 𝓞 K) : Ideal.span {a} = p.comap e ↔ Ideal.span {e a} = p := by
    have h : Ideal.map e (Ideal.span {a}) = Ideal.span {e a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← h]
    exact ⟨fun he ↦ he.symm ▸ Ideal.map_comap_of_surjective e e.surjective p, fun he ↦
      (Ideal.comap_map_of_bijective e e.bijective).symm.trans (congrArg (Ideal.comap e) he)⟩
  have sign (a : 𝓞 K) (τ : {τ : InfinitePlace F // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (pullReal f τ).property a =
        InfinitePlace.embedding_of_isReal τ.property (e a) := by
    dsimp only [pullReal]
    rw [InfinitePlace.embedding_of_isReal_comap (f : K →+* F) τ.property]
    rfl
  have mem (a : 𝓞 K) : a - 1 ∈ I.val.comap e ↔ e a - 1 ∈ I.val := by
    rw [Ideal.mem_comap, map_sub, map_one]
  constructor
  · rintro ⟨a, ha, hI, hs⟩
    exact ⟨e a, (span a).mp ha, (mem a).mp hI, fun τ hτ ↦
      (sign a τ) ▸ hs _ (Set.mem_image_of_mem _ hτ)⟩
  · rintro ⟨b, hb, hI, hs⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    refine ⟨a, (span a).mpr hb, (mem a).mpr hI, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    rw [sign]
    exact hs τ hτ

variable [Algebra K L] [Algebra F E]

private theorem comap_over_iff (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) (Q : Ideal (𝓞 E)) :
    (Q.comap (RingOfIntegers.mapRingEquiv g)).LiesOver (p.comap (RingOfIntegers.mapRingEquiv f)) ↔
      Q.LiesOver p := by
  have hu : (Q.comap (RingOfIntegers.mapRingEquiv g)).under (𝓞 K) =
      (Q.under (𝓞 F)).comap (RingOfIntegers.mapRingEquiv f) := by
    ext a
    exact Iff.of_eq (congrArg (fun x ↦ x ∈ Q)
      (RingHom.congr_fun (RingEquiv.algebraMap_comp_mapRingEquiv f g he) a).symm)
  exact ⟨fun h ↦ ⟨Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv f).surjective
    (h.over.trans hu)⟩, fun h ↦ ⟨(congrArg _ h.over).trans hu.symm⟩⟩

private theorem ncard_comap_primesOver (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) :
    (p.primesOver (𝓞 E)).ncard =
      ((p.comap (RingOfIntegers.mapRingEquiv f)).primesOver (𝓞 L)).ncard := by
  let e := RingOfIntegers.mapRingEquiv g
  refine Set.ncard_congr (fun Q _ ↦ Q.comap e)
    (fun Q hQ ↦ ⟨hQ.1.comap e, (comap_over_iff f g he p Q).mpr hQ.2⟩)
    (fun _ _ _ _ h ↦ Ideal.comap_injective_of_surjective e e.surjective h) ?_
  rintro q ⟨hq, hover⟩
  have h := Ideal.comap_map_of_bijective e e.bijective (I := q)
  exact ⟨q.map e, ⟨Ideal.map_isPrime_of_equiv e, (comap_over_iff f g he p _).mp
    (h.symm ▸ hover)⟩, h⟩

private theorem rayLaw_transport (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c))
    [IsAbelianGalois K L] [IsAbelianGalois F E] (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (h : rayLaw ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
      mem_nonZeroDivisors_of_ne_zero (comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
      (pullReal f '' S) L) : rayLaw I S E := by
  intro v hv
  let e := RingOfIntegers.mapRingEquiv f
  let p : HeightOneSpectrum (𝓞 K) := ⟨v.asIdeal.comap e, v.isPrime.comap e, comap_ne_bot e v.ne_bot⟩
  have hp : ¬ p.asIdeal ∣ I.val.comap e := by
    intro hd
    apply hv
    have hh := Ideal.map_mono (f := e) (Ideal.le_of_dvd hd)
    rw [Ideal.map_comap_of_surjective e e.surjective] at hh
    exact Ideal.dvd_iff_le.mpr (hh.trans_eq (Ideal.map_comap_of_surjective e e.surjective _))
  obtain ⟨hs, hu⟩ := h p hp
  refine ⟨?_, fun Q hQ hQv ↦ ?_⟩
  · have hd : Module.finrank F E = Module.finrank K L := by
      rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
      exact Nat.card_congr (RingEquiv.algAutCongr f g he).toEquiv.symm
    rw [ncard_comap_primesOver f g he, hd]
    exact hs.trans (signedGenerator_comap f I S _)
  · exact (RingEquiv.isUnramifiedAt_iff_of_eq_comap (q := Q) (RingOfIntegers.mapRingEquiv f)
      (RingOfIntegers.mapRingEquiv g) (RingEquiv.algebraMap_comp_mapRingEquiv f g he) rfl).mp
        (hu _ (hQ.comap _) ((comap_over_iff f g he _ _).mpr hQv))

end RayFieldRamification

section RayFieldAction

variable {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]

/-- Identify the transported field with the specified one by the splitting test. -/
private theorem rayClassField_unramified (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ I.val) (Q : Ideal (𝓞 (rayClassField K E I S))) (hQ : Q.IsPrime)
    (hQv : Q.LiesOver v.asIdeal) : Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have : Small.{0} K := Module.Finite.small ℚ K
  let k := Shrink.{0} K
  let f : k ≃+* K := Shrink.ringEquiv K
  have : NumberField k := NumberField.of_ringEquiv K k f.symm
  let J : (Ideal (𝓞 k))⁰ := ⟨I.val.comap (RingOfIntegers.mapRingEquiv f),
    mem_nonZeroDivisors_of_ne_zero (comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩
  obtain ⟨L, _, _, _, hab, hL⟩ := small_rayLaw J (pullReal f '' S)
  let : Algebra K L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  let i := IsAlgClosed.lift (R := K) (S := L) (M := E)
  let g := i.equivFieldRange.toRingEquiv
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ g
  have he (c : k) : g (algebraMap k L c) = algebraMap K i.fieldRange (f c) := by
    rw [← i.equivFieldRange.commutes (f c)]
    exact congrArg i.equivFieldRange (congrArg (algebraMap k L) (f.symm_apply_apply c).symm)
  have he' := IsAbelianGalois.of_equiv_equiv f g (RingHom.ext fun c ↦ (he c).symm)
  have h := rayLaw_transport f g he I S hL
  have eq : i.fieldRange = rayClassField K E I S :=
    (existsUnique_isSignedRayField K E I S).unique
      ⟨inferInstance, he', fun v hv ↦ (h v hv).1⟩ (rayClassField_spec K E I S)
  have law : rayLaw I S (rayClassField K E I S) := eq ▸ h
  exact (law v hv).2 Q hQ hQv

/-- An arithmetic Frobenius in the integral closure over the base is also a Frobenius
on the absolute ring of integers. -/
private theorem rayFrobeniusOnIntegers {v : HeightOneSpectrum (𝓞 K)} {τ : Gal(E/K)}
    (hτ : IsFrobeniusAbove τ v) :
    ∃ Q : Ideal (𝓞 E), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt Q := by
  obtain ⟨P, hP, hPv, hτP⟩ := hτ
  let j : 𝓞 E →+* integralClosure (𝓞 K) E :=
    (algebraMap (𝓞 E) E).codRestrict (integralClosure (𝓞 K) E) fun x ↦
      x.isIntegral_coe.tower_top
  have hunder : (P.comap j).under (𝓞 K) = P.under (𝓞 K) := by
    ext a
    exact Iff.rfl
  refine ⟨P.comap j, hP.comap j, ⟨hPv.over.trans hunder.symm⟩, fun x ↦ ?_⟩
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  exact hτP (j x)

/-- Chebotarev realizes the restriction of an arbitrary automorphism by a Frobenius
away from the given level. The same argument works for a compositum of ray fields. -/
private theorem rayFrobeniusLift (I : (Ideal (𝓞 K))⁰) (M : IntermediateField K E)
    [FiniteDimensional K M] [IsAbelianGalois K M] (σ : Gal(E/K)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (_ : ¬ v.asIdeal ∣ I.val) (Q : Ideal (𝓞 E)),
      Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧ ∃ τ : Gal(E/K),
      (RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt Q ∧ σ⁻¹ * τ ∈ M.fixingSubgroup := by
  classical
  have : NumberField M := NumberField.of_module_finite K M
  let T := {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ I.val}
  have hT : T.Finite := Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨v, hv, hvT⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K M
    (ConjClasses.mk (AlgEquiv.restrictNormalHom M σ))).sdiff hT).nonempty
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAbove (Ω := E) v
  obtain ⟨Q, hQ, hQv, hτQ⟩ := rayFrobeniusOnIntegers hτ
  have hQ'M : (Q.under (𝓞 M)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_under (A := 𝓞 K) (B := 𝓞 M) Q).symm⟩
  have hur : ∀ (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) P := fun P _ _ ↦
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv P
  have hτM : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom M τ) (Q.under (𝓞 M)) :=
    IsArithFrobAt.restrictNormal (M := M) hτQ
  have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur _ hτM
  have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom M τ) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom M σ) := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem hv
  have heq : AlgEquiv.restrictNormalHom M τ = AlgEquiv.restrictNormalHom M σ := by
    obtain ⟨γ, hγ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
    rw [← hγ, mul_comm' γ, mul_inv_cancel_right]
  have hker : σ⁻¹ * τ ∈ M.fixingSubgroup :=
    M.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).mp heq
  exact ⟨v, hvT, Q, hQ, hQv, τ, hτQ, hker⟩

/-- Artin reciprocity in the direction from the finite Galois group to the monoid units. -/
private theorem exists_rayArtinInverse (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) (L : IntermediateField K E)
    (hL : IsSignedRayField I S L) :
    ∃ e : Gal(L/K) ≃* (DeligneRibet I S)ˣ, ∀ (v : HeightOneSpectrum (𝓞 K))
      (_ : ¬ v.asIdeal ∣ I.val) (Q : Ideal (𝓞 L)) (_hQ : Q.IsPrime), Q.LiesOver v.asIdeal →
      Algebra.IsUnramifiedAt (𝓞 K) Q → ∀ σ : Gal(L/K), IsArithFrobAt (𝓞 K) σ Q →
      (e σ : DeligneRibet I S) = DeligneRibet.mk I S (primeIdeal v) := by
  have := hL.1
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨art, hart, hsurj, hker⟩ := exists_isRayArtinMap L hL
  let A : RayClassGroup I S ≃* Gal(L/K) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective art hsurj)
  have ha (x : idealsPrimeToLevel I) : A (RayClassGroup.mk I S x) = art x := rfl
  obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits K I S
  refine ⟨A.symm.trans e, fun v hv Q hQ hover hur σ hσ ↦ ?_⟩
  have hs : σ = art (primeToLevel I v hv) :=
    isArithFrobAt_eq_of_isUnramifiedAt hσ (hart v hv Q hQ hover)
  rw [hs, ← ha, MulEquiv.trans_apply, A.symm_apply_apply]
  exact he _ (primeIdeal_isCoprime_of_not_dvd v hv)

end RayFieldAction

/-- Paper: Complete B.1.2, p. 601. Combining Artin reciprocity (`exists_isRayArtinMap`) with
`Cl_𝔣(F) ≃ DR(𝔣)ˣ` (`exists_rayClassGroupEquivDeligneRibetUnits`), there exists a unique
homomorphism `ρ_𝔣 : Gal(F̄/F) →* DR(𝔣)ˣ` with kernel equal to the closed subgroup
`(F(𝔣)).fixingSubgroup` (so `ρ_𝔣` is continuous and factors through `Gal(F(𝔣)/F)`) sending every
arithmetic Frobenius at a prime `v ∤ I` to `[𝔭_v] ∈ DR(𝔣)ˣ`. -/
theorem existsUnique_deligneRibetGaloisHom (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃! ρ : Gal(Ω/F) →* (DeligneRibet I S)ˣ,
      ρ.ker = (rayClassField F Ω I S).fixingSubgroup ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ v.asIdeal ∣ I.val)
        (Q : Ideal (𝓞 Ω)), Q.IsPrime → Q.LiesOver v.asIdeal →
        ∀ σ : Gal(Ω/F), (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q →
          (ρ σ : DeligneRibet I S) = DeligneRibet.mk I S (primeIdeal v) := by
  let K := rayClassField F Ω I S
  have hK := rayClassField_spec F Ω I S
  have : FiniteDimensional F K := hK.1
  have : IsAbelianGalois F K := hK.2.1
  obtain ⟨e, he⟩ := exists_rayArtinInverse I S K hK
  let ρ := e.toMonoidHom.comp (AlgEquiv.restrictNormalHom K (K₁ := Ω))
  have hk : ρ.ker = K.fixingSubgroup :=
    (MonoidHom.ker_comp_of_injective _ _ e.injective).trans K.restrictNormalHom_ker
  have hρ (v : HeightOneSpectrum (𝓞 F)) (hv : ¬ v.asIdeal ∣ I.val)
      (Q : Ideal (𝓞 Ω)) (hQ : Q.IsPrime) (hover : Q.LiesOver v.asIdeal)
      (σ : Gal(Ω/F)) (hσ : (RingOfIntegers.mapAlgEquiv σ).toAlgHom.IsArithFrobAt Q) :
      (ρ σ : DeligneRibet I S) = DeligneRibet.mk I S (primeIdeal v) := by
    have hP : (Q.under (𝓞 K)).LiesOver v.asIdeal :=
      ⟨hover.over.trans (Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) Q).symm⟩
    exact he v hv _ inferInstance hP (rayClassField_unramified (E := Ω) I S v hv _ inferInstance hP)
      _ (IsArithFrobAt.restrictNormal (M := K) hσ)
  refine ⟨ρ, ⟨hk, hρ⟩, fun ρ' h' ↦ MonoidHom.ext fun σ ↦ ?_⟩
  obtain ⟨v, hv, Q, hQ, hover, τ, hτ, hfix⟩ := rayFrobeniusLift I K σ
  have e₁ : ρ' τ = ρ' σ := (MonoidHom.eq_iff _).mpr (h'.1.symm ▸ hfix)
  have e₂ : ρ τ = ρ σ := (MonoidHom.eq_iff _).mpr (hk.symm ▸ hfix)
  rw [← e₁, ← e₂]
  exact Units.ext ((h'.2 v hv Q hQ hover τ hτ).trans (hρ v hv Q hQ hover τ hτ).symm)

/-- Paper: Complete B.1.2, p. 601. The Galois action homomorphism `Gal(F̄/F) →* DR(𝔣)ˣ` making
`DR(𝔣)` into a `G_F`-set via monoid multiplication. -/
@[expose] def deligneRibetGaloisHom (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Gal(Ω/F) →* (DeligneRibet I S)ˣ :=
  (existsUnique_deligneRibetGaloisHom F Ω I S).exists.choose

/-- Paper: Complete B.1.2, p. 601. The finite étale `F`-algebra `Map_{G_F}(DR(𝔣), F̄)` whose
geometric points form the regular `DR(𝔣)`-set, realized as the `G_F`-equivariant subalgebra of
`DR(𝔣) → Ω`. -/
@[expose] def genericRayClassSubalgebra (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Subalgebra F (DeligneRibet I S → Ω) where
  carrier := { f | ∀ (σ : Gal(Ω/F)) (x : DeligneRibet I S),
    f ((deligneRibetGaloisHom F Ω I S σ : DeligneRibet I S) * x) = σ (f x) }
  mul_mem' hf hg σ x := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hf, hg]
  one_mem' _ _ := by simp
  add_mem' hf hg σ x := by rw [Pi.add_apply, Pi.add_apply, map_add, hf, hg]
  zero_mem' _ _ := by simp
  algebraMap_mem' c σ _ := by simp

/-- Paper: Complete B.1.2, p. 601. The generic ray class algebra `E(𝔣) = Map_{G_F}(DR(𝔣), F̄)`. -/
@[expose] def GenericRayClassAlgebra (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) : Type u :=
  genericRayClassSubalgebra F Ω I S

instance instCommRingGenericRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    CommRing (GenericRayClassAlgebra F Ω I S) :=
  inferInstanceAs (CommRing (genericRayClassSubalgebra F Ω I S))

instance instAlgebraFGenericRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Algebra F (GenericRayClassAlgebra F Ω I S) :=
  inferInstanceAs (Algebra F (genericRayClassSubalgebra F Ω I S))

instance instAlgebraAGenericRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Algebra (𝓞 F) (GenericRayClassAlgebra F Ω I S) :=
  ((algebraMap F (GenericRayClassAlgebra F Ω I S)).comp (algebraMap (𝓞 F) F)).toAlgebra

instance instIsScalarTowerGenericRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IsScalarTower (𝓞 F) F (GenericRayClassAlgebra F Ω I S) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Underlying `G_F`-equivariant function `DR(𝔣) → Ω` of an element of `E(𝔣)`. -/
@[expose] def GenericRayClassAlgebra.toFun {F Ω : Type u} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
    (f : GenericRayClassAlgebra F Ω I S) : DeligneRibet I S → Ω :=
  Subtype.val f

/-- Paper: Complete B.1.2, p. 601. The commuting `F`-algebra endomorphisms `ψ_𝔞` on `E(𝔣)`,
acting on a `G_F`-equivariant function `f : DR(𝔣) → Ω` by `(ψ_𝔞 f)(x) = f([𝔞] · x)`. -/
@[expose] def genericRayClassPsi (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    (Ideal (𝓞 F))⁰ →*
      (GenericRayClassAlgebra F Ω I S →ₐ[F] GenericRayClassAlgebra F Ω I S) where
  toFun a :=
    { toFun := fun f ↦
        (⟨fun x ↦ f.toFun (DeligneRibet.mk I S a * x), fun σ x ↦ by
          dsimp only
          rw [mul_left_comm]
          exact f.property σ (DeligneRibet.mk I S a * x)⟩ :
            genericRayClassSubalgebra F Ω I S)
      map_one' := Subtype.ext (funext fun _ ↦ rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_zero' := Subtype.ext (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      commutes' := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  map_one' := AlgHom.ext fun f ↦ Subtype.ext <| funext fun x ↦ by
    change f.toFun (DeligneRibet.mk I S 1 * x) = f.toFun x
    rw [map_one, one_mul]
  map_mul' a b := AlgHom.ext fun f ↦ Subtype.ext <| funext fun x ↦ by
    change f.toFun (DeligneRibet.mk I S (a * b) * x) =
      f.toFun (DeligneRibet.mk I S b * (DeligneRibet.mk I S a * x))
    rw [map_mul, mul_comm (DeligneRibet.mk I S a), mul_assoc]

section GcdDecomposition

variable {F : Type u} [Field F] [NumberField F]

/-- The maps from the individual ray groups are disjoint and exhaust the monoid,
since the gcd can be recovered from any representative. -/
private theorem exists_drDecomposition (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ e : (Σ D : IdealDivisor I, RayClassGroup (idealDiv I D.val D.property) S) ≃ DeligneRibet I S,
      ∀ (D : IdealDivisor I) (a : (Ideal (𝓞 F))⁰)
        (ha : IsCoprime a.val (idealDiv I D.val D.property).val),
        e ⟨D, coprimeClass _ S a ha⟩ = DeligneRibet.mk I S (D.val * a) := by
  let J (D : IdealDivisor I) := idealDiv I D.val D.property
  have hI (D : IdealDivisor I) : D.val * J D = I := mul_idealDiv _ _ _
  choose f hf ef using fun D : IdealDivisor I ↦ exists_drFiber S (hI D)
  let g : (Σ D : IdealDivisor I, RayClassGroup (J D) S) → DeligneRibet I S := fun x ↦ f x.1 x.2
  have inj : Function.Injective g := by
    rintro ⟨D, x⟩ ⟨E, y⟩ h
    have de : D = E := by
      obtain ⟨a, ha, rfl⟩ := exists_coprimeClass (J D) S x
      obtain ⟨b, hb, rfl⟩ := exists_coprimeClass (J E) S y
      have eq := (ef D a ha).symm.trans (h.trans (ef E b hb))
      exact Subtype.ext (Subtype.ext (((dr_factor_gcd (hI D)).mp ha).trans
        ((dr_same_gcd I S eq).trans ((dr_factor_gcd (hI E)).mp hb).symm)))
    subst E
    exact congrArg (Sigma.mk D) (hf D h)
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I S x
    have hd : a.val ⊔ I.val ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero a.property
      (bot_unique (le_sup_left.trans h.le))
    let D : IdealDivisor I :=
      ⟨⟨a.val ⊔ I.val, mem_nonZeroDivisors_of_ne_zero hd⟩, Ideal.dvd_iff_le.mpr le_sup_right⟩
    obtain ⟨b, hb⟩ := (existsUnique_idealDiv a D.val (Ideal.dvd_iff_le.mpr le_sup_left)).exists
    have hcop : IsCoprime b.val (J D).val := (dr_factor_gcd (hI D)).mpr (by rw [hb])
    exact ⟨⟨D, coprimeClass _ S b hcop⟩, (ef D b hcop).trans (congrArg _ hb)⟩
  exact ⟨Equiv.ofBijective g ⟨inj, surj⟩, ef⟩

end GcdDecomposition

section LambdaGenerators

variable {F : Type u} [Field F] [NumberField F]
  {E : Type u} [CommRing E] [Algebra F E] [Algebra (𝓞 F) E] [IsScalarTower (𝓞 F) F E]

private theorem invIdeal_mul_mem {p J : Ideal (𝓞 F)} (hp : p ≠ ⊥)
    {s : F} (hs : s ∈ (p : FractionalIdeal (𝓞 F)⁰ F)⁻¹) {r : 𝓞 F} (hr : r ∈ p * J) :
    ∃ b ∈ J, algebraMap (𝓞 F) F b = s * algebraMap (𝓞 F) F r := by
  apply (FractionalIdeal.mem_coeIdeal _).mp
  have h := FractionalIdeal.mul_mem_mul hs
    ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, hr, rfl⟩)
  rw [FractionalIdeal.coeIdeal_mul, ← mul_assoc, inv_mul_cancel₀
    (FractionalIdeal.coeIdeal_ne_zero.mpr hp), one_mul] at h
  exact h

private theorem invIdeal_mul_scalar {p : Ideal (𝓞 F)} (hp : p ≠ ⊥)
    {s : F} (hs : s ∈ (p : FractionalIdeal (𝓞 F)⁰ F)⁻¹) {r : 𝓞 F} (hr : r ∈ p) :
    ∃ b : 𝓞 F, algebraMap (𝓞 F) F b = s * algebraMap (𝓞 F) F r :=
  (FractionalIdeal.mem_one_iff _).mp ((FractionalIdeal.mem_inv_iff
    (FractionalIdeal.coeIdeal_ne_zero.mpr hp)).mp hs _
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩))

/-- Test membership in pO by multiplication by the inverse fractional ideal. -/
private theorem lambda_mem_map (O : Subalgebra (𝓞 F) E) (p : Ideal (𝓞 F)) (hp : p ≠ ⊥)
    (x : O) (h : ∀ s ∈ (p : FractionalIdeal (𝓞 F)⁰ F)⁻¹, s • x.val ∈ O) :
    x ∈ p.map (algebraMap (𝓞 F) O) := by
  let P := p.map (algebraMap (𝓞 F) O)
  let J := (p : FractionalIdeal (𝓞 F)⁰ F)
  have h1 : (1 : F) ∈ J * J⁻¹ := by
    rw [mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr hp)]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1, map_one _⟩
  have aux : ∃ y ∈ P, (y : O).val = (1 : F) • x.val := by
    refine FractionalIdeal.mul_induction_on (C := fun t ↦ ∃ y ∈ P, (y : O).val = t • x.val)
      h1 ?_ ?_
    · intro r hr s hs
      obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hr
      let z : O := ⟨_, h s hs⟩
      refine ⟨algebraMap (𝓞 F) O a * z, P.mul_mem_right _ (Ideal.mem_map_of_mem _ ha), ?_⟩
      rw [mul_smul, IsScalarTower.algebraMap_smul, Algebra.smul_def]
      rfl
    · rintro r s ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
      exact ⟨a + b, P.add_mem ha hb, by rw [Subalgebra.coe_add, ea, eb, add_smul]⟩
  obtain ⟨y, hy, ey⟩ := aux
  exact (Subtype.ext (ey.trans (one_smul F x.val)) : y = x) ▸ hy

/-- Modulo each prime, the reduction of ψ and the residue field Frobenius are algebra
homomorphisms. Their agreement on a stable set of generators gives the Λ-structure. -/
private theorem lambda_on_generators (ψ : (Ideal (𝓞 F))⁰ →* (E →ₐ[F] E)) (s : Set E)
    (hstable : ∀ a, ∀ x ∈ s, ψ a x ∈ s)
    (hgen : ∀ (v : HeightOneSpectrum (𝓞 F)) (x : Algebra.adjoin (𝓞 F) s), x.val ∈ s →
      ∀ y : Algebra.adjoin (𝓞 F) s, y.val = ψ (primeIdeal v) x.val →
        y - x ^ Ideal.absNorm v.asIdeal ∈ v.asIdeal.map (algebraMap (𝓞 F) _))
    (hint : ∀ x ∈ s, IsIntegral (𝓞 F) x) :
    IsIntegralLambdaSubring F ψ (Algebra.adjoin (𝓞 F) s) := by
  let O := Algebra.adjoin (𝓞 F) s
  have stable (a) : O ≤ O.comap ((ψ a).restrictScalars (𝓞 F)) :=
    Algebra.adjoin_le fun x hx ↦ Algebra.subset_adjoin (hstable a x hx)
  let f (a) : O →ₐ[𝓞 F] O := (((ψ a).restrictScalars (𝓞 F)).comp O.val).codRestrict O
    (fun x ↦ stable a x.property)
  refine ⟨fun _ hx ↦ (Algebra.adjoin_le (S := integralClosure (𝓞 F) E) hint) hx,
    ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, ?_⟩, fun _ _ ↦ rfl⟩
  · exact AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_one ψ) (y : E))
  · exact fun a b ↦ AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_mul ψ a b) (y : E))
  · rintro v ⟨x, hx⟩
    let P := v.asIdeal.map (algebraMap (𝓞 F) O)
    let q := Ideal.Quotient.mk P
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
    let _ := Ideal.Quotient.field v.asIdeal
    let _ : Algebra (𝓞 F ⧸ v.asIdeal) (O ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp le_rfl)
    let g := FiniteField.frobeniusAlgHom (𝓞 F ⧸ v.asIdeal) (O ⧸ P)
    have hg (z : O) : g (q z) = q (z ^ Ideal.absNorm v.asIdeal) := by
      rw [map_pow, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
      rfl
    suffices eq : ∀ (x : E) (hx : x ∈ Algebra.adjoin (𝓞 F) s),
        q (f (primeIdeal v) ⟨x, hx⟩) = g (q ⟨x, hx⟩) from
      Ideal.Quotient.eq.mp ((eq x hx).trans (hg _))
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact (Ideal.Quotient.eq.mpr (hgen v _ hz _ rfl)).trans (hg _).symm
    | algebraMap r =>
      have hr : q (algebraMap (𝓞 F) O r) =
          algebraMap (𝓞 F ⧸ v.asIdeal) (O ⧸ P) (Ideal.Quotient.mk _ r) := rfl
      exact (congrArg q ((f (primeIdeal v)).commutes r)).trans
        (hr.trans (((g.commutes _).symm).trans (congrArg g hr.symm)))
    | add a b ha hb ia ib =>
      exact (congrArg q (map_add (f (primeIdeal v)) (⟨a, ha⟩ : O) ⟨b, hb⟩)).trans
        (by rw [map_add, ia, ib, ← map_add, ← map_add]; rfl)
    | mul a b ha hb ia ib =>
      exact (congrArg q (map_mul (f (primeIdeal v)) (⟨a, ha⟩ : O) ⟨b, hb⟩)).trans
        (by rw [map_mul, ia, ib, ← map_mul, ← map_mul]; rfl)

/-- Adjoin every integral Λ-subring to the spanning family. The Frobenius congruences
pass to the resulting subalgebra from each of these sets of generators. -/
private theorem maximal_of_spanning (ψ : (Ideal (𝓞 F))⁰ →* (E →ₐ[F] E)) (s : Set E)
    (hstable : ∀ a, ∀ x ∈ s, ψ a x ∈ s) (hint : ∀ x ∈ s, IsIntegral (𝓞 F) x)
    (hspan : Submodule.span F s = ⊤)
    (hdelta : ∀ (v : HeightOneSpectrum (𝓞 F)) (x : E), x ∈ s →
      ∀ t ∈ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹,
      t • (ψ (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal) ∈ Algebra.adjoin (𝓞 F) s) :
    ∃! O : Subalgebra (𝓞 F) E, IsMaximalIntegralLambdaOrder F ψ O := by
  let T := s ∪ {x | ∃ B, IsIntegralLambdaSubring F ψ B ∧ x ∈ B}
  let O := Algebra.adjoin (𝓞 F) T
  have hB (B) (h : IsIntegralLambdaSubring F ψ B) : B ≤ O :=
    fun _ hx ↦ Algebra.subset_adjoin (Or.inr ⟨B, h, hx⟩)
  have hs : s ⊆ (O : Set E) := fun _ hx ↦ Algebra.subset_adjoin (Or.inl hx)
  have h : IsIntegralLambdaSubring F ψ O := by
    apply lambda_on_generators
    · rintro a x (hx | ⟨B, h, hx⟩)
      · exact Or.inl (hstable a x hx)
      obtain ⟨L, hL⟩ := h.2
      exact Or.inr ⟨B, h, hL a ⟨x, hx⟩ ▸ (L.psi a ⟨x, hx⟩).property⟩
    · rintro v x (hx | ⟨B, h, hx⟩) y ey
      · apply lambda_mem_map O _ v.ne_bot
        intro t ht
        exact Algebra.adjoin_le hs (by
          rw [Subalgebra.coe_sub, Subalgebra.coe_pow, ey]
          exact hdelta v x hx t ht)
      obtain ⟨L, hL⟩ := h.2
      let j := Subalgebra.inclusion (hB B h)
      let z : B := ⟨x, hx⟩
      have hm := Ideal.mem_map_of_mem j.toRingHom (L.frobenius v z)
      have he : j.toRingHom.comp (algebraMap (𝓞 F) B) = algebraMap (𝓞 F) O := RingHom.ext j.commutes
      have ey' : j.toRingHom (L.psi (primeIdeal v) z) = y := Subtype.ext ((hL _ z).trans ey.symm)
      rw [Ideal.map_map, he, map_sub, map_pow, ey'] at hm
      exact hm
    · rintro x (hx | ⟨B, h, hx⟩)
      · exact hint _ hx
      · exact h.1 _ hx
  have htop : Submodule.span F (O : Set E) = ⊤ := top_unique (hspan ▸ Submodule.span_mono hs)
  exact ⟨O, ⟨h, htop, hB⟩, fun B hb ↦ le_antisymm (hB B hb.1) (hb.2.2 _ h)⟩

end LambdaGenerators

section RayFrobenius

variable {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]
  {I D J : (Ideal (𝓞 K))⁰} {S : Set {τ : InfinitePlace K // τ.IsReal}}

/-- At two levels a single prime computes both actions. -/
private theorem simultaneousRayPrime (S : Set {τ : InfinitePlace K // τ.IsReal}) (hI : D * J = I)
    (σ : Gal(E/K)) :
    ∃ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ I.val ∧
      (deligneRibetGaloisHom K E I S σ : DeligneRibet I S) = DeligneRibet.mk I S (primeIdeal v) ∧
      (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) = DeligneRibet.mk J S (primeIdeal v) := by
  let L := rayClassField K E I S
  let L' := rayClassField K E J S
  have : FiniteDimensional K L := (rayClassField_spec K E I S).1
  have : FiniteDimensional K L' := (rayClassField_spec K E J S).1
  have : IsAbelianGalois K L := (rayClassField_spec K E I S).2.1
  have : IsAbelianGalois K L' := (rayClassField_spec K E J S).2.1
  let M : IntermediateField K E := L ⊔ L'
  have : FiniteDimensional K M := inferInstanceAs (FiniteDimensional K (↥(L ⊔ L') : Type u))
  have : IsAbelianGalois K M := inferInstanceAs (IsAbelianGalois K (↥(L ⊔ L') : Type u))
  obtain ⟨v, hv, Q, hQ, hQv, τ, hτQ, hker⟩ := rayFrobeniusLift I M σ
  have action (J : (Ideal (𝓞 K))⁰) (hJ : rayClassField K E J S ≤ M)
      (hvJ : ¬ v.asIdeal ∣ J.val) :
      (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) =
        DeligneRibet.mk J S (primeIdeal v) := by
    have hs := (existsUnique_deligneRibetGaloisHom K E J S).exists.choose_spec
    have hfix : σ⁻¹ * τ ∈ (rayClassField K E J S).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone hJ hker
    have he : deligneRibetGaloisHom K E J S τ = deligneRibetGaloisHom K E J S σ :=
      (MonoidHom.eq_iff _).mpr (hs.1.symm ▸ hfix)
    rw [← he]
    exact hs.2 v hvJ Q hQ hQv τ hτQ
  have dvd : J.val ∣ I.val := ⟨D.val, (congrArg Subtype.val ((mul_comm J D).trans hI)).symm⟩
  exact ⟨v, hv, action I le_sup_left hv, action J le_sup_right (fun h ↦ hv (h.trans dvd))⟩

private theorem ray_action_factor (hI : D * J = I) (σ : Gal(E/K)) {b : (Ideal (𝓞 K))⁰}
    (hb : IsCoprime b.val J.val)
    (hσ : (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) = DeligneRibet.mk J S b) :
    (deligneRibetGaloisHom K E I S σ : DeligneRibet I S) * DeligneRibet.mk I S D =
      DeligneRibet.mk I S (D * b) := by
  obtain ⟨v, hv, hi, hj⟩ := simultaneousRayPrime S hI σ
  have hd : J.val ∣ I.val := ⟨D.val, (congrArg Subtype.val ((mul_comm J D).trans hI)).symm⟩
  have hc := primeIdeal_isCoprime_of_not_dvd v (I := J) (fun h ↦ hv (h.trans hd))
  rw [hi, ← map_mul, mul_comm]
  apply (dr_factor_eq_iff S hI hc hb).mpr
  apply (dr_factor_eq_iff S (one_mul J) hc hb).mp
  rw [one_mul, one_mul, ← hj, hσ]

private theorem ray_value_mem (hI : D * J = I) (f : GenericRayClassAlgebra K E I S)
    (x : DeligneRibet I S) :
    f.toFun (DeligneRibet.mk I S D * x) ∈ rayClassField K E J S := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (rayClassField K E J S), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have eq : deligneRibetGaloisHom K E J S σ = 1 :=
    MonoidHom.mem_ker.mp ((existsUnique_deligneRibetGaloisHom K E J S).exists.choose_spec.1.symm ▸ hσ)
  have h := ray_action_factor hI σ (b := 1) (S := S) isCoprime_one_left (by rw [eq, map_one]; rfl)
  rw [mul_one] at h
  exact (f.property σ _).symm.trans (congrArg f.toFun (by rw [← mul_assoc, h]))

/-- Absolute arithmetic Frobenius restricts to the Artin element at every prime upstairs. -/
private theorem ray_all_frobenius (J : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 K)) (hv : ¬ v.asIdeal ∣ J.val) :
    ∃ σ : Gal(E/K), (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) =
      DeligneRibet.mk J S (primeIdeal v) ∧
      ∃ τ : Gal(rayClassField K E J S/K), (∀ x : rayClassField K E J S, (τ x : E) = σ x) ∧
        ∀ Q : Ideal (𝓞 (rayClassField K E J S)), Q.IsPrime → Q.LiesOver v.asIdeal →
          IsArithFrobAt (𝓞 K) τ Q := by
  let L := rayClassField K E J S
  have hL := rayClassField_spec K E J S
  have : FiniteDimensional K L := hL.1
  have : IsAbelianGalois K L := hL.2.1
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨art, ha, -⟩ := exists_isRayArtinMap L hL
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAbove (Ω := E) v
  obtain ⟨P, hP, hp, hs⟩ := rayFrobeniusOnIntegers hσ
  refine ⟨σ, (existsUnique_deligneRibetGaloisHom K E J S).exists.choose_spec.2 v hv P hP hp σ hs,
    art (primeToLevel J v hv), ?_, ha v hv⟩
  have hover : (P.under (𝓞 L)).LiesOver v.asIdeal :=
    ⟨hp.over.trans (Ideal.under_under (A := 𝓞 K) (B := 𝓞 L) P).symm⟩
  have hu := rayClassField_unramified (E := E) J S v hv _ inferInstance hover
  have eq : art (primeToLevel J v hv) = σ.restrictNormal L :=
    isArithFrobAt_eq_of_isUnramifiedAt (ha v hv _ inferInstance hover)
      (IsArithFrobAt.restrictNormal (M := L) hs)
  rw [eq]
  exact fun x ↦ AlgEquiv.restrictNormal_commutes σ L x

/-- The ideal generated by an unramified prime is radical, so the Frobenius
congruence at all primes above it holds modulo the extended ideal itself. -/
private theorem ray_frob_integral {L : Type u} [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (hu : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)
    (τ : Gal(L/K)) (ht : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver v.asIdeal →
      IsArithFrobAt (𝓞 K) τ Q) (s : K) (hs : s ∈ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
    (x : L) (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (s • (τ x - x ^ Ideal.absNorm v.asIdeal)) := by
  have := v.isMaximal
  let y : 𝓞 L := ⟨x, hx⟩
  let z := RingOfIntegers.mapAlgEquiv τ y - y ^ Ideal.absNorm v.asIdeal
  have hz : z ∈ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [← hu.isRadical_map.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro Q hQ
    have hover : Q.LiesOver v.asIdeal := ⟨v.isMaximal.eq_of_le
      (Ideal.comap_ne_top _ hQ.2.ne_top) (Ideal.map_le_iff_le_comap.mp hQ.1)⟩
    have h := ht Q hQ.2 hover y
    rw [← hover.over, ← Ideal.absNorm_eq_natCard] at h
    exact h
  suffices h : IsIntegral ℤ (s • (z : L)) from h
  clear_value z
  induction hz using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨b, hb⟩ := invIdeal_mul_scalar v.ne_bot hs hr
    rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (𝓞 K) K L, Algebra.smul_def, ← map_mul, ← hb]
    exact b.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ K L)
  | zero => rw [RingOfIntegers.coe_eq_algebraMap, map_zero, smul_zero]; exact isIntegral_zero
  | add a b _ _ ha hb => rw [RingOfIntegers.coe_eq_algebraMap, map_add, smul_add]; exact ha.add hb
  | smul a b _ hb =>
    rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, ← mul_smul_comm]
    exact a.isIntegral_coe.mul hb

end RayFrobenius

section ScaledImages

variable {F : Type u} [Field F] [NumberField F]
  {E : Type u} [CommRing E] [Algebra F E] [Algebra (𝓞 F) E] [IsScalarTower (𝓞 F) F E]
  (ψ : (Ideal (𝓞 F))⁰ →* (E →ₐ[F] E)) (I : (Ideal (𝓞 F))⁰)

/-- At level J = I/D allow multiples by J of all integral elements in the image of ψ_D. -/
private def scaledImages : Set E :=
  {y | ∃ D J : (Ideal (𝓞 F))⁰, D * J = I ∧ ∃ r ∈ J.val, ∃ x ∈ (ψ D).range,
    IsIntegral (𝓞 F) x ∧ y = algebraMap (𝓞 F) F r • x}

private theorem scaled_integral {x : E} (hx : IsIntegral (𝓞 F) x) (r : 𝓞 F) :
    IsIntegral (𝓞 F) (algebraMap (𝓞 F) F r • x) := by
  rw [IsScalarTower.algebraMap_smul, Algebra.smul_def]
  exact isIntegral_algebraMap.mul hx

private theorem psi_image_mem (a D : (Ideal (𝓞 F))⁰) {x : E} (hx : x ∈ (ψ D).range) :
    ψ a x ∈ (ψ D).range := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨ψ a z, DFunLike.congr_fun ((map_mul ψ D a).symm.trans
    ((congrArg ψ (mul_comm D a)).trans (map_mul ψ a D))) z⟩

private theorem scaled_stable (a) : ∀ x ∈ scaledImages ψ I, ψ a x ∈ scaledImages ψ I := by
  rintro _ ⟨D, J, e, r, hr, x, hx, hi, rfl⟩
  exact ⟨D, J, e, r, hr, ψ a x, psi_image_mem ψ a D hx, hi.map (ψ a), map_smul _ _ _⟩

private theorem scaled_span (h : ∀ x : E, ∃ r : 𝓞 F, r ≠ 0 ∧ IsIntegral (𝓞 F) (r • x)) :
    Submodule.span F (scaledImages ψ I) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, ha, hi⟩ := h x
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (nonZeroDivisors.ne_zero I.property : I.val ≠ ⊥)
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hne (b : 𝓞 F) (hb : b ≠ 0) : algebraMap (𝓞 F) F b ≠ 0 :=
    fun e ↦ hb (hinj (e.trans (map_zero _).symm))
  apply (Submodule.smul_mem_iff _ (hne a ha)).mp
  rw [IsScalarTower.algebraMap_smul]
  apply (Submodule.smul_mem_iff _ (hne r hr0)).mp
  exact Submodule.subset_span ⟨1, I, one_mul _, r, hr, _, ⟨a • x, by rw [map_one]; rfl⟩, hi, rfl⟩

/-- For v dividing J, multiplying by s ∈ v⁻¹ sends the coefficient r into J/v.
The ψ term now comes from ψ at Dv, and the power term retains a factor r since Nv ≥ 2. -/
private theorem scaled_of_dvd (v : HeightOneSpectrum (𝓞 F)) (D J : (Ideal (𝓞 F))⁰)
    (e : D * J = I) (hv : v.asIdeal ∣ J.val) (s : F)
    (hs : s ∈ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (r : 𝓞 F) (hr : r ∈ J.val) (x : E) (hx : x ∈ (ψ D).range) (hi : IsIntegral (𝓞 F) x) :
    s • (ψ (primeIdeal v) (algebraMap (𝓞 F) F r • x) -
      (algebraMap (𝓞 F) F r • x) ^ Ideal.absNorm v.asIdeal) ∈ Algebra.adjoin (𝓞 F) (scaledImages ψ I) := by
  let O := Algebra.adjoin (𝓞 F) (scaledImages ψ I)
  obtain ⟨B, hb⟩ := (existsUnique_idealDiv J (primeIdeal v) hv).exists
  have hmul : v.asIdeal * B.val = J.val := congrArg Subtype.val hb
  obtain ⟨b, hb', eb⟩ := invIdeal_mul_mem v.ne_bot hs (hmul.symm ▸ hr : r ∈ v.asIdeal * B.val)
  rw [smul_sub, map_smul, smul_smul, ← eb]
  apply O.sub_mem
  · apply Algebra.subset_adjoin
    refine ⟨D * primeIdeal v, B, by rw [mul_assoc, hb, e], b, hb', _, ?_, hi.map (ψ _), rfl⟩
    obtain ⟨z, rfl⟩ := hx
    exact ⟨z, by rw [mul_comm, map_mul]; rfl⟩
  · have hy : algebraMap (𝓞 F) F r • x ∈ O :=
      Algebra.subset_adjoin ⟨D, J, e, r, hr, x, hx, hi, rfl⟩
    have hq : 1 < Ideal.absNorm v.asIdeal := by
      have h0 : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
      have h1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hq
    have hn' : Ideal.absNorm v.asIdeal = 2 + n := hn
    rw [hn', pow_add, ← smul_mul_assoc, smul_pow, pow_two (algebraMap (𝓞 F) F r),
      smul_smul, ← mul_assoc, ← eb, mul_smul, IsScalarTower.algebraMap_smul F b]
    exact O.mul_mem (O.smul_mem (Algebra.subset_adjoin
      ⟨D, J, e, r, hr, x ^ 2, (ψ D).range.pow_mem hx _, hi.pow _, rfl⟩) b) (O.pow_mem hy n)

/-- For v prime to J, split 1 into elements of v and J. The first clears the
denominator s and the second scales the integral difference into the generating set. -/
private theorem scaled_of_not_dvd (v : HeightOneSpectrum (𝓞 F)) (D J : (Ideal (𝓞 F))⁰)
    (e : D * J = I) (hv : ¬ v.asIdeal ∣ J.val) (s : F)
    (hs : s ∈ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)⁻¹) (x : E) (hx : x ∈ (ψ D).range)
    (hx' : x ∈ scaledImages ψ I)
    (hi : IsIntegral (𝓞 F) (s • (ψ (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal))) :
    s • (ψ (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal) ∈ Algebra.adjoin (𝓞 F) (scaledImages ψ I) := by
  let O := Algebra.adjoin (𝓞 F) (scaledImages ψ I)
  let y := ψ (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal
  have hy : y ∈ O := O.sub_mem (Algebra.subset_adjoin (scaled_stable ψ I _ x hx'))
    (O.pow_mem (Algebra.subset_adjoin hx') _)
  have hd : s • y ∈ (ψ D).range := (ψ D).range.smul_mem ((ψ D).range.sub_mem
    (psi_image_mem ψ (primeIdeal v) D hx) ((ψ D).range.pow_mem hx (Ideal.absNorm v.asIdeal))) s
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp (primeIdeal_isCoprime_of_not_dvd v hv)
  obtain ⟨c, hc⟩ := invIdeal_mul_scalar v.ne_bot hs ha
  have h₁ : algebraMap (𝓞 F) F a • (s • y) ∈ O := by
    rw [smul_smul, mul_comm, ← hc, IsScalarTower.algebraMap_smul]
    exact O.smul_mem hy _
  have h₂ : algebraMap (𝓞 F) F b • (s • y) ∈ O :=
    Algebra.subset_adjoin ⟨D, J, e, b, hb, _, hd, hi, rfl⟩
  have h := O.add_mem h₁ h₂
  rw [← add_smul, ← map_add, hab, map_one, one_smul] at h
  exact h

end ScaledImages

section RayIntegrality

variable {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]
  {I D J : (Ideal (𝓞 K))⁰} {S : Set {τ : InfinitePlace K // τ.IsReal}}

private theorem dr_finite (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal}) :
    Finite (DeligneRibet I S) := by
  have : Finite (IdealDivisor I) := idealDivisor_finite I
  have (D : IdealDivisor I) : Finite (RayClassGroup (idealDiv I D.val D.property) S) :=
    finite_rayClassGroup _ _
  exact Finite.of_equiv _ (exists_drDecomposition I S).choose

open Polynomial in
private theorem integral_of_values (x : GenericRayClassAlgebra K E I S)
    (hx : ∀ y, IsIntegral ℤ (x.toFun y)) : IsIntegral (𝓞 K) x := by
  classical
  have := dr_finite I S
  let _ := Fintype.ofFinite (DeligneRibet I S)
  let j : GenericRayClassAlgebra K E I S →ₐ[ℤ] (DeligneRibet I S → E) :=
    (genericRayClassSubalgebra K E I S).val.restrictScalars ℤ
  apply IsIntegral.tower_top (R := ℤ)
  apply (isIntegral_algHom_iff j Subtype.val_injective).mp
  choose p hp hroot using hx
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ ↦ hp i), ?_⟩
  ext i
  exact (aeval_algHom_apply (Pi.evalAlgHom ℤ (fun _ : DeligneRibet I S ↦ E) i) (j x) _).symm.trans
    (by rw [Fintype.prod_eq_mul_prod_compl i, aeval_mul]; exact mul_eq_zero_of_left (hroot i) _)

private theorem ray_integral_multiple (x : GenericRayClassAlgebra K E I S) :
    ∃ r : 𝓞 K, r ≠ 0 ∧ IsIntegral (𝓞 K) (r • x) := by
  classical
  have := dr_finite I S
  let _ := Fintype.ofFinite (DeligneRibet I S)
  have : Algebra.IsAlgebraic ℤ K := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ K)
  have : Algebra.IsAlgebraic ℤ E := Algebra.IsAlgebraic.trans ℤ K E
  obtain ⟨r, hr, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image x.toFun)
  refine ⟨r, by exact_mod_cast hr, integral_of_values _ fun y ↦ ?_⟩
  rw [Int.cast_smul_eq_zsmul]
  exact hi _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))

/-- The values in the image of ψ at D lie in the ray field of level J.
There the Frobenius congruence holds at every prime above v whenever v does not divide J. -/
private theorem ray_delta_integral (v : HeightOneSpectrum (𝓞 K)) (hI : D * J = I)
    (hv : ¬ v.asIdeal ∣ J.val) (s : K) (hs : s ∈ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹)
    (x : GenericRayClassAlgebra K E I S) (hx : x ∈ (genericRayClassPsi K E I S D).range)
    (hi : IsIntegral (𝓞 K) x) :
    IsIntegral (𝓞 K) (s • (genericRayClassPsi K E I S (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal)) := by
  let L := rayClassField K E J S
  have : FiniteDimensional K L := (rayClassField_spec K E J S).1
  have : NumberField L := NumberField.of_module_finite K L
  obtain ⟨σ, hσ, τ, et, ht⟩ := ray_all_frobenius (E := E) J S v hv
  obtain ⟨f, rfl⟩ := hx
  apply integral_of_values
  intro y
  let z : L := ⟨_, ray_value_mem hI f y⟩
  let j : GenericRayClassAlgebra K E I S →ₐ[ℤ] E :=
    ((Pi.evalAlgHom K (fun _ : DeligneRibet I S ↦ E) y).comp
      (genericRayClassSubalgebra K E I S).val).restrictScalars ℤ
  have hz : IsIntegral ℤ (z : E) := (isIntegral_trans (R := ℤ) _ hi).map j
  have hz' : IsIntegral ℤ z := IsIntegral.tower_bot_of_field (B := E) hz
  have hu : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := rayClassField_unramified J S v hv
  have hh := (ray_frob_integral v hu τ ht s hs z hz').map L.val
  rw [map_smul, map_sub, map_pow] at hh
  have eq : L.val (τ z) = f.toFun (DeligneRibet.mk I S D * (DeligneRibet.mk I S (primeIdeal v) * y)) := by
    refine (et z).trans ((f.property σ (DeligneRibet.mk I S D * y)).symm.trans ?_)
    rw [← mul_assoc, ray_action_factor hI σ (primeIdeal_isCoprime_of_not_dvd v hv) hσ,
      map_mul, mul_assoc]
    rfl
  rw [eq] at hh
  exact hh

end RayIntegrality

/-- Paper: Complete B.1.2, p. 601. The generic ray class algebra `E(𝔣)` contains a unique maximal
integral `Λ_A`-order `R(𝔣)` ([BdS3, Theorem 5.5 and §7.4]). -/
theorem existsUnique_integralRayClassOrder (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃! O : Subalgebra (𝓞 F) (GenericRayClassAlgebra F Ω I S),
      IsMaximalIntegralLambdaOrder F (genericRayClassPsi F Ω I S) O := by
  let ψ := genericRayClassPsi F Ω I S
  refine maximal_of_spanning ψ (scaledImages ψ I) (scaled_stable ψ I) ?_
    (scaled_span ψ I ray_integral_multiple) ?_
  · rintro _ ⟨_, _, _, r, _, x, _, hi, rfl⟩
    exact scaled_integral hi r
  · rintro v _ ⟨D, J, e, r, hr, x, hx, hi, rfl⟩ s hs
    by_cases hv : v.asIdeal ∣ J.val
    · exact scaled_of_dvd ψ I v D J e hv s hs r hr x hx hi
    have hy := (ψ D).range.smul_mem hx (algebraMap (𝓞 F) F r)
    exact scaled_of_not_dvd ψ I v D J e hv s hs _ hy ⟨D, J, e, r, hr, x, hx, hi, rfl⟩
      (ray_delta_integral v e hv s hs _ hy (scaled_integral hi r))

/-- Paper: Complete B.1.2, p. 601. The maximal integral `Λ_A`-order `R(𝔣)` inside `E(𝔣)`. -/
@[expose] def integralRayClassOrder (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Subalgebra (𝓞 F) (GenericRayClassAlgebra F Ω I S) :=
  (existsUnique_integralRayClassOrder F Ω I S).exists.choose

/-- Paper: Complete B.1.2, p. 601. Characterizing lemma: `integralRayClassOrder` is the maximal
integral `Λ_A`-order in `GenericRayClassAlgebra`. -/
theorem integralRayClassOrder_spec (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    IsMaximalIntegralLambdaOrder F (genericRayClassPsi F Ω I S)
      (integralRayClassOrder F Ω I S) :=
  (existsUnique_integralRayClassOrder F Ω I S).exists.choose_spec

/-- Paper: Complete B.1.2, p. 601. The integral ray class algebra `R(𝔣)` as an `A`-algebra. -/
@[expose] def IntegralRayClassAlgebra (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) : Type u :=
  integralRayClassOrder F Ω I S

instance instCommRingIntegralRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    CommRing (IntegralRayClassAlgebra F Ω I S) :=
  inferInstanceAs (CommRing (integralRayClassOrder F Ω I S))

instance instAlgebraIntegralRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Algebra (𝓞 F) (IntegralRayClassAlgebra F Ω I S) :=
  inferInstanceAs (Algebra (𝓞 F) (integralRayClassOrder F Ω I S))

/-- Underlying element of `E(𝔣)` attached to an element of `R(𝔣)`. -/
@[expose] def IntegralRayClassAlgebra.toGeneric {F Ω : Type u} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
    (x : IntegralRayClassAlgebra F Ω I S) : GenericRayClassAlgebra F Ω I S :=
  Subtype.val x

/-- Paper: Complete B.1.2, p. 601. The canonical `Λ_A`-structure on `R(𝔣)`. -/
@[expose] def integralRayClassLambda (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    LambdaAStructure F (IntegralRayClassAlgebra F Ω I S) :=
  (integralRayClassOrder_spec F Ω I S).1.2.choose

section GenericDecomposition

variable {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]

/-- Restriction to the ray field has the same kernel as the action on units.
The degree formula then gives surjectivity. -/
private theorem rayCharacter (J : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) :
    ∃ χ : Gal(E/K) →* RayClassGroup J S, Function.Surjective χ ∧
      χ.ker = (rayClassField K E J S).fixingSubgroup ∧
      ∀ (σ : Gal(E/K)) (a : (Ideal (𝓞 K))⁰) (ha : IsCoprime a.val J.val),
        χ σ = coprimeClass J S a ha →
        (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) = DeligneRibet.mk J S a := by
  let L := rayClassField K E J S
  have : FiniteDimensional K L := (rayClassField_spec K E J S).1
  have : IsAbelianGalois K L := (rayClassField_spec K E J S).2.1
  obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits K J S
  let χ := e.symm.toMonoidHom.comp (deligneRibetGaloisHom K E J S)
  have hk : χ.ker = L.fixingSubgroup :=
    (MonoidHom.ker_comp_of_injective _ _ e.symm.injective).trans
      (existsUnique_deligneRibetGaloisHom K E J S).exists.choose_spec.1
  refine ⟨χ, ?_, hk, fun σ a ha h ↦ ?_⟩
  · have : Finite (RayClassGroup J S) := finite_rayClassGroup _ _
    apply MonoidHom.range_eq_top.mp
    apply χ.range.eq_top_of_card_eq
    let r : Gal(E/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
    let iso := (QuotientGroup.quotientKerEquivRange χ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq (hk.trans L.restrictNormalHom_ker.symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective r (AlgEquiv.restrictNormalHom_surjective E)))
    exact (Nat.card_congr iso.toEquiv).trans
      ((IsGalois.card_aut_eq_finrank K L).trans (rayClassField_finrank_eq_card K E J S))
  · have eq : deligneRibetGaloisHom K E J S σ = e (coprimeClass J S a ha) :=
      e.symm_apply_eq.mp h
    rw [eq]
    exact he a ha

/-- Every orbit has a unique divisor as base point. Its stabilizer fixes the
corresponding ray field, so transporting a value from the base point is well defined. -/
private theorem rayOrbits (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal}) :
    let pt := fun (D : IdealDivisor I) (σ : Gal(E/K)) ↦
      (deligneRibetGaloisHom K E I S σ : DeligneRibet I S) * DeligneRibet.mk I S D.val
    (∀ x, ∃ D σ, pt D σ = x) ∧
    ∀ (y : (D : IdealDivisor I) → rayClassField K E (idealDiv I D.val D.property) S)
      (D D' : IdealDivisor I) (σ τ : Gal(E/K)), pt D σ = pt D' τ → σ (y D) = τ (y D') := by
  let J (D : IdealDivisor I) := idealDiv I D.val D.property
  obtain ⟨e, he⟩ := exists_drDecomposition I S
  choose χ surj hk hχ using fun D : IdealDivisor I ↦ rayCharacter (E := E) (J D) S
  have act (D : IdealDivisor I) (σ : Gal(E/K)) :
      (deligneRibetGaloisHom K E I S σ : DeligneRibet I S) * DeligneRibet.mk I S D.val =
        e ⟨D, χ D σ⟩ := by
    obtain ⟨a, ha, ea⟩ := exists_coprimeClass (J D) S (χ D σ)
    rw [← ea, he]
    exact ray_action_factor (mul_idealDiv I D.val D.property) σ ha (hχ D σ a ha ea.symm)
  constructor
  · intro x
    obtain ⟨⟨D, c⟩, rfl⟩ := e.surjective x
    obtain ⟨σ, rfl⟩ := surj D c
    exact ⟨D, σ, act D σ⟩
  · intro y D D' σ τ h
    have eq := e.injective ((act D σ).symm.trans (h.trans (act D' τ)))
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj eq
    have hfix : τ⁻¹ * σ ∈ (rayClassField K E (J D) S).fixingSubgroup :=
      hk D ▸ (MonoidHom.eq_iff (χ D)).mp (eq_of_heq hc)
    have hh := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ (y D).property
    exact τ.symm_apply_eq.mp hh

/-- Equivariant functions are determined freely by a value in the fixed field
of the stabilizer of each divisor. -/
private theorem rayEvaluationEquiv (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) :
    Nonempty (GenericRayClassAlgebra K E I S ≃ₐ[K]
      ((D : IdealDivisor I) → rayClassField K E (idealDiv I D.val D.property) S)) := by
  let L (D : IdealDivisor I) := rayClassField K E (idealDiv I D.val D.property) S
  let pt (D : IdealDivisor I) := DeligneRibet.mk I S D.val
  let ρ := deligneRibetGaloisHom K E I S
  have mem (f : GenericRayClassAlgebra K E I S) (D : IdealDivisor I) : f.toFun (pt D) ∈ L D := by
    simpa only [mul_one] using ray_value_mem (mul_idealDiv I D.val D.property) f 1
  let ev : GenericRayClassAlgebra K E I S →ₐ[K] ((D : IdealDivisor I) → L D) :=
    { toFun := fun f D ↦ ⟨_, mem f D⟩
      map_one' := funext fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_zero' := funext fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl
      commutes' := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
  obtain ⟨cover, compat⟩ := rayOrbits (E := E) I S
  refine ⟨AlgEquiv.ofBijective ev ⟨?_, ?_⟩⟩
  · intro f g h
    refine Subtype.ext (funext fun x ↦ ?_)
    obtain ⟨D, σ, rfl⟩ := cover x
    exact (f.property σ (pt D)).trans ((congrArg σ (congrArg (fun z : L D ↦ z.val)
      (congrFun h D))).trans (g.property σ (pt D)).symm)
  · intro y
    choose d σ hd using fun x ↦ cover x
    let f : DeligneRibet I S → E := fun x ↦ σ x (y (d x))
    have hf (D : IdealDivisor I) (τ : Gal(E/K)) :
        f ((ρ τ : DeligneRibet I S) * pt D) = τ (y D) := compat y _ _ _ _ (hd _)
    have equiv (τ : Gal(E/K)) (x : DeligneRibet I S) :
        f ((ρ τ : DeligneRibet I S) * x) = τ (f x) := by
      obtain ⟨D, γ, rfl⟩ := cover x
      have h := hf D (τ * γ)
      rw [map_mul, Units.val_mul, mul_assoc, AlgEquiv.mul_apply] at h
      exact h.trans (congrArg τ (hf D γ).symm)
    refine ⟨⟨f, equiv⟩, funext fun D ↦ Subtype.ext ?_⟩
    have h := hf D 1
    rw [map_one, Units.val_one, one_mul] at h
    exact h

/-- Base change of a spanning subalgebra to the fraction field. Injectivity
follows by clearing a single denominator in the tensor product. -/
private theorem orderBaseChange {B : Type u} [CommRing B] [Algebra K B] [Algebra (𝓞 K) B]
    [IsScalarTower (𝓞 K) K B] (O : Subalgebra (𝓞 K) B) (h : Submodule.span K (O : Set B) = ⊤) :
    Nonempty ((K ⊗[𝓞 K] O) ≃ₐ[K] B) := by
  let f := AlgHom.liftEquiv (𝓞 K) K O B O.val
  have hf (x : O) : f ((1 : K) ⊗ₜ[𝓞 K] x) = x.val :=
    (AlgHom.liftEquiv_tmul O.val (1 : K) x).trans (one_smul K _)
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · let j := TensorProduct.mk (𝓞 K) K O 1
    refine IsLocalizedModule.injective_of_map_zero (𝓞 K)⁰ j
      (g := (f.restrictScalars (𝓞 K)).toLinearMap) fun x hx ↦ ?_
    have hx' : x = 0 := Subtype.ext ((hf x).symm.trans hx)
    rw [hx', map_zero]
  · have hs : Submodule.span K (O : Set B) ≤ f.toLinearMap.range :=
      Submodule.span_le.mpr fun x hx ↦ ⟨(1 : K) ⊗ₜ[𝓞 K] (⟨x, hx⟩ : O), hf ⟨x, hx⟩⟩
    rw [h] at hs
    exact LinearMap.range_eq_top.mp (top_unique hs)

end GenericDecomposition

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Generic decomposition of the integral ray class
algebra: `F ⊗_A R(𝔯𝔞) ≃ ∏_{𝔡 ∣ 𝔞} F(𝔯𝔞/𝔡)` as `F`-algebras (citing [BdS3, (4.1.6)–(4.1.7)
and §7.4]). -/
theorem integralRayClassAlgebra_generic_decomp (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    Nonempty ((F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S) ≃ₐ[F]
      ((D : IdealDivisor I) → rayClassField F Ω (idealDiv I D.val D.property) S)) := by
  obtain ⟨e⟩ := orderBaseChange (integralRayClassOrder F Ω I S)
    (integralRayClassOrder_spec F Ω I S).2.1
  obtain ⟨g⟩ := rayEvaluationEquiv (E := Ω) I S
  exact ⟨e.trans g⟩

/-- Paper: Complete B.1.2, (B.1.2.1), p. 601. Cardinality decomposition of the Deligne–Ribet
monoid: `#DR(𝔯𝔞) = ∑_{𝔡 ∣ 𝔞} #Cl_{𝔯𝔞/𝔡}(F)` (citing [BdS3, (4.1.6)–(4.1.7)]). -/
theorem deligneRibet_card_eq_sum_rayClassGroup
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    haveI : Finite (IdealDivisor I) := idealDivisor_finite I
    letI : Fintype (IdealDivisor I) := Fintype.ofFinite (IdealDivisor I)
    Nat.card (DeligneRibet I S) =
      ∑ D : IdealDivisor I, Nat.card (RayClassGroup (idealDiv I D.val D.property) S) := by
  have : Finite (IdealDivisor I) := idealDivisor_finite I
  let : Fintype (IdealDivisor I) := Fintype.ofFinite _
  have (D : IdealDivisor I) : Finite (RayClassGroup (idealDiv I D.val D.property) S) :=
    finite_rayClassGroup _ _
  obtain ⟨e, -⟩ := exists_drDecomposition I S
  exact (Nat.card_congr e.symm).trans Nat.card_sigma

end RayClassAlgebras

end Masullo.AppendixB
