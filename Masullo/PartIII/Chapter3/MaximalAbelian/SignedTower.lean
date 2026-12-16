module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.InvariantOrders
public import Mathlib.FieldTheory.Relrank
import Masullo.PartIII.Chapter3.MaximalAbelian.SignedTower_Imports

/-! Complete, Part III, Chapter 3.

ADIII v1, §10.1, pp. 34–35 (TeX lines 3296–3427). The tower M_S with prescribed real places
(Definition 10.1, (10.1.1)), its finite subextensions (Lemma 10.2), the real conjugations and
the subgroup C_T (Definition 10.3, (10.1.2)), and the Kronecker–Weber theorem for F^ab
(Theorem 10.4, (10.1.3)–(10.1.5)), with the example over ℚ at level 5 of "What generates the
field". §§10.2–10.3 are in Sec10.

Encoding.
* The fixed algebraic closure F̄ is a field Ω with compatible F- and H-algebra structures,
  algebraically closed over both. Point fields live in Ω as intermediate fields over H, as in
  Definition 4.2 (`pointField`, `allPointField`).
* The ray class field F_{I,S} is the point field `realizationField ρ_{I,S}` of a realization
  ρ_{I,S} of Definition 7.1 (Lemma 7.5 identifies it with the ray class field). A tower is
  indexed by a family ρ = (ρ_{I,S})_I of realizations, one for every nonzero ideal I.
* X_{I,S} is the finite flat B-scheme of Proposition 8.13; its geometric points are read on its
  generic fibre 𝒪(X_{I,S}) ⊗_B H ≃ Q_{I,S} = ∏_{D∣I} F_{D,S} (`SignedGenericAlgebra`), which is
  legitimate by Definition 4.2 (`integralModel_pointField`).
* F^ab is the compositum in Ω of all finite abelian extensions of F (`maxAbelian`). A real
  place τ splits completely in a finite extension L when every place of L above it is real
  (Mathlib's `InfinitePlace.IsUnramifiedIn`).
* The degree [K' : K] of an extension of intermediate fields K ≤ K' is Mathlib's
  `IntermediateField.relfinrank K K'`. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

universe uF uH uΩ

section Tower

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type uΩ} [Field Ω] [Algebra H Ω]
variable {S : Set {τ : InfinitePlace F // τ.IsReal}}

/-- Paper: Complete Definition III.3.1.1.1, (III.3.1.1.1), p. 284. The tower with prescribed real places
M_S = H(X_{I,S}(F̄) : 0 ≠ I ⊆ A): the compositum over all nonzero ideals I of the point fields
of X_{I,S}, each read on the generic fibre Q_{I,S} = ∏_{D∣I} F_{D,S} of Proposition 8.13 for the
realization ρ_{I,S} of the family ρ.
Deviation: X_{I,S} enters through its generic fibre (legitimate by Definition 4.2,
`integralModel_pointField`), and the realizations ρ_{I,S} are supplied as a family; every
statement below assumes each member is a realization (`IsSignedRealization`). -/
@[expose] def signedTower (ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S) :
    IntermediateField H Ω :=
  ⨆ I, allPointField H (SignedGenericAlgebra (ρ I)) Ω

/-- Paper: Complete Definition III.3.1.1.1, (III.3.1.1.1), p. 284. M_S is the compositum of the point fields of the
generic fibres Q_{I,S}. -/
theorem signedTower_def (ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S) :
    signedTower ρ = ⨆ I, allPointField H (SignedGenericAlgebra (ρ I)) Ω :=
  rfl

variable (S) in
open scoped Classical in
/-- Paper: Complete Definition III.3.1.1.1, p. 284. r_1 = #R_F is Mathlib's `nrRealPlaces F`, and S ⊆ R_F gives
|S| ≤ r_1, so the exponent r_1 − |S| of Theorem 10.4 involves no truncated subtraction. -/
theorem ncard_le_nrRealPlaces : S.ncard ≤ InfinitePlace.nrRealPlaces F := by
  show S.ncard ≤ Fintype.card _
  rw [← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card S

variable (S) in
open scoped Classical in
/-- Paper: Complete Definition III.3.1.1.3, (III.3.1.1.2), p. 284. |T| = r_1 − |S| for T = R_F ∖ S. -/
theorem ncard_compl_eq : (Sᶜ).ncard = InfinitePlace.nrRealPlaces F - S.ncard := by
  have h := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at h
  show _ = Fintype.card _ - _
  omega

section PointHelpers

/-- A geometric point of a finite product of subfields of Ω factors through one coordinate. -/
private theorem sec10a_pi_algHom_factor {H Ω ι : Type*} [Field H] [Field Ω] [Algebra H Ω]
    [Finite ι] (K : ι → IntermediateField H Ω) (P : (∀ i, K i) →ₐ[H] Ω) :
    ∃ i, ∃ Q : K i →ₐ[H] Ω, ∀ x, P x = Q (x i) := by
  classical
  cases nonempty_fintype ι
  have hsum : ∑ i, P (Pi.single i 1) = 1 := by
    have h := Finset.univ_sum_single (1 : ∀ i, K i)
    simp only [Pi.one_apply] at h
    rw [← map_sum, h, map_one]
  obtain ⟨i, hi⟩ : ∃ i, P (Pi.single i 1) ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ i, P (Pi.single i 1) = 0 := fun i ↦ by_contra fun h ↦ hcon ⟨i, h⟩
    rw [Finset.sum_eq_zero fun i _ ↦ hcon' i] at hsum
    exact zero_ne_one hsum
  have hidem : P (Pi.single i 1) * P (Pi.single i 1) = P (Pi.single i 1) := by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  have hone : P (Pi.single i 1) = 1 := mul_left_cancel₀ hi (hidem.trans (mul_one _).symm)
  have hx : ∀ x : (∀ i, K i), P x = P (Pi.single i (x i)) := fun x ↦ by
    have h1 : x * Pi.single i 1 = Pi.single i (x i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]
    rw [← h1, map_mul, hone, mul_one]
  refine ⟨i, { toFun := fun y ↦ P (Pi.single i y)
               map_one' := hone
               map_mul' := fun a b ↦ by rw [Pi.single_mul, map_mul]
               map_zero' := by rw [Pi.single_zero, map_zero]
               map_add' := fun a b ↦ by rw [Pi.single_add, map_add]
               commutes' := fun h ↦ ?_ }, hx⟩
  have h2 := hx (algebraMap H (∀ i, K i) h)
  rw [AlgHom.commutes] at h2
  exact h2.symm

end PointHelpers

/-- Paper: Complete Lemma III.3.1.1.2, proof, p. 284 (with Proposition 8.13). At one level I the point field of
X_{I,S} is F_{I,S}: the compositum of the fields of all geometric points of
Q_{I,S} = ∏_{D∣I} F_{D,S} is the field of the primitive factor. -/
theorem allPointField_signedGenericAlgebra [IsAlgClosure H Ω] {g : Ground F H}
    {I : (Ideal (𝓞 F))⁰} {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : IsSignedRealization I S g ρ) :
    allPointField H (SignedGenericAlgebra ρ) Ω = realizationField ρ := by
  classical
  have hfin : Finite {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val} := by
    have hI0 : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
    have : Fintype {x : Ideal (𝓞 F) // x ∣ I.val} :=
      UniqueFactorizationMonoid.fintypeSubtypeDvd I.val hI0
    exact Finite.of_injective (fun D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val} ↦
      (⟨D.val.val, Ideal.dvd_iff_le.mpr D.property⟩ : {x : Ideal (𝓞 F) // x ∣ I.val}))
      (fun D D' h ↦ by
        have h' := congrArg (fun x : {x : Ideal (𝓞 F) // x ∣ I.val} ↦ x.val) h
        exact Subtype.ext (Subtype.ext h'))
  have hself : realizationField ((signedResidueReduction S I I le_rfl).comp ρ) =
      realizationField ρ := by
    let _ : Algebra F Ω := ((algebraMap H Ω).comp (algebraMap F H)).toAlgebra
    have _ : IsScalarTower F H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : Algebra.IsAlgebraic H Ω := IsAlgClosure.isAlgebraic
    have _ : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F H Ω
    have _ : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed H, inferInstance⟩
    exact IntermediateField.restrictScalars_injective F
      ((hρ.reduction le_rfl).restrictScalars_eq _ hρ.isSignedRayField)
  refine le_antisymm (iSup_le fun P ↦ IntermediateField.adjoin_le_iff.mpr ?_) ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨D, Q, hQ⟩ := sec10a_pi_algHom_factor (fun D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val} ↦
      realizationField ((signedResidueReduction S I D.val D.property).comp ρ)) P
    have hrange := (hρ.reduction D.property).primitive_fieldRange Q
    have hmem : Q (x D) ∈ Q.fieldRange := ⟨x D, rfl⟩
    rw [hrange] at hmem
    have hPx : P x = Q (x D) := hQ x
    rw [SetLike.mem_coe, hPx]
    exact realizationField_reduction_le ρ D.val D.property hmem
  · intro y hy
    rw [← hself] at hy
    refine (le_iSup (fun P : SignedGenericAlgebra ρ →ₐ[H] Ω ↦ pointField P)
      ((IntermediateField.val _).comp (Pi.evalAlgHom H (fun D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val} ↦
        ↥(realizationField ((signedResidueReduction S I D.val D.property).comp ρ)))
        ⟨I, le_rfl⟩))) (IntermediateField.subset_adjoin H _
          ⟨Pi.single (⟨I, le_rfl⟩ : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) ⟨y, hy⟩, ?_⟩)
    have h3 := Pi.single_eq_same (M := fun D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val} ↦
      ↥(realizationField ((signedResidueReduction S I D.val D.property).comp ρ)))
      ⟨I, le_rfl⟩ ⟨y, hy⟩
    exact congrArg Subtype.val h3

/-- Paper: Complete Lemma III.3.1.1.2, proof, p. 284. For I ∣ I' (that is, I' ⊆ I) the ray fields satisfy
F_{I,S} ⊆ F_{I',S}, for any realizations ρ_{I,S} and ρ_{I',S}. -/
theorem realizationField_mono [IsAlgClosure H Ω] {g : Ground F H} {I I' : (Ideal (𝓞 F))⁰}
    (hII' : I'.val ≤ I.val) {ρ : Gal(Ω/H) →* SignedResidueClass I S}
    {ρ' : Gal(Ω/H) →* SignedResidueClass I' S} (hρ : IsSignedRealization I S g ρ)
    (hρ' : IsSignedRealization I' S g ρ') :
    realizationField ρ ≤ realizationField ρ' := by
  let _ : Algebra F Ω := ((algebraMap H Ω).comp (algebraMap F H)).toAlgebra
  have _ : IsScalarTower F H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsAlgebraic H Ω := IsAlgClosure.isAlgebraic
  have _ : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F H Ω
  have _ : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed H, inferInstance⟩
  have hred := hρ'.reduction hII'
  have heq : realizationField ρ =
      realizationField ((signedResidueReduction S I' I hII').comp ρ') :=
    IntermediateField.restrictScalars_injective F
      (hρ.restrictScalars_eq _ hred.isSignedRayField)
  rw [heq]
  exact realizationField_reduction_le ρ' I hII'

/-- Paper: Complete Lemma III.3.1.1.2, p. 284. M_S is the compositum of the fields F_{I,S}. -/
theorem signedTower_eq_iSup [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    signedTower ρ = ⨆ I, realizationField (ρ I) := by
  rw [signedTower_def]
  exact iSup_congr fun I ↦ allPointField_signedGenericAlgebra (hρ I)

/-- Paper: Complete Lemma III.3.1.1.2, proof, p. 284. The fields F_{I,S} form a directed family: two levels are
dominated by their least common multiple. -/
theorem directed_realizationField [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    Directed (· ≤ ·) fun I ↦ realizationField (ρ I) := by
  intro I I'
  refine ⟨I * I', realizationField_mono ?_ (hρ I) (hρ _), realizationField_mono ?_ (hρ I') (hρ _)⟩
  · rw [Submonoid.coe_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  · rw [Submonoid.coe_mul]
    exact Ideal.mul_le_inf.trans inf_le_right

/-- Paper: Complete Lemma III.3.1.1.2, p. 284. M_S is the directed union of the fields F_{I,S}: as a set it is
the union of the F_{I,S}. -/
theorem coe_signedTower [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    (signedTower ρ : Set Ω) = ⋃ I, (realizationField (ρ I) : Set Ω) := by
  rw [signedTower_eq_iSup hρ]
  exact IntermediateField.coe_iSup_of_directed (directed_realizationField hρ)

section Conductor

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

-- As in RayClassAction, transport both the splitting test and its generators.
-- Here the comparison must preserve the actual inclusions of fields as well.
variable {K L F E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field F] [NumberField F] [Field E] [NumberField E]

/-- The splitting test, stated independently of an ambient algebraic closure. -/
private def sec10a_signedGenerator (I : (Ideal (𝓞 K))⁰) (S : Set {τ : InfinitePlace K // τ.IsReal})
    (p : Ideal (𝓞 K)) : Prop :=
  ∃ a : 𝓞 K, Ideal.span {a} = p ∧ a - 1 ∈ I.val ∧
    ∀ τ ∈ S, 0 < InfinitePlace.embedding_of_isReal τ.property a

private def sec10a_rayLaw (I : (Ideal (𝓞 K))⁰)
    (S : Set {τ : InfinitePlace K // τ.IsReal}) (L : Type*) [Field L] [Algebra K L] : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ I.val →
    ((v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L ↔ sec10a_signedGenerator I S v.asIdeal)

private def sec10a_modulus {k : Type} [Field k] [NumberField k] (I : (Ideal (𝓞 k))⁰)
    (S : Set {τ : InfinitePlace k // τ.IsReal}) : Modulus k :=
  ⟨I.val, nonZeroDivisors.ne_zero I.property, S.toFinite.toFinset⟩

/-- Tau Ceti constructs its class fields over number fields in universe zero. -/
private theorem sec10a_small_rayLaw {k : Type} [Field k] [NumberField k] (I : (Ideal (𝓞 k))⁰)
    (S : Set {τ : InfinitePlace k // τ.IsReal}) :
    sec10a_rayLaw I S (rayClassField (sec10a_modulus I S)) := by
  classical
  let m := sec10a_modulus I S
  intro v hv
  let p : integralIdealsPrimeTo m := ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨v.ne_bot, (primeIdeal_isCoprime_of_not_dvd v hv).sup_eq⟩)⟩
  have hp : p.val.IsMaximal := v.isMaximal
  refine (ncard_primesOver_rayClassField_eq_finrank_iff m p).trans ?_
  have hmS (w) : w ∈ m.infinitePart ↔ w ∈ S := Set.Finite.mem_toFinset _
  simp only [hmS]
  exact ⟨fun ⟨a, ha, hs, e⟩ ↦ ⟨a, e.symm, ha, hs⟩, fun ⟨a, e, ha, hs⟩ ↦ ⟨a, ha, hs, e.symm⟩⟩

private theorem sec10a_comap_ne_bot {R T : Type*} [CommRing R] [CommRing T] (f : R ≃+* T)
    {P : Ideal T} (hP : P ≠ ⊥) : P.comap f ≠ ⊥ := by
  intro h
  apply hP
  rw [← Ideal.map_comap_of_surjective f f.surjective P, h, Ideal.map_bot]

private def sec10a_pullIdeal (f : K ≃+* F) (I : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 K))⁰ :=
  ⟨I.val.comap (RingOfIntegers.mapRingEquiv f), mem_nonZeroDivisors_of_ne_zero
    (sec10a_comap_ne_bot _ (nonZeroDivisors.ne_zero I.property))⟩

private def sec10a_pullReal (f : K ≃+* F) (τ : {τ : InfinitePlace F // τ.IsReal}) :
    {τ : InfinitePlace K // τ.IsReal} :=
  ⟨τ.val.comap (f : K →+* F), (InfinitePlace.isReal_comap_iff f).mpr τ.property⟩

private theorem sec10a_signedGenerator_comap (f : K ≃+* F) (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (p : Ideal (𝓞 F)) :
    sec10a_signedGenerator (sec10a_pullIdeal f I)
      (sec10a_pullReal f '' S) (p.comap (RingOfIntegers.mapRingEquiv f)) ↔ sec10a_signedGenerator I S p := by
  let e := RingOfIntegers.mapRingEquiv f
  have span (a : 𝓞 K) : Ideal.span {a} = p.comap e ↔ Ideal.span {e a} = p := by
    have h : Ideal.map e (Ideal.span {a}) = Ideal.span {e a} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [← h]
    exact ⟨fun he ↦ he.symm ▸ Ideal.map_comap_of_surjective e e.surjective p, fun he ↦
      (Ideal.comap_map_of_bijective e e.bijective).symm.trans (congrArg (Ideal.comap e) he)⟩
  have sign (a : 𝓞 K) (τ : {τ : InfinitePlace F // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (sec10a_pullReal f τ).property a =
        InfinitePlace.embedding_of_isReal τ.property (e a) := by
    dsimp only [sec10a_pullReal]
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

private theorem sec10a_comap_over_iff (f : K ≃+* F) (g : L ≃+* E)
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

private theorem sec10a_ncard_comap_primesOver (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c)) (p : Ideal (𝓞 F)) :
    (p.primesOver (𝓞 E)).ncard =
      ((p.comap (RingOfIntegers.mapRingEquiv f)).primesOver (𝓞 L)).ncard := by
  let e := RingOfIntegers.mapRingEquiv g
  refine Set.ncard_congr (fun Q _ ↦ Q.comap e)
    (fun Q hQ ↦ ⟨hQ.1.comap e, (sec10a_comap_over_iff f g he p Q).mpr hQ.2⟩)
    (fun _ _ _ _ h ↦ Ideal.comap_injective_of_surjective e e.surjective h) ?_
  rintro q ⟨hq, hover⟩
  have h := Ideal.comap_map_of_bijective e e.bijective (I := q)
  exact ⟨q.map e, ⟨Ideal.map_isPrime_of_equiv e, (sec10a_comap_over_iff f g he p _).mp
    (h.symm ▸ hover)⟩, h⟩

private theorem sec10a_rayLaw_transport (f : K ≃+* F) (g : L ≃+* E)
    (he : ∀ c, g (algebraMap K L c) = algebraMap F E (f c))
    [IsAbelianGalois K L] [IsAbelianGalois F E] (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (h : sec10a_rayLaw (sec10a_pullIdeal f I)
      (sec10a_pullReal f '' S) L) : sec10a_rayLaw I S E := by
  intro v hv
  let e := RingOfIntegers.mapRingEquiv f
  let p : HeightOneSpectrum (𝓞 K) := ⟨v.asIdeal.comap e, v.isPrime.comap e, sec10a_comap_ne_bot e v.ne_bot⟩
  have hp : ¬ p.asIdeal ∣ I.val.comap e := by
    intro hd
    apply hv
    have hh := Ideal.map_mono (f := e) (Ideal.le_of_dvd hd)
    rw [Ideal.map_comap_of_surjective e e.surjective] at hh
    exact Ideal.dvd_iff_le.mpr (hh.trans_eq (Ideal.map_comap_of_surjective e e.surjective _))
  have hd : Module.finrank F E = Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (RingEquiv.algAutCongr f g he).toEquiv.symm
  rw [sec10a_ncard_comap_primesOver f g he, hd]
  exact (h p hp).trans (sec10a_signedGenerator_comap f I S _)

/-- Bauer's criterion applied outside the finite set of primes dividing I. -/
private theorem sec10a_ray_unique {Ω : Type*} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
    {A B : IntermediateField F Ω} (ha : IsSignedRayField I S A) (hb : IsSignedRayField I S B) :
    A = B := by
  have := ha.1
  have := hb.1
  have := ha.2.1
  have := hb.2.1
  have : NumberField A := NumberField.of_module_finite F _
  have : NumberField B := NumberField.of_module_finite F _
  have hf : {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ I.val}.Finite :=
    Ideal.finite_factors (nonZeroDivisors.ne_zero I.property)
  apply le_antisymm <;>
    apply (IntermediateField.le_iff_eventually_splitCompletely_imp_splitCompletely _ _).mpr
  · exact Filter.mem_of_superset hf.compl_mem_cofinite fun v hv h ↦
      (ha.2.2 v hv).mpr ((hb.2.2 v hv).mp h)
  · exact Filter.mem_of_superset hf.compl_mem_cofinite fun v hv h ↦
      (hb.2.2 v hv).mpr ((ha.2.2 v hv).mp h)

end Conductor

section SmallConductor

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {k : Type} [Field k] [NumberField k] [Algebra F Ω] [IsAlgClosure F Ω]
  (f : k ≃+* F) (e : SeparableClosure k ≃+* Ω)

/-- Realize the small ray field inside Ω, retaining the membership test under the chosen
equivalence of closures. This lets us compare all levels using the same embedding of L. -/
private theorem sec10a_ray_image
    (he : ∀ x, e (algebraMap k _ x) = algebraMap F Ω (f x))
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ D : IntermediateField F Ω, IsSignedRayField I S D ∧
      ∀ x, e x ∈ D ↔ x ∈ rayClassField (sec10a_modulus (sec10a_pullIdeal f I)
        (sec10a_pullReal f '' S)) := by
  let R := rayClassField (sec10a_modulus (sec10a_pullIdeal f I) (sec10a_pullReal f '' S))
  let : Algebra F R := ((algebraMap k R).comp f.symm.toRingHom).toAlgebra
  let j : R →ₐ[F] Ω :=
    { e.toRingHom.comp R.val.toRingHom with
      commutes' := fun a ↦ (he (f.symm a)).trans (congrArg (algebraMap F Ω) (f.apply_symm_apply a)) }
  let g := j.equivFieldRange.toRingEquiv
  have : NumberField j.fieldRange := NumberField.of_ringEquiv R _ g
  have hg (c : k) : g (algebraMap k R c) = algebraMap F j.fieldRange (f c) :=
    Subtype.ext (he c)
  have hab := IsAbelianGalois.of_equiv_equiv f g (RingHom.ext fun c ↦ (hg c).symm)
  have law := sec10a_rayLaw_transport f g hg I S
    (sec10a_small_rayLaw (sec10a_pullIdeal f I) (sec10a_pullReal f '' S))
  refine ⟨j.fieldRange, ⟨inferInstance, hab, law⟩, fun x ↦ ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩⟩
  rintro ⟨y, hy⟩
  exact (e.injective (show e y = e x from hy)) ▸ y.property

/-- Ramification at real places is preserved under the change of universes. -/
private theorem sec10a_conductor_infinite {L : IntermediateField F Ω}
    {M : IntermediateField k (SeparableClosure k)} [NumberField M] [IsAbelianGalois k M]
    (g : M ≃+* L) (hg : ∀ x, g (algebraMap k M x) = algebraMap F L (f x))
    (hL : ∀ τ ∉ S, τ.val.IsUnramifiedIn L) :
    (abelianConductor k M).infinitePart ⊆ (sec10a_pullReal f '' S).toFinite.toFinset := by
  intro w hw
  rw [Set.Finite.mem_toFinset]
  have heq : (sec10a_pullReal f (sec10a_pullReal f.symm w)) = w := by
    apply Subtype.ext
    dsimp only [sec10a_pullReal]
    rw [← InfinitePlace.comap_comp, RingEquiv.symm_comp, InfinitePlace.comap_id]
  refine ⟨sec10a_pullReal f.symm w, ?_, heq⟩
  by_contra h
  apply (mem_infinitePart_abelianConductor_iff w).mp hw
  intro v hv
  have hc : (v.comap (g.symm : L →+* M)).comap (algebraMap F L) =
      (sec10a_pullReal f.symm w).val := by
    have hcomp : (g.symm : L →+* M).comp (algebraMap F L) =
        (algebraMap k M).comp (f.symm : F →+* k) := by
      apply RingHom.ext
      intro a
      exact g.symm_apply_eq.mpr ((hg (f.symm a)).trans
        (congrArg (algebraMap F L) (f.apply_symm_apply a))).symm
    rw [← InfinitePlace.comap_comp, hcomp, InfinitePlace.comap_comp, hv]
    rfl
  have hu := hL _ h _ hc
  rw [InfinitePlace.isUnramified_iff, hc, InfinitePlace.isReal_comap_iff g.symm] at hu
  exact InfinitePlace.isUnramified_iff.mpr (.inl (hu.resolve_right
    (InfinitePlace.not_isComplex_iff_isReal.mpr (sec10a_pullReal f.symm w).property)))

end SmallConductor

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields in
/-- Paper: Complete Lemma III.3.1.1.2, p. 284, and field generation, p. 35. The finite conductor
is the least finite level for the given allowed real places. Project formulation
using the split-prime recognition of Lemma 7.3. -/
theorem exists_le_rayField_of_isUnramifiedIn [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    [FiniteDimensional F L] [IsAbelianGalois F L] (hL : ∀ τ ∉ S, τ.val.IsUnramifiedIn L) :
    ∃ I : (Ideal (𝓞 F))⁰,
      (∃ K : IntermediateField F Ω, IsSignedRayField I S K ∧ L ≤ K) ∧
      ∀ (J : (Ideal (𝓞 F))⁰) (K : IntermediateField F Ω),
        IsSignedRayField J S K → (L ≤ K ↔ I.val ∣ J.val) := by
  -- Compute the conductor for the image M of L in the separable closure of a small copy of F.
  have : Small.{0} F := Module.Finite.small ℚ F
  let k := Shrink.{0} F
  let f : k ≃+* F := Shrink.ringEquiv F
  have : NumberField k := NumberField.of_ringEquiv F k f.symm
  let e := IsAlgClosure.equivOfEquiv (SeparableClosure k) Ω f
  have he (x : k) := IsAlgClosure.equivOfEquiv_algebraMap (SeparableClosure k) Ω f x
  let : Algebra k L := ((algebraMap F L).comp f.toRingHom).toAlgebra
  let i : L →ₐ[k] SeparableClosure k :=
    { e.symm.toRingHom.comp L.val.toRingHom with
      commutes' := fun a ↦ e.symm_apply_eq.mpr (he a).symm }
  let M := i.fieldRange
  let g : M ≃+* L := i.equivFieldRange.symm.toRingEquiv
  have hg (x : k) : g (algebraMap k M x) = algebraMap F L (f x) :=
    i.equivFieldRange.symm.commutes x
  have : NumberField L := NumberField.of_module_finite F L
  have : NumberField M := NumberField.of_ringEquiv L M g.symm
  have : IsAbelianGalois k M := IsAbelianGalois.of_equiv_equiv f.symm g.symm
    (RingHom.ext fun x ↦ g.injective (by
      exact (hg (f.symm x)).trans ((congrArg (algebraMap F L) (f.apply_symm_apply x)).trans
        (g.apply_symm_apply _).symm)))
  have hinf := sec10a_conductor_infinite f g hg hL
  let d := RingOfIntegers.mapRingEquiv f
  let C := abelianConductor k M
  let I : (Ideal (𝓞 F))⁰ := ⟨C.finitePart.map d, mem_nonZeroDivisors_of_ne_zero
    (mt (Ideal.map_eq_bot_iff_of_injective d.injective).mp C.finitePart_ne_bot)⟩
  have hiff (J : (Ideal (𝓞 F))⁰) (K : IntermediateField F Ω) (hK : IsSignedRayField J S K) :
      L ≤ K ↔ I.val ∣ J.val := by
    obtain ⟨D, hD, hmem⟩ := sec10a_ray_image f e he J S
    rw [sec10a_ray_unique hK hD]
    let m := sec10a_modulus (sec10a_pullIdeal f J) (sec10a_pullReal f '' S)
    have hle : L ≤ D ↔ M ≤ rayClassField m := by
      refine ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ (hmem _).mp ?_, fun h x hx ↦ ?_⟩
      · rw [show e (i.toRingHom x) = x from e.apply_symm_apply _]
        exact h x.property
      · rw [← e.apply_symm_apply x, hmem]
        exact h ⟨⟨x, hx⟩, rfl⟩
    -- The infinite part is already allowed, so only finite divisibility remains.
    have hadm := isAdmissibleModulus_iff_le_rayClassField m M.val
    rw [IntermediateField.fieldRange_val, isAdmissibleModulus_iff_abelianConductor_dvd,
      Modulus.dvd_iff] at hadm
    have hsub : (abelianConductor k M).infinitePart ⊆ m.infinitePart := hinf
    rw [hle, ← hadm, and_iff_left hsub, Ideal.dvd_iff_le, Ideal.dvd_iff_le]
    exact ⟨fun h ↦ (Ideal.map_comap_of_surjective d d.surjective J.val).ge.trans
      (Ideal.map_mono h), fun h ↦ (Ideal.comap_mono h).trans_eq (Ideal.comap_map_of_bijective d d.bijective)⟩
  obtain ⟨K, hK, -⟩ := sec10a_ray_image f e he I S
  exact ⟨I, ⟨K, hK, (hiff _ _ hK).mpr dvd_rfl⟩, hiff⟩

section UnramifiedHelpers

/-- A real place unramified in K is unramified in every subextension L ≤ K. -/
private theorem sec10a_isUnramifiedIn_mono {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {L K : IntermediateField F Ω} (h : L ≤ K) [Algebra.IsAlgebraic F K] {τ : InfinitePlace F}
    (hτ : τ.IsUnramifiedIn K) : τ.IsUnramifiedIn L := by
  intro v hv
  let f : L →ₐ[F] K := IntermediateField.inclusion h
  let _ : Algebra L K := f.toRingHom.toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := F) L
  obtain ⟨v', hv'⟩ := InfinitePlace.comap_surjective (k := L) (K := K) v
  have hv'' : v'.comap (f : L →+* K) = v := hv'
  have h1 : v'.comap (algebraMap F K) = τ := by
    rw [← hv, ← hv'', ← InfinitePlace.comap_comp, AlgHom.comp_algebraMap]
  rw [← hv'']
  exact (hτ v' h1).comap_algHom f

end UnramifiedHelpers

/-- Paper: Complete Lemma III.3.1.1.2, p. 284. A finite abelian extension L of F lies in M_S if and only if every
real place outside S splits completely in L. -/
theorem le_signedTower_iff [Algebra F Ω] [IsScalarTower F H Ω] [IsAlgClosure H Ω]
    [IsAlgClosure F Ω] {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) (L : IntermediateField F Ω)
    [FiniteDimensional F L] [IsAbelianGalois F L] :
    L ≤ (signedTower ρ).restrictScalars F ↔ ∀ τ ∉ S, τ.val.IsUnramifiedIn L := by
  constructor
  · intro hL τ hτ
    obtain ⟨a, haL, hLa⟩ : ∃ a : Ω, a ∈ L ∧ L = IntermediateField.adjoin F {a} := by
      obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
      refine ⟨α, α.property, ?_⟩
      have h := congrArg (IntermediateField.map L.val) hα
      rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
        IntermediateField.fieldRange_val] at h
      exact h.symm
    have hmem : a ∈ (signedTower ρ : Set Ω) := hL haL
    rw [coe_signedTower hρ, Set.mem_iUnion] at hmem
    obtain ⟨I, hI⟩ := hmem
    have hle : L ≤ (realizationField (ρ I)).restrictScalars F :=
      hLa.le.trans (IntermediateField.adjoin_simple_le_iff.mpr hI)
    have hfin := (hρ I).isSignedRayField.1
    exact sec10a_isUnramifiedIn_mono hle ((hρ I).isUnramifiedIn_of_not_mem τ hτ)
  · intro h x hx
    obtain ⟨I, ⟨K, hK, hLK⟩, -⟩ := exists_le_rayField_of_isUnramifiedIn S L h
    rw [← (hρ I).restrictScalars_eq K hK] at hLK
    have hx' : x ∈ realizationField (ρ I) := hLK hx
    have hle : realizationField (ρ I) ≤ signedTower ρ := by
      rw [signedTower_eq_iSup hρ]
      exact le_iSup (fun I ↦ realizationField (ρ I)) I
    exact hle hx'

end Tower

section Conjugations

variable {F : Type uF} [Field F] [NumberField F]
variable {Ω : Type uΩ} [Field Ω] [Algebra F Ω]

variable (F Ω) in
/-- Paper: Complete Definition III.3.1.1.3, p. 284 (the notation F^ab). The maximal abelian extension of F in
Ω: the compositum of all finite abelian extensions of F inside Ω. -/
@[expose] def maxAbelian : IntermediateField F Ω :=
  ⨆ L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L}, L.val

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Every finite abelian extension of F in Ω lies in F^ab. -/
theorem le_maxAbelian (L : IntermediateField F Ω) [FiniteDimensional F L]
    [IsAbelianGalois F L] : L ≤ maxAbelian F Ω :=
  le_iSup (fun L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L} ↦
    L.val) ⟨L, ‹_›, ‹_›⟩

/-- Paper: Complete Definition III.3.1.1.3, p. 284. F^ab is Galois over F. -/
theorem maxAbelian_isGalois [IsAlgClosure F Ω] : IsGalois F (maxAbelian F Ω) := by
  have hn : ∀ L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L}, Normal F L.val := fun L ↦ by
    have := L.property.2
    infer_instance
  have hnormal : Normal F (maxAbelian F Ω) := IntermediateField.normal_iSup F Ω _
  exact IsGalois.mk

section CommHelpers

/-- Automorphisms of a field M over F commute on every abelian intermediate field. -/
private theorem sec10a_comm_on_abelian {F M : Type*} [Field F] [Field M] [Algebra F M]
    (L : IntermediateField F M) [IsAbelianGalois F L] (σ σ' : M ≃ₐ[F] M) (y : M) (hy : y ∈ L) :
    σ (σ' y) = σ' (σ y) := by
  have hcomm : σ.restrictNormal L * σ'.restrictNormal L =
      σ'.restrictNormal L * σ.restrictNormal L :=
    isMulCommutative_iff.mp inferInstance _ _
  have h := congrArg (fun f : L ≃ₐ[F] L ↦ ((f ⟨y, hy⟩ : L) : M)) hcomm
  simpa only [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_apply] using h

/-- A finite compositum of abelian extensions is abelian. -/
private theorem sec10a_isAbelianGalois_biSup {F Ω ι : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (f : ι → IntermediateField F Ω) (hf : ∀ i, IsAbelianGalois F (f i)) (s : Finset ι) :
    IsAbelianGalois F ↥(⨆ i ∈ s, f i) := by
  classical
  have key : ∀ K K' : IntermediateField F Ω, K = K' → IsAbelianGalois F K' →
      IsAbelianGalois F K := by
    rintro K _ rfl h
    exact h
  induction s using Finset.induction_on with
  | empty => exact key _ ⊥ (by simp only [Finset.notMem_empty, iSup_false, iSup_bot]) inferInstance
  | insert a s ha ih =>
    have := hf a
    exact key _ _ (Finset.iSup_insert a s f) (IsAbelianGalois.sup _ _)

/-- Two embeddings of a normal extension M/F into a field K that agree on F differ by an
automorphism of M over F. -/
private theorem sec10a_exists_aut {F M K : Type*} [Field F] [Field M] [Field K] [Algebra F M]
    [Normal F M] (j₀ j : M →+* K) (h : ∀ a : F, j (algebraMap F M a) = j₀ (algebraMap F M a)) :
    ∃ s : M ≃ₐ[F] M, ∀ y, j y = j₀ (s y) := by
  let : Algebra F K := (j₀.comp (algebraMap F M)).toAlgebra
  let : Algebra M K := j₀.toAlgebra
  have : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j' : M →ₐ[F] K := { j with commutes' := h }
  exact ⟨Normal.algHomEquivAut F K M j', fun y ↦ (AlgHom.restrictNormal_commutes j' M y).symm⟩

end CommHelpers

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Gal(F^ab/F) is abelian. -/
theorem maxAbelian_mul_comm [IsAlgClosure F Ω]
    (σ σ' : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) : σ * σ' = σ' * σ := by
  refine AlgEquiv.ext fun y ↦ ?_
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup
    (f := fun L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L} ↦ L.val) y.property
  have hab := sec10a_isAbelianGalois_biSup (fun L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L} ↦ L.val) (fun L ↦ L.property.2) s
  have hle : (⨆ L ∈ s, L.val) ≤ maxAbelian F Ω :=
    iSup₂_le fun L _ ↦ le_iSup (fun L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L} ↦ L.val) L
  have hab' : IsAbelianGalois F (IntermediateField.restrict hle) :=
    IsAbelianGalois.of_algHom (IntermediateField.restrictAlgEquiv hle).symm.toAlgHom
  exact sec10a_comm_on_abelian (IntermediateField.restrict hle) σ σ' y
    ((IntermediateField.mem_restrict hle y).mpr hs)

/-- Paper: Complete Definition III.3.1.1.3, p. 284. c ∈ Gal(F^ab/F) is the complex conjugation c_τ of the real
place τ: for some embedding ι : Ω → ℂ prolonging τ, c acts on F^ab as complex conjugation
through ι. (Independence of the prolongation is `IsRealConjugation.apply_eq`.) -/
@[expose] def IsRealConjugation (τ : {τ : InfinitePlace F // τ.IsReal})
    (c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) : Prop :=
  ∃ ι : Ω →+* ℂ, InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val ∧
    ∀ y : maxAbelian F Ω, ι (c y) = starRingEnd ℂ (ι y)

section SqrtHelpers

/-- A complex square root z of a nonzero real t is purely imaginary iff t < 0 and real iff
0 < t. -/
private theorem sec10a_conj_sqrt (z : ℂ) (t : ℝ) (ht : t ≠ 0) (hz : z ^ 2 = (t : ℂ)) :
    (starRingEnd ℂ z = -z ↔ t < 0) ∧ (starRingEnd ℂ z = z ↔ 0 < t) := by
  have hre : z.re * z.re - z.im * z.im = t := by
    have h := congrArg Complex.re hz
    simpa only [pow_two, Complex.mul_re, Complex.ofReal_re] using h
  have him : z.re * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [pow_two, Complex.mul_im, Complex.ofReal_im] at h
    linarith
  rcases mul_eq_zero.mp him with h | h
  · have ht' : t < 0 := lt_of_le_of_ne (by nlinarith [mul_self_nonneg z.im]) ht
    refine ⟨iff_of_true (Complex.ext ?_ ?_) ht', iff_of_false (fun hc ↦ ?_) (not_lt.mpr ht'.le)⟩
    · rw [Complex.conj_re, Complex.neg_re, h, neg_zero]
    · rw [Complex.conj_im, Complex.neg_im]
    · have h0 : z.im = 0 := Complex.conj_eq_iff_im.mp hc
      rw [h, h0] at hre
      exact ht (by linarith)
  · have ht' : 0 < t := lt_of_le_of_ne (by nlinarith [mul_self_nonneg z.re]) (Ne.symm ht)
    refine ⟨iff_of_false (fun hc ↦ ?_) (not_lt.mpr ht'.le),
      iff_of_true (Complex.conj_eq_iff_im.mpr h) ht'⟩
    have h0 : z.re = 0 := by
      have h2 := congrArg Complex.re hc
      rw [Complex.conj_re, Complex.neg_re] at h2
      linarith
    rw [h, h0] at hre
    exact ht (by linarith)

/-- An embedding ι : Ω → ℂ prolonging the real place τ restricts on F to the real embedding
of τ. -/
private theorem sec10a_embedding_eq {F : Type uF} [Field F] [NumberField F] {Ω : Type uΩ}
    [Field Ω] [Algebra F Ω] (τ : {τ : InfinitePlace F // τ.IsReal}) (ι : Ω →+* ℂ)
    (hι : InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val) (a : F) :
    ι (algebraMap F Ω a) = ((InfinitePlace.embedding_of_isReal τ.property a : ℝ) : ℂ) := by
  have hφ : ComplexEmbedding.IsReal (ι.comp (algebraMap F Ω)) :=
    InfinitePlace.isReal_mk_iff.mp (hι ▸ τ.property)
  have he : τ.val.embedding = ι.comp (algebraMap F Ω) := by
    rw [← hι]
    exact InfinitePlace.embedding_mk_eq_of_isReal hφ
  rw [InfinitePlace.embedding_of_isReal_apply, he]
  rfl

/-- The value through ι of a square root of a ∈ F^× in F^ab squares to the real number τ(a). -/
private theorem sec10a_sqrt_data {F : Type uF} [Field F] [NumberField F] {Ω : Type uΩ}
    [Field Ω] [Algebra F Ω] (τ : {τ : InfinitePlace F // τ.IsReal}) (ι : Ω →+* ℂ)
    (hι : InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val) {a : F} (ha : a ≠ 0)
    (r : Ω) (hr : r ^ 2 = algebraMap F Ω a) :
    InfinitePlace.embedding_of_isReal τ.property a ≠ 0 ∧
      ι r ^ 2 = ((InfinitePlace.embedding_of_isReal τ.property a : ℝ) : ℂ) :=
  ⟨(map_ne_zero _).mpr ha, by rw [← map_pow, hr, sec10a_embedding_eq τ ι hι a]⟩

end SqrtHelpers

section SqrtMem

/-- A square root in Ω of a nonzero element of F lies in F^ab: F(√a) is the splitting field of
X² − a, and automorphisms of Ω over F commute on it since each sends √a to ±√a. -/
private theorem sec10a_sqrt_mem_maxAbelian [IsAlgClosure F Ω] {a : F} (ha : a ≠ 0) {r : Ω}
    (hr : r ^ 2 = algebraMap F Ω a) : r ∈ maxAbelian F Ω := by
  have halgc : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have halg : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  have hp0 : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by norm_num) a
  have hsep : (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).Separable :=
    Polynomial.separable_X_pow_sub_C a (by norm_num) ha
  have hroot : ∀ x ∈ (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω,
      x = r ∨ x = -r := by
    intro x hx
    have h := (Polynomial.mem_rootSet.mp hx).2
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((sub_eq_zero.mp h).trans hr.symm)
  have hrmem : r ∈ (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω := by
    rw [Polynomial.mem_rootSet]
    refine ⟨hp0, ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hr, sub_self]
  have hsplit := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).map (algebraMap F Ω)))
  have hfin := Polynomial.IsSplittingField.finiteDimensional
    (IntermediateField.adjoin F ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω))
    (Polynomial.X ^ 2 - Polynomial.C a : Polynomial F)
  have hgal : IsGalois F
      (IntermediateField.adjoin F ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω)) :=
    IsGalois.of_separable_splitting_field hsep
  have hnΩ : Normal F Ω := IsAlgClosure.normal F Ω
  have hcomm : ∀ s s' : Ω ≃ₐ[F] Ω, ∀ x ∈ IntermediateField.adjoin F
      ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω), s (s' x) = s' (s x) := by
    intro s s'
    have hs : ∀ t : Ω ≃ₐ[F] Ω, t r = r ∨ t r = -r := fun t ↦ by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hr, AlgEquiv.commutes]
    have hr' : s (s' r) = s' (s r) := by
      rcases hs s with h | h <;> rcases hs s' with h' | h' <;>
        simp only [h, h', map_neg, neg_neg]
    have hle : IntermediateField.adjoin F
        ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω) ≤
        (AlgHom.equalizer ((s : Ω →ₐ[F] Ω).comp (s' : Ω →ₐ[F] Ω))
          ((s' : Ω →ₐ[F] Ω).comp (s : Ω →ₐ[F] Ω))).toIntermediateField (fun x hx ↦ by
            rw [AlgHom.mem_equalizer] at hx ⊢
            rw [map_inv₀, map_inv₀, hx]) := by
      refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
      rcases hroot x hx with h | h
      · rw [h]
        exact hr'
      · rw [h]
        exact neg_mem hr'
    exact fun x hx ↦ hle hx
  have hmc : IsMulCommutative Gal(IntermediateField.adjoin F
      ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω)/F) := .of_comm fun σ σ' ↦ by
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
    obtain ⟨s', rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ'
    refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.restrictNormalHom_apply,
      AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply,
      AlgEquiv.restrictNormalHom_apply]
    exact hcomm s s' y y.property
  have hab : IsAbelianGalois F (IntermediateField.adjoin F
      ((Polynomial.X ^ 2 - Polynomial.C a : Polynomial F).rootSet Ω)) := { }
  exact le_maxAbelian _ (IntermediateField.subset_adjoin F _ hrmem)

end SqrtMem

section ConjHelpers

/-- Independence of the prolongation (Definition 10.3), in the form used for uniqueness. -/
private theorem sec10a_apply_eq [IsAlgClosure F Ω] {τ : {τ : InfinitePlace F // τ.IsReal}}
    {c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω} (hc : IsRealConjugation τ c) (ι : Ω →+* ℂ)
    (hι : InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val) (y : maxAbelian F Ω) :
    ι (c y) = starRingEnd ℂ (ι y) := by
  obtain ⟨ι₀, hι₀, h⟩ := hc
  have hgal := maxAbelian_isGalois (F := F) (Ω := Ω)
  have hF : ∀ a : F, (ι.comp (algebraMap (maxAbelian F Ω) Ω)) (algebraMap F (maxAbelian F Ω) a) =
      (ι₀.comp (algebraMap (maxAbelian F Ω) Ω)) (algebraMap F (maxAbelian F Ω) a) := fun a ↦
    (sec10a_embedding_eq τ ι hι a).trans (sec10a_embedding_eq τ ι₀ hι₀ a).symm
  obtain ⟨s, hs⟩ := sec10a_exists_aut (F := F) (ι₀.comp (algebraMap (maxAbelian F Ω) Ω))
    (ι.comp (algebraMap (maxAbelian F Ω) Ω)) hF
  have hs' : ∀ y : maxAbelian F Ω, ι (y : Ω) = ι₀ (s y : Ω) := hs
  have e : s (c y) = c (s y) := DFunLike.congr_fun (maxAbelian_mul_comm s c) y
  rw [hs', hs', ← h, e]

end ConjHelpers

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Each real place τ has exactly one complex conjugation c_τ in
Gal(F^ab/F). -/
theorem existsUnique_isRealConjugation [IsAlgClosure F Ω]
    (τ : {τ : InfinitePlace F // τ.IsReal}) :
    ∃! c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω, IsRealConjugation τ c := by
  have hgal := maxAbelian_isGalois (F := F) (Ω := Ω)
  have halg : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
  obtain ⟨ι₀, hι₀⟩ : ∃ ι₀ : Ω →+* ℂ, ι₀.comp (algebraMap F Ω) = τ.val.embedding := by
    let : Algebra F ℂ := τ.val.embedding.toAlgebra
    exact ⟨(IsAlgClosed.lift : Ω →ₐ[F] ℂ).toRingHom,
      RingHom.ext fun a ↦ (IsAlgClosed.lift : Ω →ₐ[F] ℂ).commutes a⟩
  have hmk : InfinitePlace.mk (ι₀.comp (algebraMap F Ω)) = τ.val := by
    rw [hι₀, InfinitePlace.mk_embedding]
  have hF : ∀ a : F, ((starRingEnd ℂ).comp (ι₀.comp (algebraMap (maxAbelian F Ω) Ω)))
      (algebraMap F (maxAbelian F Ω) a) =
      (ι₀.comp (algebraMap (maxAbelian F Ω) Ω)) (algebraMap F (maxAbelian F Ω) a) := fun a ↦
    (congrArg (starRingEnd ℂ) (sec10a_embedding_eq τ ι₀ hmk a)).trans
      ((Complex.conj_ofReal _).trans (sec10a_embedding_eq τ ι₀ hmk a).symm)
  obtain ⟨c, hc⟩ := sec10a_exists_aut (F := F) (ι₀.comp (algebraMap (maxAbelian F Ω) Ω))
    ((starRingEnd ℂ).comp (ι₀.comp (algebraMap (maxAbelian F Ω) Ω))) hF
  have hc' : IsRealConjugation τ c := ⟨ι₀, hmk, fun y ↦ (hc y).symm⟩
  refine ⟨c, hc', fun c' hc'' ↦ ?_⟩
  obtain ⟨ι', hι', h'⟩ := hc''
  refine AlgEquiv.ext fun y ↦ Subtype.ext (ι'.injective ?_)
  rw [h', sec10a_apply_eq hc' ι' hι']

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Restricted to the abelian extension, c_τ is independent of
the choice of a prolongation of τ: it acts as complex conjugation through every embedding
ι : Ω → ℂ prolonging τ. -/
theorem IsRealConjugation.apply_eq [IsAlgClosure F Ω] {τ : {τ : InfinitePlace F // τ.IsReal}}
    {c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω} (hc : IsRealConjugation τ c) (ι : Ω →+* ℂ)
    (hι : InfinitePlace.mk (ι.comp (algebraMap F Ω)) = τ.val) (y : maxAbelian F Ω) :
    ι (c y) = starRingEnd ℂ (ι y) := by
  exact sec10a_apply_eq hc ι hι y

/-- Paper: Complete Definition III.3.1.1.3 and Theorem III.3.1.1.4, proof, pp. 284, 285. c_τ is an involution. -/
theorem IsRealConjugation.mul_self {τ : {τ : InfinitePlace F // τ.IsReal}}
    {c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω} (hc : IsRealConjugation τ c) : c * c = 1 := by
  obtain ⟨ι, -, h⟩ := hc
  refine AlgEquiv.ext fun y ↦ Subtype.ext (ι.injective ?_)
  rw [AlgEquiv.mul_apply, h, h, Complex.conj_conj, AlgEquiv.one_apply]

/-- Paper: Complete Theorem III.3.1.1.4, proof, p. 285. For a ∈ F^× and a square root r = √a (which lies in F^ab),
c_τ sends √a to −√a precisely when τ(a) < 0. -/
theorem IsRealConjugation.apply_sqrt_eq_neg_iff {τ : {τ : InfinitePlace F // τ.IsReal}}
    {c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω} (hc : IsRealConjugation τ c) {a : F} (ha : a ≠ 0)
    (r : maxAbelian F Ω) (hr : (r : Ω) ^ 2 = algebraMap F Ω a) :
    c r = -r ↔ InfinitePlace.embedding_of_isReal τ.property a < 0 := by
  obtain ⟨ι, hι, h⟩ := hc
  obtain ⟨ht, hz⟩ := sec10a_sqrt_data τ ι hι ha (r : Ω) hr
  rw [← (sec10a_conj_sqrt _ _ ht hz).1, ← h]
  constructor
  · intro e
    rw [e, IntermediateField.coe_neg, map_neg]
  · intro e
    refine Subtype.ext (ι.injective ?_)
    rw [e, IntermediateField.coe_neg, map_neg]

/-- Paper: Complete Theorem III.3.1.1.4, proof, p. 285. For a ∈ F^× and a square root r = √a in F^ab, c_τ fixes
√a precisely when τ(a) > 0. -/
theorem IsRealConjugation.apply_sqrt_eq_self_iff {τ : {τ : InfinitePlace F // τ.IsReal}}
    {c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω} (hc : IsRealConjugation τ c) {a : F} (ha : a ≠ 0)
    (r : maxAbelian F Ω) (hr : (r : Ω) ^ 2 = algebraMap F Ω a) :
    c r = r ↔ 0 < InfinitePlace.embedding_of_isReal τ.property a := by
  obtain ⟨ι, hι, h⟩ := hc
  obtain ⟨ht, hz⟩ := sec10a_sqrt_data τ ι hι ha (r : Ω) hr
  rw [← (sec10a_conj_sqrt _ _ ht hz).2, ← h]
  constructor
  · intro e
    rw [e]
  · intro e
    exact Subtype.ext (ι.injective e)

variable (Ω) in
/-- Paper: Complete Definition III.3.1.1.3, (III.3.1.1.2), p. 284. The subgroup C_T = ⟨c_τ : τ ∈ T⟩ of Gal(F^ab/F)
generated by the complex conjugations at the real places of T (in the paper T = R_F ∖ S). -/
@[expose] def conjugationSubgroup (T : Set {τ : InfinitePlace F // τ.IsReal}) :
    Subgroup (maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) :=
  Subgroup.closure {c | ∃ τ ∈ T, IsRealConjugation τ c}

/-- Paper: Complete Definition III.3.1.1.3, (III.3.1.1.2), p. 284. C_T is generated by the c_τ, τ ∈ T. -/
theorem conjugationSubgroup_def (T : Set {τ : InfinitePlace F // τ.IsReal}) :
    conjugationSubgroup Ω T = Subgroup.closure {c | ∃ τ ∈ T, IsRealConjugation τ c} :=
  rfl

/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.4), p. 285. Weak approximation at the real places: for each
real place τ there is a_τ ∈ F^× with τ(a_τ) < 0 and τ'(a_τ) > 0 for every other real place τ'. -/
theorem exists_signBasis (τ : {τ : InfinitePlace F // τ.IsReal}) :
    ∃ a : F, InfinitePlace.embedding_of_isReal τ.property a < 0 ∧
      ∀ τ' : {τ : InfinitePlace F // τ.IsReal}, τ' ≠ τ →
        0 < InfinitePlace.embedding_of_isReal τ'.property a := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ F
  have hadj : Algebra.adjoin ℚ {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ θ),
      hθ, IntermediateField.top_toSubalgebra]
  let ev : {τ : InfinitePlace F // τ.IsReal} → ℝ := fun σ ↦
    InfinitePlace.embedding_of_isReal σ.property θ
  have hinj : ∀ σ σ' : {τ : InfinitePlace F // τ.IsReal}, ev σ = ev σ' → σ = σ' := by
    intro σ σ' h
    have h1 : (InfinitePlace.embedding_of_isReal σ.property).toRatAlgHom =
        (InfinitePlace.embedding_of_isReal σ'.property).toRatAlgHom :=
      AlgHom.ext_of_adjoin_eq_top hadj (by rintro _ rfl; exact h)
    have h2 : σ.val.embedding = σ'.val.embedding := RingHom.ext fun x ↦ by
      rw [← InfinitePlace.embedding_of_isReal_apply σ.property,
        ← InfinitePlace.embedding_of_isReal_apply σ'.property]
      exact congrArg (fun r : ℝ ↦ (r : ℂ)) (DFunLike.congr_fun h1 x)
    exact Subtype.ext (by rw [← InfinitePlace.mk_embedding σ.val, h2, InfinitePlace.mk_embedding])
  have hopen : IsOpen (ev '' {σ | σ ≠ τ})ᶜ :=
    ((Set.toFinite {σ | σ ≠ τ}).image ev).isClosed.isOpen_compl
  have ht : ev τ ∈ (ev '' {σ | σ ≠ τ})ᶜ := by
    rintro ⟨σ, hσ, h⟩
    exact hσ (hinj σ τ h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ ht
  obtain ⟨q₁, h1, h1'⟩ := exists_rat_btwn (show ev τ - ε < ev τ by linarith)
  obtain ⟨q₂, h2, h2'⟩ := exists_rat_btwn (show ev τ < ev τ + ε by linarith)
  have hval : ∀ σ : {τ : InfinitePlace F // τ.IsReal},
      InfinitePlace.embedding_of_isReal σ.property ((θ - (q₁ : F)) * (θ - (q₂ : F))) =
        (ev σ - q₁) * (ev σ - q₂) := fun σ ↦ by
    rw [map_mul, map_sub, map_sub, map_ratCast, map_ratCast]
  refine ⟨(θ - (q₁ : F)) * (θ - (q₂ : F)), ?_, fun σ hσ ↦ ?_⟩
  · rw [hval]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [hval]
    have hnot : ev σ ∉ Metric.ball (ev τ) ε := fun hb ↦ hball hb ⟨σ, hσ, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
    rcases le_abs'.mp hnot with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)

section GroupHelpers

private theorem sec10a_zmod2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  revert x
  decide

/-- The homomorphism ℤ/2 → G attached to an involution c. -/
private def sec10a_zmod2Hom {G : Type*} [Group G] (c : G) (hc : c * c = 1) :
    Multiplicative (ZMod 2) →* G where
  toFun x := if x = 1 then 1 else c
  map_one' := by simp
  map_mul' x y := by
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    have h2 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases sec10a_zmod2_cases x with rfl | rfl <;> rcases sec10a_zmod2_cases y with rfl | rfl <;>
      simp [h1, h2, hc]

private theorem sec10a_zmod2Hom_gen {G : Type*} [Group G] (c : G) (hc : c * c = 1) :
    sec10a_zmod2Hom c hc (Multiplicative.ofAdd 1) = c := by
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [sec10a_zmod2Hom, h2]

/-- Commuting involutions c_τ separated by characters χ_τ generate a group isomorphic to
(ℤ/2)^T, the τ-th generator going to c_τ. -/
private theorem sec10a_involution_equiv {G T : Type*} [Group G] [Finite T] [DecidableEq T]
    (c : T → G) (hinv : ∀ τ, c τ * c τ = 1) (hcomm : ∀ τ τ', c τ * c τ' = c τ' * c τ)
    (χ : T → G →* ℤˣ) (hχ : ∀ τ τ', χ τ (c τ') = if τ' = τ then -1 else 1)
    (C : Subgroup G) (hC : C = Subgroup.closure (Set.range c)) :
    ∃ e : (T → Multiplicative (ZMod 2)) ≃* C,
      ∀ τ, (e (Pi.mulSingle τ (Multiplicative.ofAdd 1)) : G) = c τ := by
  subst hC
  cases nonempty_fintype T
  have hval : ∀ τ x, sec10a_zmod2Hom (c τ) (hinv τ) x = 1 ∨
      sec10a_zmod2Hom (c τ) (hinv τ) x = c τ := fun τ x ↦ by
    rcases sec10a_zmod2_cases x with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (sec10a_zmod2Hom_gen _ _)
  have hpair : Pairwise fun i j : T ↦ ∀ x y,
      Commute (sec10a_zmod2Hom (c i) (hinv i) x) (sec10a_zmod2Hom (c j) (hinv j) y) := by
    intro i j _ x y
    rcases hval i x with h | h <;> rcases hval j y with h' | h' <;> simp only [h, h'] <;>
      first
      | exact Commute.one_left _
      | exact Commute.one_right _
      | exact hcomm i j
  have hφ : ∀ τ x, MonoidHom.noncommPiCoprod (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) hpair
      (Pi.mulSingle τ x) = sec10a_zmod2Hom (c τ) (hinv τ) x := fun τ x ↦
    MonoidHom.noncommPiCoprod_mulSingle (hcomm := hpair)
      (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) τ x
  have hgen : ∀ τ, MonoidHom.noncommPiCoprod (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) hpair
      (Pi.mulSingle τ (Multiplicative.ofAdd 1)) = c τ := fun τ ↦
    (hφ τ _).trans (sec10a_zmod2Hom_gen _ _)
  have hrange : (MonoidHom.noncommPiCoprod (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) hpair).range =
      Subgroup.closure (Set.range c) := by
    apply le_antisymm
    · rw [MonoidHom.noncommPiCoprod_range]
      refine iSup_le fun τ ↦ ?_
      rintro _ ⟨x, rfl⟩
      rcases hval τ x with h | h
      · rw [h]
        exact one_mem _
      · rw [h]
        exact Subgroup.subset_closure ⟨τ, rfl⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨τ, rfl⟩
      exact ⟨_, hgen τ⟩
  obtain ⟨η, hη⟩ : ∃ η : Multiplicative (ZMod 2) →* ℤˣ, η (Multiplicative.ofAdd 1) = -1 :=
    ⟨sec10a_zmod2Hom (-1) (by simp), sec10a_zmod2Hom_gen _ _⟩
  have hinj : Function.Injective
      (MonoidHom.noncommPiCoprod (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) hpair) := by
    rw [injective_iff_map_eq_one]
    intro f hf
    funext τ
    have hcomp : (χ τ).comp
        (MonoidHom.noncommPiCoprod (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) hpair) =
        η.comp (Pi.evalMonoidHom _ τ) := by
      refine MonoidHom.pi_ext fun τ' x ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, Pi.evalMonoidHom_apply]
      rcases sec10a_zmod2_cases x with rfl | rfl
      · simp
      · rw [sec10a_zmod2Hom_gen, hχ]
        by_cases h : τ' = τ
        · subst h
          simp [hη]
        · simp [h]
    have h1 : η (f τ) = 1 := by
      have h2 := DFunLike.congr_fun hcomp f
      rw [MonoidHom.comp_apply, hf, map_one] at h2
      exact h2.symm
    rcases sec10a_zmod2_cases (f τ) with h | h
    · exact h
    · rw [h, hη] at h1
      exact absurd (congrArg Units.val h1) (by norm_num)
  refine ⟨MulEquiv.ofBijective
    ((MonoidHom.noncommPiCoprod (fun τ ↦ sec10a_zmod2Hom (c τ) (hinv τ)) hpair).codRestrict
      (Subgroup.closure (Set.range c)) fun f ↦ hrange.le ⟨f, rfl⟩) ⟨?_, ?_⟩, fun τ ↦ hgen τ⟩
  · intro f g h
    exact hinj (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := hrange.ge hy
    exact ⟨f, rfl⟩

end GroupHelpers

open scoped Classical in
/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.5), p. 285. The complex conjugations at the places of T are
independent commuting involutions: C_T = ∏_{τ∈T} ⟨c_τ⟩ ≃ (ℤ/2ℤ)^T, with the generator of the
τ-th factor sent to c_τ. -/
theorem conjugationSubgroup_mulEquiv [IsAlgClosure F Ω]
    (T : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ e : (T → Multiplicative (ZMod 2)) ≃* conjugationSubgroup Ω T,
      ∀ (τ : T) (c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω), IsRealConjugation τ.val c →
        (e (Pi.mulSingle τ (Multiplicative.ofAdd 1)) : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) =
          c := by
  have halgc : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have hex : ∀ τ : {τ : InfinitePlace F // τ.IsReal}, ∃ c : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω,
      IsRealConjugation τ c ∧ ∀ y, IsRealConjugation τ y → y = c := fun τ ↦
    existsUnique_isRealConjugation τ
  choose cc hcc huniq using hex
  choose a ha ha' using fun τ : {τ : InfinitePlace F // τ.IsReal} ↦ exists_signBasis τ
  choose r hr using fun τ : {τ : InfinitePlace F // τ.IsReal} ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (a τ)) (n := 2) (by norm_num)
  have ha0 : ∀ τ, a τ ≠ 0 := fun τ h ↦ by
    have h1 := ha τ
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  have hrm : ∀ τ, r τ ∈ maxAbelian F Ω := fun τ ↦ sec10a_sqrt_mem_maxAbelian (ha0 τ) (hr τ)
  have hpm : ∀ τ (σ : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω),
      σ ⟨r τ, hrm τ⟩ = ⟨r τ, hrm τ⟩ ∨ σ ⟨r τ, hrm τ⟩ = -⟨r τ, hrm τ⟩ := fun τ σ ↦ by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have h1 : (⟨r τ, hrm τ⟩ : maxAbelian F Ω) ^ 2 = algebraMap F (maxAbelian F Ω) (a τ) :=
      Subtype.ext (hr τ)
    rw [← map_pow, h1, AlgEquiv.commutes]
  have hne : ∀ τ, -(⟨r τ, hrm τ⟩ : maxAbelian F Ω) ≠ ⟨r τ, hrm τ⟩ := fun τ h ↦ by
    have h2 : (2 : maxAbelian F Ω) * ⟨r τ, hrm τ⟩ = 0 := by linear_combination (-1 : maxAbelian F Ω) * h
    have h0 : (⟨r τ, hrm τ⟩ : maxAbelian F Ω) = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hx0 : r τ = 0 := congrArg Subtype.val h0
    exact ha0 τ ((map_eq_zero (algebraMap F Ω)).mp (by rw [← hr τ, hx0]; exact zero_pow two_ne_zero))
  let χ : {τ : InfinitePlace F // τ.IsReal} → (maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) →* ℤˣ := fun τ ↦
    { toFun := fun σ ↦ if σ ⟨r τ, hrm τ⟩ = ⟨r τ, hrm τ⟩ then 1 else -1
      map_one' := by simp
      map_mul' := fun σ σ' ↦ by
        rcases hpm τ σ with h | h <;> rcases hpm τ σ' with h' | h' <;>
          simp [AlgEquiv.mul_apply, h, h', hne τ, map_neg] }
  have hχ : ∀ τ τ' : T, χ τ.val (cc τ'.val) = if τ' = τ then -1 else 1 := fun τ τ' ↦ by
    by_cases h : τ' = τ
    · subst h
      have h1 := ((hcc τ'.val).apply_sqrt_eq_neg_iff (ha0 τ'.val) ⟨r τ'.val, hrm τ'.val⟩
        (hr τ'.val)).mpr (ha τ'.val)
      simp [χ, h1, hne τ'.val]
    · have h1 := ((hcc τ'.val).apply_sqrt_eq_self_iff (ha0 τ.val) ⟨r τ.val, hrm τ.val⟩
        (hr τ.val)).mpr (ha' τ.val τ'.val fun h' ↦ h (Subtype.ext h'))
      simp [χ, h1, h]
  have hC : conjugationSubgroup Ω T = Subgroup.closure (Set.range fun τ : T ↦ cc τ.val) := by
    rw [conjugationSubgroup_def]
    congr 1
    ext c
    constructor
    · rintro ⟨τ, hτ, h⟩
      exact ⟨⟨τ, hτ⟩, (huniq τ c h).symm⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨τ.val, τ.property, hcc τ.val⟩
  obtain ⟨e, he⟩ := sec10a_involution_equiv (fun τ : T ↦ cc τ.val)
    (fun τ ↦ (hcc τ.val).mul_self) (fun τ τ' ↦ maxAbelian_mul_comm _ _)
    (fun τ : T ↦ χ τ.val) hχ (conjugationSubgroup Ω T) hC
  exact ⟨e, fun τ c hc ↦ (he τ).trans (huniq τ.val c hc).symm⟩

end Conjugations

section KroneckerWeber

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type uΩ} [Field Ω] [Algebra H Ω] [Algebra F Ω] [IsScalarTower F H Ω]
  [IsAlgClosure H Ω] [IsAlgClosure F Ω]
variable {S : Set {τ : InfinitePlace F // τ.IsReal}}

/-- Paper: Complete Theorem III.3.1.1.4, p. 285. M_S is the maximal abelian extension of F in which every real
place in R_F ∖ S splits completely: it is the compositum of all finite abelian extensions of F in
which every real place outside S splits completely. -/
theorem signedTower_eq_iSup_splitting {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    (signedTower ρ).restrictScalars F =
      ⨆ L : {L : IntermediateField F Ω // FiniteDimensional F L ∧ IsAbelianGalois F L ∧
        ∀ τ ∉ S, τ.val.IsUnramifiedIn L}, L.val := by
  refine le_antisymm ?_ (iSup_le fun L ↦ ?_)
  · intro x hx
    have hx' : x ∈ (signedTower ρ : Set Ω) := hx
    rw [coe_signedTower hρ, Set.mem_iUnion] at hx'
    obtain ⟨I, hI⟩ := hx'
    have hray := (hρ I).isSignedRayField
    exact le_iSup (fun L : {L : IntermediateField F Ω // FiniteDimensional F L ∧
        IsAbelianGalois F L ∧ ∀ τ ∉ S, τ.val.IsUnramifiedIn L} ↦ L.val)
      ⟨(realizationField (ρ I)).restrictScalars F, hray.1, hray.2.1,
        fun τ hτ ↦ (hρ I).isUnramifiedIn_of_not_mem τ hτ⟩ hI
  · obtain ⟨L, h1, h2, h3⟩ := L
    exact (le_signedTower_iff hρ L).mpr h3

/-- Paper: Complete Theorem III.3.1.1.4, p. 285. M_S is an abelian extension of F: M_S ⊆ F^ab. -/
theorem signedTower_le_maxAbelian {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    (signedTower ρ).restrictScalars F ≤ maxAbelian F Ω := by
  rw [signedTower_eq_iSup_splitting hρ]
  exact iSup_le fun L ↦ @le_maxAbelian _ _ _ _ _ _ L.val L.property.1 L.property.2.1

section FixedFields

private theorem sec10a_maxAbelian_abelian : IsAbelianGalois F (maxAbelian F Ω) := by
  have := maxAbelian_isGalois (F := F) (Ω := Ω)
  have : IsMulCommutative Gal(maxAbelian F Ω/F) := .of_comm maxAbelian_mul_comm
  exact { }

/-- A prolongation to a Galois subfield is real exactly when conjugation fixes the subfield. -/
private theorem sec10a_unramified_iff_fixed {L : IntermediateField F Ω} [IsGalois F L]
    {τ : {τ : InfinitePlace F // τ.IsReal}} {c : Gal(maxAbelian F Ω/F)}
    (hc : IsRealConjugation τ c) (hle : L ≤ maxAbelian F Ω) :
    τ.val.IsUnramifiedIn L ↔ ∀ y : maxAbelian F Ω, (y : Ω) ∈ L → c y = y := by
  obtain ⟨ι, hι, h⟩ := hc
  let j := ι.comp L.val.toRingHom
  have hj : (InfinitePlace.mk j).comap (algebraMap F L) = τ.val := hι
  have hr : τ.val.IsUnramifiedIn L ↔ ComplexEmbedding.IsReal j := by
    rw [← hj, InfinitePlace.isUnramifiedIn_comap, InfinitePlace.isUnramified_iff,
      hj, or_iff_left (InfinitePlace.not_isComplex_iff_isReal.mpr τ.property),
      InfinitePlace.isReal_mk_iff]
  rw [hr, ComplexEmbedding.isReal_iff, RingHom.ext_iff]
  constructor
  · intro hreal y hy
    refine Subtype.ext (ι.injective ?_)
    rw [h]
    exact hreal ⟨_, hy⟩
  · intro hfix x
    let y : maxAbelian F Ω := ⟨x, hle x.property⟩
    exact (h y).symm.trans (congrArg (fun z : maxAbelian F Ω ↦ ι z) (hfix y x.property))

/-- Test fixed elements on their finite simple subextensions and tower elements at one level. -/
private theorem sec10a_fixedField {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    ((signedTower ρ).restrictScalars F).comap (maxAbelian F Ω).val =
      IntermediateField.fixedField (conjugationSubgroup Ω Sᶜ) := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, conjugationSubgroup_def,
      Subgroup.closure_le]
    rintro c ⟨τ, hτ, hc⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hm : (y : Ω) ∈ (signedTower ρ : Set Ω) := hy
    rw [coe_signedTower hρ, Set.mem_iUnion] at hm
    obtain ⟨I, hI⟩ := hm
    have hray := (hρ I).isSignedRayField
    have := hray.1
    have := hray.2.1
    exact (sec10a_unramified_iff_fixed hc
      (le_maxAbelian ((realizationField (ρ I)).restrictScalars F))).mp
        ((hρ I).isUnramifiedIn_of_not_mem τ hτ) y hI
  · intro y hy
    let L := IntermediateField.adjoin F {(y : Ω)}
    have hle : L ≤ maxAbelian F Ω := IntermediateField.adjoin_simple_le_iff.mpr y.property
    have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
    have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (y : Ω))
    have := sec10a_maxAbelian_abelian (F := F) (Ω := Ω)
    have : IsAbelianGalois F L := IsAbelianGalois.of_algHom (IntermediateField.inclusion hle)
    have hfix : L ≤ (IntermediateField.fixedField (conjugationSubgroup Ω Sᶜ)).map
        (maxAbelian F Ω).val := IntermediateField.adjoin_simple_le_iff.mpr
      ((IntermediateField.mem_map _ (f := (maxAbelian F Ω).val)).mpr ⟨y, hy, rfl⟩)
    refine (le_signedTower_iff hρ L).mpr ?_ (IntermediateField.mem_adjoin_simple_self _ _)
    intro τ hτ
    obtain ⟨c, hc, -⟩ := existsUnique_isRealConjugation (Ω := Ω) τ
    refine (sec10a_unramified_iff_fixed hc hle).mpr fun z hz ↦ ?_
    obtain ⟨x, hx, he⟩ := (IntermediateField.mem_map _).mp (hfix hz)
    rw [← (Subtype.ext he : x = z)]
    exact (IntermediateField.mem_fixedField_iff _ _).mp hx c
      (Subgroup.subset_closure ⟨τ, hτ, hc⟩)

private theorem sec10a_conjugation_finite (T : Set {τ : InfinitePlace F // τ.IsReal}) :
    Finite (conjugationSubgroup Ω T) := by
  obtain ⟨e, -⟩ := conjugationSubgroup_mulEquiv (Ω := Ω) T
  exact Finite.of_equiv _ e.toEquiv

end FixedFields

/-- Paper: Complete Theorem III.3.1.1.4, (III.3.1.1.3), p. 285. [F^ab : M_S] = 2^{r_1 − |S|}. The subtraction is exact
by `ncard_le_nrRealPlaces`, and r_1 − |S| = |R_F ∖ S| by `ncard_compl_eq`. -/
theorem relfinrank_signedTower_maxAbelian {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    IntermediateField.relfinrank ((signedTower ρ).restrictScalars F) (maxAbelian F Ω) =
      2 ^ (InfinitePlace.nrRealPlaces F - S.ncard) := by
  classical
  obtain ⟨e, -⟩ := conjugationSubgroup_mulEquiv (Ω := Ω) (Sᶜ)
  have := sec10a_conjugation_finite (Ω := Ω) (Sᶜ)
  let := Fintype.ofFinite (conjugationSubgroup Ω Sᶜ)
  have h := ((signedTower ρ).restrictScalars F).finrank_comap (maxAbelian F Ω).val
  rw [IntermediateField.fieldRange_val, sec10a_fixedField hρ] at h
  rw [← h, ← ncard_compl_eq S]
  refine (FixedPoints.finrank_eq_card (conjugationSubgroup Ω Sᶜ) (maxAbelian F Ω)).trans ?_
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e.toEquiv, Nat.card_fun,
    Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod, Nat.card_coe_set_eq]

/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.5), p. 285. Gal(F^ab/M_S) = C_T for T = R_F ∖ S: an
automorphism of F^ab over F lies in C_T if and only if it fixes M_S. -/
theorem mem_conjugationSubgroup_compl_iff {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) (σ : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) :
    σ ∈ conjugationSubgroup Ω Sᶜ ↔ ∀ y : maxAbelian F Ω, (y : Ω) ∈ signedTower ρ → σ y = y := by
  have := maxAbelian_isGalois (F := F) (Ω := Ω)
  have := sec10a_conjugation_finite (Ω := Ω) (Sᶜ)
  let C : ClosedSubgroup Gal(maxAbelian F Ω/F) :=
    ⟨conjugationSubgroup Ω Sᶜ, (Set.toFinite _).isClosed⟩
  have he := InfiniteGalois.fixingSubgroup_fixedField C
  rw [← sec10a_fixedField hρ] at he
  exact (SetLike.ext_iff.mp he σ).symm.trans (IntermediateField.mem_fixingSubgroup_iff _ _)

/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.5), p. 285. Gal(F^ab/M_S) ≃ (ℤ/2ℤ)^T for T = R_F ∖ S. -/
theorem signedTower_galEquiv {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I))
    : let h := signedTower_le_maxAbelian hρ
    Nonempty ((IntermediateField.extendScalars h ≃ₐ[(signedTower ρ).restrictScalars F]
        IntermediateField.extendScalars h) ≃* ((Sᶜ : Set {τ : InfinitePlace F // τ.IsReal}) →
          Multiplicative (ZMod 2))) := by
  classical
  let h := signedTower_le_maxAbelian hρ
  have he : (IntermediateField.extendScalarsAlgEquivHom h).range =
      conjugationSubgroup Ω Sᶜ := by
    ext σ
    rw [IntermediateField.mem_range_extendScalarsAlgEquivHom_iff,
      mem_conjugationSubgroup_compl_iff hρ]
    exact ⟨fun hf y hy ↦ Subtype.ext (hf ⟨y, hy⟩),
      fun hf x ↦ congrArg Subtype.val (hf ⟨x, h x.property⟩ x.property)⟩
  obtain ⟨e, -⟩ := conjugationSubgroup_mulEquiv (Ω := Ω) (Sᶜ)
  exact ⟨(MonoidHom.ofInjective (IntermediateField.extendScalarsAlgEquivHom_injective h)).trans
    ((MulEquiv.subgroupCongr he).trans e.symm)⟩

section SignCoordinates

/-- If the generator at i alone moves x, every group element fixing x has trivial i-coordinate. -/
private theorem sec10a_coordinate {T K E : Type*} [Finite T] [DecidableEq T]
    [Field K] [Field E] [Algebra K E]
    (φ : (T → Multiplicative (ZMod 2)) →* Gal(E/K)) (x : E) (i : T)
    (h : ∀ j, φ (Pi.mulSingle j (Multiplicative.ofAdd 1)) x = x ↔ j ≠ i)
    (f : T → Multiplicative (ZMod 2)) (hf : φ f x = x) : f i = 1 := by
  cases nonempty_fintype T
  have hzero (g : T → Multiplicative (ZMod 2)) (hg : g i = 1) : φ g x = x := by
    rw [← Finset.univ_prod_mulSingle g]
    refine Finset.prod_induction _ (fun u ↦ φ u x = x) ?_ ?_ ?_
    · intro a b ha hb
      rw [map_mul, AlgEquiv.mul_apply, hb, ha]
    · rw [map_one, AlgEquiv.one_apply]
    · intro j _
      rcases sec10a_zmod2_cases (g j) with hj | hj
      · rw [hj, Pi.mulSingle_one, map_one, AlgEquiv.one_apply]
      · rw [hj]
        exact (h j).mpr fun hji ↦ by
          subst j
          rw [hg] at hj
          exact absurd hj (by decide)
  rcases sec10a_zmod2_cases (f i) with hi | hi
  · exact hi
  · have he := hzero (Pi.mulSingle i (Multiplicative.ofAdd 1) * f) (by
      rw [Pi.mul_apply, Pi.mulSingle_eq_same, hi]
      decide)
    rw [map_mul, AlgEquiv.mul_apply, hf] at he
    exact False.elim ((h i).mp he rfl)

end SignCoordinates

/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.4)–(III.3.1.1.5), p. 285. For any a_τ ∈ F (τ ∈ T = R_F ∖ S) with
τ(a_τ) < 0 and τ'(a_τ) > 0 for every other real place τ', and any square roots r_τ = √a_τ in Ω,
F^ab = M_S(√a_τ : τ ∈ T). -/
theorem maxAbelian_eq_sup_adjoin_sqrt {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I))
    (a : (Sᶜ : Set {τ : InfinitePlace F // τ.IsReal}) → F)
    (ha : ∀ τ, InfinitePlace.embedding_of_isReal τ.val.property (a τ) < 0 ∧
      ∀ τ' : {τ : InfinitePlace F // τ.IsReal}, τ' ≠ τ.val →
        0 < InfinitePlace.embedding_of_isReal τ'.property (a τ))
    (r : (Sᶜ : Set {τ : InfinitePlace F // τ.IsReal}) → Ω)
    (hr : ∀ τ, r τ ^ 2 = algebraMap F Ω (a τ)) :
    maxAbelian F Ω = (signedTower ρ).restrictScalars F ⊔ IntermediateField.adjoin F (Set.range r) := by
  classical
  have ha0 : ∀ τ, a τ ≠ 0 := fun τ h ↦ by
    have ht := (ha τ).1
    rw [h, map_zero] at ht
    exact lt_irrefl _ ht
  have hm (τ) := sec10a_sqrt_mem_maxAbelian (ha0 τ) (hr τ)
  let D := (signedTower ρ).restrictScalars F ⊔ IntermediateField.adjoin F (Set.range r)
  have hle : D ≤ maxAbelian F Ω := sup_le (signedTower_le_maxAbelian hρ)
    (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨τ, rfl⟩; exact hm τ))
  let B := D.comap (maxAbelian F Ω).val
  have hgal := maxAbelian_isGalois (F := F) (Ω := Ω)
  obtain ⟨e, he⟩ := conjugationSubgroup_mulEquiv (Ω := Ω) (Sᶜ)
  let φ := (conjugationSubgroup Ω Sᶜ).subtype.comp e.toMonoidHom
  have hb : B.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    have hs := (IntermediateField.mem_fixingSubgroup_iff B σ).mp hσ
    have hc := (mem_conjugationSubgroup_compl_iff hρ σ).mpr fun y hy ↦
      hs y (show (y : Ω) ∈ D from (le_sup_left : (signedTower ρ).restrictScalars F ≤ D) hy)
    obtain ⟨f, hf⟩ := e.surjective ⟨σ, hc⟩
    have hφ : φ f = σ := congrArg Subtype.val hf
    have h1 : f = 1 := by
      funext τ
      let x : maxAbelian F Ω := ⟨r τ, hm τ⟩
      refine sec10a_coordinate φ x τ ?_ f ?_
      · intro τ'
        obtain ⟨c, hconj, -⟩ := existsUnique_isRealConjugation (Ω := Ω) τ'.val
        have hgen : φ (Pi.mulSingle τ' (Multiplicative.ofAdd 1)) = c := he τ' c hconj
        rw [hgen, hconj.apply_sqrt_eq_self_iff (ha0 τ) x (hr τ)]
        exact ⟨fun hp heq ↦ by subst τ'; exact (ha τ).1.not_gt hp,
          fun hne ↦ (ha τ).2 τ'.val fun h ↦ hne (Subtype.ext h)⟩
      · rw [hφ]
        exact hs x (show r τ ∈ D from (le_sup_right : IntermediateField.adjoin F (Set.range r) ≤ D)
          (IntermediateField.subset_adjoin F _ (Set.mem_range_self τ)))
    exact Subgroup.mem_bot.mpr (hφ.symm.trans ((congrArg φ h1).trans (map_one φ)))
  have htop := InfiniteGalois.fixedField_fixingSubgroup B
  rw [hb, IntermediateField.fixedField_bot] at htop
  refine le_antisymm (fun y hy ↦ ?_) hle
  have hmem : (⟨y, hy⟩ : maxAbelian F Ω) ∈ B := htop.le trivial
  exact hmem

/-- Paper: Complete Theorem III.3.1.1.4, (III.3.1.1.3), p. 285. With every real place in the modulus,
H(X_{I,R_F}(F̄) : 0 ≠ I ⊆ A) = F^ab. -/
theorem signedTower_univ_eq_maxAbelian {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰,
      Gal(Ω/H) →* SignedResidueClass I (Set.univ : Set {τ : InfinitePlace F // τ.IsReal})}
    (hρ : ∀ I, IsSignedRealization I Set.univ g (ρ I)) :
    (signedTower ρ).restrictScalars F = maxAbelian F Ω := by
  refine le_antisymm (signedTower_le_maxAbelian hρ) (iSup_le fun L ↦ ?_)
  obtain ⟨L, h1, h2⟩ := L
  exact (le_signedTower_iff hρ L).mpr fun τ hτ ↦ absurd (Set.mem_univ τ) hτ

end KroneckerWeber

section Witnesses

local notation "Qbar" => AlgebraicClosure ℚ
local notation "RealPlacesQ" => {τ : InfinitePlace ℚ // τ.IsReal}

section RationalRadicals

open Polynomial in
/-- A rational prime has valuation one, so it cannot be an n-th power for prime n. -/
private theorem sec10a_radical_minpoly {p n : ℕ} (hp : p.Prime) (hn : n.Prime)
    {x : Qbar} (hx : x ^ n = p) :
    X ^ n - C (p : ℚ) = minpoly ℚ x := by
  have : Fact p.Prime := ⟨hp⟩
  refine minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime hn ?_)
    ?_ (monic_X_pow_sub_C _ hn.ne_zero)
  · intro b hb
    have h := congrArg (padicValRat p) hb
    rw [padicValRat.pow, padicValRat.self hp.one_lt] at h
    have hd : (n : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨_, h.symm⟩
    exact hn.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd))
  · rw [map_sub, map_pow, aeval_X, aeval_C, hx, map_natCast, sub_self]

private theorem sec10a_radical_degree {p n : ℕ} (hp : p.Prime) (hn : n.Prime)
    {x : Qbar} (hx : x ^ n = p) : Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) = n := by
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x),
    ← sec10a_radical_minpoly hp hn hx, Polynomial.natDegree_X_pow_sub_C]

end RationalRadicals

section Five

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

/-- Transfer the splitting test from the ray class field in the separable closure. -/
private theorem sec10a_rat_ray {I : (Ideal (𝓞 ℚ))⁰} {S : Set RealPlacesQ}
    {K : IntermediateField ℚ Qbar} [NumberField K] [IsAbelianGalois ℚ K]
    (j : K →ₐ[ℚ] SeparableClosure ℚ)
    (hj : j.fieldRange = rayClassField (sec10a_modulus I S)) : IsSignedRayField I S K := by
  refine ⟨inferInstance, inferInstance, fun v hv ↦ ?_⟩
  have h := sec10a_small_rayLaw I S v hv
  rw [← hj, Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv j.equivFieldRange),
    ← j.equivFieldRange.toLinearEquiv.finrank_eq] at h
  exact h

private theorem sec10a_five_signed {I : (Ideal (𝓞 ℚ))⁰}
    (hI : I.val = Ideal.span {(5 : 𝓞 ℚ)}) {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 5) :
    IsSignedRayField I Set.univ (IntermediateField.adjoin ℚ {ζ}) := by
  let K := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {5} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {5} ℚ _
  have : NumberField K := NumberField.of_module_finite ℚ _
  have := IsCyclotomicExtension.isAbelianGalois {5} ℚ K
  have hm : sec10a_modulus I Set.univ = ratModulus 5 (NeZero.ne _) := by
    refine Modulus.ext (by rw [ratModulus_finitePart]; exact hI) ?_
    ext w
    rw [ratModulus_infinitePart, Finset.mem_singleton]
    exact iff_of_true ((Set.Finite.mem_toFinset (Set.univ : Set RealPlacesQ).toFinite).mpr (Set.mem_univ w))
      (Subtype.ext (Subsingleton.elim _ _))
  apply sec10a_rat_ray (K := K) IsSepClosed.lift
  rw [hm, fieldRange_eq_rayClassField_iff]
  exact range_ideleClassNormMap_eq_raySubgroup_ratModulus 5 K

/-- At level five, twice the sum of a root and its inverse, plus one, squares to five. -/
private theorem sec10a_five_le {ζ x : Qbar} (hζ : IsPrimitiveRoot ζ 5) (hx : x ^ 2 = 5) :
    IntermediateField.adjoin ℚ {x} ≤ IntermediateField.adjoin ℚ {ζ} := by
  have hsum := hζ.geom_sum_eq_zero (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at hsum
  have hs : (2 * (ζ + ζ ^ 4) + 1) ^ 2 = (5 : Qbar) := by
    linear_combination 4 * hsum + 4 * (ζ ^ 3 + 2) * hζ.pow_eq_one
  let K := IntermediateField.adjoin ℚ {ζ}
  have hz : ζ ∈ K := IntermediateField.mem_adjoin_simple_self _ _
  have hm : 2 * (ζ + ζ ^ 4) + 1 ∈ K :=
    K.add_mem (K.mul_mem (K.natCast_mem 2) (K.add_mem hz (pow_mem hz 4))) K.one_mem
  apply IntermediateField.adjoin_simple_le_iff.mpr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hs.symm) with h | h
  · exact h.symm ▸ hm
  · exact h.symm ▸ K.neg_mem hm

private theorem sec10a_five_real {x : Qbar} (hx : x ^ 2 = 5)
    (w : RealPlacesQ) : w.val.IsUnramifiedIn (IntermediateField.adjoin ℚ {x}) := by
  let K := IntermediateField.adjoin ℚ {x}
  have hsq : x ^ 2 = algebraMap ℚ Qbar 5 := by rw [hx, map_ofNat]
  have hxM := sec10a_sqrt_mem_maxAbelian (by norm_num : (5 : ℚ) ≠ 0) hsq
  have hle : K ≤ maxAbelian ℚ Qbar := IntermediateField.adjoin_simple_le_iff.mpr hxM
  let j := IntermediateField.inclusion hle
  have := sec10a_maxAbelian_abelian (F := ℚ) (Ω := Qbar)
  have : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom j
  obtain ⟨c, hc, -⟩ := existsUnique_isRealConjugation (Ω := Qbar) w
  have he : c.toAlgHom.comp j = j := by
    apply IntermediateField.algHom_ext_of_eq_adjoin ℚ (show K = IntermediateField.adjoin ℚ {x} from rfl)
    intro z hz
    have hz' : z = x := Set.mem_singleton_iff.mp hz
    subst z
    exact (hc.apply_sqrt_eq_self_iff (by norm_num : (5 : ℚ) ≠ 0) ⟨x, hxM⟩ hsq).mpr
      (by rw [map_ofNat]; norm_num)
  exact (sec10a_unramified_iff_fixed hc hle).mpr fun y hy ↦ DFunLike.congr_fun he ⟨y, hy⟩

private theorem sec10a_five_unsigned {I : (Ideal (𝓞 ℚ))⁰}
    (hI : I.val = Ideal.span {(5 : 𝓞 ℚ)}) {x : Qbar} (hx : x ^ 2 = 5) :
    IsSignedRayField I ∅ (IntermediateField.adjoin ℚ {x}) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 5
  let K := IntermediateField.adjoin ℚ {x}
  let L := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {5} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {5} ℚ _
  have : NumberField L := NumberField.of_module_finite ℚ _
  have := IsCyclotomicExtension.isAbelianGalois {5} ℚ L
  let j : K →ₐ[ℚ] L := IntermediateField.inclusion (sec10a_five_le hζ hx)
  have : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom j
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  have : NumberField K := NumberField.of_module_finite ℚ _
  let : Algebra K L := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have hadm : IsAdmissibleModulus ℚ K (ratModulus 5 (NeZero.ne _)) :=
    (isAdmissibleModulus_ratModulus 5 L).tower_bot
  -- The quadratic subfield is real, so we may remove the infinite part of the modulus.
  have h0 : IsAdmissibleModulus ℚ K (Modulus.spanNat ℚ 5) := by
    rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff] at hadm ⊢
    rw [ratModulus_finitePart] at hadm
    rw [Modulus.spanNat_finitePart]
    exact ⟨hadm.1, fun w hw ↦ False.elim
      ((mem_infinitePart_abelianConductor_iff w).mp hw (sec10a_five_real hx w))⟩
  have hm : sec10a_modulus I ∅ = Modulus.spanNat ℚ 5 := by
    refine Modulus.ext hI ?_
    ext w
    rw [Modulus.spanNat_infinitePart]
    simp only [sec10a_modulus, Set.Finite.mem_toFinset, Set.notMem_empty, Finset.notMem_empty]
  apply sec10a_rat_ray (K := K) IsSepClosed.lift
  rw [hm]
  apply AlgHom.fieldRange_eq_rayClassField_of_isAdmissibleModulus_of_finrank_eq_card _ h0
  have hcard := two_mul_card_rayClassGroup_spanNat_rat (n := 5) (by decide)
  rw [Nat.totient_prime Nat.prime_five] at hcard
  have hdeg : Module.finrank ℚ K = 2 := sec10a_radical_degree Nat.prime_five Nat.prime_two hx
  omega

end Five

/-- Paper: ADIII §10.1, "What generates the field", p. 35 (the example over ℚ at level 5). For the
rational ground at I = (5), the point field with the real place in the modulus is ℚ(ζ_5), and
with the real place omitted it is ℚ(√5). -/
theorem rationalLevelFiveExample (g : Ground ℚ ℚ) (I : (Ideal (𝓞 ℚ))⁰)
    (hI : I.val = Ideal.span {(5 : 𝓞 ℚ)})
    {ρ₀ : Gal(Qbar/ℚ) →* SignedResidueClass I (∅ : Set RealPlacesQ)}
    {ρ₁ : Gal(Qbar/ℚ) →* SignedResidueClass I (Set.univ : Set RealPlacesQ)}
    (hρ₀ : IsSignedRealization I ∅ g ρ₀) (hρ₁ : IsSignedRealization I Set.univ g ρ₁) :
    (∀ ζ : Qbar, IsPrimitiveRoot ζ 5 → realizationField ρ₁ = IntermediateField.adjoin ℚ {ζ}) ∧
      ∀ x : Qbar, x ^ 2 = 5 → realizationField ρ₀ = IntermediateField.adjoin ℚ {x} := by
  constructor
  · intro ζ hζ
    exact sec10a_ray_unique hρ₁.isSignedRayField (sec10a_five_signed hI hζ)
  · intro x hx
    exact sec10a_ray_unique hρ₀.isSignedRayField (sec10a_five_unsigned hI hx)

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Non-triviality of `maxAbelian`: over ℚ, F^ab contains a
square root of −1 and is not all of ℚ̄ (it omits a cube root of 2). -/
theorem rationalMaxAbelianWitness :
    (∃ i ∈ maxAbelian ℚ Qbar, i ^ 2 = -1) ∧ ∃ x : Qbar, x ^ 3 = 2 ∧ x ∉ maxAbelian ℚ Qbar := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (n := 2) (by decide)
  have hi' : i ^ 2 = algebraMap ℚ Qbar (-1) := by rw [hi, map_neg, map_one]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (n := 3) (by decide)
  refine ⟨⟨i, sec10a_sqrt_mem_maxAbelian (by norm_num) hi', hi⟩, x, hx, fun hmem ↦ ?_⟩
  let K := IntermediateField.adjoin ℚ {x}
  have hle : K ≤ maxAbelian ℚ Qbar := IntermediateField.adjoin_simple_le_iff.mpr hmem
  have := sec10a_maxAbelian_abelian (F := ℚ) (Ω := Qbar)
  have : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom (IntermediateField.inclusion hle)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  -- Normality would put the conjugate xζ in K and hence force a quadratic subfield.
  have hprod : (x * ζ) ^ 3 = 2 := by rw [mul_pow, hx, hζ.pow_eq_one, mul_one]
  have he : minpoly ℚ (x * ζ) = minpoly ℚ x :=
    (sec10a_radical_minpoly Nat.prime_two Nat.prime_three hprod).symm.trans
      (sec10a_radical_minpoly Nat.prime_two Nat.prime_three hx)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit Qbar).mp he
  have hxK : x ∈ K := IntermediateField.mem_adjoin_simple_self _ _
  have hm : x * ζ ∈ K := by
    have heq : (σ.restrictNormal K ⟨x, hxK⟩ : Qbar) = x * ζ :=
      (σ.restrictNormal_commutes K ⟨x, hxK⟩).trans hσ
    exact heq ▸ (σ.restrictNormal K ⟨x, hxK⟩).property
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; norm_num at hx
  have hz : ζ ∈ K := (mul_div_cancel_left₀ ζ hx0) ▸ K.div_mem hm hxK
  have hd := IntermediateField.finrank_dvd_of_le_right
    (IntermediateField.adjoin_simple_le_iff.mpr hz)
  have : IsCyclotomicExtension {3} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hk : Module.finrank ℚ K = 3 := sec10a_radical_degree Nat.prime_two Nat.prime_three hx
  rw [hk, IsCyclotomicExtension.finrank (n := 3) _
    (Polynomial.cyclotomic.irreducible_rat (n := 3) (by decide)), Nat.totient_prime Nat.prime_three] at hd
  exact absurd hd (by decide)

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Joint non-vacuity and non-triviality of `IsRealConjugation`
and `conjugationSubgroup`: over ℚ the complex conjugation of the real place is a nontrivial
element of C_{R_ℚ}. -/
theorem rationalRealConjugationWitness :
    ∃ (τ : RealPlacesQ) (c : maxAbelian ℚ Qbar ≃ₐ[ℚ] maxAbelian ℚ Qbar),
      IsRealConjugation τ c ∧ c ≠ 1 ∧ c ∈ conjugationSubgroup Qbar Set.univ := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (n := 2) (by norm_num)
  have hi' : i ^ 2 = algebraMap ℚ Qbar (-1) := by rw [hi, map_neg, map_one]
  have him : i ∈ maxAbelian ℚ Qbar := sec10a_sqrt_mem_maxAbelian (by norm_num) hi'
  obtain ⟨c, hc, -⟩ := existsUnique_isRealConjugation (Ω := Qbar)
    (⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ : RealPlacesQ)
  refine ⟨_, c, hc, fun h1 ↦ ?_, Subgroup.subset_closure ⟨_, Set.mem_univ _, hc⟩⟩
  have hneg : c ⟨i, him⟩ = -⟨i, him⟩ :=
    (hc.apply_sqrt_eq_neg_iff (a := -1) (by norm_num) ⟨i, him⟩ hi').mpr
      (by rw [map_neg, map_one]; norm_num)
  rw [h1, AlgEquiv.one_apply] at hneg
  have h2 : i = -i := congrArg Subtype.val hneg
  have hi0 : i = 0 := by
    have h3 : (2 : Qbar) * i = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  rw [hi0] at hi
  norm_num at hi

end Witnesses

end Masullo.ADIII
