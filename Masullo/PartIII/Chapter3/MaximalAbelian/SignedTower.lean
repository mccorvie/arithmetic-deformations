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
  sorry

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

/-- Paper: Complete Theorem III.3.1.1.4, (III.3.1.1.3), p. 285. [F^ab : M_S] = 2^{r_1 − |S|}. The subtraction is exact
by `ncard_le_nrRealPlaces`, and r_1 − |S| = |R_F ∖ S| by `ncard_compl_eq`. -/
theorem relfinrank_signedTower_maxAbelian {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) :
    IntermediateField.relfinrank ((signedTower ρ).restrictScalars F) (maxAbelian F Ω) =
      2 ^ (InfinitePlace.nrRealPlaces F - S.ncard) := by
  sorry

/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.5), p. 285. Gal(F^ab/M_S) = C_T for T = R_F ∖ S: an
automorphism of F^ab over F lies in C_T if and only if it fixes M_S. -/
theorem mem_conjugationSubgroup_compl_iff {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I)) (σ : maxAbelian F Ω ≃ₐ[F] maxAbelian F Ω) :
    σ ∈ conjugationSubgroup Ω Sᶜ ↔ ∀ y : maxAbelian F Ω, (y : Ω) ∈ signedTower ρ → σ y = y := by
  sorry

/-- Paper: Complete Theorem III.3.1.1.4, proof, (III.3.1.1.5), p. 285. Gal(F^ab/M_S) ≃ (ℤ/2ℤ)^T for T = R_F ∖ S. -/
theorem signedTower_galEquiv {g : Ground F H}
    {ρ : ∀ I : (Ideal (𝓞 F))⁰, Gal(Ω/H) →* SignedResidueClass I S}
    (hρ : ∀ I, IsSignedRealization I S g (ρ I))
    : let h := signedTower_le_maxAbelian hρ
    Nonempty ((IntermediateField.extendScalars h ≃ₐ[(signedTower ρ).restrictScalars F]
        IntermediateField.extendScalars h) ≃* ((Sᶜ : Set {τ : InfinitePlace F // τ.IsReal}) →
          Multiplicative (ZMod 2))) := by
  sorry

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
  sorry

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
  sorry

/-- Paper: Complete Definition III.3.1.1.3, p. 284. Non-triviality of `maxAbelian`: over ℚ, F^ab contains a
square root of −1 and is not all of ℚ̄ (it omits a cube root of 2). -/
theorem rationalMaxAbelianWitness :
    (∃ i ∈ maxAbelian ℚ Qbar, i ^ 2 = -1) ∧ ∃ x : Qbar, x ^ 3 = 2 ∧ x ∉ maxAbelian ℚ Qbar := by
  sorry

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
