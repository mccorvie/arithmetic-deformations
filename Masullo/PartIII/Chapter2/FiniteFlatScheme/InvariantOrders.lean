module

public import Masullo.PartIII.Chapter2.FiniteFlatScheme.LocalReciprocity
import Masullo.PartIII.Chapter2.FiniteFlatScheme.InvariantOrders_Imports

/-! Complete, Part III, Chapter 2.

ADIII v1, §8.4, pp. 31–32 (TeX lines 2986–3115). The invariant local order and the
generic algebra (Definition 8.9, (8.4.1)), flat descent of the invariant order (Lemma 8.10,
(8.4.2)–(8.4.3)), the order with specified completions (Definition 8.11, (8.4.4)), patching
orders inside the integral closure (Lemma 8.12, (8.4.5)) and the global finite flat scheme
X_{I,S} (Proposition 8.13). §8.1 is in Sec8a–Sec8b and §§8.2–8.3 are in Sec8b.

Encoding.
* 𝒯_w = 𝒪(Z_{I,S,w}) is D ⊗_{𝒪_L} U for the data of `IsLocalSignedScheme`, and
  R_w = 𝒯_w^{E_{I,S}} is the subalgebra fixed by the unit action α (`invariantLocalOrder`).
* Q_{I,S} = ∏_{D∣I} F_{D,S} is the product over the moduli D ⊇ I of the point fields of the
  reductions of a realization ρ_{I,S} (Lemma 7.12), `SignedGenericAlgebra`.
* Definition 8.11 and Lemma 8.12 are stated for a finite étale H-algebra Q and, at each prime
  w of B dividing IB, an 𝒪_{H_w}-algebra R_w with a chosen marking
  L ⊗_{𝒪_L} R_w ≃ L ⊗_H Q (8.4.2). The completed integral closure M_w = M ⊗_B 𝒪_{H_w} is
  identified with the integral closure of 𝒪_{H_w} in H_w ⊗_H Q.
* The completion at w of a B-algebra X is 𝒪_{H_w} ⊗_B X (X is finite over B). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors TensorProduct

universe uF uH

section Sec8Helpers

variable {H : Type*} [Field H] [NumberField H] (w : HeightOneSpectrum (𝓞 H))

/-- The image of b ∈ B in the completed integers, viewed in H_w, is the image of b through
H. -/
private theorem sec8_coe_int (b : 𝓞 H) :
    algebraMap (w.adicCompletionIntegers H) (w.adicCompletion H)
        (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b) =
      algebraMap H (w.adicCompletion H) (algebraMap (𝓞 H) H b) :=
  rfl

/-- A marking is H_w-linear, so it sends the image of b ∈ B in R_w to 1 ⊗ b. -/
private theorem sec8_mark_algebraMap {Q : Type*} [CommRing Q] [Algebra H Q] [Algebra (𝓞 H) Q]
    [IsScalarTower (𝓞 H) H Q] {R : Type*} [CommRing R] [Algebra (w.adicCompletionIntegers H) R]
    (mark : (w.adicCompletion H ⊗[w.adicCompletionIntegers H] R) ≃ₐ[w.adicCompletion H]
      (w.adicCompletion H ⊗[H] Q)) (b : 𝓞 H) :
    mark (1 ⊗ₜ algebraMap (w.adicCompletionIntegers H) R
        (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b)) = 1 ⊗ₜ algebraMap (𝓞 H) Q b := by
  have h1 : (1 : w.adicCompletion H) ⊗ₜ[w.adicCompletionIntegers H]
        algebraMap (w.adicCompletionIntegers H) R
          (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b) =
      algebraMap (w.adicCompletion H) (w.adicCompletion H ⊗[w.adicCompletionIntegers H] R)
        (algebraMap (w.adicCompletionIntegers H) (w.adicCompletion H)
          (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b)) := by
    rw [Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one (A := R) (algebraMap (𝓞 H) (w.adicCompletionIntegers H) b),
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Algebra.algebraMap_self_apply]
  rw [h1, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
    IsScalarTower.algebraMap_apply (𝓞 H) H Q,
    Algebra.algebraMap_eq_smul_one (A := Q) (algebraMap (𝓞 H) H b),
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Algebra.algebraMap_self_apply,
    sec8_coe_int]

end Sec8Helpers

section Sec8GaloisHelpers

variable {H : Type*} [Field H] [NumberField H] {Ω : Type*} [Field Ω] [Algebra H Ω]

/-- The fixed field of the kernel of a character is stable under every H-embedding into H̄:
the kernel is a normal subgroup. -/
private theorem sec8_fieldRange_realizationField [IsAlgClosure H Ω] {G : Type*} [Group G]
    (ρ : Gal(Ω/H) →* G) (P : realizationField ρ →ₐ[H] Ω) :
    P.fieldRange = realizationField ρ := by
  have _ : Algebra.IsAlgebraic H Ω := IsAlgClosure.isAlgebraic
  have _ : Normal H Ω := IsAlgClosure.normal H Ω
  let τ : Ω →ₐ[H] Ω := P.liftNormal Ω
  have hτ : ∀ x : realizationField ρ, τ x = P x := fun x ↦ P.liftNormal_commutes Ω x
  let σ : Gal(Ω/H) := AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ)
  have hσ : ∀ x : realizationField ρ, σ x = P x := hτ
  have key : ∀ (γ : Gal(Ω/H)) (x : Ω), x ∈ realizationField ρ → γ x ∈ realizationField ρ := by
    intro γ x hx
    rw [realizationField_def, IntermediateField.mem_fixedField_iff] at hx ⊢
    intro n hn
    have h1 : γ⁻¹ * n * γ ∈ ρ.ker := by
      rw [MonoidHom.mem_ker] at hn ⊢
      rw [map_mul, map_mul, hn, mul_one, ← map_mul, inv_mul_cancel, map_one]
    have h3 := congrArg γ (hx _ h1)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply γ, mul_inv_cancel,
      AlgEquiv.one_apply] at h3
    exact h3
  ext y
  rw [AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← hσ]
    exact key σ _ x.2
  · intro hy
    refine ⟨⟨σ⁻¹ y, key σ⁻¹ y hy⟩, ?_⟩
    rw [← hσ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end Sec8GaloisHelpers

section Sec8ResidueHelpers

/-- The algebra structure on the geometric special point fixed in Sec3c (through the residue
map) is Mathlib's `AlgebraicClosure.instAlgebra`. -/
private theorem sec8_residue_algebra_eq (R : Type*) [CommRing R] [IsLocalRing R] :
    ((algebraMap (IsLocalRing.ResidueField R)
      (AlgebraicClosure (IsLocalRing.ResidueField R))).comp (IsLocalRing.residue R)).toAlgebra =
      AlgebraicClosure.instAlgebra (IsLocalRing.ResidueField R) := by
  refine Algebra.algebra_ext _ _ fun r ↦ ?_
  exact (IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R)
    (AlgebraicClosure (IsLocalRing.ResidueField R)) r).symm

end Sec8ResidueHelpers

section Sec8FreeHelpers

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]
  {D U : Type*} [CommRing D] [CommRing U] [Algebra R D] [Algebra R U]

/-- Over a local principal ideal domain, every subalgebra of D ⊗ U, with D finite free and U
finite étale, is a finite free module. -/
private theorem sec8_subalgebra_finite_free [Module.Finite R D] [Module.Free R D]
    [Module.Finite R U] [Algebra.Etale R U] (T : Subalgebra R (D ⊗[R] U)) :
    Module.Finite R T ∧ Module.Free R T := by
  have hUfree : Module.Free R U := Module.free_of_flat_of_isLocalRing
  have h1 : Module.Finite R (Subalgebra.toSubmodule T) := inferInstance
  have h2 : Module.Free R (Subalgebra.toSubmodule T) := inferInstance
  exact ⟨h1, h2⟩

end Sec8FreeHelpers

section InvariantOrder

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

variable {U : Type*} [CommRing U] [Algebra (w.adicCompletionIntegers H) U]

/-- Paper: Complete Definition III.2.6.4.1, (III.2.6.4.1), pp. 275, 276. The invariant local order R_w = 𝒯_w^{E_{I,S}}: the
functions on Z_{I,S,w} = Spec(D ⊗ U) fixed by the unit action α. -/
@[expose] def invariantLocalOrder (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))) :
    Subalgebra Rw (D ⊗[Rw] U) :=
  { carrier := {y | ∀ e, α e y = y}
    mul_mem' := fun {x y} hx hy e ↦ by rw [map_mul, hx e, hy e]
    add_mem' := fun {x y} hx hy e ↦ by rw [map_add, hx e, hy e]
    algebraMap_mem' := fun r e ↦ AlgEquiv.commutes _ r }

/-- Paper: Complete Definition III.2.6.4.1, (III.2.6.4.1), pp. 275, 276. Membership in R_w: invariance under every unit. -/
theorem mem_invariantLocalOrder_iff (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U)))
    (y : D ⊗[Rw] U) : y ∈ invariantLocalOrder M s m α ↔ ∀ e, α e y = y :=
  Iff.rfl

variable (J : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- Paper: Complete Definition III.2.6.4.1, p. 275, and Theorem 4.3(2), p. 18. A B-algebra X has, at w, the
completed local order of Theorem 4.3(2) exactly when I = 𝔭^m J with (𝔭, J) = 1 and
𝒪_{H_w} ⊗_B X embeds onto the invariant order R_w of a local signed division scheme.
(The geometric special points carry the algebra structure fixed in Sec3c there and Mathlib's
`AlgebraicClosure.instAlgebra` here; these agree.) -/
theorem isCompletedOrbitOrder_iff (I : (Ideal (𝓞 F))⁰) (X : Type*) [CommRing X]
    [Algebra (𝓞 H) X] :
    IsCompletedOrbitOrder I S M s m J X ↔
      I = primeIdeal v ^ (m : ℕ) * J ∧ ¬ v.asIdeal ∣ J.val ∧
      ∃ (U : Type uH) (_ : CommRing U) (_ : Algebra Rw U)
        (label : (U →ₐ[Rw] AlgebraicClosure (IsLocalRing.ResidueField Rw)) ≃
          ((𝓞 F ⧸ J.val) × (S → SignTypeˣ)))
        (β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)) (α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))),
        IsLocalSignedScheme M s m J S U label β α ∧
        ∃ j : (Rw ⊗[𝓞 H] X) →ₐ[Rw] (D ⊗[Rw] U), Function.Injective j ∧
          ∀ y, y ∈ Set.range j ↔ y ∈ invariantLocalOrder M s m α := by
  have hinst := sec8_residue_algebra_eq Rw
  constructor
  · rintro ⟨hI, hJ, U, iU, aU, hfin, het, label, β, α, hfrob, hunit, hα, j, hj, hrange⟩
    generalize ((algebraMap (IsLocalRing.ResidueField Rw)
      (AlgebraicClosure (IsLocalRing.ResidueField Rw))).comp
        (IsLocalRing.residue Rw)).toAlgebra = a at hinst label hfrob hunit
    subst hinst
    exact ⟨hI, hJ, U, iU, aU, label, β, α, ⟨hfin, het, hfrob, hunit, hα⟩, j, hj, hrange⟩
  · rintro ⟨hI, hJ, U, iU, aU, label, β, α, ⟨hfin, het, hfrob, hunit, hα⟩, j, hj, hrange⟩
    generalize (AlgebraicClosure.instAlgebra (IsLocalRing.ResidueField Rw) :
      Algebra Rw (AlgebraicClosure (IsLocalRing.ResidueField Rw))) = a
      at hinst label hfrob hunit
    subst hinst
    exact ⟨hI, hJ, U, iU, aU, hfin, het, label, β, α, hfrob, hunit, hα, j, hj, hrange⟩

/-- Paper: Complete Lemma III.2.6.4.2, p. 276. The local order R_w is finite free over 𝒪_L. -/
theorem invariantLocalOrder_finite_free {label : (U →ₐ[Rw] AlgebraicClosure (IsLocalRing.ResidueField Rw)) ≃
      ((𝓞 F ⧸ J.val) × (S → SignTypeˣ))} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))}
    (h : IsLocalSignedScheme M s m J S U label β α) :
    Module.Finite Rw (invariantLocalOrder M s m α) ∧ Module.Free Rw (invariantLocalOrder M s m α) := by
  obtain ⟨hfin, het, -⟩ := h
  obtain ⟨b⟩ := M.divisionAlgebra_basis s m
  have hDfin : Module.Finite Rw D := Module.Finite.of_basis b
  have hDfree : Module.Free Rw D := Module.Free.of_basis b
  exact sec8_subalgebra_finite_free (invariantLocalOrder M s m α)

end InvariantOrder

section GenericAlgebra

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {Ω : Type*} [Field Ω] [Algebra H Ω]
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

/-- Paper: Complete Definition III.2.6.4.1, (III.2.6.4.1), pp. 275, 276, and Lemma 7.12, (III.2.5.3.4), p. 28. The generic algebra
Q_{I,S} = ∏_{D∣I} F_{D,S}, with F_{D,S} the point field of the reduction of ρ_{I,S} to
level D (a realization at level D by `IsSignedRealization.reduction`). -/
@[expose] def SignedGenericAlgebra (ρ : Gal(Ω/H) →* SignedResidueClass I S) : Type _ :=
  (D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) →
    realizationField ((signedResidueReduction S I D.val D.property).comp ρ)

instance instCommRingSignedGenericAlgebraSec8 (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    CommRing (SignedGenericAlgebra ρ) :=
  inferInstanceAs (CommRing ((D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) →
    realizationField ((signedResidueReduction S I D.val D.property).comp ρ)))

instance instAlgebraSignedGenericAlgebraSec8 (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    Algebra H (SignedGenericAlgebra ρ) :=
  inferInstanceAs (Algebra H ((D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) →
    realizationField ((signedResidueReduction S I D.val D.property).comp ρ)))

/-- Paper: Complete Definition III.2.6.4.1 and Proposition III.2.6.4.5, pp. 275, 277. Q_{I,S} is a B-algebra through
B → H, so that the patched order of Definition 8.11 applies to it. -/
instance instAlgebraRingOfIntegersSignedGenericAlgebraSec8
    (ρ : Gal(Ω/H) →* SignedResidueClass I S) : Algebra (𝓞 H) (SignedGenericAlgebra ρ) :=
  ((algebraMap H (SignedGenericAlgebra ρ)).comp (algebraMap (𝓞 H) H)).toAlgebra

/-- Paper: Complete Definition III.2.6.4.1, p. 275. The B-algebra structure of Q_{I,S} factors through H. -/
theorem signedGenericAlgebra_algebraMap_ringOfIntegers
    (ρ : Gal(Ω/H) →* SignedResidueClass I S) (b : 𝓞 H) :
    algebraMap (𝓞 H) (SignedGenericAlgebra ρ) b = algebraMap H (SignedGenericAlgebra ρ) b :=
  rfl

instance instIsScalarTowerSignedGenericAlgebraSec8 (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    IsScalarTower (𝓞 H) H (SignedGenericAlgebra ρ) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Paper: Complete Definition III.2.6.4.1, p. 275. An element of Q_{I,S} is a family of elements of the fields
F_{D,S}. -/
theorem signedGenericAlgebra_def (ρ : Gal(Ω/H) →* SignedResidueClass I S) :
    SignedGenericAlgebra ρ = ((D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) →
      realizationField ((signedResidueReduction S I D.val D.property).comp ρ)) :=
  rfl

/-- Paper: Complete Definition III.2.6.4.1, p. 275. The H-algebra structure of Q_{I,S} is componentwise. -/
theorem signedGenericAlgebra_algebraMap_apply (ρ : Gal(Ω/H) →* SignedResidueClass I S) (x : H)
    (D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) :
    (algebraMap H (SignedGenericAlgebra ρ) x : ((D : {D : (Ideal (𝓞 F))⁰ // I.val ≤ D.val}) →
      realizationField ((signedResidueReduction S I D.val D.property).comp ρ))) D =
      algebraMap H _ x :=
  rfl

/-- Paper: Complete Proposition III.2.6.4.5, proof, p. 277. Every factor F_{D,S} is a subfield of F_{I,S}, by
divisibility of moduli. -/
theorem realizationField_reduction_le (ρ : Gal(Ω/H) →* SignedResidueClass I S)
    (D : (Ideal (𝓞 F))⁰) (hD : I.val ≤ D.val) :
    realizationField ((signedResidueReduction S I D hD).comp ρ) ≤ realizationField ρ := by
  intro x hx
  rw [realizationField_def, IntermediateField.mem_fixedField_iff] at hx ⊢
  intro σ hσ
  refine hx σ ?_
  rw [MonoidHom.mem_ker] at hσ ⊢
  rw [MonoidHom.comp_apply, hσ, map_one]

/-- Paper: Complete Proposition III.2.6.4.5, p. 277. Every primitive geometric point has field of definition
F_{I,S} over H: every H-embedding of the primitive factor F_{I,S} into H̄ has image F_{I,S}. -/
theorem IsSignedRealization.primitive_fieldRange [IsAlgClosure H Ω] {g : Ground F H}
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ)
    (P : realizationField ρ →ₐ[H] Ω) : P.fieldRange = realizationField ρ := by
  have _hρ := hρ
  exact sec8_fieldRange_realizationField ρ P

end GenericAlgebra

section Marking

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
variable (s : LocalGround g v w) (m : ℕ+)
variable (J : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]

local notation "Lw" => w.adicCompletion H
local notation "Rw" => w.adicCompletionIntegers H
local notation "D" => PowerSeries Rw ⧸ M.divisionIdeal s m

/-- Paper: Complete Lemma III.2.6.4.2, (III.2.6.4.2), p. 276. For I = 𝔭^m J, a choice of generator of the geometric
𝔭^m-division module identifies the generic fibre of the invariant order with the generic
algebra over L: R_w ⊗_{𝒪_L} L ≃ Q_{I,S} ⊗_H L, for the generic algebra of any realization
ρ_{I,S}. This includes the residue characteristics dividing |E_{I,S}|. -/
theorem invariantLocalOrder_genericMarking {U : Type*} [CommRing U] [Algebra Rw U]
    {label : (U →ₐ[Rw] AlgebraicClosure (IsLocalRing.ResidueField Rw)) ≃
      ((𝓞 F ⧸ J.val) × (S → SignTypeˣ))} {β : (𝓞 F)ˣ →* (U ≃ₐ[Rw] U)}
    {α : (𝓞 F)ˣ →* ((D ⊗[Rw] U) ≃ₐ[Rw] (D ⊗[Rw] U))}
    (h : IsLocalSignedScheme M s m J S U label β α) (I : (Ideal (𝓞 F))⁰)
    (hI : I = primeIdeal v ^ (m : ℕ) * J) (hJ : ¬ v.asIdeal ∣ J.val)
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    Nonempty ((Lw ⊗[Rw] invariantLocalOrder M s m α) ≃ₐ[Lw] (Lw ⊗[H] SignedGenericAlgebra ρ)) := by
  sorry

end Marking

section Patching

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {I : (Ideal (𝓞 F))⁰}
variable {Q : Type*} [CommRing Q] [Algebra H Q] [Algebra (𝓞 H) Q] [IsScalarTower (𝓞 H) H Q]

local notation "LevelPrime" => {w : HeightOneSpectrum (𝓞 H) // w.asIdeal ∣ Subtype.val (extendedLevel H I)}

variable {Rloc : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal ∣ Subtype.val (extendedLevel H I)} → Type uH}
  [∀ w, CommRing (Rloc w)]
  [∀ w : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal ∣ Subtype.val (extendedLevel H I)}, Algebra (HeightOneSpectrum.adicCompletionIntegers H (Subtype.val w)) (Rloc w)]

local notation "Lp" w => HeightOneSpectrum.adicCompletion H (Subtype.val w)
local notation "Rp" w => HeightOneSpectrum.adicCompletionIntegers H (Subtype.val w)

/-- Paper: Complete Definition III.2.6.4.3, (III.2.6.4.4), p. 276. The order R_{I,S} = {b ∈ M : b ⊗ 1 ∈ R_w for every
w ∣ I} as a subring: b is integral over B, and for every w ∣ IB the element 1 ⊗ b of
H_w ⊗_H Q is the image under the chosen marking of an element 1 ⊗ r, r ∈ R_w. -/
@[expose] def patchedOrderRing
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q)) :
    Subring Q :=
  (integralClosure (𝓞 H) Q).toSubring ⊓
    ⨅ w : LevelPrime, Subring.comap
      (Algebra.TensorProduct.includeRight : Q →ₐ[H] (Lp w) ⊗[H] Q).toRingHom
      ((mark w).toRingHom.comp
        (Algebra.TensorProduct.includeRight : Rloc w →ₐ[Rp w] (Lp w) ⊗[Rp w] Rloc w).toRingHom).range

/-- Paper: Complete Definition III.2.6.4.3, p. 276, and Proposition 8.13, proof, p. 32. Each local condition
contains B: the image of b ∈ B in Q lies in the patched order. -/
theorem patchedOrderRing_algebraMap_mem
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q)) (b : 𝓞 H) :
    algebraMap (𝓞 H) Q b ∈ patchedOrderRing mark := by
  rw [patchedOrderRing, Subring.mem_inf, Subring.mem_iInf]
  refine ⟨isIntegral_algebraMap, fun w ↦ ?_⟩
  rw [Subring.mem_comap]
  exact ⟨algebraMap (Rp w) (Rloc w) (algebraMap (𝓞 H) (Rp w) b),
    sec8_mark_algebraMap w.val (mark w) b⟩

/-- Paper: Complete Definition III.2.6.4.3, (III.2.6.4.4), p. 276. The order R_{I,S} ⊆ M as a B-subalgebra of Q;
X_{I,S} = Spec(R_{I,S}). -/
@[expose] def patchedOrder
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q)) :
    Subalgebra (𝓞 H) Q :=
  { patchedOrderRing mark with
    algebraMap_mem' := patchedOrderRing_algebraMap_mem mark }

/-- Paper: Complete Definition III.2.6.4.3, (III.2.6.4.4), p. 276. b ∈ R_{I,S} iff b is integral over B and
1 ⊗ b ∈ R_w (through the marking) for every w ∣ IB. -/
theorem mem_patchedOrder_iff
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q)) (b : Q) :
    b ∈ patchedOrder mark ↔ IsIntegral (𝓞 H) b ∧
      ∀ w : LevelPrime, ∃ r : Rloc w, mark w (1 ⊗ₜ r) = 1 ⊗ₜ b := by
  have h : b ∈ patchedOrder mark ↔ b ∈ patchedOrderRing mark := Iff.rfl
  rw [h, patchedOrderRing, Subring.mem_inf, Subring.mem_iInf]
  exact Iff.rfl

/-- Paper: Complete Definition III.2.6.4.3, p. 276. Sanity check: with no prime dividing IB (I = (1)), the
patched order is the integral closure M of B in Q. -/
theorem patchedOrder_of_isEmpty [IsEmpty (LevelPrime)]
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q)) :
    patchedOrder mark = integralClosure (𝓞 H) Q := by
  ext b
  rw [mem_patchedOrder_iff, mem_integralClosure_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun w ↦ isEmptyElim w⟩⟩

variable [Module.Finite H Q] [Algebra.Etale H Q]
  [∀ w : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal ∣ Subtype.val (extendedLevel H I)},
    Module.Finite (HeightOneSpectrum.adicCompletionIntegers H (Subtype.val w)) (Rloc w)]
  [∀ w : {w : HeightOneSpectrum (𝓞 H) // w.asIdeal ∣ Subtype.val (extendedLevel H I)},
    Module.Free (HeightOneSpectrum.adicCompletionIntegers H (Subtype.val w)) (Rloc w)]

/-- Paper: Complete Lemma III.2.6.4.4, (III.2.6.4.5), p. 276. The sequence 0 → R_{I,S} → M → ⊕_{w∣I} M_w/R_w → 0 is
exact. Its kernel is R_{I,S} by definition (`mem_patchedOrder_iff`); here: each R_w lies in
M_w (the integral closure of 𝒪_{H_w} in H_w ⊗_H Q), and M → ⊕ M_w/R_w is surjective: for every
family y_w ∈ M_w there is b ∈ M with 1 ⊗ b − y_w ∈ R_w for all w ∣ IB. -/
theorem patchedOrder_exact
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q)) :
    (∀ (w : LevelPrime) (r : Rloc w), IsIntegral (Rp w) (mark w (1 ⊗ₜ r))) ∧
    ∀ y : (w : LevelPrime) → (Lp w) ⊗[H] Q, (∀ w, IsIntegral (Rp w) (y w)) →
      ∃ b : Q, IsIntegral (𝓞 H) b ∧ ∀ w : LevelPrime, ∃ r : Rloc w,
        mark w (1 ⊗ₜ r) = 1 ⊗ₜ b - y w := by
  sorry

/-- Paper: Complete Lemma III.2.6.4.4, p. 276. The order R_{I,S} has completion R_w at each w ∣ IB, compatibly
with the chosen marking: 𝒪_{H_w} ⊗_B R_{I,S} = R_w inside H_w ⊗_H Q. -/
theorem patchedOrder_completion
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : LevelPrime) :
    ∃ e : ((Rp w) ⊗[𝓞 H] patchedOrder mark) ≃ₐ[Rp w] Rloc w,
      ∀ (a : Rp w) (b : patchedOrder mark),
        mark w (1 ⊗ₜ e (a ⊗ₜ b)) = (a : Lp w) ⊗ₜ (b : Q) := by
  sorry

/-- Paper: Complete Lemma III.2.6.4.4, p. 276. At a finite prime w' of B not dividing IB the completion of
R_{I,S} is the maximal order inside H_{w'} ⊗_H Q: 𝒪_{H_{w'}} ⊗_B R_{I,S} maps isomorphically,
via a ⊗ b ↦ a ⊗ b, onto the integral closure of 𝒪_{H_{w'}} in H_{w'} ⊗_H Q. -/
theorem patchedOrder_completion_away
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w' : HeightOneSpectrum (𝓞 H)) (hw' : ¬ w'.asIdeal ∣ (extendedLevel H I).val) :
    ∃ e : (w'.adicCompletionIntegers H ⊗[𝓞 H] patchedOrder mark) ≃ₐ[w'.adicCompletionIntegers H]
        integralClosure (w'.adicCompletionIntegers H) (w'.adicCompletion H ⊗[H] Q),
      ∀ (a : w'.adicCompletionIntegers H) (b : patchedOrder mark),
        (e (a ⊗ₜ b) : w'.adicCompletion H ⊗[H] Q) = (a : w'.adicCompletion H) ⊗ₜ (b : Q) := by
  sorry

end Patching

section PatchingWitness

local notation "LevelPrimeQ" I =>
  {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal ∣ Subtype.val (extendedLevel ℚ I)}

/-- Paper: Complete Definition III.2.6.4.3, (III.2.6.4.4), p. 276. Non-trivial witness for `patchedOrder`: over
H = F = ℚ with I = (2) and Q = ℚ × ℚ, there are local orders R_w and markings at the unique
prime w = (2) dividing IB for which the patched order is the non-maximal order
{(a, b) ∈ ℤ × ℤ : a ≡ b mod 2}, a proper suborder of the integral closure ℤ × ℤ (so the local
conditions are not vacuous), properly containing the image of ℤ. The local orders are finite
free over 𝒪_{H_w}, as Lemma 8.12 requires. -/
theorem patchedOrder_rational_witness :
    ∃ (I : (Ideal (𝓞 ℚ))⁰), I.val = Ideal.span {(2 : 𝓞 ℚ)} ∧
      ∃ (Rloc : (LevelPrimeQ I) → Type) (_ : ∀ w, CommRing (Rloc w))
        (_ : ∀ w : LevelPrimeQ I,
          Algebra (HeightOneSpectrum.adicCompletionIntegers ℚ (Subtype.val w)) (Rloc w))
        (_ : ∀ w : LevelPrimeQ I,
          Module.Finite (HeightOneSpectrum.adicCompletionIntegers ℚ (Subtype.val w)) (Rloc w))
        (_ : ∀ w : LevelPrimeQ I,
          Module.Free (HeightOneSpectrum.adicCompletionIntegers ℚ (Subtype.val w)) (Rloc w))
        (mark : ∀ w : LevelPrimeQ I,
          ((HeightOneSpectrum.adicCompletion ℚ (Subtype.val w)) ⊗[HeightOneSpectrum.adicCompletionIntegers ℚ (Subtype.val w)] Rloc w) ≃ₐ[HeightOneSpectrum.adicCompletion ℚ (Subtype.val w)]
            ((HeightOneSpectrum.adicCompletion ℚ (Subtype.val w)) ⊗[ℚ] (ℚ × ℚ))),
        (∀ a b : ℤ, ((a : ℚ), (b : ℚ)) ∈ patchedOrder mark ↔ (2 : ℤ) ∣ a - b) ∧
        patchedOrder mark ≠ integralClosure (𝓞 ℚ) (ℚ × ℚ) ∧
        patchedOrder mark ≠ ⊥ := by
  sorry

end PatchingWitness

section GlobalScheme

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]

/-- Paper: Complete Proposition III.2.6.4.5, p. 277. For every modulus (I, S) and realization ρ_{I,S} there is a
finite flat B-algebra 𝒪(X_{I,S}), finite étale away from IB, with generic fibre
𝒪(X_{I,S}) ⊗_B H ≃ ∏_{D∣I} F_{D,S}, whose completion at each w ∣ IB (over v with I = 𝔭_v^m J,
(𝔭_v, J) = 1) is the affine coarse quotient of Z_{I,S,w} by E_{I,S}, as in Theorem 4.3(2).
(Every primitive geometric point has field of definition F_{I,S}:
`IsSignedRealization.primitive_fieldRange`.) -/
theorem signedIntegralModel_exists (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    {ρ : Gal(Ω/H) →* SignedResidueClass I S} (hρ : IsSignedRealization I S g ρ) :
    ∃ (X : Type uH) (_ : CommRing X) (_ : Algebra (𝓞 H) X),
      Module.Finite (𝓞 H) X ∧ Module.Flat (𝓞 H) X ∧
      Nonempty ((H ⊗[𝓞 H] X) ≃ₐ[H] SignedGenericAlgebra ρ) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)),
        w.asIdeal.LiesOver v.asIdeal → ¬ v.asIdeal ∣ I.val →
        let Bq := Localization.AtPrime w.asIdeal
        Algebra.Etale Bq (Bq ⊗[𝓞 H] X)) ∧
      ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
        (s : LocalGround g v w) (m : ℕ+) (J : (Ideal (𝓞 F))⁰),
        I = primeIdeal v ^ (m : ℕ) * J → ¬ v.asIdeal ∣ J.val →
        IsCompletedOrbitOrder I S M s m J X := by
  sorry

end GlobalScheme

section Witnesses

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

/-- Paper: Complete Definitions III.2.6.1.3 and III.2.6.4.1, pp. 273, 275. Joint non-vacuity of `IsLocalSignedScheme`
and non-triviality of `invariantLocalOrder`: over ℚ at the prime 3 with I = (3), J = (1) and
the real place, the unit −1 acts by [−1] on the 3-division algebra, so the invariant order is
a proper subalgebra of 𝒯_w. -/
theorem rationalThreeInvariantOrderWitness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 ℚ)) (s : LocalGround g v w)
      (U : Type) (_ : CommRing U) (_ : Algebra (w.adicCompletionIntegers ℚ) U)
      (label : (U →ₐ[w.adicCompletionIntegers ℚ]
        AlgebraicClosure (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) ≃
          ((𝓞 ℚ ⧸ (1 : (Ideal (𝓞 ℚ))⁰).val) × (AllReal → SignTypeˣ)))
      (β : (𝓞 ℚ)ˣ →* (U ≃ₐ[w.adicCompletionIntegers ℚ] U))
      (α : (𝓞 ℚ)ˣ →* (((PowerSeries (w.adicCompletionIntegers ℚ) ⧸ M.divisionIdeal s 1) ⊗[w.adicCompletionIntegers ℚ] U) ≃ₐ[w.adicCompletionIntegers ℚ]
        ((PowerSeries (w.adicCompletionIntegers ℚ) ⧸ M.divisionIdeal s 1) ⊗[w.adicCompletionIntegers ℚ] U))),
      v.asIdeal = Ideal.span {(3 : 𝓞 ℚ)} ∧
      IsLocalSignedScheme M s 1 1 AllReal U label β α ∧
      invariantLocalOrder M s 1 α ≠ ⊤ := by
  sorry

end Witnesses

end Masullo.ADIII
