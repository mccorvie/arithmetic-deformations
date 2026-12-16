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

section Sec8Normalization

-- Adapted from the private normalization comparison in PartIV/Chapter1/LocalChartIntegral.lean.

open scoped AdicCompletionExtension
open TauCeti

/-- The integral and generic semilocal decompositions identify the completed normalization. -/
private theorem sec8_integralClosure_completion_field {R K L : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (w : HeightOneSpectrum R) :
    ∃ e : (w.adicCompletionIntegers K ⊗[R] integralClosure R L) ≃ₐ[w.adicCompletionIntegers K]
        integralClosure (w.adicCompletionIntegers K) (w.adicCompletion K ⊗[K] L),
      ∀ s : integralClosure R L, (e (1 ⊗ₜ[R] s)).val = 1 ⊗ₜ[K] s.val := by
  let V := w.adicCompletionIntegers K
  let B := integralClosure R L
  let Kv := w.adicCompletion K
  have : Module.Finite R B := IsIntegralClosure.finite R K L B
  have : IsDedekindDomain B := integralClosure.isDedekindDomain R K L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2 fun a b h ↦ by
    apply IsFractionRing.injective R K
    apply (algebraMap K L).injective
    rw [← IsScalarTower.algebraMap_apply R K L, ← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R B L, IsScalarTower.algebraMap_apply R B L, h]
  let I := {v : HeightOneSpectrum B // v.asIdeal.LiesOver w.asIdeal}
  have : Finite I := Finite.of_equiv _ (w.liesOverEquivPrimesOver B).symm
  let Lw (i : I) := i.val.adicCompletion L
  let Ow (i : I) := i.val.adicCompletionIntegers L
  let eK : Kv ⊗[K] L ≃ₐ[Kv] ∀ i, Lw i := w.adicCompletionSemilocalEquiv K B L
  let eV : V ⊗[R] B ≃ₐ[V] ∀ i, Ow i := w.adicCompletionIntegersSemilocalEquiv K B L
  let j (i : I) : Ow i ≃ₐ[V] integralClosure V (Lw i) :=
    IsIntegralClosure.equiv V (Ow i) (Lw i) (integralClosure V (Lw i))
  let q := (eK.restrictScalars V).mapIntegralClosure.trans (integralClosurePiAlgEquiv V Lw)
  let e := eV.trans ((AlgEquiv.piCongrRight j).trans q.symm)
  refine ⟨e, fun s ↦ eK.injective ?_⟩
  funext i
  have hq (x : integralClosure V (Kv ⊗[K] L)) : (q x i).val = eK x.val i :=
    (integralClosurePiAlgEquiv_apply V Lw ((eK.restrictScalars V).mapIntegralClosure x) i).trans
      (congrFun (AlgEquiv.coe_mapIntegralClosure (eK.restrictScalars V) x) i)
  rw [← hq]
  have he : q (e (1 ⊗ₜ[R] s)) = (AlgEquiv.piCongrRight j) (eV (1 ⊗ₜ[R] s)) :=
    q.apply_symm_apply _
  rw [he, AlgEquiv.piCongrRight_apply]
  have hc := w.adicCompletionIntegersSemilocalEquiv_fieldCompatibility
    (K := K) (B := B) (L := L) (1 ⊗ₜ[R] s)
  rw [HeightOneSpectrum.adicCompletionIntegersSemilocalToField_tmul] at hc
  exact (IsIntegralClosure.algebraMap_equiv V (Ow i) (Lw i) (integralClosure V (Lw i))
    (eV (1 ⊗ₜ[R] s) i)).trans (congrFun hc.symm i)

/-- Completion commutes with integral closure in a finite étale generic algebra. -/
private theorem sec8_integralClosure_completion {R K E : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing E] [Algebra K E]
    [Algebra R E] [IsScalarTower R K E] [Algebra.Etale K E] (w : HeightOneSpectrum R) :
    ∃ e : (w.adicCompletionIntegers K ⊗[R] integralClosure R E) ≃ₐ[w.adicCompletionIntegers K]
        integralClosure (w.adicCompletionIntegers K) (w.adicCompletion K ⊗[K] E),
      ∀ s : integralClosure R E, (e (1 ⊗ₜ[R] s)).val = 1 ⊗ₜ[K] s.val := by
  classical
  let V := w.adicCompletionIntegers K
  let Kv := w.adicCompletion K
  obtain ⟨I, _, L, _, _, d, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K E).mp inferInstance
  let := Fintype.ofFinite I
  let (i : I) : Algebra R (L i) := ((algebraMap K (L i)).comp (algebraMap R K)).toAlgebra
  have (i : I) : IsScalarTower R K (L i) := .of_algebraMap_eq' rfl
  have hd (i : I) := by
    have : FiniteDimensional K (L i) := (hL i).1
    have := (hL i).2
    exact sec8_integralClosure_completion_field (K := K) (L := L i) w
  choose j hj using hd
  let dR := (d.restrictScalars R).mapIntegralClosure.trans (integralClosurePiAlgEquiv R L)
  let eV := (Algebra.TensorProduct.congr (AlgEquiv.refl : V ≃ₐ[V] V) dR).trans
    (Algebra.TensorProduct.piRight R V V (fun i ↦ integralClosure R (L i)))
  let eK := (Algebra.TensorProduct.congr (AlgEquiv.refl : Kv ≃ₐ[Kv] Kv) d).trans
    (Algebra.TensorProduct.piRight K Kv Kv L)
  let q := (eK.restrictScalars V).mapIntegralClosure.trans
    (integralClosurePiAlgEquiv V (fun i ↦ Kv ⊗[K] L i))
  let e := eV.trans ((AlgEquiv.piCongrRight j).trans q.symm)
  refine ⟨e, fun s ↦ eK.injective ?_⟩
  funext i
  have hq (x : integralClosure V (Kv ⊗[K] E)) : (q x i).val = eK x.val i :=
    (integralClosurePiAlgEquiv_apply V (fun i ↦ Kv ⊗[K] L i)
      ((eK.restrictScalars V).mapIntegralClosure x) i).trans
      (congrFun (AlgEquiv.coe_mapIntegralClosure (eK.restrictScalars V) x) i)
  rw [← hq]
  have he : q (e (1 ⊗ₜ[R] s)) = (AlgEquiv.piCongrRight j) (eV (1 ⊗ₜ[R] s)) :=
    q.apply_symm_apply _
  rw [he, AlgEquiv.piCongrRight_apply]
  simp only [eK, eV, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply,
    Algebra.TensorProduct.piRight_tmul]
  have hr : (dR s i).val = d s.val i :=
    (integralClosurePiAlgEquiv_apply R L ((d.restrictScalars R).mapIntegralClosure s) i).trans
      (congrFun (AlgEquiv.coe_mapIntegralClosure (d.restrictScalars R) s) i)
  exact (hj i (dR s i)).trans (congrArg (fun x : L i ↦ (1 : Kv) ⊗ₜ[K] x) hr)

end Sec8Normalization

section Sec8Denominators

private def sec8_markMap {V L R A : Type*} [CommRing V] [Field L] [CommRing R] [CommRing A]
    [Algebra V L] [Algebra V R] [Algebra V A] [Algebra L A] [IsScalarTower V L A]
    (e : (L ⊗[V] R) ≃ₐ[L] A) : R →ₐ[V] A :=
  (e.restrictScalars V).toAlgHom.comp Algebra.TensorProduct.includeRight

private theorem sec8_markIntegral {V L R A : Type*} [CommRing V] [Field L] [CommRing R] [CommRing A]
    [Algebra V L] [Algebra V R] [Algebra V A] [Algebra L A] [IsScalarTower V L A]
    [Module.Finite V R] (e : (L ⊗[V] R) ≃ₐ[L] A) (r : R) :
    IsIntegral V (e (1 ⊗ₜ r)) :=
  (Algebra.IsIntegral.isIntegral r : IsIntegral V r).map (sec8_markMap e)

/-- Each local vector can be moved into the marked order by a nonzero global scalar. -/
private theorem sec8_localDenom {H : Type*} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) {R A : Type*} [CommRing R] [CommRing A]
    [Algebra (w.adicCompletionIntegers H) R] [Algebra (w.adicCompletionIntegers H) A]
    [Algebra (w.adicCompletion H) A] [IsScalarTower (w.adicCompletionIntegers H) (w.adicCompletion H) A]
    (e : (w.adicCompletion H ⊗[w.adicCompletionIntegers H] R) ≃ₐ[w.adicCompletion H] A) (x : A) :
    ∃ d : 𝓞 H, d ≠ 0 ∧ algebraMap (𝓞 H) (w.adicCompletionIntegers H) d • x ∈
      (sec8_markMap e).range := by
  let V := w.adicCompletionIntegers H
  let L := w.adicCompletion H
  obtain ⟨⟨r, t⟩, ht⟩ := IsLocalizedModule.surj V⁰ (TensorProduct.mk V L R 1) (e.symm x)
  have ht' : (t.val • x) ∈ (sec8_markMap e).range := by
    refine ⟨r, ?_⟩
    have h := congrArg (e.restrictScalars V) ht
    rw [Submonoid.smul_def, map_smul, AlgEquiv.restrictScalars_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (↥V)
    (IsPrincipalIdealRing.principal _) _ (Ideal.span_singleton_eq_bot.not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp t.property))
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero n w.ne_bot)
  have hd' : algebraMap (𝓞 H) V d ∈ Ideal.span {t.val} := by
    rw [hn, ← Ideal.mem_comap, ← Ideal.under_def, w.under_maximalIdeal_pow_adicCompletionIntegers]
    exact hd
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hd'
  refine ⟨d, hd0, ?_⟩
  rw [ha, mul_comm, mul_smul]
  exact (sec8_markMap e).range.toSubmodule.smul_mem a ht'

end Sec8Denominators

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

section Sec8Approximation

local notation "V" w => HeightOneSpectrum.adicCompletionIntegers H w
local notation "L" w => HeightOneSpectrum.adicCompletion H w
local notation "diag" w => (Algebra.TensorProduct.includeRight : Q →ₐ[H] (L w) ⊗[H] Q)

private theorem sec8_diag_smul (w : HeightOneSpectrum (𝓞 H)) (d : 𝓞 H) (x : Q) :
    (diag w) (d • x) = algebraMap (𝓞 H) (V w) d • (diag w) x := by
  rw [← IsScalarTower.algebraMap_smul H d x, map_smul,
    ← IsScalarTower.algebraMap_smul (L w) (algebraMap (𝓞 H) (V w) d),
    sec8_coe_int, IsScalarTower.algebraMap_smul (L w) (algebraMap (𝓞 H) H d)]

private theorem sec8_finite_level : Finite (LevelPrime) :=
  (Ideal.finite_factors (mem_nonZeroDivisors_iff_ne_zero.mp (extendedLevel H I).property)).to_subtype

/-- Clear all the local denominators of a global integral element at once. -/
private theorem sec8_globalDenom
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (x : Q) (hx : IsIntegral (𝓞 H) x) :
    ∃ d : 𝓞 H, d ≠ 0 ∧ d • x ∈ patchedOrder mark := by
  classical
  have : Finite (LevelPrime) := sec8_finite_level
  let := Fintype.ofFinite (LevelPrime)
  choose c hc hmem using fun w : LevelPrime ↦
    sec8_localDenom w.val (mark w) ((diag w.val) x)
  let d := ∏ w, c w
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun w _ ↦ hc w), ?_⟩
  rw [mem_patchedOrder_iff]
  refine ⟨hx.smul d, fun w ↦ ?_⟩
  have hd : c w ∣ d := Finset.dvd_prod_of_mem c (Finset.mem_univ w)
  obtain ⟨a, ha⟩ := hd
  have hm : (diag w.val) (d • x) ∈ (sec8_markMap (mark w)).range := by
    rw [sec8_diag_smul, ha, mul_comm, map_mul, mul_smul]
    exact (sec8_markMap (mark w)).range.toSubmodule.smul_mem _ (hmem w)
  exact hm

/-- Approximate one completed integral element modulo any local module containing the
patched order, while landing in the marked orders at all other level primes. -/
private theorem sec8_approx [Algebra.Etale H Q]
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : HeightOneSpectrum (𝓞 H)) (N : Submodule (V w) ((L w) ⊗[H] Q))
    (hN : ∀ x ∈ patchedOrder mark, (diag w) x ∈ N)
    (z : (L w) ⊗[H] Q) (hz : IsIntegral (V w) z) :
    ∃ b : Q, IsIntegral (𝓞 H) b ∧ (diag w) b - z ∈ N ∧
      ∀ u : LevelPrime, u.val ≠ w → (diag u.val) b ∈ (sec8_markMap (mark u)).range := by
  classical
  obtain ⟨e, he⟩ := sec8_integralClosure_completion (K := H) (E := Q) w
  obtain ⟨y, hy⟩ := e.surjective ⟨z, hz⟩
  have hy' : (e y).val = z := congrArg Subtype.val hy
  rw [← hy']
  clear hy hy'
  induction y using TensorProduct.inductionOn with
  | add y y' ih ih' =>
    obtain ⟨b, hb, hbN, hbu⟩ := ih
    obtain ⟨c, hc, hcN, hcu⟩ := ih'
    refine ⟨b + c, hb.add hc, ?_, fun u hu ↦ ?_⟩
    · rw [map_add, map_add, Subalgebra.coe_add, add_sub_add_comm]
      exact N.add_mem hbN hcN
    · rw [map_add]
      exact Subalgebra.add_mem _ (hbu u hu) (hcu u hu)
  | tmul a x =>
    obtain ⟨d, hd, hdx⟩ := sec8_globalDenom mark x.val x.property
    obtain ⟨c, hc⟩ := HeightOneSpectrum.exists_forall_sub_mem_span_singleton (K := H)
      hd (Pi.single w a)
    refine ⟨c • x.val, (x.property : IsIntegral (𝓞 H) x.val).smul c, ?_, fun u hu ↦ ?_⟩
    · have hw := hc w
      rw [Pi.single_eq_same] at hw
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hw
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul e,
        Subalgebra.coe_smul, he, sec8_diag_smul, ← Algebra.TensorProduct.includeRight_apply,
        ← sub_smul, ht, mul_comm, mul_smul, ← sec8_diag_smul]
      exact N.smul_mem t (hN _ hdx)
    · have hv := hc u.val
      rw [Pi.single_eq_of_ne hu, sub_zero] at hv
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hv
      rw [sec8_diag_smul, ht, mul_comm, mul_smul, ← sec8_diag_smul]
      exact Subalgebra.smul_mem _ (((mem_patchedOrder_iff mark _).mp hdx).2 u) t

end Sec8Approximation

section Sec8Completion

local notation "V" w => HeightOneSpectrum.adicCompletionIntegers H w
local notation "L" w => HeightOneSpectrum.adicCompletion H w
local notation "diag" w => (Algebra.TensorProduct.includeRight : Q →ₐ[H] (L w) ⊗[H] Q)

/-- Flatness embeds the completed order in the completed normalization. -/
private theorem sec8_completionInclusion [Algebra.Etale H Q]
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : HeightOneSpectrum (𝓞 H)) :
    ∃ f : ((V w) ⊗[𝓞 H] patchedOrder mark) →ₐ[V w] ((L w) ⊗[H] Q), Function.Injective f ∧
      ∀ (a : V w) (b : patchedOrder mark), f (a ⊗ₜ b) = a • (diag w) b.val := by
  obtain ⟨e, he⟩ := sec8_integralClosure_completion (K := H) (E := Q) w
  have h : patchedOrder mark ≤ integralClosure (𝓞 H) Q :=
    fun x hx ↦ ((mem_patchedOrder_iff mark x).mp hx).1
  let i := Algebra.TensorProduct.map (AlgHom.id (V w) (V w)) (Subalgebra.inclusion h)
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap (Subalgebra.inclusion h).toLinearMap
      (Subalgebra.inclusion_injective h)
  let f := (integralClosure (V w) ((L w) ⊗[H] Q)).val.comp (e.toAlgHom.comp i)
  refine ⟨f, Subtype.val_injective.comp (e.injective.comp hi), fun a b ↦ ?_⟩
  have hf : f (1 ⊗ₜ b) = (diag w) b.val := by
    simp only [f, i, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Subalgebra.val_apply, he]
    rfl
  rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul f, hf, smul_eq_mul, mul_one]

/-- The same image criterion applies to a marked order and to the full normalization
at an away prime. -/
private theorem sec8_completionOfRange [Algebra.Etale H Q]
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : HeightOneSpectrum (𝓞 H)) {T : Type*} [CommRing T] [Algebra (V w) T]
    (j : T →ₐ[V w] ((L w) ⊗[H] Q)) (hj : Function.Injective j)
    (hint : ∀ t, IsIntegral (V w) (j t))
    (hin : ∀ x ∈ patchedOrder mark, (diag w) x ∈ j.range)
    (hout : ∀ x, (diag w) x ∈ j.range → ∀ u : LevelPrime, u.val = w →
      (diag u.val) x ∈ (sec8_markMap (mark u)).range) :
    ∃ e : ((V w) ⊗[𝓞 H] patchedOrder mark) ≃ₐ[V w] T,
      ∀ (a : V w) (b : patchedOrder mark), j (e (a ⊗ₜ b)) = (a : L w) ⊗ₜ (b : Q) := by
  obtain ⟨f, hf, htm⟩ := sec8_completionInclusion mark w
  have hsub : f.range ≤ j.range := by
    intro z hz
    obtain ⟨z, rfl⟩ := f.mem_range.mp hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [htm]
      exact j.range.smul_mem (hin _ b.property) a
    | add x y hx hy => rw [map_add]; exact j.range.add_mem hx hy
  have hN (x : Q) (hx : x ∈ patchedOrder mark) : (diag w) x ∈ f.range := by
    refine f.mem_range.mpr ⟨1 ⊗ₜ ⟨x, hx⟩, ?_⟩
    rw [htm, one_smul]
  -- Approximation modulo the actual image makes the global representative
  -- satisfy every patching condition, including the one at w.
  have heq : f.range = j.range := by
    refine le_antisymm hsub ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, hx, hdiff, hother⟩ := sec8_approx mark w f.range.toSubmodule hN _ (hint t)
    have hxj : (diag w) x ∈ j.range := by
      rw [← sub_add_cancel ((diag w) x) (j t)]
      exact j.range.add_mem (hsub hdiff) ⟨t, rfl⟩
    have hxp : x ∈ patchedOrder mark := by
      rw [mem_patchedOrder_iff]
      exact ⟨hx, fun u ↦ (eq_or_ne u.val w).elim (hout x hxj u) (hother u)⟩
    have hm := f.range.sub_mem (hN x hxp) hdiff
    rwa [sub_sub_cancel] at hm
  let k := (AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ heq)
  let e := k.trans (AlgEquiv.ofInjective j hj).symm
  refine ⟨e, fun a b ↦ ?_⟩
  have h : j (e (a ⊗ₜ b)) = f (a ⊗ₜ b) :=
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply (k (a ⊗ₜ b)))
  rw [h, htm, Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul',
    Algebra.smul_def, mul_one]
  rfl

end Sec8Completion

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
  classical
  refine ⟨fun w r ↦ sec8_markIntegral (mark w) r, fun y hy ↦ ?_⟩
  have : Finite (LevelPrime) := sec8_finite_level
  let := Fintype.ofFinite (LevelPrime)
  choose b hb he hu using fun w : LevelPrime ↦
    sec8_approx mark w.val (sec8_markMap (mark w)).range.toSubmodule
      (fun x hx ↦ ((mem_patchedOrder_iff mark x).mp hx).2 w) (y w) (hy w)
  refine ⟨∑ w, b w, ?_, fun w ↦ ?_⟩
  · exact (integralClosure (𝓞 H) Q).sum_mem fun w _ ↦ hb w
  · let f := (Algebra.TensorProduct.includeRight : Q →ₐ[H] (Lp w) ⊗[H] Q)
    have h : f (∑ u, b u) - y w ∈ (sec8_markMap (mark w)).range := by
      rw [← Finset.sum_erase_add _ b (Finset.mem_univ w), map_add, add_sub_assoc, map_sum]
      refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun u h ↦ ?_) (he w)
      exact hu u w (fun hwu ↦ (Finset.mem_erase.mp h).1 (Subtype.ext hwu.symm))
    exact h

/-- Paper: Complete Lemma III.2.6.4.4, p. 276. The order R_{I,S} has completion R_w at each w ∣ IB, compatibly
with the chosen marking: 𝒪_{H_w} ⊗_B R_{I,S} = R_w inside H_w ⊗_H Q. -/
theorem patchedOrder_completion
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : LevelPrime) :
    ∃ e : ((Rp w) ⊗[𝓞 H] patchedOrder mark) ≃ₐ[Rp w] Rloc w,
      ∀ (a : Rp w) (b : patchedOrder mark),
        mark w (1 ⊗ₜ e (a ⊗ₜ b)) = (a : Lp w) ⊗ₜ (b : Q) := by
  refine sec8_completionOfRange mark w.val (sec8_markMap (mark w)) ?_
    (sec8_markIntegral (mark w)) (fun x hx ↦ ((mem_patchedOrder_iff mark x).mp hx).2 w) ?_
  · exact (mark w).injective.comp (Algebra.TensorProduct.includeRight_injective
      (IsFractionRing.injective (Rp w) (Lp w)))
  · intro x hx u hu
    have h : u = w := Subtype.ext hu
    subst u
    exact hx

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
  let T := integralClosure (w'.adicCompletionIntegers H) (w'.adicCompletion H ⊗[H] Q)
  refine sec8_completionOfRange mark w' T.val Subtype.val_injective (fun t ↦ t.property) ?_ ?_
  · intro x hx
    obtain ⟨e, he⟩ := sec8_integralClosure_completion (K := H) (E := Q) w'
    let b : integralClosure (𝓞 H) Q := ⟨x, ((mem_patchedOrder_iff mark x).mp hx).1⟩
    exact ⟨e (1 ⊗ₜ b), he b⟩
  · intro _ _ u hu
    exact (hw' (hu ▸ u.property)).elim

end Patching

section PatchingWitness

local notation "LevelPrimeQ" I =>
  {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal ∣ Subtype.val (extendedLevel ℚ I)}

section Sec8Parity

/-- The two coordinates agree modulo two. -/
private def sec8_modTwo (R : Type*) [CommRing R] : Subalgebra R (R × R) :=
  let q := Ideal.Quotient.mkₐ R (Ideal.span {(2 : R)})
  AlgHom.equalizer (q.comp (AlgHom.fst R R R)) (q.comp (AlgHom.snd R R R))

private theorem sec8_mem_modTwo {R : Type*} [CommRing R] (x : R × R) :
    x ∈ sec8_modTwo R ↔ (2 : R) ∣ x.1 - x.2 :=
  (Ideal.Quotient.eq (I := Ideal.span {(2 : R)}) (x := x.1) (y := x.2)).trans
    Ideal.mem_span_singleton

private def sec8_split (R K : Type*) [CommRing R] [Field K] [Algebra R K] :
    K ⊗[R] (R × R) ≃ₐ[K] K × K :=
  (Algebra.TensorProduct.prodRight R K K R R).trans
    (AlgEquiv.prodCongr (Algebra.TensorProduct.rid R K K) (Algebra.TensorProduct.rid R K K))

private theorem sec8_split_tmul {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (a : K) (x : R × R) :
    sec8_split R K (a ⊗ₜ x) = (algebraMap R K x.1 * a, algebraMap R K x.2 * a) := by
  rw [← Algebra.smul_def, ← Algebra.smul_def]
  rfl

/-- In the generic fibre the two coordinate vectors are recovered from (2,0) and (0,2). -/
private theorem sec8_split_modTwo (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [Module.Flat R K] [CharZero K] :
    ∃ e : K ⊗[R] sec8_modTwo R ≃ₐ[K] K × K, ∀ x : sec8_modTwo R,
      e (1 ⊗ₜ x) = (algebraMap R K x.val.1, algebraMap R K x.val.2) := by
  let i := Algebra.TensorProduct.map (AlgHom.id K K) (sec8_modTwo R).val
  have hi : Function.Injective i :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  let f := (sec8_split R K).toAlgHom.comp i
  have hf (a : K) (x : sec8_modTwo R) :
      f (a ⊗ₜ x) = (algebraMap R K x.val.1 * a, algebraMap R K x.val.2 * a) := by
    simp only [f, i, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Subalgebra.val_apply, sec8_split_tmul]
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    let u : sec8_modTwo R := ⟨(2, 0), (sec8_mem_modTwo _).mpr (by simp only [sub_zero, dvd_refl])⟩
    let v : sec8_modTwo R :=
      ⟨(0, 2), (sec8_mem_modTwo _).mpr (by simp only [zero_sub, dvd_neg, dvd_refl])⟩
    refine ⟨(2⁻¹ * a) ⊗ₜ u + (2⁻¹ * b) ⊗ₜ v, ?_⟩
    simp only [map_add, hf, u, v, map_ofNat, map_zero, zero_mul, mul_inv_cancel_left₀
      (two_ne_zero : (2 : K) ≠ 0), Prod.mk_add_mk, zero_add, add_zero]
  refine ⟨AlgEquiv.ofBijective f ⟨(sec8_split R K).injective.comp hi, hs⟩, fun x ↦ ?_⟩
  exact (hf 1 x).trans (by rw [mul_one, mul_one])

private theorem sec8_pair_integral (a b : ℤ) :
    IsIntegral (𝓞 ℚ) ((a : ℚ), (b : ℚ)) := by
  let f := Algebra.ofId (𝓞 ℚ) ℚ
  have h : IsIntegral (𝓞 ℚ) ((a : 𝓞 ℚ), (b : 𝓞 ℚ)) :=
    Algebra.IsIntegral.isIntegral _
  have he : (f.prodMap f) ((a : 𝓞 ℚ), (b : 𝓞 ℚ)) = ((a : ℚ), (b : ℚ)) :=
    Prod.ext (map_intCast f a) (map_intCast f b)
  rw [← he]
  exact IsIntegral.map_of_comp_eq (RingHom.id (𝓞 ℚ)) (f.prodMap f).toRingHom
    (RingHom.ext fun r ↦ ((f.prodMap f).commutes r).symm) h

private theorem sec8_ratPrime (p : ℕ) (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  let P := Ideal.span {(p : 𝓞 ℚ)}
  have h : P.absNorm = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hP : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (h ▸ hp)
  have hne : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.absNorm_bot] at h
    exact hp.ne_zero h.symm
  exact ⟨⟨P, hP, hne⟩, rfl⟩

local notation "V" w => HeightOneSpectrum.adicCompletionIntegers ℚ w
local notation "L" w => HeightOneSpectrum.adicCompletion ℚ w

private theorem sec8_parityMark (w : HeightOneSpectrum (𝓞 ℚ)) [Algebra ℚ (L w)] :
    ∃ mark : (L w) ⊗[V w] sec8_modTwo (V w) ≃ₐ[L w] (L w) ⊗[ℚ] (ℚ × ℚ),
      ∀ a b : ℤ, (∃ r, mark (1 ⊗ₜ r) = 1 ⊗ₜ ((a : ℚ), (b : ℚ))) ↔
        (2 : V w) ∣ (a : V w) - (b : V w) := by
  obtain ⟨e, he⟩ := sec8_split_modTwo (V w) (L w)
  let f := sec8_split ℚ (L w)
  refine ⟨e.trans f.symm, fun a b ↦ ?_⟩
  have hs (r : sec8_modTwo (V w)) :
      e.trans f.symm (1 ⊗ₜ r) = 1 ⊗ₜ ((a : ℚ), (b : ℚ)) ↔
      r.val = ((a : V w), (b : V w)) := by
    rw [AlgEquiv.trans_apply, f.symm_apply_eq, he, sec8_split_tmul, mul_one, mul_one,
      map_intCast, map_intCast, Prod.mk.injEq, Prod.ext_iff]
    have hi := IsFractionRing.injective (V w) (L w)
    rw [← map_intCast (algebraMap (V w) (L w)) a, ← map_intCast (algebraMap (V w) (L w)) b,
      hi.eq_iff, hi.eq_iff]
  simp only [hs]
  constructor
  · rintro ⟨r, hr⟩
    exact (sec8_mem_modTwo ((a : V w), (b : V w))).mp (hr ▸ r.property)
  · exact fun h ↦ ⟨⟨((a : V w), (b : V w)), (sec8_mem_modTwo _).mpr h⟩, rfl⟩

private theorem sec8_two_test (w : HeightOneSpectrum (𝓞 ℚ))
    (hw : w.asIdeal = Ideal.span {(2 : 𝓞 ℚ)}) (a b : ℤ)
    (h : (2 : V w) ∣ (a : V w) - (b : V w)) : (2 : ℤ) ∣ a - b := by
  have hm : (a : 𝓞 ℚ) - (b : 𝓞 ℚ) ∈ w.asIdeal := by
    rw [← w.under_maximalIdeal_adicCompletionIntegers (K := ℚ), Ideal.under_def, Ideal.mem_comap,
      ← w.map_asIdeal_adicCompletionIntegers, hw, Ideal.map_span, Set.image_singleton, map_ofNat,
      map_sub, map_intCast, map_intCast, Ideal.mem_span_singleton]
    exact h
  rw [hw, Ideal.mem_span_singleton] at hm
  simpa only [map_ofNat, map_sub, map_intCast, Int.cast_id] using map_dvd Rat.ringOfIntegersEquiv hm

end Sec8Parity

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
  obtain ⟨v, hv⟩ := sec8_ratPrime 2 Nat.prime_two
  rw [Nat.cast_ofNat] at hv
  let I := primeIdeal v
  have hI : I.val = Ideal.span {(2 : 𝓞 ℚ)} := hv
  have hvI : v.asIdeal ∣ (extendedLevel ℚ I).val := by
    rw [extendedLevel_val, hI, Ideal.map_span, Set.image_singleton, map_ofNat, hv]
  let V (w : LevelPrimeQ I) := w.val.adicCompletionIntegers ℚ
  let T (w : LevelPrimeQ I) := sec8_modTwo (V w)
  -- Use the completion algebra on ℚ required by patchedOrder.
  choose mark hmark using fun w : LevelPrimeQ I ↦
    @sec8_parityMark w.val (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ w.val)
  have hm (a b : ℤ) :
      ((a : ℚ), (b : ℚ)) ∈ patchedOrder (Rloc := fun w ↦ ↥(T w)) mark ↔ (2 : ℤ) ∣ a - b := by
    rw [mem_patchedOrder_iff]
    constructor
    · intro h
      exact sec8_two_test v hv a b ((hmark ⟨v, hvI⟩ a b).mp (h.2 _))
    · intro h
      refine ⟨sec8_pair_integral a b, fun w ↦ (hmark w a b).mpr ?_⟩
      have hd := map_dvd (Int.castRingHom (V w)) h
      rw [map_ofNat, map_sub] at hd
      exact hd
  refine ⟨I, hI, fun w ↦ ↥(T w), fun w ↦ inferInstance, fun w ↦ inferInstance,
    fun w ↦ inferInstanceAs (Module.Finite (V w) (T w).toSubmodule),
    fun w ↦ inferInstanceAs (Module.Free (V w) (T w).toSubmodule), mark, hm, ?_, ?_⟩
  · intro he
    have h : (2 : ℤ) ∣ 1 - 0 := (hm 1 0).mp (by rw [he]; exact sec8_pair_integral 1 0)
    exact (by decide : ¬ (2 : ℤ) ∣ 1 - 0) h
  · intro he
    have h := (hm 2 0).mpr (by decide)
    rw [he, Algebra.mem_bot] at h
    obtain ⟨b, hb⟩ := h
    have hdiag : (↑(2 : ℤ) : ℚ) = (↑(0 : ℤ) : ℚ) :=
      (congrArg Prod.fst hb).symm.trans (congrArg Prod.snd hb)
    exact (by decide : (↑(2 : ℤ) : ℚ) ≠ (↑(0 : ℤ) : ℚ)) hdiag

end PatchingWitness

-- Adapt the unramified ray field construction from PointField/KroneckerWeber.
section Sec8RayTransport
variable {F : Type*} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
variable (f : K ≃+* F)

-- Changing the base by an isomorphism does not change the split-prime test.
private theorem sec8_pullRay_split {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [Algebra F L] [IsAbelianGalois K L] [IsAbelianGalois F L]
    (hc : ∀ x, algebraMap K L x = algebraMap F L (f x)) (v : Ideal (𝓞 F)) :
    (v.primesOver (𝓞 L)).ncard = Module.finrank F L ↔
    ((v.comap (RingOfIntegers.mapRingEquiv f)).primesOver (𝓞 L)).ncard = Module.finrank K L := by
  let e := RingOfIntegers.mapRingEquiv f
  have hr : Module.finrank K L = Module.finrank F L := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (RingEquiv.algAutCongr f (RingEquiv.refl L) hc).toEquiv
  have he : (algebraMap (𝓞 F) (𝓞 L)).comp e.toRingHom = algebraMap (𝓞 K) (𝓞 L) :=
    RingHom.ext fun x ↦ RingOfIntegers.coe_injective (K := L) (hc x).symm
  have hp : v.primesOver (𝓞 L) = (v.comap e).primesOver (𝓞 L) := by
    ext q
    refine and_congr_right fun _ ↦ ?_
    rw [Ideal.liesOver_iff, Ideal.liesOver_iff, Ideal.under, Ideal.under,
      ← (Ideal.comap_injective_of_surjective e.toRingHom e.surjective).eq_iff (a := v),
      Ideal.comap_comap, he]
    rfl
  rw [hp, hr]
end Sec8RayTransport

section UnramifiedRay

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {B Ω : Type*} [Field B] [NumberField B] [Field Ω] [Algebra B Ω] [IsAlgClosure B Ω]
variable {k : Type} [Field k] [NumberField k] (f : k ≃+* B)
variable (J : (Ideal (𝓞 B))⁰) (T : Set {τ : InfinitePlace B // τ.IsReal})

private def sec8_rayModulusAcross : Modulus k :=
  ⟨J.val.comap (RingOfIntegers.mapRingEquiv f), by
    intro h
    apply nonZeroDivisors.ne_zero J.property
    let e := RingOfIntegers.mapRingEquiv f
    exact (Ideal.map_comap_of_surjective e e.surjective J.val).symm.trans
      ((congrArg (Ideal.map e) h).trans Ideal.map_bot),
    ((fun τ : {τ : InfinitePlace B // τ.IsReal} ↦
      (⟨τ.val.comap f.toRingHom, τ.property.comap _⟩ : {τ : InfinitePlace k // τ.IsReal})) ''
        T).toFinite.toFinset⟩

-- Pull the splitting test and unramifiedness back together. The splitting test
-- alone would only determine Frobenius outside an unspecified finite set.
private theorem sec8_rayPrimeAcross (v : HeightOneSpectrum (𝓞 B)) (hv : ¬ v.asIdeal ∣ J.val) :
    let m := sec8_rayModulusAcross f J T
    let p := v.asIdeal.comap (RingOfIntegers.mapRingEquiv f)
    ((p.primesOver (𝓞 (rayClassField m))).ncard = Module.finrank k (rayClassField m) ↔
      ∃ a : 𝓞 B, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ J.val ∧
        ∀ τ ∈ T, 0 < InfinitePlace.embedding_of_isReal τ.property a) ∧
    ∀ (P : Ideal (𝓞 (rayClassField m))) (_hp : P.IsPrime), P.LiesOver p → Algebra.IsUnramifiedAt (𝓞 k) P := by
  let m := sec8_rayModulusAcross f J T
  let e := RingOfIntegers.mapRingEquiv f
  let w := (HeightOneSpectrum.equivOfRingEquiv e).symm v
  let p : integralIdealsPrimeTo m := ⟨w.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
    (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨w.ne_bot, (map_sup e.idealComapOrderIso
      v.asIdeal J.val).symm.trans ((congrArg e.idealComapOrderIso
        (primeIdeal_isCoprime_of_not_dvd v hv).sup_eq).trans (map_top e.idealComapOrderIso))⟩)⟩
  have : p.val.IsMaximal := w.isMaximal
  refine ⟨(ncard_primesOver_rayClassField_eq_finrank_iff m p).trans ?_, fun P hP ho ↦ ?_⟩
  rotate_left
  · have : P.LiesOver p.val := ho
    exact (isAdmissibleModulus_rayClassField m).isUnramifiedAt_of_integralIdealsPrimeTo p P
  have span (b : 𝓞 k) : p.val = Ideal.span {b} ↔ Ideal.span {e b} = v.asIdeal := by
    rw [← Set.image_singleton, ← Ideal.map_span]
    exact ⟨fun h ↦ (congrArg (Ideal.map e) h.symm).trans
      (Ideal.map_comap_of_surjective e e.surjective _), fun h ↦
      (congrArg (Ideal.comap e) h.symm).trans (Ideal.comap_map_of_bijective e e.bijective)⟩
  have mem (b : 𝓞 k) : b - 1 ∈ m.finitePart ↔ e b - 1 ∈ J.val := by
    dsimp only [m, sec8_rayModulusAcross]
    rw [Ideal.mem_comap, map_sub, map_one]
  have sign (b : 𝓞 k) (τ : {τ : InfinitePlace B // τ.IsReal}) :
      InfinitePlace.embedding_of_isReal (τ.property.comap f.toRingHom) b =
        InfinitePlace.embedding_of_isReal τ.property (e b) :=
    DFunLike.congr_fun (InfinitePlace.embedding_of_isReal_comap f.toRingHom τ.property) (b : k)
  constructor
  · rintro ⟨b, h, hs, he⟩
    exact ⟨e b, (span b).mp he, (mem b).mp h, fun τ hτ ↦
      lt_of_lt_of_eq (hs _ ((Set.Finite.mem_toFinset _).mpr ⟨τ, hτ, rfl⟩)) (sign b τ)⟩
  · rintro ⟨a, he, h, hs⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    refine ⟨b, (mem b).mpr h, fun t ht ↦ ?_, (span b).mpr he⟩
    obtain ⟨τ, hτ, rfl⟩ := (Set.Finite.mem_toFinset _).mp ht
    exact lt_of_lt_of_eq (hs τ hτ) (sign b τ).symm

-- Work over an abstract extension so the two scalar structures on the
-- transported field are distinguished even when the small copy reduces to B.
private theorem sec8_transportRayField (L : Type) [Field L] [NumberField L] [Algebra k L]
    [IsAbelianGalois k L] (hl : ∀ v : HeightOneSpectrum (𝓞 B), ¬ v.asIdeal ∣ J.val →
      let p := v.asIdeal.comap (RingOfIntegers.mapRingEquiv f)
      ((p.primesOver (𝓞 L)).ncard = Module.finrank k L ↔
        ∃ a : 𝓞 B, Ideal.span {a} = v.asIdeal ∧ a - 1 ∈ J.val ∧
          ∀ τ ∈ T, 0 < InfinitePlace.embedding_of_isReal τ.property a) ∧
      ∀ (P : Ideal (𝓞 L)) (_hp : P.IsPrime), P.LiesOver p → Algebra.IsUnramifiedAt (𝓞 k) P) :
    ∃ K : IntermediateField B Ω, IsSignedRayField J T K ∧
      ∀ v : HeightOneSpectrum (𝓞 B), ¬ v.asIdeal ∣ J.val →
        ∀ (P : Ideal (𝓞 K)) (_hp : P.IsPrime), P.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 B) P := by
  let : Algebra B L := ((algebraMap k L).comp f.symm.toRingHom).toAlgebra
  have hc (x : k) : algebraMap k L x = algebraMap B L (f x) :=
    congrArg (algebraMap k L) (f.symm_apply_apply x).symm
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed B
  let i := IsAlgClosed.lift (R := B) (S := L) (M := Ω)
  let d := i.equivFieldRange
  have : NumberField i.fieldRange := NumberField.of_ringEquiv L _ d.toRingEquiv
  have he (x : k) : d (algebraMap k L x) = algebraMap B i.fieldRange (f x) :=
    (congrArg d (hc x)).trans (d.commutes _)
  have : IsAbelianGalois B L := IsAbelianGalois.of_equiv_equiv f (RingEquiv.refl L)
    (RingHom.ext fun x ↦ (hc x).symm)
  refine ⟨i.fieldRange, ⟨inferInstance, IsAbelianGalois.of_equiv_equiv f d.toRingEquiv
    (RingHom.ext fun x ↦ (he x).symm), fun v hv ↦ ?_⟩, fun v hv P hP hPv ↦ ?_⟩
  · have hr : Module.finrank B L = Module.finrank B i.fieldRange :=
      Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl B) d.toRingEquiv
        (RingHom.ext fun x ↦ (d.commutes x).symm)
    rw [Ideal.ncard_primesOver_congr (RingOfIntegers.mapAlgEquiv d),
      ← hr, sec8_pullRay_split f hc]
    exact (hl v hv).1
  · let u := RingOfIntegers.mapRingEquiv f
    let r := RingOfIntegers.mapRingEquiv d.toRingEquiv
    have comm := RingEquiv.algebraMap_comp_mapRingEquiv f d.toRingEquiv he
    have ho : (P.comap r).LiesOver (v.asIdeal.comap u) := by
      rw [Ideal.liesOver_iff, hPv.over]
      ext a
      exact Iff.of_eq (congrArg (fun x ↦ x ∈ P) (RingHom.congr_fun comm a))
    exact (RingEquiv.isUnramifiedAt_iff_of_eq_comap (q := P) u r comm rfl).mp
      ((hl v hv).2 _ (hP.comap r) ho)

private theorem sec8_unramifiedRayAcross :
    ∃ K : IntermediateField B Ω, IsSignedRayField J T K ∧
      ∀ v : HeightOneSpectrum (𝓞 B), ¬ v.asIdeal ∣ J.val →
        ∀ (P : Ideal (𝓞 K)) (_hp : P.IsPrime), P.LiesOver v.asIdeal → Algebra.IsUnramifiedAt (𝓞 B) P := by
  have : Small.{0} B := Module.Finite.small ℚ B
  let k := Shrink.{0} B
  let f : k ≃+* B := Shrink.ringEquiv B
  have : NumberField k := NumberField.of_ringEquiv B _ f.symm
  exact sec8_transportRayField f J T (rayClassField (sec8_rayModulusAcross f J T)) (sec8_rayPrimeAcross f J T)

end UnramifiedRay

section Sec8Etale

/-- Test unramifiedness at the maximal ideals of the localized finite flat algebra.
Their contractions lie over p, and the unramified locus is open. -/
private theorem sec8_etaleAt {R A : Type*} [CommRing R] [IsDedekindDomain R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Module.Flat R A] (p : Ideal R) [p.IsPrime]
    (h : ∀ (q : Ideal A) [q.IsPrime], q.LiesOver p → Algebra.IsUnramifiedAt R q) :
    Algebra.Etale (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] A) := by
  let B := Localization.AtPrime p
  let C := B ⊗[R] A
  let : Algebra A C := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) C :=
    IsLocalization.tensorRight B _
  have hu : Algebra.FormallyUnramified B C := by
    refine Algebra.formallyUnramified_iff_forall.mpr fun P ↦ ?_
    obtain ⟨Q, hQ, hPQ⟩ := Ideal.exists_le_maximal P.asIdeal P.isPrime.ne_top
    have hm := Ideal.IsMaximal.under B Q
    have hp : (Q.under A).LiesOver p := by
      rw [Ideal.liesOver_iff, Ideal.under_under, ← Ideal.under_under (B := B),
        IsLocalRing.eq_maximalIdeal hm, IsLocalization.AtPrime.under_maximalIdeal B p]
    have := h _ hp
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid A p.primeCompl) (Localization.AtPrime Q) Q
    let e : Localization.AtPrime (Q.under A) ≃ₐ[R] Localization.AtPrime Q :=
      (IsLocalization.algEquiv (Q.under A).primeCompl _ _).restrictScalars R
    have : Algebra.FormallyUnramified R (Localization.AtPrime Q) := .of_equiv e
    have hq : Algebra.IsUnramifiedAt B Q := Algebra.FormallyUnramified.of_restrictScalars R _ _
    exact (PrimeSpectrum.le_iff_specializes P ⟨Q, hQ.isPrime⟩).mp hPQ |>.mem_open
      Algebra.isOpen_unramifiedLocus hq
  exact TauCeti.Algebra.Etale.of_formallyUnramified_of_flat_of_isNoetherianRing

variable {F H Ω : Type*} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
  {g : Ground F H} {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
  {ρ : Gal(Ω/H) →* SignedResidueClass I S}

/-- Each point field has étale ring of integers away from its level. -/
private theorem sec8_factorEtale (hρ : IsSignedRealization I S g ρ)
    [FiniteDimensional H (realizationField ρ)]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (hw : w.asIdeal.LiesOver v.asIdeal) (hv : ¬ v.asIdeal ∣ I.val) :
    Algebra.Etale (Localization.AtPrime w.asIdeal)
      (Localization.AtPrime w.asIdeal ⊗[𝓞 H] 𝓞 (realizationField ρ)) := by
  let : Algebra F Ω := ((algebraMap H Ω).comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H Ω := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic H Ω := IsAlgClosure.isAlgebraic
  have : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed H, Algebra.IsAlgebraic.trans F H Ω⟩
  obtain ⟨K, hK, hu⟩ := sec8_unramifiedRayAcross (Ω := Ω) I S
  rw [← hρ.restrictScalars_eq K hK] at hu
  have : NumberField (realizationField ρ) := NumberField.of_module_finite H _
  let : Algebra F (realizationField ρ) := ((algebraMap H _).comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H (realizationField ρ) := .of_algebraMap_eq fun _ ↦ rfl
  refine sec8_etaleAt w.asIdeal fun P hP hp ↦ ?_
  have : Algebra.IsUnramifiedAt (𝓞 F) P :=
    hu v hv P hP (Ideal.LiesOver.trans P w.asIdeal v.asIdeal)
  exact Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 F) P

/-- Transport the normalization of the generic algebra to the product of the rings
of integers, retaining the integral scalar structure. -/
private theorem sec8_genericData (hρ : IsSignedRealization I S g ρ) :
    Module.Finite H (SignedGenericAlgebra ρ) ∧ Algebra.Etale H (SignedGenericAlgebra ρ) ∧
    Module.Finite (𝓞 H) (integralClosure (𝓞 H) (SignedGenericAlgebra ρ)) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)),
      w.asIdeal.LiesOver v.asIdeal → ¬ v.asIdeal ∣ I.val →
      Algebra.Etale (Localization.AtPrime w.asIdeal)
        (Localization.AtPrime w.asIdeal ⊗[𝓞 H] integralClosure (𝓞 H) (SignedGenericAlgebra ρ)) := by
  classical
  let T := {J : (Ideal (𝓞 F))⁰ // I.val ≤ J.val}
  have : Finite (𝓞 F ⧸ I.val) := Ring.HasFiniteQuotients.finiteQuotient
    (nonZeroDivisors.ne_zero I.property)
  have : Finite T := by
    refine Finite.of_injective (fun j : T ↦ j.val.val.map (Ideal.Quotient.mk I.val)) ?_
    intro i j he
    exact Subtype.ext (Subtype.ext ((Ideal.comap_map_mk i.property).symm.trans
      ((congrArg (Ideal.comap (Ideal.Quotient.mk I.val)) he).trans (Ideal.comap_map_mk j.property))))
  let := Fintype.ofFinite T
  let E (j : T) := realizationField ((signedResidueReduction S I j.val j.property).comp ρ)
  have := signedOrbits_finite I S
  have (j : T) : Finite (SignedResidueClass j.val S) :=
    Finite.of_injective _ (orbitStratum_torsor I S j.val j.property).choose.injective
  have hf (j : T) : FiniteDimensional H (E j) := Module.finite_of_finrank_pos
    (by dsimp only [E]; rw [(hρ.reduction j.property).finrank_eq]; exact Nat.card_pos)
  have (j : T) : NumberField (E j) := NumberField.of_module_finite H _
  have (j : T) : Algebra.Etale H (E j) :=
    ⟨Algebra.FormallyEtale.of_isSeparable H _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let q : SignedGenericAlgebra ρ ≃ₐ[H] (∀ j, E j) := AlgEquiv.refl
  let qB : SignedGenericAlgebra ρ ≃ₐ[𝓞 H] (∀ j, E j) :=
    AlgEquiv.ofCommutes q.toRingEquiv fun b ↦ funext fun j ↦
      (IsScalarTower.algebraMap_apply (𝓞 H) H (E j) b).symm
  let d : integralClosure (𝓞 H) (SignedGenericAlgebra ρ) ≃ₐ[𝓞 H] ∀ j, 𝓞 (E j) :=
    (qB.mapIntegralClosure.trans (TauCeti.integralClosurePiAlgEquiv (𝓞 H) (fun j ↦ ↥(E j)))).trans
      (AlgEquiv.piCongrRight fun j ↦
        IsIntegralClosure.equiv (𝓞 H) (integralClosure (𝓞 H) (E j)) (E j) (𝓞 (E j)))
  refine ⟨inferInstanceAs (Module.Finite H (∀ j, E j)), inferInstanceAs (Algebra.Etale H (∀ j, E j)),
    Module.Finite.of_injective d.toLinearMap d.injective, fun v w hw hv ↦ ?_⟩
  let B := Localization.AtPrime w.asIdeal
  have (j : T) : Algebra.Etale B (B ⊗[𝓞 H] 𝓞 (E j)) :=
    sec8_factorEtale (hρ.reduction j.property) v w hw
      (fun h ↦ hv (dvd_trans h (Ideal.dvd_iff_le.mpr j.property)))
  exact Algebra.Etale.of_equiv ((Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) d).trans
    (Algebra.TensorProduct.piRight (𝓞 H) B B (fun j ↦ 𝓞 (E j)))).symm

end Sec8Etale

section Sec8PatchGeneric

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

/-- Clearing denominators first in the normalization and then in the patched order
identifies the generic fibre by the universal property of localization. -/
private theorem sec8_genericPatch
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    [Module.Finite H Q] :
    Nonempty ((H ⊗[𝓞 H] patchedOrder mark) ≃ₐ[H] Q) := by
  let X := patchedOrder mark
  have : Algebra.IsPushout (𝓞 H) H X Q := by
    rw [Algebra.isPushout_iff, ← isLocalizedModule_iff_isBaseChange (𝓞 H)⁰ H]
    refine ⟨fun t ↦ ?_, fun x ↦ ?_, fun {x y} h ↦ ⟨1, congrArg (fun z : X ↦ (1 : (𝓞 H)⁰) • z)
      (Subtype.ext h)⟩⟩
    · rw [← (Algebra.lsmul (𝓞 H) (A := H) (𝓞 H) Q).commutes]
      exact (IsLocalization.map_units H t).map _
    · obtain ⟨a, ha, hx⟩ := IsAlgebraic.iff_exists_smul_integral.mp
        ((IsFractionRing.isAlgebraic_iff (𝓞 H) H Q).mpr (IsAlgebraic.of_finite H x))
      obtain ⟨b, hb, hm⟩ := sec8_globalDenom mark _ hx
      refine ⟨(⟨_, hm⟩, ⟨b * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hb ha)⟩), ?_⟩
      exact mul_smul b a x
  exact ⟨Algebra.IsPushout.equiv (𝓞 H) H X Q⟩

/-- Choose a denominator congruent to one at w and divisible by the given denominator
at every prime of the level. -/
private theorem sec8_awayDenom
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : HeightOneSpectrum (𝓞 H))
    (hw : ¬ w.asIdeal ∣ (extendedLevel H I).val) (x : integralClosure (𝓞 H) Q) :
    ∃ a : 𝓞 H, a ∉ w.asIdeal ∧ a • x.val ∈ patchedOrder mark := by
  classical
  obtain ⟨d, hd, hdx⟩ := sec8_globalDenom mark _ x.property
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_forall_sub_mem_span_singleton (K := H)
    (mul_ne_zero ht0 hd) (Pi.single w 1)
  refine ⟨a, ?_, (mem_patchedOrder_iff mark _).mpr ⟨(x.property : IsIntegral (𝓞 H) x.val).smul a,
    fun u ↦ ?_⟩⟩
  · have h := ha w
    rw [Pi.single_eq_same] at h
    let V := w.adicCompletionIntegers H
    have hmem : algebraMap (𝓞 H) V t ∈ IsLocalRing.maximalIdeal V := by
      rw [← Ideal.mem_comap, ← Ideal.under_def, ← pow_one (IsLocalRing.maximalIdeal V),
        w.under_maximalIdeal_pow_adicCompletionIntegers, pow_one]
      exact ht
    have hle : Ideal.span {algebraMap (𝓞 H) V (t * d)} ≤ IsLocalRing.maximalIdeal V := by
      rw [Ideal.span_singleton_le_iff_mem, map_mul]
      exact Ideal.mul_mem_right _ _ hmem
    have hsub := hle h
    intro hbad
    have hm : algebraMap (𝓞 H) V a ∈ IsLocalRing.maximalIdeal V := by
      rw [← Ideal.mem_comap, ← Ideal.under_def, ← pow_one (IsLocalRing.maximalIdeal V),
        w.under_maximalIdeal_pow_adicCompletionIntegers, pow_one]
      exact hbad
    have hone := (IsLocalRing.maximalIdeal V).sub_mem hm hsub
    rw [sub_sub_cancel] at hone
    exact Ideal.one_notMem (IsLocalRing.maximalIdeal V) hone
  · have h := ha u.val
    have hne : u.val ≠ w := fun e ↦ hw (e ▸ u.property)
    rw [Pi.single_eq_of_ne hne, sub_zero, map_mul] at h
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
    let f : Q →ₐ[H] (Lp u) ⊗[H] Q := Algebra.TensorProduct.includeRight
    have hm : f (a • x.val) ∈ (sec8_markMap (mark u)).range := by
      dsimp only [f]
      rw [sec8_diag_smul, hb, mul_right_comm, mul_smul, ← sec8_diag_smul]
      exact Subalgebra.smul_mem _ (((mem_patchedOrder_iff mark _).mp hdx).2 u) _
    exact hm

private theorem sec8_awayPatch
    (mark : ∀ w : LevelPrime, ((Lp w) ⊗[Rp w] Rloc w) ≃ₐ[Lp w] ((Lp w) ⊗[H] Q))
    (w : HeightOneSpectrum (𝓞 H))
    (hw : ¬ w.asIdeal ∣ (extendedLevel H I).val) :
    let B := Localization.AtPrime w.asIdeal
    Nonempty ((B ⊗[𝓞 H] patchedOrder mark) ≃ₐ[B] (B ⊗[𝓞 H] integralClosure (𝓞 H) Q)) := by
  let B := Localization.AtPrime w.asIdeal
  have h : patchedOrder mark ≤ integralClosure (𝓞 H) Q :=
    fun x hx ↦ ((mem_patchedOrder_iff mark x).mp hx).1
  let i := Subalgebra.inclusion h
  let f := Algebra.TensorProduct.map (AlgHom.id B B) i
  refine ⟨AlgEquiv.ofBijective f ⟨Module.Flat.lTensor_preserves_injective_linearMap
    i.toLinearMap (Subalgebra.inclusion_injective h), fun y ↦ ?_⟩⟩
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => exact f.range.add_mem ha hb
  | tmul b x =>
    obtain ⟨a, ha, hx⟩ := sec8_awayDenom mark w hw x
    obtain ⟨c, hc⟩ := (IsLocalization.map_units B (⟨a, ha⟩ : w.asIdeal.primeCompl)).exists_right_inv
    have hi : i ⟨_, hx⟩ = a • x := rfl
    have hc' : algebraMap (𝓞 H) B a * c = 1 := hc
    refine ⟨(c * b) ⊗ₜ ⟨_, hx⟩, ?_⟩
    dsimp only [f]
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hi, ← TensorProduct.smul_tmul,
      Algebra.smul_def, ← mul_assoc, hc', one_mul]

end Sec8PatchGeneric

section Sec8LocalModel

variable {F : Type uF} {H : Type uH} [Field F] [NumberField F] [Field H] [NumberField H]
  [Algebra F H] {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
  {Ω : Type*} [Field Ω] [Algebra H Ω] [IsAlgClosure H Ω]
  {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}
  {ρ : Gal(Ω/H) →* SignedResidueClass I S}

private theorem sec8_splitExp (v : HeightOneSpectrum (𝓞 F))
    {m : ℕ+} {J : (Ideal (𝓞 F))⁰} (hi : I = primeIdeal v ^ (m : ℕ) * J)
    (hj : ¬ v.asIdeal ∣ J.val) : multiplicity v.asIdeal I.val = m := by
  have he : I.val = v.asIdeal ^ (m : ℕ) * J.val := congrArg Subtype.val hi
  rw [he]
  apply multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ v.ne_bot)]
  exact hj

private theorem sec8_levelDvd {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    w.asIdeal ∣ (extendedLevel H I).val ↔ v.asIdeal ∣ I.val := by
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, hw.over, extendedLevel_val, Ideal.map_le_iff_le_comap]

/-- A single marked order at w works for all presentations of the level at w.
The exponent is the multiplicity, and the division series is independent of the
choice of the completed ground data. -/
private theorem sec8_localModel (hρ : IsSignedRealization I S g ρ)
    (w : HeightOneSpectrum (𝓞 H)) (hw : w.asIdeal ∣ (extendedLevel H I).val) :
    let R := w.adicCompletionIntegers H
    let L := w.adicCompletion H
    ∃ (A : Type uH) (_ : CommRing A) (_ : Algebra R A), Module.Finite R A ∧ Module.Free R A ∧
      Nonempty ((L ⊗[R] A) ≃ₐ[L] (L ⊗[H] SignedGenericAlgebra ρ)) ∧
      ∀ (X : Type uH) [CommRing X] [Algebra (𝓞 H) X], ((R ⊗[𝓞 H] X) ≃ₐ[R] A) →
        ∀ (v : HeightOneSpectrum (𝓞 F)) (s : LocalGround g v w) (m : ℕ+) (J : (Ideal (𝓞 F))⁰),
          I = primeIdeal v ^ (m : ℕ) * J → ¬ v.asIdeal ∣ J.val →
          IsCompletedOrbitOrder I S M s m J X := by
  let v := w.under (𝓞 F)
  have h : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨m, J, hi, hj⟩ := exists_levelSplit I v ((sec8_levelDvd h).mp hw)
  obtain ⟨s⟩ := localGround_nonempty g h
  obtain ⟨U, _, _, l, β, α, ha⟩ := exists_isLocalSignedScheme M s m J S hj
  obtain ⟨hf, hfr⟩ := invariantLocalOrder_finite_free M s m J S ha
  refine ⟨invariantLocalOrder M s m α, inferInstance, inferInstance, hf, hfr,
    invariantLocalOrder_genericMarking M s m J S ha I hi hj hρ, ?_⟩
  intro X _ _ e v' s' m' J' hi' hj'
  have hv : v' = v := HeightOneSpectrum.ext s'.liesOver.over
  subst v'
  have hm : m' = m := Subtype.ext ((sec8_splitExp v hi' hj').symm.trans (sec8_splitExp v hi hj))
  subst m'
  have hJ : J' = J := mul_left_cancel (hi'.symm.trans hi)
  subst J'
  apply (isCompletedOrbitOrder_iff M s' m J S I X).mpr
  let j := (invariantLocalOrder M s m α).val.comp e.toAlgHom
  refine ⟨hi, hj, U, inferInstance, inferInstance, l, β, α, ha, j,
    Subtype.val_injective.comp e.injective, fun y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro hy
    exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

end Sec8LocalModel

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
  classical
  obtain ⟨hf, het, hN, haway⟩ := sec8_genericData hρ
  let T := {w : HeightOneSpectrum (𝓞 H) // w.asIdeal ∣ (extendedLevel H I).val}
  choose A iA aA fin free mark localSpec using fun w : T ↦ sec8_localModel M hρ w.val w.property
  let μ := fun w : T ↦ Classical.choice (mark w)
  let X := patchedOrder μ
  have h : X ≤ integralClosure (𝓞 H) (SignedGenericAlgebra ρ) :=
    fun x hx ↦ ((mem_patchedOrder_iff μ x).mp hx).1
  have : Module.Finite (𝓞 H) X := Module.Finite.of_injective
    (Subalgebra.inclusion h).toLinearMap (Subalgebra.inclusion_injective h)
  have : Module.IsTorsionFree (𝓞 H) (SignedGenericAlgebra ρ) :=
    .trans_faithfulSMul (𝓞 H) H _
  have : Module.Flat (𝓞 H) X := inferInstanceAs (Module.Flat (𝓞 H) X.toSubmodule)
  have : Small.{uH} X := Module.Finite.small (𝓞 H) X
  let Y := Shrink.{uH} X
  let d : Y ≃ₐ[𝓞 H] X := Shrink.algEquiv _ _
  let bc (B : Type uH) [CommRing B] [Algebra (𝓞 H) B] :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) d
  obtain ⟨e⟩ := sec8_genericPatch μ
  refine ⟨Y, inferInstance, inferInstance, Module.Finite.of_injective d.toLinearMap d.injective,
    Module.Flat.of_linearEquiv d.toLinearEquiv, ⟨(bc H).trans e⟩, ?_, ?_⟩
  · intro v w hw hv
    have := haway v w hw hv
    obtain ⟨e'⟩ := sec8_awayPatch μ w (mt (sec8_levelDvd hw).mp hv)
    exact Algebra.Etale.of_equiv ((bc (Localization.AtPrime w.asIdeal)).trans e').symm
  · intro v w s m J hi hj
    have hd : v.asIdeal ∣ I.val := by
      rw [hi]
      exact dvd_mul_of_dvd_left (dvd_pow_self v.asIdeal m.ne_zero) J.val
    let t : T := ⟨w, (sec8_levelDvd s.liesOver).mpr hd⟩
    obtain ⟨e', -⟩ := patchedOrder_completion μ t
    let : Algebra (w.adicCompletionIntegers H) (A t) := aA t
    exact localSpec t Y ((bc (w.adicCompletionIntegers H)).trans e') v s m J hi hj

end GlobalScheme

section Witnesses

local notation "RealPlaces" => ({τ : InfinitePlace ℚ // τ.IsReal})
local notation "AllReal" => (Set.univ : Set RealPlaces)

section Sec8UnitAction

open TauCeti
variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)} (s : LocalGround g v w)
local notation "R" => w.adicCompletionIntegers H
local notation "O" => v.adicCompletionIntegers F
local notation "D" => PowerSeries R ⧸ M.divisionIdeal s 1

/-- On division coordinates the scalar series preserve the torsion ideal. Composition
reverses the scalars, which commute. -/
private theorem sec8_divisionAction :
    ∃ δ : (𝓞 F)ˣ →* (D ≃ₐ[R] D), ∀ e (f : PowerSeries R),
      δ e (Ideal.Quotient.mk (M.divisionIdeal s 1) f) =
        Ideal.Quotient.mk (M.divisionIdeal s 1)
          (f.subst ((M.action.act (e : 𝓞 F)).toPowerSeries.map (algebraMap (𝓞 H) R))) := by
  let := s.intMap.toAlgebra
  obtain ⟨ρ, hρ, -, hspan⟩ := M.divisionIdeal_eq_torsion s 1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (↥O)
  let t (e : (𝓞 F)ˣ) := ρ.act (algebraMap (𝓞 F) O e.val)
  let J := M.divisionIdeal s 1
  have hle (e : (𝓞 F)ˣ) : J ≤ J.comap (PowerSeries.substAlgHom (t e).hasSubst) := by
    dsimp only [J]
    rw [hspan π hπ, Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton, PowerSeries.coe_substAlgHom]
    dsimp only [t]
    rw [← ρ.act_mul_toPowerSeries]
    exact ρ.act_dvd_act_of_dvd (Dvd.intro _ rfl)
  let f (e : (𝓞 F)ˣ) : D →ₐ[R] D :=
    Ideal.quotientMapₐ (I := J) (R₁ := ↥R) J (PowerSeries.substAlgHom (t e).hasSubst) (hle e)
  have hf (e : (𝓞 F)ˣ) (x : PowerSeries R) : f e (Ideal.Quotient.mk J x) =
      Ideal.Quotient.mk J (x.subst (t e).toPowerSeries) := by
    exact congrArg (Ideal.Quotient.mk J) (congrFun (PowerSeries.coe_substAlgHom (t e).hasSubst) x)
  have h1 : f 1 = AlgHom.id R D := by
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hf]
    simp only [t, Units.val_one, map_one, ρ.act_one, FormalGroupHom.id_toPowerSeries,
      PowerSeries.X_subst, AlgHom.id_apply, J]
  have hm (e d : (𝓞 F)ˣ) : f (e * d) = (f e).comp (f d) := by
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AlgHom.comp_apply, hf, hf, hf, PowerSeries.subst_comp_subst_apply (t d).hasSubst
      (t e).hasSubst]
    simp only [t, Units.val_mul, map_mul, ← ρ.act_mul_toPowerSeries, mul_comm]
  let δ (e : (𝓞 F)ˣ) := AlgEquiv.ofAlgHom (f e) (f e⁻¹)
    (by rw [← hm, mul_inv_cancel, h1]) (by rw [← hm, inv_mul_cancel, h1])
  let δ' : (𝓞 F)ˣ →* (D ≃ₐ[R] D) :=
    { toFun := δ
      map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun h1 x
      map_mul' := fun e d ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun (hm e d) x }
  refine ⟨δ', fun e x ↦ ?_⟩
  rw [← hρ]
  exact hf e x

end Sec8UnitAction

section Sec8SplitSigns

/-- A point of a finite disjoint union selects exactly one coordinate. -/
private theorem sec8_evalEquiv (R K X : Type*) [CommRing R] [Field K] [Algebra R K] [Finite X] :
    ∃ l : ((X → R) →ₐ[R] K) ≃ X, ∀ (P : (X → R) →ₐ[R] K) (b : X → R), P b = algebraMap R K (b (l P)) := by
  classical
  let := Fintype.ofFinite X
  let j := fun i : X ↦ (Algebra.ofId R K).comp (Pi.evalAlgHom R (fun _ ↦ R) i)
  have hj (i : X) (b : X → R) : j i b = algebraMap R K (b i) := rfl
  have hinj : Function.Injective j := by
    intro i k h
    by_contra hik
    have h' := DFunLike.congr_fun h (Pi.single i 1)
    rw [hj, hj, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hik), map_one, map_zero] at h'
    exact one_ne_zero h'
  have hsurj : Function.Surjective j := by
    intro P
    have hsum : ∑ i : X, (Pi.single i 1 : X → R) = 1 := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · exact Pi.single_eq_same _ _
      · exact fun i _ hi ↦ Pi.single_eq_of_ne (Ne.symm hi) _
      · exact fun h ↦ (h (Finset.mem_univ k)).elim
    obtain ⟨i, hi⟩ : ∃ i, P (Pi.single i 1) ≠ 0 := by
      by_contra! h
      have h1 := congrArg P hsum
      rw [map_sum, Finset.sum_eq_zero (fun i _ ↦ h i), map_one] at h1
      exact zero_ne_one h1
    refine ⟨i, AlgHom.ext fun b ↦ mul_right_cancel₀ hi ?_⟩
    rw [hj, ← P.commutes, ← map_mul, ← map_mul]
    apply congrArg P
    funext k
    by_cases hk : k = i
    · subst k
      rfl
    · simp only [Pi.mul_apply, Pi.single_eq_of_ne hk, mul_zero]
  let e := Equiv.ofBijective j ⟨hinj, hsurj⟩
  refine ⟨e.symm, fun P b ↦ ?_⟩
  exact (DFunLike.congr_fun (e.apply_symm_apply P) b).symm

private def sec8_translate (R X : Type*) [CommRing R] [CommGroup X] :
    X →* ((X → R) ≃ₐ[R] (X → R)) where
  toFun x := AlgEquiv.piCongrLeft' R (fun _ ↦ R) (Equiv.mulLeft x).symm
  map_one' := AlgEquiv.ext fun f ↦ funext fun i ↦ congrArg f (one_mul i)
  map_mul' x y := AlgEquiv.ext fun f ↦ funext fun i ↦
    congrArg f ((congrArg (· * i) (mul_comm x y)).trans (mul_assoc y x i))

private theorem sec8_translate_apply {R X : Type*} [CommRing R] [CommGroup X] (x i : X) (f : X → R) :
    sec8_translate R X x f i = f (x * i) := rfl

private def sec8_tensorAction {R D U G : Type*} [CommRing R] [CommRing D] [CommRing U]
    [Algebra R D] [Algebra R U] [Group G] (δ : G →* (D ≃ₐ[R] D)) (β : G →* (U ≃ₐ[R] U)) :
    G →* ((D ⊗[R] U) ≃ₐ[R] (D ⊗[R] U)) where
  toFun e := Algebra.TensorProduct.congr (δ e) (β e)
  map_one' := by rw [map_one, map_one]; exact Algebra.TensorProduct.congr_refl
  map_mul' e d := by
    rw [map_mul, map_mul]
    exact Algebra.TensorProduct.congr_trans (δ d) (δ e) (β d) (β e)

private theorem sec8_tensorAction_tmul {R D U G : Type*} [CommRing R] [CommRing D] [CommRing U]
    [Algebra R D] [Algebra R U] [Group G] (δ : G →* (D ≃ₐ[R] D)) (β : G →* (U ≃ₐ[R] U))
    (e : G) (d : D) (b : U) :
    sec8_tensorAction δ β e (d ⊗ₜ b) = δ e d ⊗ₜ β e b :=
  Algebra.TensorProduct.map_tmul _ _ _ _

end Sec8SplitSigns

section Sec8Labels

/-- Frobenius fixes the coordinate labels, and translations permute them by multiplication. -/
private theorem sec8_labelSigns (R K X : Type*) [CommRing R] [Field K] [Algebra R K]
    [CommGroup X] [Finite X] :
    ∃ l : ((X → R) →ₐ[R] K) ≃ X,
      (∀ (P Q : (X → R) →ₐ[R] K) (n : ℕ), (∀ b, Q b = P b ^ n) → l Q = l P) ∧
      ∀ (P : (X → R) →ₐ[R] K) (x : X),
        l (P.comp (sec8_translate R X x).toAlgHom) = x * l P := by
  classical
  obtain ⟨l, hl⟩ := sec8_evalEquiv R K X
  refine ⟨l, fun P Q n h ↦ ?_, fun P x ↦ ?_⟩
  · by_contra hne
    have h' := h (Pi.single (l P) 1)
    rw [hl, hl, Pi.single_eq_same, Pi.single_eq_of_ne hne, map_one, map_zero, one_pow] at h'
    exact zero_ne_one h'
  · apply l.symm.injective
    rw [Equiv.symm_apply_apply]
    apply AlgHom.ext
    intro b
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hl, sec8_translate_apply, hl,
      Equiv.apply_symm_apply]

end Sec8Labels

section Sec8Nontrivial

/-- The indicator of the identity sign is moved by any nonidentity translation. -/
private theorem sec8_movedIndicator {R D G X : Type*} [CommRing R] [Nontrivial R] [CommRing D]
    [Algebra R D] [Module.Free R D] [Nontrivial D] [Group G] [CommGroup X] [Finite X]
    (δ : G →* (D ≃ₐ[R] D)) (χ : G →* X) (e : G) (he : χ e ≠ 1) :
    ∃ b, sec8_tensorAction δ ((sec8_translate R X).comp χ) e b ≠ b := by
  classical
  let b : X → R := Pi.single 1 1
  refine ⟨1 ⊗ₜ b, fun h ↦ ?_⟩
  rw [sec8_tensorAction_tmul, map_one, MonoidHom.comp_apply] at h
  have h' : sec8_translate R X (χ e) b = b :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective R D) h
  have hh := congrFun h' 1
  simp only [sec8_translate_apply, mul_one, b, Pi.single_eq_of_ne he, Pi.single_eq_same] at hh
  exact zero_ne_one hh

private theorem sec8_negative : unitSignHom AllReal (-1) ≠ 1 := by
  let τ : AllReal := ⟨⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩, Set.mem_univ _⟩
  intro h
  have hn : (unitSignHom AllReal (-1)) τ = -1 := by
    apply Units.ext
    simp [unitSignHom, modulusSigns]
  rw [h, Pi.one_apply] at hn
  exact (by decide : (1 : SignTypeˣ) ≠ -1) hn

private theorem sec8_positiveNorm {v : HeightOneSpectrum (𝓞 ℚ)}
    (z : ℚˣ) (hz : (z : ℚ) = (v.asIdeal.absNorm : ℚ)) :
    modulusSigns AllReal z = 1 := by
  funext τ
  rw [Pi.one_apply, ← Units.val_eq_one]
  have hp : 0 < InfinitePlace.embedding_of_isReal τ.val.property (z : ℚ) := by
    rw [hz, map_natCast]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v)))
  exact sign_pos hp

end Sec8Nontrivial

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
  obtain ⟨g, c, hpi, hnorm, -⟩ := rationalExample
  obtain ⟨M⟩ := globalRelativeFormalModule c
  obtain ⟨v, hv⟩ := sec8_ratPrime 3 Nat.prime_three
  rw [Nat.cast_ofNat] at hv
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  obtain ⟨s⟩ := localGround_nonempty g hw
  let R : Type := v.adicCompletionIntegers ℚ
  let D := PowerSeries R ⧸ M.divisionIdeal s 1
  let K := AlgebraicClosure (IsLocalRing.ResidueField R)
  let X := AllReal → SignTypeˣ
  let Z := 𝓞 ℚ ⧸ (1 : (Ideal (𝓞 ℚ))⁰).val
  have : Subsingleton Z := Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  obtain ⟨l, hl, htr⟩ := sec8_labelSigns R K X
  let label : ((X → R) →ₐ[R] K) ≃ Z × X :=
    ⟨fun P ↦ (0, l P), fun x ↦ l.symm x.2, l.symm_apply_apply,
      fun x ↦ Prod.ext (Subsingleton.elim _ _) (l.apply_symm_apply _)⟩
  let β := (sec8_translate R X).comp (unitSignHom AllReal)
  obtain ⟨δ, hδ⟩ := sec8_divisionAction M s
  let α := sec8_tensorAction δ β
  refine ⟨g, c, M, v, v, s, X → R, inferInstance, inferInstance, label, β, α, hv,
    ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩, ?_⟩
  · intro P Q h ξ hξ z hz
    have halg (a : 𝓞 ℚ) :
        @algebraMap (𝓞 ℚ) (𝓞 ℚ) _ _ (NumberField.inst_ringOfIntegersAlgebra ℚ ℚ) a = a :=
      RingOfIntegers.coe_injective (K := ℚ) rfl
    rw [halg, hnorm, hpi] at hξ
    have hz' : (z : ℚ) = (v.asIdeal.absNorm : ℚ) := by
      rw [hz, hξ]
      exact map_natCast (algebraMap (𝓞 ℚ) ℚ) _
    rw [sec8_positiveNorm (v := v) z hz', one_mul]
    exact Prod.ext (Subsingleton.elim _ _) (hl P Q _ h)
  · intro e P
    exact Prod.ext (Subsingleton.elim _ _) (htr P (unitSignHom AllReal e))
  · intro e f b
    exact (sec8_tensorAction_tmul δ β e _ b).trans (congrArg (· ⊗ₜ[R] β e b) (hδ e f))
  · obtain ⟨B⟩ := M.divisionAlgebra_basis s 1
    have : Module.Free R D := Module.Free.of_basis B
    have hn := pow_ne_zero ((1 : ℕ+) : ℕ) (Ideal.absNorm_ne_zero_of_nonZeroDivisors (primeIdeal v))
    have : Nontrivial D := ⟨_, 0, B.ne_zero ⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨b, hb⟩ := sec8_movedIndicator δ (unitSignHom AllReal) (-1) sec8_negative
    intro ht
    have hmem : b ∈ invariantLocalOrder M s 1 α := by rw [ht]; exact Algebra.mem_top
    exact hb ((mem_invariantLocalOrder_iff M s 1 α b).mp hmem (-1))

end Witnesses

end Masullo.ADIII
