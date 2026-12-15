module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Cochains
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageReduction_Imports

/-! Proposition I.1.7.2.1, p. 50. Reduction of evaluation at one finite stage.

We recover the quotient formula for specialization from its values on polynomials
and on the parameter. An endomorphism of the classical completion fixing the
polynomials fixes the envelope by factorial cancellation. It then fixes the
completion by reduction modulo every positive integer and separation.

The normalization inclusion remains a quasi-isomorphism after reduction by the
short exact sequences for multiplication by h. This compares the specified
descent map with evaluation on the alternating integral cochains. -/

noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open Crystalline PrimePowerEnvelope
open scoped Pointwise
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

section Separation

private theorem exists_integer_mem {B : Type} [CommRing B] [Algebra.FiniteType ℤ B]
    (m : Ideal B) [m.IsMaximal] : ∃ p : ℕ, 0 < p ∧ (p : B) ∈ m := by
  have : IsJacobsonRing ℤ := by
    refine isJacobsonRing_iff_prime_eq.mpr fun I hI => ?_
    by_cases h : I = ⊥
    · rw [h, Ideal.jacobson_bot]
      refine eq_bot_iff.mpr fun a ha => ?_
      rw [Ring.mem_jacobson_iff] at ha
      have h₁ := Int.isUnit_iff.mp (ha 1)
      have h₂ := Int.isUnit_iff.mp (ha 2)
      rw [Ideal.mem_bot]
      omega
    · have := hI.isMaximal h
      exact Ideal.jacobson_eq_self_of_isMaximal
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType ℤ (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ m)
  obtain ⟨p, hp⟩ := CharP.exists (B ⧸ m)
  refine ⟨p, Nat.pos_of_ne_zero ?_, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · rintro rfl
    have := CharP.charP_to_charZero (B ⧸ m)
    exact Int.not_isField (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ m)).injective_int
      (Field.toIsField (B ⧸ m)))
  · rw [map_natCast, CharP.cast_eq_zero (B ⧸ m) p]

-- Apply Krull intersection at a maximal ideal containing the annihilator of x.
private theorem eq_zero_of_divisible {B : Type} [CommRing B] [Algebra.FiniteType ℤ B]
    (x : B) (hx : ∀ k : ℕ, 0 < k → (k : B) ∣ x) : x = 0 := by
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  by_contra h
  let I := LinearMap.ker (LinearMap.mulRight B x)
  have hi : I ≠ ⊤ := fun he => h (by
    have : 1 * x = 0 := LinearMap.mem_ker.mp (show (1 : B) ∈ I from he.symm ▸ Submodule.mem_top)
    exact (one_mul x).symm.trans this)
  obtain ⟨m, hm, him⟩ := Ideal.exists_le_maximal I hi
  obtain ⟨p, hp, hpm⟩ := exists_integer_mem m
  have hx' : x ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule B B) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨y, hy⟩ := hx (p ^ i) (pow_pos hp i)
    rw [hy, Nat.cast_pow]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hpm i) Submodule.mem_top
  obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp hx'
  have hI : 1 - r.val ∈ I := by
    change (1 - r.val) * x = 0
    rw [sub_mul, one_mul, ← smul_eq_mul, hr, sub_self]
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr ((sub_add_cancel 1 r.val) ▸
    m.add_mem (him hI) r.property))

end Separation

section Envelopes

variable {B : Type} [CommRing B] [Algebra.FiniteType ℤ B] {K : Ideal B}
  {hK : (botDPRing B).ideal.map (RingHom.id B) ≤ K}
  (D : DividedPowerEnvelope (botDPRing B) (RingHom.id B) K hK)

-- Modulo J^[n] only the divided powers of order < n of a finite set of
-- equations are needed. This argument concerns the unweighted quotient.
private theorem truncated_finiteType (n : ℕ) :
    Algebra.FiniteType ℤ (D.object ⧸ D.object.dividedPowers.pdFiltration n) := by
  have := Algebra.FiniteType.isNoetherianRing ℤ B
  obtain ⟨m, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian K)
  let q := Ideal.Quotient.mk (D.object.dividedPowers.pdFiltration n)
  let := (q.comp D.algebraMap.toRingHom).toAlgebra
  let a (i : Fin m) := D.algebraMap.toRingHom (x i)
  let g (u : Fin m × Fin n) := q (D.object.dividedPowers.dpow u.2 (a u.1))
  let T := Algebra.adjoin B (Set.range g)
  refine Algebra.FiniteType.trans («S» := B) inferInstance
    ⟨Subalgebra.fg_def.mpr ⟨Set.range g, Set.finite_range _, top_unique ?_⟩⟩
  intro z _
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine envelope_generated (botDPRing B) D x ((bot_sup_eq _).trans hx).symm
    (T.toSubring.comap q) (fun c => T.algebraMap_mem c) ?_ b
  intro i k
  change q (D.object.dividedPowers.dpow k (a i)) ∈ T
  by_cases h : k < n
  · exact Algebra.subset_adjoin (Set.mem_range_self (f := g) (i, ⟨k,h⟩))
  · have hi : a i ∈ D.object.ideal := D.algebraMap.ideal_comp
      (Ideal.mem_map_of_mem _ (show x i ∈ K from hx ▸ Ideal.subset_span (Set.mem_range_self i)))
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr
      (D.object.dividedPowers.dpow_mem_pdFiltration_of_le (le_of_not_gt h) hi)
    exact hz.symm ▸ T.zero_mem

local notation "F" => pdSystem D.object.dividedPowers

private theorem limit_regular
    (hr : ∀ k : ℕ, 0 < k → Function.Injective (fun z : D.object => (k : D.object) * z))
    (k : ℕ) (hk : 0 < k) : Function.Injective (fun z : (F).limit => (k : (F).limit) * z) := by
  rw [← map_natCast (F).of]
  exact (F).regular _ (hr k hk) (System.factorial_shrinks _ k hk)

-- Divide by n! first. The quotient is still divisible by all integers, hence
-- vanishes modulo J^[n]. Multiplying back gives zero modulo n! J^[n].
private theorem limit_divisible_zero
    (hr : ∀ k : ℕ, 0 < k → Function.Injective (fun z : D.object => (k : D.object) * z))
    (z : (F).limit) (hz : ∀ k : ℕ, 0 < k → (k : (F).limit) ∣ z) : z = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨w, hw⟩ := hz n.factorial (Nat.factorial_pos _)
  have hle : (F).level n ≤ D.object.dividedPowers.pdFiltration n := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
    exact Ideal.mul_mem_left _ _ hb
  let f : (F).limit →+* D.object ⧸ D.object.dividedPowers.pdFiltration n :=
    (Ideal.Quotient.factor hle).comp
      (TauCeti.ringTowerLimit.π (A := fun k => D.object ⧸ (F).level k) (F).step n)
  have hft : Algebra.FiniteType ℤ (D.object ⧸ D.object.dividedPowers.pdFiltration n) :=
    truncated_finiteType D n
  have hf : f w = 0 := by
    refine @eq_zero_of_divisible _ _ hft (f w) ?_
    intro k hk
    obtain ⟨y, hy⟩ := hz (n.factorial * k) (Nat.mul_pos (Nat.factorial_pos _) hk)
    rw [Nat.cast_mul, mul_assoc, hw] at hy
    have he := limit_regular D hr _ (Nat.factorial_pos n) hy
    exact ⟨f y, by rw [he, map_mul, map_natCast]⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (w.val n)
  rw [show f w = Ideal.Quotient.factor hle (w.val n) from congrArg (Ideal.Quotient.factor hle)
    (TauCeti.ringTowerLimit.π_apply (A := fun k => D.object ⧸ (F).level k) (F).step n w)] at hf
  rw [← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hf
  rw [hw, ← map_natCast (F).of]
  change Ideal.Quotient.mk ((F).level n) (n.factorial : D.object) * w.val n = 0
  rw [← hb, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Submodule.smul_mem_pointwise_smul _ _ _ hf

private theorem fixes_envelope
    (hr : ∀ k : ℕ, 0 < k → Function.Injective (fun z : D.object => (k : D.object) * z))
    (g : (F).limit →+* (F).limit)
    (hg : ∀ b : B, g ((F).of (D.algebraMap.toRingHom b)) = (F).of (D.algebraMap.toRingHom b))
    (a : D.object) : g ((F).of a) = (F).of a := by
  let x : K → B := fun i => i.val
  have hx : K = (botDPRing B).ideal ⊔ Ideal.span (Set.range x) := by
    change K = (⊥ : Ideal B) ⊔ Ideal.span (Set.range x)
    rw [bot_sup_eq, show Set.range x = (K : Set B) from Subtype.range_coe, Ideal.span_eq]
  refine envelope_generated (botDPRing B) D x hx ((g.comp (F).of).eqLocus (F).of) hg ?_ a
  intro i n
  let u := D.algebraMap.toRingHom (x i)
  have hu : u ∈ D.object.ideal := D.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ i.property)
  change g ((F).of (D.object.dividedPowers.dpow n u)) = (F).of (D.object.dividedPowers.dpow n u)
  apply limit_regular D hr n.factorial (Nat.factorial_pos n)
  have he : (n.factorial : (F).limit) * (F).of (D.object.dividedPowers.dpow n u) =
      (F).of u ^ n := by
    rw [← map_natCast (F).of, ← map_mul, D.object.dividedPowers.factorial_mul_dpow_eq_pow hu,
      map_pow]
  have hm := congrArg g he
  rw [map_mul, map_natCast, map_pow, show g ((F).of u) = (F).of u from hg (x i)] at hm
  exact hm.trans he.symm

private theorem fixes_completion
    (hr : ∀ k : ℕ, 0 < k → Function.Injective (fun z : D.object => (k : D.object) * z))
    (g : (F).limit →+* (F).limit)
    (hg : ∀ b : B, g ((F).of (D.algebraMap.toRingHom b)) = (F).of (D.algebraMap.toRingHom b))
    (z : (F).limit) : g z = z := by
  apply sub_eq_zero.mp
  apply limit_divisible_zero D hr
  intro k hk
  let q := Ideal.Quotient.mk (Ideal.span {(F).of (k : D.object)})
  obtain ⟨x, hx⟩ := (F).reduce_surjective _ (hr k hk) (System.factorial_shrinks _ k hk) (q z)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [System.reduce, Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    map_natCast] at hx
  obtain ⟨y, hy⟩ := hx
  have he : g ((F).of b) - g z = (k : (F).limit) * g y := by
    rw [← map_sub, hy, map_mul, map_natCast]
  refine ⟨y - g y, ?_⟩
  rw [mul_sub, ← hy, ← he, fixes_envelope D hr g hg, sub_sub_sub_cancel_left]

end Envelopes

section Specialization

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private theorem classical_regular (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun z : U.C => (k : U.C) * z) := by
  obtain ⟨ι, hi, _⟩ := local_integral_fiber_embedding U.toPresentation poly
  intro x y he
  apply hi
  apply smul_right_injective _ (Nat.cast_ne_zero.mpr hk.ne' : (k : ℚ) ≠ 0)
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, map_mul, map_natCast] using
    congrArg ι he

/-- Paper: Theorem I.1.4.2.1, p. 39. In the Taylor model, the projection in the evaluation map is
the canonical quotient followed by the special fibre equivalence. -/
public theorem specialize_eq_specialFiberEquiv (x : coefficient U) :
    let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
    letI := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
    let Y := OrderRing.localD U.toPresentation poly
    specialize U x = Y.specialFiberEquiv (Ideal.Quotient.mk _ x) := by
  intro F
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  intro Y
  let E := Y.specialFiberEquiv.toRingEquiv
  let I := Ideal.span {parameter Y.HLimit}
  have hi : I ≤ RingHom.ker (specialize U) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (specialize_parameter U))
  let g : F.limit →+* F.limit :=
    (Ideal.Quotient.lift I (specialize U) (fun _ ha => hi ha)).comp E.symm.toRingHom
  have hg (z : coefficient U) : g (E (Ideal.Quotient.mk I z)) = specialize U z := by
    exact congrArg (Ideal.Quotient.lift I (specialize U) (fun _ ha => hi ha))
      (E.symm_apply_apply (Ideal.Quotient.mk I z))
  rw [← hg]
  let Q := trunc (CommAlgCat.of P[e] P[e]) 1
  have : Algebra.FiniteType ℤ P[e] := Algebra.FiniteType.trans («S» := S) inferInstance inferInstance
  have : Algebra.FiniteType ℤ Q :=
    Algebra.FiniteType.trans («S» := P[e]) inferInstance
      (inferInstanceAs (Algebra.FiniteType P[e] (P[e] ⧸ level (algebraMap S P[e] h) 1)))
  refine fixes_completion (B := Q) U.specialEnvelope (classical_regular U) g ?_ _
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := level (algebraMap S P[e] h) 1) b
  have he : E (Ideal.Quotient.mk I (U.polynomial p)) = F.of (algebraMap P[e] U.C p) :=
    Y.specialFiberEquiv.commutes p
  exact (congrArg g he.symm).trans ((hg _).trans (specialize_polynomial U p))

private theorem completed_parameter :
    algebraMap Sh (coefficient U) (algebraMap S Sh h) =
      parameter (OrderRing.localD U.toPresentation poly).HLimit := by
  let Y := OrderRing.localD U.toPresentation poly
  let B := U.toAmbient.Bf U.J
  let f := ((algebraMap P[e] B).comp (algebraMap S P[e])).toIntAlgHom
  have hf : Ideal.span {h} ≤ (Ideal.span {parameter B}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _))
  exact congrArg Y.HSystem.of ((AdicCompletion.mapₐ_of f hf h).trans
    ((toCompletion B).commutes (algebraMap S P[e] h)))

/-- Paper: Theorem I.1.4.2.1, p. 39. In the Taylor model, the specialization used in evaluation
is onto, and its kernel consists of multiples of the completed parameter. -/
public theorem specialize_exact :
    Function.Surjective (specialize U) ∧ ∀ x : coefficient U, specialize U x = 0 ↔
      ∃ y : coefficient U, (algebraMap S Sh h) • y = x := by
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  let Y := OrderRing.localD U.toPresentation poly
  constructor
  · intro z
    obtain ⟨b, hb⟩ := Y.specialFiberEquiv.surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨x, (specialize_eq_specialFiberEquiv U x).trans hb⟩
  · intro x
    rw [specialize_eq_specialFiberEquiv U x]
    refine (map_eq_zero_iff Y.specialFiberEquiv Y.specialFiberEquiv.injective).trans ?_
    erw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun y =>
      have he : (algebraMap S Sh h) • (show coefficient U from y) = parameter Y.HLimit * y :=
        (Algebra.smul_def _ _).trans
          (congrArg (fun z : coefficient U => z * (show coefficient U from y)) (completed_parameter U))
      eq_comm.trans (iff_of_eq (congrArg (fun z : coefficient U => z = x) he.symm))

end Specialization

open CategoryTheory AlgebraicTopology Descent HomologicalComplex
open scoped Simplicial TensorProduct
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "t₀" => algebraMap S Sh h
local notation "Ext" => ModuleCat.extendScalars completedBaseAug
local notation "Ints" => ModuleCat.restrictScalars (algebraMap ℤ Sh)
local notation "baseChange" => Functor.mapHomologicalComplex (Ext) (ComplexShape.up ℕ)
local notation "overZ" => Functor.mapHomologicalComplex (Ints) (ComplexShape.up ℕ)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat ℤ)
local notation "AltSh" => alternatingCofaceMapComplex (ModuleCat Sh)
local notation "modules" => forget₂ (CommAlgCat Sh) (AlgCat Sh) ⋙
  forget₂ (AlgCat Sh) (ModuleCat Sh)
local notation "adj" => ModuleCat.extendRestrictScalarsAdj completedBaseAug

section Reduction

private theorem unit_exact (M : ModuleCat.{0} Sh) :
    Function.Surjective ((adj).unit.app M) ∧ ∀ x, (adj).unit.app M x = 0 ↔ ∃ y : M, t₀ • y = x := by
  let := completedBaseAug.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId Sh ℤ) specialFibre_quotient.1
  let v := e.symm.toLinearEquiv.rTensor M ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul M _
  have hv (x : M) : v (1 ⊗ₜ[Sh] x) = Submodule.Quotient.mk x := by
    change TensorProduct.quotTensorEquivQuotSMul M _ (e.symm.toLinearEquiv.rTensor M (1 ⊗ₜ[Sh] x)) = _
    rw [LinearEquiv.rTensor_tmul, AlgEquiv.toLinearEquiv_apply, map_one,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  constructor
  · exact TensorProduct.mk_surjective Sh M ℤ specialFibre_quotient.1
  · intro x
    change (1 : ℤ) ⊗ₜ[Sh] x = 0 ↔ _
    rw [← v.injective.eq_iff, hv, map_zero, Submodule.Quotient.mk_eq_zero]
    change x ∈ RingHom.ker completedBaseAug • (⊤ : Submodule Sh M) ↔ _
    rw [specialFibre_quotient.2, Submodule.ideal_span_singleton_smul]
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

private def reductionSequence (K : CochainComplex (ModuleCat.{0} Sh) ℕ) :=
  ShortComplex.mk ((parameterAction.mapHomologicalComplex (.up ℕ)).app K)
    ((reductionProjection.mapHomologicalComplex (.up ℕ)).app K)
    (by ext n : 1; exact parameter_reduction_zero _)

private theorem reductionSequence_exact (K : CochainComplex (ModuleCat.{0} Sh) ℕ)
    (hr : ∀ n, IsSMulRegular (K.X n) t₀) : (reductionSequence K).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => reduction_shortExact _ (hr n)

private theorem quasiIso_baseChange {K L : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : K ⟶ L)
    (hf : QuasiIso f) (hK : ∀ n, IsSMulRegular (K.X n) t₀) (hL : ∀ n, IsSMulRegular (L.X n) t₀) :
    QuasiIso ((baseChange).map f) := by
  let φ : reductionSequence K ⟶ reductionSequence L :=
    { τ₁ := (overZ).map f
      τ₂ := (overZ).map f
      τ₃ := (baseChange).map f
      comm₁₂ := (parameterAction.mapHomologicalComplex (.up ℕ)).naturality f
      comm₂₃ := (reductionProjection.mapHomologicalComplex (.up ℕ)).naturality f }
  have hi : QuasiIso ((overZ).map f) := quasiIso_map_of_preservesHomology f (Ints)
  exact HomologySequence.quasiIso_τ₃ φ (reductionSequence_exact K hK)
    (reductionSequence_exact L hL) hi hi

private theorem stage_inclusion {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    QuasiIso ((baseChange).map (normalizationInclusion.app (finiteCech U))) := by
  refine quasiIso_baseChange _ (quasiIso_normalizationInclusion _) ?_
    (fun n => Comparison.coefficient_regular (U.blocks n))
  intro n x y hxy
  exact Subtype.ext (Comparison.coefficient_regular (U.blocks n) (congrArg Subtype.val hxy))

end Reduction

section Alternating

private def altIso (X : CosimplicialObject (ModuleCat.{0} Sh)) (G : ModuleCat.{0} Sh ⥤ ModuleCat.{0} ℤ)
    [G.Additive] : (G.mapHomologicalComplex (.up ℕ)).obj ((AltSh).obj X) ≅ (Alt).obj (X ⋙ G) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change ((Alt).obj (X ⋙ G)).d i (i+1) = G.map (((AltSh).obj X).d i (i+1))
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl)

end Alternating

section Blocks

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private theorem exists_coefficientIso :
    ∃ E : (Ext).obj (ModuleCat.of Sh (coefficient U)) ≅ ModuleCat.of ℤ (complete U.specialEnvelope.object),
      ∀ x : coefficient U, E.hom ((adj).unit.app (ModuleCat.of Sh (coefficient U)) x) =
        specialize U x := by
  let M := ModuleCat.of Sh (coefficient U)
  let v : M →ₗ[ℤ] complete U.specialEnvelope.object :=
    (specialize U).toAddMonoidHom.toIntLinearMap
  let w : M →ₗ[ℤ] (Ext).obj M := ((adj).unit.app M).hom.toAddMonoidHom.toIntLinearMap
  have he : LinearMap.ker v = LinearMap.ker w := by
    ext x
    exact ((specialize_exact U).2 x).trans ((unit_exact M).2 x).symm
  have hv : Function.Surjective v := (specialize_exact U).1
  have hw : Function.Surjective w := (unit_exact M).1
  let E := (w.quotKerEquivOfSurjective hw).symm.trans
    ((Submodule.quotEquivOfEq _ _ he.symm).trans (v.quotKerEquivOfSurjective hv))
  refine ⟨E.toModuleIso, fun x => ?_⟩
  change E (w x) = v x
  dsimp only [E, LinearEquiv.trans_apply]
  rw [w.quotKerEquivOfSurjective_symm_apply hw x]
  rfl

/-- Paper: Theorem I.1.4.2.1, p. 39. In the Taylor model, the scalar extension of a finite coefficient
algebra as an integral module is the completed special envelope. -/
public def coefficientIso :
    (Ext).obj (ModuleCat.of Sh (coefficient U)) ≅ ModuleCat.of ℤ (complete U.specialEnvelope.object) :=
  (exists_coefficientIso U).choose

/-- The identification on representatives is the same projection used in evaluation. -/
public theorem coefficientIso_unit (x : coefficient U) :
    (coefficientIso U).hom ((adj).unit.app (ModuleCat.of Sh (coefficient U)) x) = specialize U x :=
  (exists_coefficientIso U).choose_spec x

/-- Paper: Proposition I.1.7.2.1, p. 50. The completed classical envelopes of
the blocks, with the simplex operators transported through the special-fibre identification in Theorem I.1.4.2.1. -/
@[expose] public def specialBlocks : CosimplicialObject (ModuleCat.{0} ℤ) :=
  ((finiteCech U ⋙ (modules)) ⋙ (Ext)).copyObj
    (fun a => ModuleCat.of ℤ (complete (U.blocks a.len).specialEnvelope.object))
    (fun a => coefficientIso (U.blocks a.len))

private def blocksIso : ((finiteCech U ⋙ (modules)) ⋙ (Ext)) ≅ specialBlocks U :=
  ((finiteCech U ⋙ (modules)) ⋙ (Ext)).isoCopyObj
    (fun a => ModuleCat.of ℤ (complete (U.blocks a.len).specialEnvelope.object))
    (fun a => coefficientIso (U.blocks a.len))

/-- The transported maps act by the given block maps on representatives. -/
public theorem specialBlocks_map {a b : SimplexCategory} (u : a ⟶ b)
    (x : coefficient (U.blocks a.len)) :
    (specialBlocks U).map u (specialize (U.blocks a.len) x) =
      specialize (U.blocks b.len) (U.blockMap u.toOrderHom x) := by
  let f := (finiteCech U ⋙ (modules)).map u
  have he := ConcreteCategory.congr_hom ((blocksIso U).hom.naturality u)
    ((adj).unit.app (ModuleCat.of Sh (coefficient (U.blocks a.len))) x)
  rw [← coefficientIso_unit]
  refine he.symm.trans ?_
  exact (congrArg (coefficientIso (U.blocks b.len)).hom
    (ConcreteCategory.congr_hom ((adj).unit.naturality f) x).symm).trans
      (coefficientIso_unit (U.blocks b.len) (U.blockMap u.toOrderHom x))

/-- Each simplex operator is the completed PD map of the corresponding
block substitution. It suffices to give its action on polynomial variables. -/
public theorem specialBlocks_map_pd {a b : SimplexCategory} (u : a ⟶ b)
    (r : (U.blocks a.len).specialEnvelope.object ⟶ (U.blocks b.len).specialEnvelope.object)
    (hr : ∀ i, r (algebraMap P[(a.len+1)*e] (U.blocks a.len).C (MvPolynomial.X i)) =
      algebraMap P[(b.len+1)*e] (U.blocks b.len).C
        (MvPolynomial.X (ToricPresentation.blockIndex u.toOrderHom i)))
    (x : complete (U.blocks a.len).specialEnvelope.object) :
    (specialBlocks U).map u x = completeMap r x := by
  obtain ⟨z, rfl⟩ := (specialize_exact (U.blocks a.len)).1 x
  let B := U.blocks a.len
  let C := U.blocks b.len
  have hg := B.exists_rename C (ToricPresentation.blockIndex u.toOrderHom)
    (U.blockIndex_eval u.toOrderHom)
  have he := specialize_square B C hg.choose _ hg.choose_spec (𝟙 _) (𝟙 _) r hr z
  rw [completeMap_id, completeMap_id] at he
  exact (specialBlocks_map U u z).trans he.symm

end Blocks

section Target

/-- Paper: Proposition I.1.7.2.1, p. 50. The completed diagonal nerve regarded
as a cosimplicial integral module, before normalization. -/
@[expose] public def integralNerve (A : SmoothZ) : CosimplicialObject (ModuleCat.{0} ℤ) :=
  (nerve A ⋙ (modules)) ⋙ (Ints)

variable (A : SmoothZ)

private def targetInclusion : integral.obj A ⟶ (Alt).obj (integralNerve A) :=
  (overZ).map (normalizationInclusion.app (nerve A)) ≫
    (altIso (nerve A ⋙ (modules)) (Ints)).hom

private theorem targetInclusion_val (n : ℕ) (x : normalizedTerm (nerve A) n) :
    (targetInclusion A).f n x = x.val :=
  normalizationInclusion_apply (nerve A) n x

private theorem targetInclusion_quasiIso : QuasiIso (targetInclusion A) := by
  have := quasiIso_normalizationInclusion (nerve A)
  exact quasiIso_comp (hφ := quasiIso_map_of_preservesHomology
    (normalizationInclusion.app (nerve A)) (Ints)) _ (altIso (nerve A ⋙ (modules)) (Ints)).hom

end Target

section Source

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private def sourceIso :
    (baseChange).obj ((AltSh).obj (finiteCech U ⋙ (modules))) ≅
      (Alt).obj (specialBlocks U) :=
  let : (ModuleCat.extendScalars.{0} completedBaseAug).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0} completedBaseAug).left_adjoint_additive
  altIso (finiteCech U ⋙ (modules)) (Ext) ≪≫ (Alt).mapIso (blocksIso U)

private def sourceInclusion :
    (baseChange).obj (normalize (finiteCech U)) ⟶ (Alt).obj (specialBlocks U) :=
  (baseChange).map (normalizationInclusion.app (finiteCech U)) ≫ (sourceIso U).hom

private theorem sourceInclusion_quasiIso : QuasiIso (sourceInclusion U) :=
  quasiIso_comp (hφ := stage_inclusion U) _ (sourceIso U).hom

private theorem sourceInclusion_unit (n : ℕ) (x : normalizedTerm (finiteCech U) n) :
    (sourceInclusion U).f n ((adj).unit.app ((normalize (finiteCech U)).X n) x) =
      specialize (U.blocks n) x.val := by
  let f := (normalizationInclusion.app (finiteCech U)).f n
  change (coefficientIso (U.blocks n)).hom ((Ext).map f
    ((adj).unit.app ((normalize (finiteCech U)).X n) x)) = _
  refine (congrArg (coefficientIso (U.blocks n)).hom
    (ConcreteCategory.congr_hom ((adj).unit.naturality f) x).symm).trans ?_
  exact (coefficientIso_unit (U.blocks n) (f x)).trans
    (congrArg (specialize (U.blocks n)) (normalizationInclusion_apply (finiteCech U) n x))

end Source

section Stage

variable (A : SmoothZ) (V : generatingSets A.obj)
local notation "U" => stage A V

private theorem stage_square
    (f : (Alt).obj (specialBlocks (U)) ⟶ (Alt).obj (integralNerve A))
    (hf : ∀ (n : ℕ) (x : complete ((U).blocks n).specialEnvelope.object),
      f.f n x = completeMap (stagePD A V n) x) :
    descend (stageEvaluation A V) ≫ targetInclusion A = sourceInclusion (U) ≫ f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x₀, rfl⟩ := (unit_exact ((normalize (finiteCech (U))).X n)).1 z
  let x : normalizedTerm (finiteCech (U)) n := x₀
  let g := stageEvaluation A V
  let y : normalizedTerm (nerve A) n :=
    (descend g).f n ((adj).unit.app ((normalize (finiteCech (U))).X n) x)
  refine (targetInclusion_val A n y).trans ?_
  refine (congrArg Subtype.val (descend_unit g n x)).trans ?_
  refine (normalizeMap_apply_val g n x).trans ?_
  refine (stageEvaluation_app A V ⦋n⦌ x.val).trans ?_
  exact (hf n (specialize ((U).blocks n) x.val)).symm.trans
    (congrArg (f.f n) (sourceInclusion_unit (U) n x).symm)

/-- Paper: Proposition I.1.7.2.1, p. 50. A quasi-isomorphism on the alternating
integral cochains given degreewise by completed PD evaluation induces the
required quasi-isomorphism on reduced normalized cochains at this stage. -/
public theorem quasiIso_descend_stageEvaluation
    (f : (Alt).obj (specialBlocks (U)) ⟶ (Alt).obj (integralNerve A))
    (hf : ∀ (n : ℕ) (x : complete ((U).blocks n).specialEnvelope.object),
      f.f n x = completeMap (stagePD A V n) x)
    (hq : QuasiIso f) : QuasiIso (descend (stageEvaluation A V)) := by
  have := targetInclusion_quasiIso A
  apply (quasiIso_iff_comp_right _ (targetInclusion A)).mp
  rw [stage_square A V f hf]
  exact quasiIso_comp (hφ := sourceInclusion_quasiIso (U)) _ f

end Stage

end Masullo.ADII.Affine.ClassicalCech
