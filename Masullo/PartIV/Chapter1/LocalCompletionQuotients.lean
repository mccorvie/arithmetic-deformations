module

public import Masullo.PartIV.Chapter1.LocalCompletionFields
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Masullo.PartIV.Chapter1.LocalCompletionQuotients_Imports

/-! Complete IV.1.6 (2026-12-13), the analytic quotients (pp. 390–393). -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.LocalCompletion

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "O" => D.v.adicCompletionIntegers F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V

/-- Paper: Complete IV.1.6.1, p. 391. Tests on the analytic puncture after
change of coefficients. The underlying integral point already deletes the
common zero of the division coordinates. -/
structure X (M : IntegralModel c) (B : Base D) extends IntegralLocalTest M D.w.w where
  coeff : B.R →+* test.carrier
  cont : Continuous coeff
  bounded : ∀ b ∈ B.plus, coeff b ∈ test.plus
  comm : coeff.comp B.ι = toV

/-- Paper: Complete (IV.1.6.1.1), p. 391. A presentation by a puncture
over a coefficient pair and a subgroup of Eˣ with its subspace topology.
Its arrows and continuous finite étale covers are defined below. -/
structure Presentation (D : Place g) where
  base : Base D
  scalars : Subgroup (D.v.adicCompletion F)ˣ

/-- Paper: Complete (IV.1.6.1.1), p. 391. Z_w, including the closed fibre. -/
@[expose] def Z (D : Place g) : Presentation D := ⟨integral D, ⊤⟩

/-- Paper: Complete (IV.1.6.1.1), p. 391. Z_{w,η}. -/
@[expose] def Zη (D : Place g) : Presentation D := ⟨generic D, ⊤⟩

/-- Paper: Complete (IV.1.6.1.1), p. 391. Z_{w,C}. -/
@[expose] def ZC (A : ClosureData D) : Presentation D := ⟨geometric A, ⊤⟩

/-- Paper: Complete IV.1.6.4, p. 393. Z_{w,s}. -/
@[expose] def Zs (D : Place g) : Presentation D := ⟨special D, ⊤⟩

/-- Paper: Complete IV.1.6.4, p. 393. Z over the geometric special point. -/
@[expose] def Zbar (D : Place g) : Presentation D := ⟨geometricSpecial D, ⊤⟩

/-- Paper: Complete IV.1.6.4, p. 394. Integral quotient over 𝓞_C. -/
@[expose] def ZOC (A : ClosureData D) : Presentation D := ⟨geometricIntegral A, ⊤⟩

/-- Paper: Complete IV.1.6.2, p. 391. Restrict the acting group to global
scalars with the v-adic topology. -/
@[expose] def Zv (B : Base D) : Presentation D := ⟨B, D.denseScalars⟩

/-- Paper: Complete IV.1.6.1, p. 391. With any tower parameter, t is an
invertible topologically nilpotent element even on the geometric special fibre. -/
theorem X.puncture {B : Base D} (U : X M B) (T : TowerParameter D.w M) :
    Huber.IsPseudoUniformizer (T.root U.toIntegralLocalTest 0) :=
  T.punctured U.toIntegralLocalTest

/-- Paper: Complete IV.1.6.1, p. 391. The generic open is exactly the
invertibility locus of the common uniformizer. -/
theorem generic_iff (W : IntegralLocalTest M D.w.w) :
    (∃ U : X M (generic D), U.toIntegralLocalTest = W) ↔ IsUnit (W.toV D.w.π) := by
  have hπ : (D.w.π : K) ≠ 0 :=
    Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  constructor
  · rintro ⟨U, rfl⟩
    rw [← RingHom.congr_fun U.comm D.w.π]
    exact hπ.isUnit.map U.coeff
  · intro hunit
    let : Algebra V K := Algebra.ofSubsemiring (D.w.w.adicCompletionIntegers H).toSubring
    have hopen : IsOpen ((D.w.w.adicCompletionIntegers H).toSubring : Set K) :=
      Valued.isOpen_valuationSubring K
    have hnil : IsTopologicallyNilpotent (D.w.π : K) :=
      Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le
    let : IsLocalization.Away D.w.π K :=
      (D.w.w.adicCompletionIntegers H).toSubring.isLocalizationAway_of_isOpen
        hopen D.w.π hnil hπ.isUnit
    let f : K →+* W.test.carrier := IsLocalization.Away.lift (S := K) D.w.π hunit
    have hf (b : V) : f (b : K) = W.toV b := IsLocalization.Away.lift_eq D.w.π hunit b
    have hcont : Continuous f := by
      apply continuous_of_continuousAt_zero f
      have hn : Filter.map (fun b : V ↦ (b : K)) (nhds 0) = nhds (0 : K) :=
        hopen.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
      rw [ContinuousAt, ← hn, Filter.tendsto_map'_iff]
      simpa only [Function.comp_def, hf, map_zero] using W.continuous_toV.tendsto 0
    refine ⟨⟨W, f, hcont, ?_, RingHom.ext hf⟩, rfl⟩
    intro b hb
    exact (hf ⟨b, hb⟩).symm ▸ W.map_plus ⟨b, hb⟩

/-- Paper: Complete IV.1.6.3, p. 392. The closed puncture cuts out precisely π = 0. -/
theorem special_iff (W : IntegralLocalTest M D.w.w) :
    (∃ U : X M (special D), U.toIntegralLocalTest = W) ↔ W.toV D.w.π = 0 := by
  have hmax : IsLocalRing.maximalIdeal V = Ideal.span {D.w.π} :=
    Valuation.maximalIdeal_eq_span_of_map_eq_exp_neg_one Valued.v D.w.uniformizer
  constructor
  · rintro ⟨U, rfl⟩
    have hπ : IsLocalRing.residue V D.w.π = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (hmax ▸ Ideal.mem_span_singleton_self _)
    rw [← RingHom.congr_fun U.comm D.w.π]
    exact (congrArg U.coeff hπ).trans (map_zero _)
  · intro hπ
    have hker : IsLocalRing.maximalIdeal V ≤ RingHom.ker W.toV := by
      rw [hmax, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hπ
    let f : k →+* W.test.carrier := Ideal.Quotient.lift _ W.toV (fun _ hb ↦ hker hb)
    have hf (b : V) : f (IsLocalRing.residue V b) = W.toV b := rfl
    refine ⟨⟨W, f, continuous_bot, ?_, RingHom.ext hf⟩, rfl⟩
    intro b _
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective b
    exact (hf a).symm ▸ W.map_plus a

/-- Paper: Complete IV.1.6.1–2, p. 391. Arrows of the action groupoid on
affinoid tests in the ring direction. The image of the source point is
a times the target point. In particular a scalar arrow alone acts by
pulling functions on aU back to functions on U. -/
structure Arrow (Q : Presentation D) (U W : X M Q.base) where
  a : Eˣ
  allowed : a ∈ Q.scalars
  φ : U.test ⟶ W.test
  coeff : φ.toRingHom.comp U.coeff = W.coeff
  point : U.pt.map φ = (translate D a W.toIntegralLocalTest).pt

variable {Q : Presentation D}

/-- The pullback algebra map on a quotient arrow must exhibit base change.
This condition uses the actual ring homomorphism of tests, also for nonidentity scalars. -/
@[expose] def Cartesian {U W : X M Q.base} (f : Arrow Q U W)
    {R : CommAlgCat.FiniteEtale.{u} U.test.carrier}
    {S : CommAlgCat.FiniteEtale.{u} W.test.carrier} (ψ : R.obj →+* S.obj) : Prop :=
  letI := f.φ.toRingHom.toAlgebra
  ∃ e : (W.test.carrier ⊗[U.test.carrier] R.obj) ≃ₐ[W.test.carrier] S.obj,
    ∀ x, e (1 ⊗ₜ[U.test.carrier] x) = ψ x

/-- Paper: Complete IV.1.6.2, p. 391. An algebra on each test with
pullbacks, including the descent maps along scalar arrows. -/
structure Family (M : IntegralModel c) (Q : Presentation D) where
  alg : ∀ U : X M Q.base, CommAlgCat.FiniteEtale.{u} U.test.carrier
  pull : ∀ {U W : X M Q.base}, Arrow Q U W → (alg U).obj →+* (alg W).obj

/-- Paper: Complete IV.1.6.2, p. 391. A test stable under an open
subgroup. Its semilinear operators on the base are continuous on sections. -/
structure Stable (Q : Presentation D) (U : X M Q.base) where
  group : Subgroup Q.scalars
  isOpen : IsOpen (group : Set Q.scalars)
  act : group → Arrow Q U U
  scalar : ∀ a, (act a).a = a.val.val
  one : (act 1).φ = 𝟙 U.test
  mul : ∀ a b, (act (a * b)).φ = (act a).φ ≫ (act b).φ
  continuous : ∀ b, Continuous (fun a ↦ (act a).φ.toRingHom b)

/-- Paper: Complete IV.1.6.2, p. 391. On every stable affinoid the
orbit of each section of the finite algebra is continuous in the finite
module (Banach) topology. The subgroup has the induced topology from Eˣ. -/
@[expose] def Family.ContinuousAction (Y : Family M Q) : Prop :=
  ∀ (U : X M Q.base) (S : Stable Q U) (x : (Y.alg U).obj),
    letI := moduleTopology U.test.carrier (Y.alg U).obj
    Continuous (fun a ↦ Y.pull (S.act a) x)

/-- Paper: Complete IV.1.6.1–2, p. 391. Base change, functoriality
(including the cocycle), and continuity for the indicated subgroup. -/
structure Family.Descent (Y : Family M Q) : Prop where
  cartesian : ∀ {U W : X M Q.base} (f : Arrow Q U W),
    Cartesian (R := Y.alg U) (S := Y.alg W) f (Y.pull f)
  identity : ∀ {U : X M Q.base} (f : Arrow Q U U), f.a = 1 → f.φ = 𝟙 U.test →
    Y.pull f = RingHom.id _
  composition : ∀ {U W T : X M Q.base} (f : Arrow Q U W) (h : Arrow Q W T) (j : Arrow Q U T),
    j.a = f.a * h.a → j.φ = f.φ ≫ h.φ → Y.pull j = (Y.pull h).comp (Y.pull f)
  continuous : Y.ContinuousAction

/-- Paper: Complete IV.1.6.2, p. 391. Finite étale covers of the presented
quotient in the uniform analytic test convention of IV.1.1.3. -/
structure Cover (M : IntegralModel c) (Q : Presentation D) extends Family M Q where
  descent : toFamily.Descent

/-- Morphisms have geometric variance and must commute with *all* pullbacks. -/
@[ext] structure Cover.Hom (Y Y' : Cover M Q) where
  app : ∀ U : X M Q.base, (Y'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj
  natural : ∀ {U W : X M Q.base} (f : Arrow Q U W) (x : (Y'.alg U).obj),
    app W (Y'.pull f x) = Y.pull f (app U x)

/-- Composites of equivariant morphisms commute with pullback. -/
theorem Cover.Hom.comp_natural {Y Y' Y'' : Cover M Q} (f : Y.Hom Y') (h : Y'.Hom Y'')
    {U W : X M Q.base} (a : Arrow Q U W) (x : (Y''.alg U).obj) :
    f.app W (h.app W (Y''.pull a x)) = Y.pull a (f.app U (h.app U x)) := by
  rw [h.natural a x, f.natural a (h.app U x)]

instance instCategoryLocalCompletionCover : Category (Cover M Q) where
  Hom := Cover.Hom
  id Y := ⟨fun U ↦ AlgHom.id U.test.carrier (Y.alg U).obj, fun _ _ ↦ rfl⟩
  comp f h := ⟨fun U ↦ (f.app U).comp (h.app U), Cover.Hom.comp_natural f h⟩
  id_comp _ := Cover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  comp_id _ := Cover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)
  assoc _ _ _ := Cover.Hom.ext (funext fun _ ↦ AlgHom.ext fun _ ↦ rfl)

section

private theorem integralPoint_heq {W T : IntegralLocalTest M D.w.w} (h : W = T) :
    HEq W.pt T.pt := h ▸ HEq.rfl

end

/-- Every test admits identity and composite arrows. These laws ensure that
the descent conditions cover all composites, including products of scalars. -/
theorem arrow_laws (U : X M Q.base) :
    (∃ f : Arrow Q U U, f.a = 1 ∧ f.φ = 𝟙 U.test) ∧
    ∀ {W T : X M Q.base} (f : Arrow Q U W) (h : Arrow Q W T),
      ∃ j : Arrow Q U T, j.a = f.a * h.a ∧ j.φ = f.φ ≫ h.φ := by
  constructor
  · refine ⟨⟨1, Q.scalars.one_mem, 𝟙 U.test, RingHom.id_comp _, ?_⟩, rfl, rfl⟩
    have hone := translate_global D (1 : Fˣ) U.toIntegralLocalTest
    rw [map_one] at hone
    have hpt : (translate D (1 : Eˣ) U.toIntegralLocalTest).pt = (1 : Fˣ) • U.pt :=
      eq_of_heq (integralPoint_heq hone)
    rw [PuncturedTowerPoint.map_id]
    exact (hpt.trans (one_smul Fˣ U.pt)).symm
  · intro W T f h
    have hV : h.φ.toRingHom.comp W.toV = (translate D h.a T.toIntegralLocalTest).toV := by
      rw [← W.comm, ← RingHom.comp_assoc, h.coeff]
      exact T.comm
    let hh : IntegralLocalTest.Hom W.toIntegralLocalTest (translate D h.a T.toIntegralLocalTest) :=
      ⟨⟨h.φ, h.point⟩, hV⟩
    refine ⟨⟨f.a * h.a, Q.scalars.mul_mem f.allowed h.allowed, f.φ ≫ h.φ, ?_, ?_⟩, rfl, rfl⟩
    · calc
        (h.φ.toRingHom.comp f.φ.toRingHom).comp U.coeff = h.φ.toRingHom.comp W.coeff := by
          rw [RingHom.comp_assoc, f.coeff]
        _ = T.coeff := h.coeff
    · rw [PuncturedTowerPoint.map_comp, f.point]
      have hmul := integralPoint_heq (translate_mul D f.a h.a T.toIntegralLocalTest)
      exact (translate_natural D f.a hh).trans (eq_of_heq hmul).symm

end Masullo.PartIV.Chapter1.LocalCompletion
