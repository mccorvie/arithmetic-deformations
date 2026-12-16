module

public import Masullo.PartIV.Chapter1.LocalCompletionCoefficients
import Masullo.PartIV.Chapter1.LocalCompletionComparison_Imports

/-! Complete IV.1.6 (2026-12-13), the three local groups (pp. 391–393). -/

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
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)

variable {A : ClosureData D} (p : Points M A)

/-! The following are the separate geometric comparison obligations in
the test-site formulation. They include the transfer to the actual formal
module. They are not declarations of external axioms. -/

/-- Paper: Complete Theorem IV.1.6.3.1, (IV.1.6.3.1) (iv:C), p. 391.
The geometric generic calculation. The proof on p. 392 uses [W, Theorems
3.5.6 and 4.4.1] after height-one descent [WeiLT, §§2.1, 2.3] and
[Dia, Proposition 10.11 and Lemma 15.6]. -/
theorem localC : Nonempty (Aut p.pc.fiber ≃ₜ* GE) := by sorry

/-- Paper: Complete Theorem IV.1.6.3.1, (IV.1.6.3.2) (iv:K), p. 391.
The generic product with the actual coefficient projection. This is the
application on p. 392 of analytic Drinfeld to the partial Frobenius quotient
of the two factors in (IV.1.6.3.4) after dividing by Γ. See [KedSC, Theorem
10.6] and [CKZ, Definition 3.23 and Theorem 3.25]. -/
theorem localK : ∃ e : Aut p.η ≃ₜ* GE × GK, ∀ γ, (e γ).2 = p.genericProjection γ := by sorry

/-- Paper: Complete IV.1.6.3, p. 393. The closed fibre calculation uses
the canonical Frobenius lift [W′, Lemma 4.0.9] and the action on constants
for its second coordinate. -/
theorem closed_product :
    ∃ e : Aut p.s ≃ₜ* GE × Gk, ∀ γ, (e γ).2 = p.specialProjection γ := by sorry

/-- Paper: Complete Theorem IV.1.6.3.1, (IV.1.6.3.3) (iv:V), p. 391.
The integral product, by restriction to the closed fibre (iv:germs). -/
theorem localV :
    ∃ e : Aut p.integralFiber ≃ₜ* GE × Gk, ∀ γ, (e γ).2 = p.integralProjection γ := by
  obtain ⟨e, he⟩ := closed_product p
  refine ⟨p.specialIso.symm.trans e, ?_⟩
  intro γ
  exact he (p.specialIso.symm γ)

/-- Paper: Complete Theorem IV.1.6.3.1, pp. 391–392. Compatible coordinates
for the three groups. The projection of the division tower is shared, the
other projections are tested on coefficient covers. All maps on the left
are induced by the actual restriction functors. -/
structure Coordinates where
  overC : Aut p.pc.fiber ≃ₜ* GE
  overK : Aut p.η ≃ₜ* GE × GK
  overV : Aut p.integralFiber ≃ₜ* GE × Gk
  coefficientsK : ∀ γ, (overK γ).2 = p.genericProjection γ
  coefficientsV : ∀ γ, (overV γ).2 = p.integralProjection γ
  toGeneric : ∀ γ, overK (p.fromC γ) = (overC γ, 1)
  toIntegral : ∀ γ, overV (p.fromη γ) = ((overK γ).1, res A (overK γ).2)

/-- Paper: Complete Theorem IV.1.6.3.1 (iv:localth), pp. 391–392.
The three topological isomorphisms can be chosen simultaneously with the
two indicated maps and the specified actions on constants. -/
theorem localComparison : Nonempty (Coordinates p) := by sorry

namespace Points

section

private theorem induced_bijective_of_isEquivalence {J L : Type (u + 1)}
    [Category.{u+1} J] [Category.{u+1} L]
    (T : J ⥤ L) [T.IsEquivalence] (Φ : L ⥤ FintypeCat.{u}) :
    Function.Bijective (induced T (Iso.refl (T ⋙ Φ))) := by
  let W := (Functor.whiskeringLeft J L FintypeCat).obj T
  let e : Aut Φ ≃* Aut (T ⋙ Φ) :=
    (Functor.FullyFaithful.ofFullyFaithful W).autMulEquivOfFullyFaithful Φ
  have h (γ : Aut Φ) : induced T (Iso.refl (T ⋙ Φ)) γ = e γ := by
    rw [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
    rfl
  rw [funext h]
  exact e.bijective

end

/-- Paper: Complete IV.1.6.4, p. 394. Geometric restriction to the
closed fibre induces an isomorphism, by contraction over 𝓞_C. -/
theorem barToIntegral_bijective : Function.Bijective p.barToIntegral := by
  exact @induced_bijective_of_isEquivalence _ _ _ _ ((barToOC A).restrict M)
    (geometric_germs A M) p.pb.fiber

/-- The geometric counterpart of the isomorphism from the closed fibre over V. -/
@[expose] def barIso : Aut p.pb.fiber ≃ₜ* Aut p.oc :=
  ContinuousMulEquiv.ofBijectiveOfCompact p.barToIntegral p.barToIntegral.continuous
    p.barToIntegral_bijective

/-- Paper: Complete Corollary IV.1.6.4.1, pp. 393–394. Extend closed-fibre
covers to the integral quotient, then restrict to the generic open. -/
@[expose] def specialize : Aut p.η →ₜ* Aut p.s :=
  p.specialIso.symm.toContinuousMonoidHom.comp p.fromη

/-- Paper: Complete Corollary IV.1.6.4.1, pp. 393–394. The geometric
specialization is defined by the same two operations over 𝓞_C. -/
@[expose] def geometricSpecialize : Aut p.pc.fiber →ₜ* Aut p.pb.fiber :=
  p.barIso.symm.toContinuousMonoidHom.comp p.cToIntegral

/-- Composing specialization with the special immersion recovers the generic immersion. -/
theorem specialize_spec (γ : Aut p.η) : p.fromS (p.specialize γ) = p.fromη γ := by
  have h : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  rw [← h]
  simpa only [specialize, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom] using p.specialIso.apply_symm_apply (p.fromη γ)

/-- The analogous identity over the integers of C. -/
theorem geometricSpecialize_spec (γ : Aut p.pc.fiber) :
    p.barToIntegral (p.geometricSpecialize γ) = p.cToIntegral γ := by
  have h : ⇑p.barIso = ⇑p.barToIntegral :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.barToIntegral p.barToIntegral.continuous
      p.barToIntegral_bijective
  rw [← h]
  simpa only [geometricSpecialize, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMulEquiv.coe_toContinuousMonoidHom] using p.barIso.apply_symm_apply (p.cToIntegral γ)

section

open Functor

private theorem whisker_conjugate {J L : Type (u + 1)}
    [Category.{u+1} J] [Category.{u+1} L] {U W : J ⥤ L}
    (q : U ≅ W) {Φ : L ⥤ FintypeCat.{u}} (σ : Φ ≅ Φ) :
    isoWhiskerRight q Φ ≪≫ isoWhiskerLeft W σ ≪≫ (isoWhiskerRight q Φ).symm =
      isoWhiskerLeft U σ := by
  rw [← Iso.trans_assoc, ← isoWhiskerLeft_trans_isoWhiskerRight,
    Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

private theorem induced_specialization_square
    {J O' S N B C : Type (u + 1)} [Category.{u+1} J] [Category.{u+1} O']
    [Category.{u+1} S] [Category.{u+1} N] [Category.{u+1} B] [Category.{u+1} C]
    (iη : J ⥤ N) (jη : N ⥤ C) (is : J ⥤ S) (js : S ⥤ B)
    (i : J ⥤ O') (jc : O' ⥤ C) (jb : O' ⥤ B)
    {Ψ : C ⥤ FintypeCat.{u}} {Φ : B ⥤ FintypeCat.{u}}
    (qη : iη ⋙ jη ≅ i ⋙ jc) (qs : is ⋙ js ≅ i ⋙ jb)
    (α : jb ⋙ Φ ≅ jc ⋙ Ψ) (σ : Aut Ψ) (τ : Aut Φ)
    (h : induced jb (Iso.refl (jb ⋙ Φ)) τ = induced jc α σ) :
    induced iη (Ψ := jη ⋙ Ψ) (isoWhiskerRight qs Φ ≪≫ isoWhiskerLeft i α ≪≫
      isoWhiskerRight qη.symm Ψ) (induced jη (Iso.refl (jη ⋙ Ψ)) σ) =
      induced is (Iso.refl (is ⋙ (js ⋙ Φ))) (induced js (Iso.refl (js ⋙ Φ)) τ) := by
  simp only [induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl] at h ⊢
  apply Aut.ext
  let s := isoWhiskerRight qs Φ
  let g := isoWhiskerRight qη.symm Ψ
  let a := isoWhiskerLeft i α
  have hη : g ≪≫ isoWhiskerLeft iη (isoWhiskerLeft jη σ.asIso) ≪≫ g.symm =
      isoWhiskerLeft i (isoWhiskerLeft jc σ.asIso) :=
    whisker_conjugate qη.symm σ.asIso
  have hs : s ≪≫ isoWhiskerLeft i (isoWhiskerLeft jb τ.asIso) ≪≫ s.symm =
      isoWhiskerLeft is (isoWhiskerLeft js τ.asIso) :=
    whisker_conjugate qs τ.asIso
  have hα : isoWhiskerLeft jb τ.asIso = α ≪≫ isoWhiskerLeft jc σ.asIso ≪≫ α.symm :=
    congrArg Aut.asIso h
  have hi : isoWhiskerLeft i (isoWhiskerLeft jb τ.asIso) =
      a ≪≫ isoWhiskerLeft i (isoWhiskerLeft jc σ.asIso) ≪≫ a.symm := by
    rw [hα, isoWhiskerLeft_trans, isoWhiskerLeft_trans, ← isoWhiskerLeft_symm]
  calc
    (s ≪≫ a ≪≫ g) ≪≫ isoWhiskerLeft iη (isoWhiskerLeft jη σ.asIso) ≪≫
        (s ≪≫ a ≪≫ g).symm =
      s ≪≫ (a ≪≫ (g ≪≫ isoWhiskerLeft iη (isoWhiskerLeft jη σ.asIso) ≪≫
        g.symm) ≪≫ a.symm) ≪≫ s.symm := by
          simp only [Iso.trans_symm, Iso.trans_assoc]
    _ = isoWhiskerLeft is (isoWhiskerLeft js τ.asIso) := by rw [hη, ← hi, hs]

end

/-- Paper: Complete Corollary IV.1.6.4.1, (IV.1.6.4.1) (iv:specdiag), p. 393.
The square of continuous homomorphisms commutes before passing to coordinates. -/
theorem specialization_square :
    p.specialize.comp p.fromC = p.fromBar.comp p.geometricSpecialize := by
  apply ContinuousMonoidHom.ext
  intro γ
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply]
  apply p.fromS_bijective.injective
  rw [p.specialize_spec]
  exact induced_specialization_square ((ηToV D).restrict M) ((cToη A).restrict M)
    ((sToV D).restrict M) ((barToS D).restrict M) ((ocToV A).restrict M)
    ((cToOC A).restrict M) ((barToOC A).restrict M)
    (eqToIso (generic_square A M)) (eqToIso (special_square A M)) p.path γ
    (p.geometricSpecialize γ) (p.geometricSpecialize_spec γ)

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The right arrow is onto. -/
theorem specialize_surjective : Function.Surjective p.specialize := by
  obtain ⟨e⟩ := localComparison p
  intro x
  obtain ⟨δ, hδ⟩ := res_surjective A (e.overV (p.fromS x)).2
  refine ⟨e.overK.symm ((e.overV (p.fromS x)).1, δ), ?_⟩
  apply p.fromS_bijective.injective
  apply e.overV.injective
  rw [p.specialize_spec, e.toIntegral, e.overK.apply_symm_apply]
  exact Prod.ext rfl hδ

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The left arrow is bijective. -/
theorem geometricSpecialize_bijective : Function.Bijective p.geometricSpecialize := by sorry

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The left vertical
topological isomorphism induced by specialization. -/
@[expose] def geometricSpecializationIso : Aut p.pc.fiber ≃ₜ* Aut p.pb.fiber :=
  ContinuousMulEquiv.ofBijectiveOfCompact p.geometricSpecialize p.geometricSpecialize.continuous
    p.geometricSpecialize_bijective

end Points

namespace Coordinates

variable {p} (e : Coordinates p)

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. Coordinates on the
arithmetic special fibre via the actual closed immersion. -/
@[expose] def overSpecial : Aut p.s ≃ₜ* GE × Gk := p.specialIso.trans e.overV

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. Coordinates on the
geometric special fibre transported by geometric specialization. -/
@[expose] def overBar : Aut p.pb.fiber ≃ₜ* GE := p.geometricSpecializationIso.symm.trans e.overC

/-- Paper: Complete (IV.1.6.4.1), p. 393. Left vertical in coordinates. -/
theorem left (γ : Aut p.pc.fiber) :
    e.overBar (p.geometricSpecialize γ) = e.overC γ := by
  have h : ⇑p.geometricSpecializationIso = ⇑p.geometricSpecialize :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.geometricSpecialize
      p.geometricSpecialize.continuous p.geometricSpecialize_bijective
  rw [overBar, ContinuousMulEquiv.trans_apply, ← h,
    p.geometricSpecializationIso.symm_apply_apply]

/-- Paper: Complete (IV.1.6.4.1), p. 393. Right vertical in coordinates. -/
theorem right (γ : Aut p.η) :
    e.overSpecial (p.specialize γ) = ((e.overK γ).1, res A (e.overK γ).2) := by
  have h : ⇑p.specialIso = ⇑p.fromS :=
    ContinuousMulEquiv.coe_ofBijectiveOfCompact p.fromS p.fromS.continuous p.fromS_bijective
  rw [overSpecial, ContinuousMulEquiv.trans_apply, h, p.specialize_spec]
  exact e.toIntegral γ

/-- Paper: Complete Corollary IV.1.6.4.1 (iv:spcor), p. 393. The bottom
horizontal identifies the geometric group with the first factor. -/
theorem horizontal (γ : Aut p.pb.fiber) :
    e.overSpecial (p.fromBar γ) = (e.overBar γ, 1) := by
  obtain ⟨δ, rfl⟩ := p.geometricSpecialize_bijective.surjective γ
  have h := DFunLike.congr_fun p.specialization_square δ
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply] at h
  simp only [← h, e.right, e.toGeneric, e.left, map_one]

/-- Paper: Complete Corollary IV.1.6.4.1, p. 393. The kernel of the
actual specialization homomorphism in the generic coordinates is {1} × I_K. -/
theorem specialization_kernel :
    p.specialize.toMonoidHom.ker.map e.overK.toMulEquiv.toMonoidHom =
      (⊥ : Subgroup GE).prod (inertia A) := by
  ext x
  obtain ⟨γ, rfl⟩ := e.overK.surjective x
  have h : e.overK.toMulEquiv.symm (e.overK γ) = γ := e.overK.symm_apply_apply γ
  rw [Subgroup.mem_map_equiv, h, Subgroup.mem_prod, Subgroup.mem_bot, inertia]
  simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom]
  calc
    p.specialize γ = 1 ↔ e.overSpecial (p.specialize γ) = e.overSpecial 1 :=
      e.overSpecial.injective.eq_iff.symm
    _ ↔ _ := by
      rw [e.right, map_one]
      exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

end Coordinates

end Masullo.PartIV.Chapter1.LocalCompletion
