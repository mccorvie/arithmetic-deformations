module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Retract
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativePD.Taylor
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Envelope
import Masullo.PartI.Chapter1.TaylorModel.DeRham.StageReduction
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Pull

/-! Complete I.3.5.5.1. Compare specialization and the selected
derivatives on the two factorial completions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory ToricPresentation
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

open RelativeNerve Hab _root_.Masullo.ADII.Affine ClassicalCech Crystalline
local notation "H" => algebraMap S Habiro h
attribute [local instance] jacksonBase

private theorem ker_spec (x : U.coeff) :
    specialize U x = 0 ↔ ∃ y : U.coeff, x = h • y := by
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  let Y := OrderRing.localD U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  erw [specialize_eq_specialFiberEquiv U x]
  refine (map_eq_zero_iff Y.specialFiberEquiv Y.specialFiberEquiv.injective).trans ?_
  erw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr fun y => by
    erw [Algebra.smul_def h (show U.coeff from y)]
    rfl

theorem ringTaylor_div (x : U.habiroEnvelope) :
    (∃ y : U.coeff, ringTaylor U x = h • y) ↔ ∃ y, x = (H) • y := by
  erw [← ker_spec U (ringTaylor U x), specialize_ringTaylor,
    map_eq_zero_iff (habiroPD U) (habiroPD U).injective, Ideal.Quotient.eq_zero_iff_mem,
    fibreIdeal, Ideal.mem_span_singleton]
  simp only [Algebra.smul_def, dvd_def]

theorem ringTaylor_dense (x : U.coeff) :
    ∃ (y : U.habiroEnvelope) (z : U.coeff), x = (show U.coeff from ringTaylor U y) + h • z := by
  obtain ⟨w,hw⟩ := (habiroPD U).surjective (specialize U x)
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective w
  have hv : specialize U (x - (show U.coeff from ringTaylor U y)) = 0 := by
    erw [map_sub, specialize_ringTaylor, hw, sub_self]
  obtain ⟨z,hz⟩ := (ker_spec U _).mp hv
  exact ⟨y,z,sub_eq_iff_eq_add'.mp hz⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Jackson differentiation
commutes with Taylor expansion on the actual finite envelopes. -/
theorem ringTaylor_partial (i : Fin e) (x : U.habiroEnvelope) :
    ringTaylor U (envelopePartial U i x) = U.partialOp i (ringTaylor U x) := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  apply Subtype.ext
  funext r
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x.val (3*(r+1)))
  have h₁ := ringTaylor_residue U x (3*(r+1)) z hz.symm
  have h₂ := envelopePartial_residue U i r x z hz.symm
  refine (ringTaylor_residue U (envelopePartial U i x) r (fractionPartial U i z) h₂).trans ?_
  exact (congrArg (Ideal.Quotient.mk _) (toCompletion_fractionPartial U i z)).trans
    ((c.exists_jacksonCcD U.toric i).exists.choose_spec _ r _ h₁).symm

section
variable {k m : ℕ} (W : ToricPresentation k R)
open MvPolynomial

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The relative column
test for the Habiro map induced by adjoining a block with repeated values. -/
theorem selected_habiro (a : Fin m ↪o Fin k) (b : Fin e → Fin k) (c : Fin k → Fin e)
    (hb : ∀ i, W.ε (X (b i)) = U.ε (X i)) (hc : ∀ i, U.ε (X (c i)) = W.ε (X i))
    (cb : ∀ i, c (b i) = i) (hm : ∀ i j, b i ≠ a j)
    (cover : ∀ x, x ∈ Set.range b ∨ x ∈ Set.range a)
    (g : PresentationMap U.toAmbient U.J W.toAmbient W.J)
    (hg : g.toRingHom = (MvPolynomial.rename b (R := S)).toRingHom) :
    FibreExact (X := U.habiroEnvelope) (Y := W.habiroEnvelope)
      (habiroEnvelopeMap (U := U) (V := W) g)
      (fun i x => envelopePartial W (a i) x) (H • ·) (H • ·) := by
  have hf (x : U.habiroEnvelope) :
      ringTaylor W (habiroEnvelopeMap (U := U) (V := W) g x) =
        U.rename W b hb (ringTaylor U x) := by
    have he : g = (exists_rename W b hb).choose :=
      presentationMap_eq U W (hg.trans (exists_rename W b hb).choose_spec.symm)
    subst g
    exact ringTaylor_natural U W _ x
  exact fibreExact_pull (X' := U.coeff) (Y' := W.coeff)
    (U.rename W b hb).toLinearMap.toAddMonoidHom
    (fun i => (W.partialOp (a i)).toAddMonoidHom)
    (DistribSMul.toAddMonoidHom U.coeff h) (DistribSMul.toAddMonoidHom W.coeff h)
    (ringTaylor U).toAddMonoidHom (ringTaylor W).toAddMonoidHom
    (ringTaylor_dense U) (ringTaylor_dense W)
    (fun x y hy => (ringTaylor_div U x).mp ⟨y,hy⟩)
    (fun x => (ringTaylor_div W _).mpr ⟨x,rfl⟩)
    (fun x y hy => (ringTaylor_div W x).mp ⟨y,hy⟩)
    hf (fun i => ringTaylor_partial W (a i)) (map_smul (U.rename W b hb) h)
    (fun i => map_smul (W.partialOp (a i)) h) (selected_star U W a b c hb hc cb hm cover)

end

end Masullo.ADII.Scholze.RelativeTotal.Framed
