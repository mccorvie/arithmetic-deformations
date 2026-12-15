module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Adic
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! The comparison between the Taylor completion of a finite h-factorial
envelope and the coefficient ring of ADII §§5–6 is horizontal.
We use both directions of (4.1.1), keeping the h-power and factorial
precisions separate. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Ht(" A ")" => AdicCompletion (taylorIdeal A) A
local notation "unitH(" A ")" => algebraMap A Ht(A)
local notation "evH(" A ")" => AdicCompletion.evalₐ (taylorIdeal A)
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
attribute [local instance] jacksonBase

section

private def changeIdeal {A : Type} [CommRing A] {I J : Ideal A} (he : I = J) :
    AdicCompletion I A ≃+* AdicCompletion J A := by
  subst J
  exact RingEquiv.refl _

private theorem changeIdeal_of {A : Type} [CommRing A] {I J : Ideal A} (he : I = J) (x : A) :
    changeIdeal he (algebraMap _ _ x) = algebraMap _ _ x := by
  subst J
  rfl

private theorem through_dense {A : Type} [CommRing A] (t : A)
    (D : AdicCompletion (Ideal.span {t}) A →+ AdicCompletion (Ideal.span {t}) A)
    (hD : ∀ x, D (algebraMap _ _ t * x) = algebraMap _ _ t * D x)
    (h₀ : ∀ a : A, D (algebraMap _ _ a) = 0) (x : AdicCompletion (Ideal.span {t}) A) :
    D x = 0 := by
  let I : Ideal A := Ideal.span {t}
  let j := algebraMap A (AdicCompletion I A)
  have hker (r : ℕ) : RingHom.ker (AdicCompletion.evalₐ I r).toRingHom =
      Ideal.span {j t ^ r} := by
    refine (AdicCompletion.ker_evalₐ_eq_map_powTC (I := I) (Submodule.fg_span_singleton _) r).trans ?_
    unfold I
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
  have hp (r : ℕ) (y : AdicCompletion I A) : D (j t ^ r * y) = j t ^ r * D y := by
    induction r with
    | zero => rw [pow_zero, one_mul, one_mul]
    | succ r ih => rw [pow_succ', mul_assoc, hD, ih, mul_assoc]
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I r x)
  have hx : x - j a ∈ RingHom.ker (AdicCompletion.evalₐ I r).toRingHom :=
    RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr ha.symm)
  rw [hker] at hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [map_zero]
  suffices hm : D x ∈ RingHom.ker (AdicCompletion.evalₐ I r).toRingHom from RingHom.mem_ker.mp hm
  rw [hker]
  refine Ideal.mem_span_singleton.mpr ⟨D y, ?_⟩
  have hd := congrArg D hy
  rw [map_sub, h₀, sub_zero, hp] at hd
  exact hd

end

variable {n : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation n T)
local notation "B" => U.toAmbient.Bf U.J
local notation "Xf" => U.fractional
local notation "Yf" => OrderRing.localD U.toPresentation poly
local notation "pair" => CompletionPair.localPolynomial U.toPresentation poly

section

private theorem taylor_level (r : ℕ) : (Xf).H r ≤ ((Yf).H r).comap (toCompletion B).toRingHom := by
  apply OrderRing.map_H Xf Yf (PresentationMap.id U.toAmbient U.J)
  · apply RingHom.ext
    intro x
    refine ((toCompletion B).commutes x).trans (congrArg (algebraMap _ _) ?_)
    change x = TauCeti.PreLambdaHom.id _ x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  · rw [completedMap_id]
    rfl

private def expansion : U.habiroEnvelope →+* U.coeff :=
  (Xf).HSystem.map (Yf).HSystem (toCompletion B).toRingHom id monotone_id (taylor_level U)

private theorem expansion_partial (i : Fin n) (x : U.habiroEnvelope) :
    expansion U (envelopePartial U i x) = U.partialOp i (expansion U x) := by
  have hs : Residue.Extends (Yf).HSystem (fun r => 3 * (r + 1))
      ((pair).jacksonD U.toric i).toAddMonoidHom (U.partialOp i).toAddMonoidHom :=
    fun r z a ha => ((pair).exists_jacksonCcD U.toric i).exists.choose_spec z r a ha
  exact (envelopePartial_residue U i).natural hs (toCompletion B).toRingHom
    (taylor_level U) (toCompletion_fractionPartial U i) x

private theorem comparisonIdeal : Ideal.span {parameter (Xf).HLimit} =
    (show Ideal (Xf).HLimit from taylorIdeal U.habiroEnvelope) :=
  congrArg (fun x : (Xf).HLimit => Ideal.span {x}) (U.toHabiroEnvelope_algebraMap h)

private theorem mixed_expansion (x : (Xf).HLimit) :
    (pair).mixedEquiv (expansion U x) =
      (Xf).iteratedEquiv.symm (toCompletion (Xf).HLimit x) := by
  apply Subtype.ext
  funext p
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x.val p.2)
  have hm := (Xf).exists_iteratedEquiv.choose_spec
    ((Xf).iteratedEquiv.symm (toCompletion (Xf).HLimit x)) p x
    (by change AdicCompletion.evalₐ _ _
          ((Xf).iteratedEquiv ((Xf).iteratedEquiv.symm _)) = _
        rw [AlgEquiv.apply_symm_apply]
        rfl)
  erw [hm, ← hb, Ideal.Quotient.factor_mk]
  apply ((pair).exists_mixedEquiv.choose_spec _ p b).mpr
  have he : (show (Yf).HLimit from expansion U x).val p.2 =
      Ideal.Quotient.mk _ (toCompletion B b) :=
    Residue.map (Xf).HSystem (Yf).HSystem (toCompletion B).toRingHom (taylor_level U) hb.symm
  erw [he, Ideal.Quotient.factor_mk]

end

/-- Paper: Complete (I.1.4.2.2), p. 39. The §5 coefficient ring as the
h-adic completion of the finite Habiro envelope. -/
def coefficientEquiv : U.coeff ≃+* Ht(U.habiroEnvelope) :=
  (((pair).mixedEquiv.trans (Xf).iteratedEquiv).toRingEquiv).trans (changeIdeal (comparisonIdeal U))

private theorem coefficientEquiv_expansion (x : U.habiroEnvelope) :
    coefficientEquiv U (expansion U x) = unitH(U.habiroEnvelope) x := by
  change changeIdeal (comparisonIdeal U)
    ((Xf).iteratedEquiv ((pair).mixedEquiv (expansion U x))) = _
  erw [mixed_expansion, AlgEquiv.apply_symm_apply]
  exact changeIdeal_of (comparisonIdeal U) x

/-- The comparison takes polynomial coefficients to polynomial coefficients. -/
theorem coefficientEquiv_polynomial (p : P[n]) :
    coefficientEquiv U (U.polynomial p) =
      unitH(U.habiroEnvelope) (U.toHabiroEnvelope (algebraMap P[n] B p)) := by
  have he : expansion U (U.toHabiroEnvelope (algebraMap P[n] B p)) = U.polynomial p := by
    refine ((Xf).HSystem.map_of (Yf).HSystem _ id monotone_id (taylor_level U) _).trans ?_
    exact congrArg (Yf).HSystem.of ((toCompletion B).commutes p)
  rw [← he, coefficientEquiv_expansion]

section

private theorem adic_smul {A : CommAlgCat.{0} Habiro} (D : A →ₗ[Habiro] A)
    (s : Habiro) (x : Ht(A)) :
    adicPartial D (unitH(A) (algebraMap Habiro A s) * x) =
      unitH(A) (algebraMap Habiro A s) * adicPartial D x := by
  apply AdicCompletion.ext_evalₐ
  intro r
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evH(A) r x)
  have hs : evH(A) r (unitH(A) (algebraMap Habiro A s)) =
      Ideal.Quotient.mk _ (algebraMap Habiro A s) := rfl
  rw [adicPartial_eval D r _ (s • a) (by rw [map_mul, hs, ← ha, Algebra.smul_def, map_mul]),
    map_smul, Algebra.smul_def, map_mul, map_mul, hs, adicPartial_eval D r _ a ha.symm]

private theorem coefficientEquiv_scalar (s : S) :
    coefficientEquiv U (algebraMap S U.coeff s) =
      unitH(U.habiroEnvelope) (algebraMap Habiro U.habiroEnvelope (algebraMap S Habiro s)) :=
  (coefficientEquiv_polynomial U (algebraMap S P[n] s)).trans
    (congrArg (unitH(U.habiroEnvelope)) (U.toHabiroEnvelope_algebraMap s))

end

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Under the
iterated-completion comparison the Taylor extension of the operator on
the Habiro envelope agrees with the §5 Jackson derivative. -/
theorem coefficientEquiv_partial (i : Fin n) (x : U.coeff) :
    adicPartial (envelopePartial U i) (coefficientEquiv U x) =
      coefficientEquiv U (U.partialOp i x) := by
  let e := coefficientEquiv U
  let t := algebraMap Habiro U.habiroEnvelope (algebraMap S Habiro h)
  let j := unitH(U.habiroEnvelope)
  let D := adicPartial (envelopePartial U i)
  let L := e.toAddMonoidHom.comp ((U.partialOp i).toAddMonoidHom.comp e.symm.toAddMonoidHom)
  have hL (y) : L y = e (U.partialOp i (e.symm y)) := rfl
  have he : e (algebraMap S U.coeff h) = j t := coefficientEquiv_scalar U h
  have hs (y) : (D - L) (j t * y) = j t * (D - L) y := by
    have hD : D (j t * y) = j t * D y := adic_smul _ _ _
    rw [AddMonoidHom.sub_apply, hD, AddMonoidHom.sub_apply, mul_sub, hL, hL,
      map_mul e.symm, ← he, RingEquiv.symm_apply_apply, ← Algebra.smul_def, map_smul,
      Algebra.smul_def, map_mul e]
  have hz (a : U.habiroEnvelope) : (D - L) (j a) = 0 := by
    have ha : e.symm (j a) = expansion U a :=
      e.symm_apply_eq.mpr (coefficientEquiv_expansion U a).symm
    have hd : D (j a) = j (envelopePartial U i a) := adicPartial_of _ _
    rw [AddMonoidHom.sub_apply, hd, hL, ha, ← expansion_partial]
    exact sub_eq_zero.mpr (coefficientEquiv_expansion U _).symm
  have hzero := through_dense t (D - L) hs hz (e x)
  change D (e x) - L (e x) = 0 at hzero
  rw [hL, RingEquiv.symm_apply_apply] at hzero
  exact sub_eq_zero.mp hzero

end Masullo.ADII.Scholze.RelativeNerve

namespace Masullo.ADII.Scholze.RelativeNerve

section MixedResidues

open Hab

private theorem eval_changeIdeal {A : Type} [CommRing A] {I J : Ideal A} (he : I = J)
    (m : ℕ) (z : AdicCompletion I A) (w : A)
    (hw : AdicCompletion.evalₐ J m (changeIdeal he z) = Ideal.Quotient.mk _ w) :
    AdicCompletion.evalₐ I m z = Ideal.Quotient.mk _ w := by
  subst J
  exact hw

/-- Paper: Complete (I.1.4.2.2), p. 39. A representative of the Taylor
residue of the coefficient comparison computes the mixed residue by
reduction at the independent factorial precision. -/
theorem coefficientEquiv_mixed_eval {n : ℕ} {T : Type} [CommRing T] [Algebra (Polynomial ℤ) T]
    (U : ToricPresentation n T) (x : U.coeff) (i : ℕ × ℕ) (w : U.habiroEnvelope)
    (hw : AdicCompletion.evalₐ (taylorIdeal U.habiroEnvelope) i.1 (coefficientEquiv U x) =
      Ideal.Quotient.mk _ w) :
    ((CompletionPair.localPolynomial U.toPresentation ⟨n, ⟨AlgEquiv.refl⟩⟩).mixedEquiv x).val i =
      Ideal.Quotient.factor (show U.fractional.H i.2 ≤ U.fractional.mixedIdeal i from
        le_sup_right) ((show U.fractional.HLimit from w).val i.2) := by
  refine U.fractional.exists_iteratedEquiv.choose_spec _ i w ?_
  exact eval_changeIdeal (comparisonIdeal U) i.1 _ w hw

end MixedResidues

end Masullo.ADII.Scholze.RelativeNerve
