module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Strict

/-! Mixed residues in the strict Taylor representative.
Complete Theorem I.3.5.5.1, pp. 107–108, and ADII v1 Proposition 6.2.1,
p. 12. The two indices below are the Taylor and factorial precisions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab ToricPresentation RelativeNerve
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "J(" A ")" => Ideal.span {algebraMap Habiro A H}
local notation "T(" U ")" => AdicCompletion (J(habiroEnvelope U)) (habiroEnvelope U)

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  (U : ToricPresentation e R) (V : ToricPresentation k R')

section

private theorem exists_mixed :
    ∃ e : (T(U)) ≃+* U.fractional.mixedLimit,
      ∀ (z : T(U)) (i : ℕ × ℕ) (w : U.habiroEnvelope),
        AdicCompletion.evalₐ J(U.habiroEnvelope) i.1 z = Ideal.Quotient.mk _ w →
        (e z).val i =
          Ideal.Quotient.factor (show U.fractional.H i.2 ≤ U.fractional.mixedIdeal i from
            le_sup_right) ((show U.fractional.HLimit from w).val i.2) := by
  suffices aux : ∀ I : Ideal U.habiroEnvelope,
      I = Ideal.span {parameter U.fractional.HLimit} →
      ∃ e : AdicCompletion I U.habiroEnvelope ≃+* U.fractional.mixedLimit,
        ∀ (z : AdicCompletion I U.habiroEnvelope) (i : ℕ × ℕ) (w : U.habiroEnvelope),
          AdicCompletion.evalₐ I i.1 z = Ideal.Quotient.mk _ w →
          (e z).val i =
            Ideal.Quotient.factor (show U.fractional.H i.2 ≤ U.fractional.mixedIdeal i from
              le_sup_right) ((show U.fractional.HLimit from w).val i.2) by
    apply aux J(U.habiroEnvelope)
    exact congrArg (fun x : U.habiroEnvelope => Ideal.span {x})
      (U.toHabiroEnvelope_algebraMap h).symm
  intro I hI
  subst I
  refine ⟨U.fractional.iteratedEquiv.symm.toRingEquiv, fun z i w hw => ?_⟩
  refine U.fractional.exists_iteratedEquiv.choose_spec
    (U.fractional.iteratedEquiv.symm z) i w ?_
  exact (congrArg (AdicCompletion.evalₐ (Ideal.span {parameter U.fractional.HLimit}) i.1)
    (U.fractional.iteratedEquiv.apply_symm_apply z)).trans hw

end

/-- The Taylor completion of each stage is the ring of compatible mixed
residues of the fractional algebra. -/
def mixed : (T(U)) ≃+* U.fractional.mixedLimit := (exists_mixed U).choose

/-- Compute the mixed coordinate from a representative at Taylor precision m. -/
theorem mixed_eval (z : T(U)) (i : ℕ × ℕ) (w : U.habiroEnvelope)
    (hw : AdicCompletion.evalₐ J(U.habiroEnvelope) i.1 z = Ideal.Quotient.mk _ w) :
    (mixed U z).val i =
      Ideal.Quotient.factor (show U.fractional.H i.2 ≤ U.fractional.mixedIdeal i from
        le_sup_right) ((show U.fractional.HLimit from w).val i.2) :=
  (exists_mixed U).choose_spec z i w hw

theorem mixed_of (p : P[e]) :
    mixed U (expand.app U.habiroEnvelope (U.toHabiroEnvelope (algebraMap _ _ p))) =
      algebraMap P[e] U.fractional.mixedLimit p := by
  apply Subtype.ext
  funext i
  exact mixed_eval U _ i (U.toHabiroEnvelope (algebraMap _ _ p)) rfl

section
variable (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)

theorem mixed_le (i : ℕ × ℕ) :
    U.fractional.mixedIdeal i ≤ (V.fractional.mixedIdeal i).comap (fractionalMap g) := by
  refine sup_le ?_ ((fractionalMap_H g i.2).trans (Ideal.comap_mono le_sup_right))
  apply Ideal.map_le_iff_le_comap.mp
  have he : fractionalMap g (parameter (U.toAmbient.Bf U.J)) = parameter (V.toAmbient.Bf V.J) :=
    (fractional_coeff g _).trans (congrArg (algebraMap _ _) (g.over h))
  rw [level, Ideal.map_pow, Ideal.map_span, Set.image_singleton, he]
  exact le_sup_left

/-- For all presentation maps the Taylor-expanded substitution respects
each pair of precisions. -/
theorem mixed_map (i : ℕ × ℕ) (x : T(U)) :
    (mixed V (completeAlgebra.map (habiroEnvelopeMap g) x)).val i =
      Ideal.quotientMap _ (fractionalMap g) (mixed_le U V g i) ((mixed U x).val i) := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J(U.habiroEnvelope) i.1 x)
  have he : AdicCompletion.evalₐ J(V.habiroEnvelope) i.1
      (completeAlgebra.map (habiroEnvelopeMap g) x) =
      Ideal.Quotient.mk _ (habiroEnvelopeMap g w) := by
    refine (AdicCompletion.evalₐ_mapₐ (habiroEnvelopeMap g).hom
      (map_ideal (habiroEnvelopeMap g)) i.1 x).trans ?_
    rw [← hw, Ideal.quotientMap_mk]
    rfl
  rw [mixed_eval V _ i _ he, mixed_eval U _ i _ hw.symm]
  have hw' : (show V.fractional.HLimit from habiroEnvelopeMap g w).val i.2 =
      Ideal.quotientMap _ (fractionalMap g) (fractionalMap_H g i.2)
        ((show U.fractional.HLimit from w).val i.2) := rfl
  rw [hw']
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective ((show U.fractional.HLimit from w).val i.2)
  rw [← hp]
  rfl

end

section
variable {d l : ℕ} (G : FramedPresentation d l R)

local notation "A(" G ")" => AdicCompletion (Presentation.a
  (ToricPresentation.toPresentation (FramedPresentation.presentation G))) (MvPolynomial (Fin (d+l)) S)

/-- The continuous extension from the ordinary (h,J)-adic completion
into the expanded finite-stage algebra. -/
@[expose] def ordinaryLift : A(G) →+* T(G.presentation) :=
  (mixed G.presentation).symm.toRingHom.comp
    ((CompletionPair.localPolynomial G.presentation.toPresentation
      ⟨d+l, ⟨AlgEquiv.refl⟩⟩).mixedEquiv.toRingHom.comp G.fromAdic.toRingHom)

/-- On polynomials the continuous extension is the original coefficient
followed by expansion. -/
theorem ordinaryLift_of (p : P[d+l]) :
    ordinaryLift G (AdicCompletion.of _ _ p) =
      expand.app G.presentation.habiroEnvelope
        (G.presentation.toHabiroEnvelope (algebraMap _ _ p)) := by
  let c := CompletionPair.localPolynomial G.presentation.toPresentation ⟨d+l, ⟨AlgEquiv.refl⟩⟩
  apply (mixed G.presentation).injective
  refine ((mixed G.presentation).apply_symm_apply
    (c.mixedEquiv (G.fromAdic (algebraMap _ (A(G)) p)))).trans ?_
  exact (congrArg c.mixedEquiv (G.exists_fromAdic.exists.choose_spec.1 p)).trans
    ((c.mixedEquiv.commutes p).trans (mixed_of G.presentation p).symm)

/-- At a fixed pair of precisions the extension only sees a finite
ordinary jet. -/
theorem ordinaryLift_continuous (i : ℕ × ℕ) :
    ∃ m : ℕ, ∀ z : A(G), AdicCompletion.evalₐ _ m z = 0 →
      (mixed G.presentation (ordinaryLift G z)).val i = 0 := by
  let c := CompletionPair.localPolynomial G.presentation.toPresentation ⟨d+l, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨m, hm⟩ := G.exists_fromAdic.exists.choose_spec.2 i
  refine ⟨m, fun z hz => ?_⟩
  exact (congrArg (fun t : G.presentation.fractional.mixedLimit => t.val i)
    ((mixed G.presentation).apply_symm_apply (c.mixedEquiv (G.fromAdic z)))).trans (hm z hz)

end

end Masullo.ADII.Scholze.RelativeTotal
