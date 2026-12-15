module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Reduction
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial.Derived
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-!
ADII v1, Proposition 10.1.1 and Lemma 10.4.1, pp. 33, 35–36.
Complete, Lemma I.3.1.2.1 and Proposition I.3.2.1.3, pp. 74–75, 84.

A change of envelopes inducing an isomorphism modulo h on h-regular
coefficients induces an isomorphism after derived Taylor completion.
We pass through the colimit on generating sets before forming the cone.
-/

noncomputable section
namespace Masullo.ADII.Hab.EnlargedTaylor

open CategoryTheory Limits _root_.Masullo.ADII.Affine
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "H" => algebraMap S Habiro h
local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "U₀" => forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) (ModuleCat Habiro)

-- The map to the specified iterated limit is an equivalence modulo h.
-- Apply Taylor completion to compare it to the original double completion.
private theorem compare_totals (A : SmoothZ) {K C T : D}
    (f : derivedTotal habiroData A ⟶ K) (hf : IsIso ((derivedReduction H).map f))
    (hC : IsCyclotomicCompletion K C) (hT : IsTaylorCompletion C T) :
    Nonempty (T ≅ taylorRestrictedCochains A) := by
  let g := f ≫ hC.unit ≫ hT.unit
  have hg : IsIso ((derivedReduction H).map g) := by
    have hc := hC.unit_reduction isTaylorOrCyclotomic_h (le_refl 1)
    have ht := hT.unit_reduction 1
    rw [pow_one] at hc ht
    unfold g
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have := isIso_taylorCompletionFunctor_map hg
  have := isIso_taylorCompletionUnit_app
    (taylorCompletion_complete hT _ (Ideal.mem_span_singleton_self _))
  obtain ⟨e⟩ := taylor_comparison A (isCyclotomicCompletion_obj _) (isTaylorCompletion_obj _)
  exact ⟨asIso (taylorCompletionUnit.app T) ≪≫ (asIso (taylorCompletionFunctor.map g)).symm ≪≫
    taylorCompletionCyclotomicIso.app (derivedTotal habiroData A) ≪≫ e⟩

private def stageCocone (F : EnvelopeData) (A : SmoothZ) (a : SimplexCategory) :=
  (U₀).mapCocone (((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a).mapCocone
    (colimit.cocone (stages F A)))

private def stageColimit (F : EnvelopeData) (A : SmoothZ) (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone (stageCocone F A a)) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a)
      (colimit.isColimit (stages F A)))

private theorem colimit_reduction {F : EnvelopeData} {A : SmoothZ}
    (ι : stages habiroData A ⟶ stages F A)
    (hr : ∀ V a, Reduction H ((U₀).map ((ι.app V).app a))) (a : SimplexCategory) :
    Reduction H ((U₀).map ((colimMap ι).app a)) := by
  let := generatingSets_filtered A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a
  refine Reduction.filtered (stageColimit habiroData A a) (stageColimit F A a)
    (Functor.whiskerRight (Functor.whiskerRight ι ev) U₀) (fun V => hr V a) _ ?_
  intro V
  exact (ev ⋙ U₀).map_comp _ _ |>.symm.trans
    ((congrArg (ev ⋙ U₀).map (ι_colimMap ι V)).trans ((ev ⋙ U₀).map_comp _ _))

private theorem compare_stages {F : EnvelopeData} (A : SmoothZ)
    (ι : stages habiroData A ⟶ stages F A)
    (hr : ∀ V a, Reduction H ((U₀).map ((ι.app V).app a)))
    {C T : D} (hC : IsCyclotomicCompletion (derivedTotal F A) C) (hT : IsTaylorCompletion C T) :
    Nonempty (T ≅ taylorRestrictedCochains A) := by
  let g : totalComplex habiroData A ⟶ totalComplex F A :=
    (AlgebraicTopology.alternatingCofaceMapComplex _).map (Functor.whiskerRight (colimMap ι) U₀)
  let f := HomologicalComplex.extendMap g ComplexShape.embeddingUpNat
  refine compare_totals A (DerivedCategory.Q.map f) ?_ hC hT
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished f)
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
      (Reduction.cone (g := g) (fun n => colimit_reduction ι hr ⦋n⦌))

private theorem presentation_ext {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hfg : f.toRingHom = g.toRingHom) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  have he : f = g := TauCeti.PreLambdaHom.ext (RingHom.congr_fun hfg)
  subst g
  rfl

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. A natural map from the original
envelopes that is an equivalence modulo h on regular terms transports the
Taylor comparison of Proposition 10.1.1 to the new envelope data. -/
public theorem comparison (F : EnvelopeData)
    (ι : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      U.habiroEnvelope ⟶ F.obj U)
    (hn : ∀ {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
      {U : ToricPresentation e R} {V : ToricPresentation k R'}
      (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ V.J),
      ToricPresentation.habiroEnvelopeMap g ≫ ι V = ι U ≫ F.map g hg)
    (hr : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
      Reduction H ((U₀).map (ι U)))
    (A : SmoothZ) {C T : D} (hC : IsCyclotomicCompletion (derivedTotal F A) C)
    (hT : IsTaylorCompletion C T) : Nonempty (T ≅ taylorRestrictedCochains A) := by
  let finite (V : generatingSets A.obj) : cech habiroData (stage A V) ⟶ cech F (stage A V) :=
    { app a := ι ((stage A V).blocks a.len)
      naturality _ _ f := hn (blockPresentationMap (stage A V) f.toOrderHom)
        (blockPresentationMap_J (stage A V) _) }
  refine compare_stages A ⟨finite, ?_⟩ (fun V a => hr ((stage A V).blocks a.len)) hC hT
  intro V W i
  apply NatTrans.ext
  funext a
  let hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ W.val := fun _ hx => leOfHom i hx
  let v := labelMap (𝟙 A) V W hw
  obtain ⟨g, hgJ, hg, eg⟩ := substitution_app F (stage A V) (stage A W) _ v
    (stage_eval_labelMap (𝟙 A) V W hw) a
  obtain ⟨p, hpJ, hp, ep⟩ := substitution_app habiroData (stage A V) (stage A W) _ v
    (stage_eval_labelMap (𝟙 A) V W hw) a
  have he : p = g := presentation_ext (hp.trans hg.symm)
  subst p
  change (stageMap habiroData (𝟙 A) V W hw).app a ≫ (finite W).app a =
    (finite V).app a ≫ (stageMap F (𝟙 A) V W hw).app a
  unfold stageMap
  rw [ep, eg]
  exact hn g hgJ

end Masullo.ADII.Hab.EnlargedTaylor
