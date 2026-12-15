module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.TaylorNerve.Coefficients
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-!
ADII v1, Theorem 10.5.1, p. 37 (`thm:hab-rat`, lines 2922–2925),
with (10.1.2) and Lemma 10.4.1. Complete, Theorem I.3.1.3.1, p. 76
(`1:thm:hab-rat`, lines 5620–5625).

At m = 1, compare the two enlarged nerves with the ordinary nerve of §7
over ℤ, before normalization. The comparison is natural in the entire
category of smooth rings. Its values on all finite stages are specified.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNerve

open CategoryTheory Limits _root_.Masullo.ADII.Affine

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory

/-- Termwise scalar extension to ℤ on the underlying cosimplicial modules. -/
@[expose] def specializeNerve {R : Type} [CommRing R] (φ : R →+* ℤ) :
    (SimplexCategory ⥤ CommAlgCat.{0} R) ⥤ (SimplexCategory ⥤ ModuleCat.{0} ℤ) :=
  (Functor.whiskeringRight _ _ _).obj (specialize φ)

local notation "L" => specializeNerve aug
local notation "D" => specializeNerve completedBaseAug

variable (ν : Enlargement) {A B : SmoothZ}

section Finite

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

private theorem presentation_ext {U : ToricPresentation e R} {V : ToricPresentation k R'}
    {f g : PresentationMap U.toAmbient U.J V.toAmbient V.J}
    (hfg : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have he : f = g := TauCeti.PreLambdaHom.ext (RingHom.congr_fun hfg)
      subst g
      rfl

/-- Paper: Complete §I.3.1.2. The special-fibre isomorphism on one
presentation, compatible with every simplex operator. -/
def finiteIso (U : ToricPresentation e R) :
    (L).obj (cech (enlargedData ν) U) ≅ (D).obj (finiteCech U) :=
  NatIso.ofComponents (fun a => coefficientIso (U.blocks a.len) ν) (by
    intro a b f
    refine coefficientIso_natural (U.blocks a.len) ν (blockPresentationMap U f.toOrderHom)
      (blockPresentationMap_J U _) ((finiteCech U).map f) ?_
    have he := (U.blocks a.len).exists_rename (U.blocks b.len)
      (ToricPresentation.blockIndex f.toOrderHom) (U.blockIndex_eval f.toOrderHom)
    have hg : blockPresentationMap U f.toOrderHom = he.choose :=
      presentation_ext ((blockPresentationMap_toRingHom U _).trans he.choose_spec.symm)
    rw [hg]
    rfl)

/-- The component on a simplex is the coefficient comparison on its blocks. -/
theorem finiteIso_app (U : ToricPresentation e R) (a : SimplexCategory) :
    (finiteIso ν U).hom.app a = (coefficientIso (U.blocks a.len) ν).hom := by
  unfold finiteIso
  rfl

/-- Paper: Complete (I.1.6.1.2), p. 42. For a smooth-ring morphism the
finite comparisons intertwine the two given substitutions, including when
several source labels have the same image. -/
theorem finiteIso_stageMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (L).map (stageMap (enlargedData ν) f V W hw) ≫ (finiteIso ν (stage B W)).hom =
      (finiteIso ν (stage A V)).hom ≫ (D).map (Affine.stageMap f V W hw) := by
  apply NatTrans.ext
  funext a
  rw [NatTrans.comp_app, NatTrans.comp_app, finiteIso_app, finiteIso_app]
  let v := labelMap f V W hw
  obtain ⟨g, hgJ, hg, eg⟩ := substitution_app (enlargedData ν) (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  obtain ⟨p, hp, ep⟩ := Affine.substitution_spec (stage A V) (stage B W) _ v
    (labelMap_eval f V W hw) a
  have he : p = g := presentation_ext (hp.trans hg.symm)
  subst p
  change (specialize aug).map ((stageMap (enlargedData ν) f V W hw).app a) ≫ _ =
    _ ≫ (specialize completedBaseAug).map ((Affine.stageMap f V W hw).app a)
  unfold stageMap
  rw [eg]
  exact coefficientIso_natural _ ν g hgJ ((Affine.stageMap f V W hw).app a) ep

end Finite

section Colimits

private def specializeColimit {R : Type} [CommRing R] (φ : R →+* ℤ)
    {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ (SimplexCategory ⥤ CommAlgCat.{0} R)) :
    IsColimit ((specializeNerve φ).mapCocone (colimit.cocone F)) := by
  apply evaluationJointlyReflectsColimits
  intro a
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} R)).obj a
  let U := forget₂ (CommAlgCat.{0} R) (AlgCat.{0} R) ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  have h : IsColimit (U.mapCocone (ev.mapCocone (colimit.cocone F))) := by
    apply isColimitOfReflects (forget (ModuleCat.{0} R))
    exact isColimitOfPreserves (forget (CommAlgCat.{0} R))
      (isColimitOfPreserves ev (colimit.isColimit F))
  exact isColimitOfPreserves (ModuleCat.extendScalars φ) h

variable (A)

private def stagesIso :
    stages (enlargedData ν) A ⋙ L ≅ Affine.stages A ⋙ D :=
  NatIso.ofComponents (fun V => finiteIso ν (stage A V)) (by
    intro V W i
    exact finiteIso_stageMap ν (𝟙 A) V W (fun _ hx => leOfHom i hx))

/-- Paper: Complete Lemma I.3.1.2.1 (proof), p. 74. At precision one the
filtered colimits of completed stages agree as cosimplicial ℤ-modules. -/
def commonIso : (L).obj (common (enlargedData ν) A) ≅ (D).obj (Affine.common A) :=
  letI := generatingSets_filtered A
  (specializeColimit aug (stages (enlargedData ν) A)).coconePointsIsoOfNatIso
    (specializeColimit completedBaseAug (Affine.stages A)) (stagesIso ν A)

/-- The map on the common nerve agrees with the finite isomorphism
on every colimit inclusion. -/
theorem ι_commonIso (V : generatingSets A.obj) :
    (L).map (colimit.ι (stages (enlargedData ν) A) V) ≫ (commonIso ν A).hom =
      (finiteIso ν (stage A V)).hom ≫ (D).map (colimit.ι (Affine.stages A) V) := by
  let := generatingSets_filtered A
  exact (specializeColimit aug (stages (enlargedData ν) A)).comp_coconePointsIsoOfNatIso_hom
    (specializeColimit completedBaseAug (Affine.stages A)) (stagesIso ν A) V

private theorem map_square {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
    {X Y Z T : C} {i : X ⟶ Y} {f : Y ⟶ T} {u : X ⟶ Z} {j : Z ⟶ T}
    (h : i ≫ f = u ≫ j) : F.map i ≫ F.map f = F.map u ≫ F.map j :=
  (F.map_comp i f).symm.trans ((congrArg F.map h).trans (F.map_comp u j))

-- Paste the finite square and the colimit squares before specializing the objects.
private theorem paste {C : Type*} [Category* C]
    {X Y X' Y' P Q P' Q' : C}
    {i : X ⟶ P} {j : Y ⟶ Q} {i' : X' ⟶ P'} {j' : Y' ⟶ Q'}
    {f : P ⟶ Q} {g : P' ⟶ Q'} {u : X ⟶ Y} {v : X' ⟶ Y'}
    {s : X ⟶ X'} {t : Y ⟶ Y'} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (hi : i ≫ f = u ≫ j) (hi' : i' ≫ g = v ≫ j')
    (ha : i ≫ a = s ≫ i') (hb : j ≫ b = t ≫ j') (hs : u ≫ t = s ≫ v) :
    i ≫ f ≫ b = i ≫ a ≫ g := by
  rw [← Category.assoc, hi, Category.assoc, hb, ← Category.assoc, hs,
    Category.assoc, ← hi', ← Category.assoc, ← ha, Category.assoc]

end Colimits

/-- Paper: Complete (I.1.6.1.2), p. 42, and Definition 7.1.1, p. 13.
The comparison is natural for the actual common maps. -/
theorem commonIso_natural (f : A ⟶ B) :
    (L).map (commonMap (enlargedData ν) f) ≫ (commonIso ν B).hom =
      (commonIso ν A).hom ≫ (D).map (Affine.commonMap f) := by
  let := generatingSets_filtered A
  apply (specializeColimit aug (stages (enlargedData ν) A)).hom_ext
  intro V
  obtain ⟨W, hw⟩ := exists_targetStage f V
  exact paste (map_square L (ι_commonMap (enlargedData ν) f V W hw))
    (map_square D (Affine.ι_commonMap f V W hw))
    (ι_commonIso ν A V) (ι_commonIso ν B W) (finiteIso_stageMap ν f V W hw)

/-- Paper: Complete Theorem I.3.1.3.1 (proof at m = 1), p. 76. For either
enlargement the nerve at q = 1 is naturally isomorphic to the ordinary
integral reduction of the §7 nerve, before taking cochains. -/
def nerveIso :
    Hab.commonFunctor (enlargedData ν) ⋙ specializeNerve aug ≅
      Affine.commonFunctor ⋙ specializeNerve completedBaseAug :=
  NatIso.ofComponents (commonIso ν) (fun f => commonIso_natural ν f)

/-- Evaluation of the natural isomorphism is the comparison specified on
finite stages by `ι_commonIso`. -/
theorem nerveIso_app (A : SmoothZ) : (nerveIso ν).app A = commonIso ν A := by
  unfold nerveIso
  rfl

end Masullo.ADII.Hab.TaylorNerve
