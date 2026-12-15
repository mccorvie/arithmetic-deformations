module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Derived
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Hypercohomology of the relative diagrams.

Sheafification on the affine étale basis followed by the equivalence with
the small site realizes the universal property used in §9.3. The explicit
choices below reproduce the two choices in `Sec9e2`. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.GlobalFibre

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex DerivedCategory
open Masullo.ADII.Higher
attribute [local instance] HasDerivedCategory.standard
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat

section Resolutions

/-- Every nonnegative complex admits a nonnegative resolution by injectives
in an abelian category with enough injectives. -/
theorem exists_injective {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (K : CochainComplex C ℕ) :
    ∃ (I : CochainComplex C ℕ) (i : K ⟶ I), QuasiIso i ∧ ∀ n, Injective (I.X n) := by
  let e := ComplexShape.embeddingUpIntGE 0
  obtain ⟨L, i, hi, hL, hL0⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let F := e.extendFunctor C
  let φ : K ⟶ HomologicalComplex.truncGE' L e := F.preimage (i ≫ HomologicalComplex.πTruncGE L e)
  have hφ : HomologicalComplex.extendMap φ e = i ≫ HomologicalComplex.πTruncGE L e :=
    F.map_preimage _
  refine ⟨HomologicalComplex.truncGE' L e, φ, ?_, fun n => ?_⟩
  · rw [← HomologicalComplex.quasiIso_extendMap_iff φ e, hφ]
    infer_instance
  · have e1 : L.X (e.f n) ≅ (HomologicalComplex.truncGE L e).X (e.f n) :=
      HomologicalComplex.Hom.isoApp (asIso (HomologicalComplex.πTruncGE L e)) (e.f n)
    exact Injective.of_iso
      (e1 ≪≫ HomologicalComplex.extendXIso (HomologicalComplex.truncGE' L e) e rfl) (hL _)

private theorem adj_object_iso {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P : C} {K : D}
    (u : P ⟶ G.obj K)
    (hu : ∀ L, Function.Bijective (fun f : K ⟶ L => u ≫ G.map f)) :
    Nonempty (F.obj P ≅ K) := by
  let f := (adj.homEquiv _ _).symm u
  obtain ⟨g, hg⟩ := (hu _).surjective (adj.unit.app P)
  change u ≫ G.map g = _ at hg
  have hf : adj.unit.app P ≫ G.map f = u := (adj.homEquiv _ _).apply_symm_apply u
  refine ⟨⟨f, g, (adj.homEquiv _ _).injective ?_, (hu _).injective ?_⟩⟩
  · rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
      ← Category.assoc, hf, hg, G.map_id]
    exact (Category.comp_id _).symm
  · rw [Functor.map_comp, ← Category.assoc, hg, hf, G.map_id, Category.comp_id]

end Resolutions

section Basis

variable (X : Scheme.{0}) (B : Type) [CommRing B]

/-- Sheafification from the affine basis to the small étale site. -/
@[expose] def sheafify :=
  presheafToSheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} B) ⋙
    (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} B)).functor

/-- Its right adjoint is the chart restriction of §9.3. -/
def chartAdj : sheafify X B ⊣ relRestrictCharts X B :=
  (sheafificationAdjunction (Scheme.AffineEtale.topology X) (ModuleCat.{0} B)).comp
    (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} B)).toAdjunction

instance sheafifyLimits : PreservesFiniteLimits (sheafify X B) := by
  unfold sheafify
  infer_instance

instance sheafifyColimits : PreservesFiniteColimits (sheafify X B) := by
  unfold sheafify
  infer_instance

instance sheafifyAdditive : (sheafify X B).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Evaluation of a sheaf at the identity chart. -/
@[expose] def sectionsFunctor :=
  let Xid : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} B) ⋙ (evaluation _ _).obj (op Xid)

instance sectionsAdditive : (sectionsFunctor X B).Additive := by
  unfold sectionsFunctor
  infer_instance

end Basis

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] {B : Type} [CommRing B]

section Choices

variable (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)

/-- Identify the chosen universal sheaf complex with termwise sheafification. -/
theorem sheafify_iso_choice :
    Nonempty (((sheafify X B).mapHomologicalComplex upN).obj (relChartComplex f G) ≅
      (exists_relEtaleComplex f G).choose) := by
  obtain ⟨u, hu⟩ := (exists_relEtaleComplex f G).choose_spec
  have : (relRestrictCharts X B).Additive := by unfold relRestrictCharts; infer_instance
  exact adj_object_iso ((chartAdj X B).mapHomologicalComplexAdjunction upN) u hu

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Derived sections with the choices of
`relEtaleComplex` and `relEtaleSections` written out. -/
@[expose] def chartSections : DerivedCategory (ModuleCat.{0} B) :=
  let I := (exists_injective (exists_relEtaleComplex f G).choose).choose
  Q.obj ((((sectionsFunctor X B).mapHomologicalComplex upN).obj I).extend extN)

/-- Compute these sections on a resolution of the explicit sheafification. -/
theorem chartSections_resolution :
    ∃ (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)
      (i : ((sheafify X B).mapHomologicalComplex upN).obj (relChartComplex f G) ⟶ I),
      QuasiIso i ∧ (∀ n, Injective (I.X n)) ∧
      chartSections f G = Q.obj ((((sectionsFunctor X B).mapHomologicalComplex upN).obj I).extend
        extN) := by
  obtain ⟨e⟩ := sheafify_iso_choice f G
  obtain ⟨i, hi, hI⟩ := (exists_injective (exists_relEtaleComplex f G).choose).choose_spec
  exact ⟨_, e.hom ≫ i, inferInstance, hI, rfl⟩

end Choices

section Diagrams

variable {G H : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}

/-- A natural cochain map on smooth algebras, evaluated at all relative charts. -/
@[expose] def chartMap (i : G ⟶ H) : relChartComplex f G ⟶ relChartComplex f H where
  f n := Functor.whiskerLeft (relChartRings f) (Functor.whiskerRight i (eval _ _ n))
  comm' n m _ := by
    apply NatTrans.ext
    funext U
    exact (i.app ((relChartRings f).obj U)).comm n m

/-- A quasi-isomorphism on every chart gives a quasi-isomorphism of the
associated complexes of étale sheaves. -/
theorem chartMap_quasiIso (i : G ⟶ H)
    (hi : ∀ U, QuasiIso (i.app ((relChartRings f).obj U))) :
    QuasiIso (((sheafify X B).mapHomologicalComplex upN).map (chartMap f i)) := by
  have : QuasiIso (chartMap f i) :=
    (quasiIso_iff_evaluation _).mpr hi
  infer_instance

/-- Derived sections are invariant under a morphism of diagrams inducing
a quasi-isomorphism at each affine étale chart. -/
theorem chartSections_iso (i : G ⟶ H)
    (hi : ∀ U, QuasiIso (i.app ((relChartRings f).obj U))) :
    Nonempty (chartSections f G ≅ chartSections f H) := by
  obtain ⟨I, u, hu, hI, eu⟩ := chartSections_resolution f G
  obtain ⟨J, v, hv, hJ, ev⟩ := chartSections_resolution f H
  let a := ((sheafify X B).mapHomologicalComplex upN).map (chartMap f i)
  have ha : QuasiIso a := chartMap_quasiIso f i hi
  have : QuasiIso (extendMap u extN) := (quasiIso_extendMap_iff _ _).mpr hu
  have : QuasiIso (extendMap (a ≫ v) extN) := (quasiIso_extendMap_iff _ _).mpr inferInstance
  rw [eu, ev]
  exact Descent.eval_injective_iso (sectionsFunctor X B) (X := I) (Y := J)
    ((asIso (Q.map (extendMap u extN))).symm ≪≫ asIso (Q.map (extendMap (a ≫ v) extN)))

end Diagrams

end Masullo.ADII.Scholze.GlobalFibre
