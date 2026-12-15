module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Identity.Charts
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Adjunction.Additive
import StacksFrontier.CategoryTheory.Localization.DerivingAdjoints

/-!
# The affine étale left Kan extension in the relative construction

ADII v1, Theorem 9.3.1, p. 26. Compare the universal arrow of Sec9e2
with degreewise left Kan extension along the inclusion of affine charts,
followed by étale sheafification. The comparison applies to any smooth
scheme and any of the coefficient complexes in that section.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex

local notation "Mod₀" B:arg => (ModuleCat B : Type 1)
local notation "upN" => ComplexShape.up ℕ

section Kan

variable (X : Scheme.{0}) (B : Type) [CommRing B]

/-- The pointwise Kan extension exists without enlarging the coefficient
modules. Its indexing categories are essentially small. -/
theorem relChartHasPointwiseLan (F : X.AffineEtaleᵒᵖ ⥤ Mod₀ B) :
    (Scheme.AffineEtale.Spec X).op.HasPointwiseLeftKanExtension F := by
  intro U
  have := hasColimitsOfShape_of_essentiallySmall.{0}
    (CostructuredArrow (Scheme.AffineEtale.Spec X).op U) (Mod₀ B)
  infer_instance

attribute [local instance] relChartHasPointwiseLan

/-- Left Kan extension of a chart presheaf followed by sheafification
on the small étale site. -/
@[expose] def relChartKanSheafify :
    (X.AffineEtaleᵒᵖ ⥤ Mod₀ B) ⥤ Sheaf X.smallEtaleTopology (Mod₀ B) :=
  (Scheme.AffineEtale.Spec X).op.lan ⋙ presheafToSheaf X.smallEtaleTopology (Mod₀ B)

/-- The two adjunctions identify the right adjoint with the restriction
used in the defining property of the relative étale complex. -/
def relChartKanAdjunction : relChartKanSheafify X B ⊣ relRestrictCharts X B :=
  ((Scheme.AffineEtale.Spec X).op.lanAdjunction (Mod₀ B)).comp
    (sheafificationAdjunction X.smallEtaleTopology (Mod₀ B))

private theorem restrict_additive : (relRestrictCharts X B).Additive := ⟨by intros; rfl⟩

attribute [local instance] restrict_additive

/-- The Kan extension followed by sheafification is additive. -/
theorem relChartKanSheafify_additive : (relChartKanSheafify X B).Additive :=
  (relChartKanAdjunction X B).left_adjoint_additive

private theorem restrict_full : (relRestrictCharts X B).Full :=
  inferInstanceAs ((Scheme.AffineEtale.sheafEquiv X (Mod₀ B)).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology X) (Mod₀ B)).Full

private theorem restrict_faithful : (relRestrictCharts X B).Faithful :=
  inferInstanceAs ((Scheme.AffineEtale.sheafEquiv X (Mod₀ B)).inverse ⋙
    sheafToPresheaf (Scheme.AffineEtale.topology X) (Mod₀ B)).Faithful

private theorem adjointIso {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} [G.Full] [G.Faithful]
    (a : L ⊣ G) {P : C} {K : D} (u : P ≅ G.obj K) :
    ∃ e : L.obj P ≅ K, a.unit.app P ≫ G.map e.hom = u.hom := by
  refine ⟨L.mapIso u ≪≫ asIso (a.counit.app K), ?_⟩
  exact (a.homEquiv _ _).apply_symm_apply u.hom

private theorem universalComparison {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (a : L ⊣ G) {P : C} {K : D} (u : P ⟶ G.obj K)
    (hu : ∀ Y, Function.Bijective (fun f : K ⟶ Y => u ≫ G.map f)) :
    ∃ e : L.obj P ≅ K, a.unit.app P ≫ G.map e.hom = u := by
  let f := (a.homEquiv _ _).symm u
  have hf : a.unit.app P ≫ G.map f = u := (a.homEquiv _ _).apply_symm_apply _
  obtain ⟨g, hg : u ≫ G.map g = a.unit.app P⟩ := (hu _).2 (a.unit.app P)
  refine ⟨⟨f, g, (a.homEquiv _ _).injective ?_, (hu _).1 ?_⟩, hf⟩
  · rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, G.map_comp, ← Category.assoc,
      hf, hg, G.map_id]
    exact (Category.comp_id _).symm
  · change u ≫ G.map (g ≫ f) = u ≫ G.map (𝟙 K)
    rw [G.map_comp, ← Category.assoc, hg, hf, G.map_id, Category.comp_id]

end Kan

attribute [local instance] relChartKanSheafify_additive

/-- The Kan model and the complex chosen by Sec9e2 are isomorphic, with
the identification carrying the Kan and sheafification units to the
universal arrow in every degree. -/
theorem relChartKanSheafify_iso {X : Scheme.{0}} {R B : Type} [CommRing R] [CommRing B]
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (Mod₀ B) ℕ) :
    let h := exists_relEtaleComplex f G
    ∃ e : ((relChartKanSheafify X B).mapHomologicalComplex upN).obj
          (relChartComplex f G) ≅ h.choose, ∀ n,
      (relChartKanAdjunction X B).unit.app ((relChartComplex f G).X n) ≫
        (relRestrictCharts X B).map (e.hom.f n) = h.choose_spec.choose.f n := by
  have := restrict_additive X B
  let h := exists_relEtaleComplex f G
  let a := (relChartKanAdjunction X B).mapHomologicalComplexAdjunction upN
  obtain ⟨e, he⟩ := universalComparison a h.choose_spec.choose h.choose_spec.choose_spec
  exact ⟨e, fun n => congrArg (fun k => k.f n) he⟩

section Identity

variable (R : Type) [CommRing R]
local notation "X" => Spec (CommRingCat.of R)
local notation "L" => relChartKanSheafify X R

/-- For the original Sec9e functor the chosen universal complex on the
identity is concentrated in degree zero, where it is the sheafified
left Kan extension of the original zero-forms presheaf. -/
def relDeRham_identity_kanSingle :
    (exists_relEtaleComplex (𝟙 X) (relDeRham R)).choose ≅
      (CochainComplex.single₀ _).obj ((L).obj
        ((relChartComplex (𝟙 X) (relDeRham R)).X 0)) :=
  (relChartKanSheafify_iso (𝟙 X) (relDeRham R)).choose.symm ≪≫
    ((L).mapHomologicalComplex upN).mapIso (relChartComplex_identity_single R) ≪≫
    (singleMapHomologicalComplex L upN 0).app _

local notation "res" => relRestrictCharts X R
local notation "P" => relChartComplex (𝟙 X) (specifiedRelDeRham R)

/-- With the specified pullbacks, the sheafified Kan extension of the
entire complex is the function sheaf in degree zero. The unit is
the natural chart identification. -/
theorem specifiedRelDeRham_kanIso :
    ∃ e : ((L).mapHomologicalComplex upN).obj P ≅
        (CochainComplex.single₀ _).obj (identityFunctionsSheaf R), ∀ n,
      (relChartKanAdjunction X R).unit.app ((P).X n) ≫ (res).map (e.hom.f n) =
        (specifiedRelChartComplexIso R).hom.f n := by
  have := restrict_additive X R
  have := restrict_full X R
  have := restrict_faithful X R
  let a := (relChartKanAdjunction X R).mapHomologicalComplexAdjunction upN
  obtain ⟨e, he⟩ := adjointIso a (specifiedRelChartComplexIso R)
  exact ⟨e, fun n => congrArg (fun k => k.f n) he⟩

/-- The actual universal arrow furnished by Sec9e2 for the specified
de Rham pullbacks identifies the sheafified complex with the function
sheaf in degree zero. Its unit is the comparison on the affine basis. -/
theorem specifiedRelEtaleComplexIso :
    let h := exists_relEtaleComplex (𝟙 X) (specifiedRelDeRham R)
    ∃ a : h.choose ≅ (CochainComplex.single₀ _).obj (identityFunctionsSheaf R),
      h.choose_spec.choose ≫ ((res).mapHomologicalComplex upN).map a.hom =
        (specifiedRelChartComplexIso R).hom := by
  obtain ⟨a, ha⟩ := relChartKanSheafify_iso (𝟙 X) (specifiedRelDeRham R)
  obtain ⟨b, hb⟩ := specifiedRelDeRham_kanIso R
  refine ⟨a.symm ≪≫ b, ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  simp only [comp_f, Functor.mapHomologicalComplex_map_f, Iso.trans_hom, Iso.symm_hom]
  rw [← ha n, ← hb n, Category.assoc, ← Functor.map_comp, ← Category.assoc,
    ← comp_f, Iso.hom_inv_id, id_f, Category.id_comp (b.hom.f n)]

end Identity

end Masullo.ADII.Scholze
