module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Basis
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Iterated
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Alexander
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineFibres.Acyclic

/-!
# First-level chart cochains and ordinary crystalline sections

ADII v1, Theorem 8.2.1, p. 18 and GB v1, Proposition 5.2.1, p. 28.
On the indicated whole-open subdiagram of the labelled site the system of
additive sections is isomorphic to evaluation of the ordinary GB structure
crystal. Thus its ordinary Čech–Alexander complex computes the crystalline
sections of the affine open. The resolved comparison is made on the whole diagram
of labelled affine opens. Identifying the resulting outer derived limit
with the global crystalline derived functor remains separate.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Limits Opposite AlgebraicGeometry Descent Masullo.ADII.Affine
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ

open Crystalline
local notation "Z₀" => botDPRing ℤ
local notation "ModZ" => (ModuleCat Z₀ : Type 2)
attribute [local instance] finiteType HasDerivedCategory.standard ModuleCat.hasLimitsOfShape

section Charts

variable {Y : SmSch} (L : LabelledOpen Y)

/-- The GB structure sheaf on the affine crystalline site over this open. -/
@[expose] def structureOn := (AffineCris.structureModule (base (affine L))).sheaf

/-- The system obtained by restricting the GB structure crystal to the
tensor-power presentations, with their positive factorial precisions. -/
@[expose] def gbSections : Idx ⥤ ModZ :=
  (AffineCris.evaluate (gbNerve (affine L) L.V)).obj (structureOn L)

private theorem fixed_base {i j : Idx} (f : i ⟶ j) :
    (Index.subst ((fixed L).map f).unop.hom).base = 𝟙 (affine L) := by
  apply ObjectProperty.hom_ext
  change Y.obj.presheaf.map (homOfLE (le_refl L.U.val)).op = 𝟙 _
  rw [show homOfLE (le_refl L.U.val) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Y.obj.presheaf.map_id]

private def compareAt (i : Idx) :
    ((fixed L ⋙ coefficients Y).obj i : Type 1) ≃+
      ((forget₂ ModZ Ab).obj ((gbSections L).obj i) : Type 1) :=
  AddEquiv.ulift.trans ((finiteEquiv (affine L) L.V i).toAddEquiv.trans AddEquiv.ulift.symm)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The additive sheaf of the actual
induced site on one labelled chart, in the classical universe, agrees with
the GB coefficient system by a natural isomorphism. -/
theorem chart_iso :
    Nonempty (chartSections L ≅ gbSections L ⋙ forget₂ ModZ Ab) := by
  refine ⟨(chartSections_iso L).some.symm ≪≫
    NatIso.ofComponents (fun i => (compareAt L i).toAddCommGrpIso) ?_⟩
  intro i j f
  ext x
  exact ULift.ext (finiteEquiv_natural (affine L) L.V f
    (Index.subst ((fixed L).map f).unop.hom) (fixed_base L f) rfl x.down)

/-- Passage from additive groups to the integer modules used by the GB resolution. -/
@[expose] def integers : ModZ ≌ Ab := by
  letI : (forget₂ ModZ Ab).IsEquivalence :=
    inferInstanceAs (forget₂ (ModuleCat.{1} ℤ) Ab).IsEquivalence
  exact (forget₂ ModZ Ab).asEquivalence

/-- First-level chart sections as modules over the trivial PD base. -/
@[expose] def chartCoefficients : Idx ⥤ ModZ := chartSections L ⋙ integers.inverse

/-- The coefficient comparison in the category used for GB cochains. -/
theorem chartModules_iso : Nonempty (chartCoefficients L ≅ gbSections L) :=
  ⟨Functor.isoWhiskerRight (chart_iso L).some integers.inverse ≪≫
    Functor.isoWhiskerLeft (gbSections L) integers.unitIso.symm⟩

/-- The ordinary alternating complex after taking the inverse limit in n. -/
@[expose] def chartCochains := (AffineCris.cechAlexander ModZ).obj (chartCoefficients L)

/-- The affine structure sheaf in the comparison has an injective resolution. -/
theorem structure_resolution : Nonempty (InjectiveResolution (structureOn L)) :=
  (AffineCris.resolutions_exist (AffineCris.structureModule (base (affine L)))
    (gbNerve (affine L) L.V)).1

/-- Paper: Complete Theorem I.3.2.1.4, p. 84 and GB Proposition 5.2.1, p. 28.
At any fixed labelled affine open, ordinary first-level chart cochains compute
crystalline sections over the zero divided power ideal of the integers. -/
theorem chart_classical (I : InjectiveResolution (structureOn L)) :
    let Q := ComplexShape.embeddingUpNat.extendFunctor ModZ ⋙ DerivedCategory.Q
    Nonempty (Q.obj (chartCochains L) ≅ Q.obj (AffineCris.derivedSections I)) := by
  intro Q
  let A := affine L
  let F := AffineCris.structureModule (base A)
  have hF : AffineCris.IsCrystal F := AffineCris.structure_isCrystal _
  have hq : AffineCris.qcohaffine F := fun {_ _} f _ => hF f
  have hl := AffineCris.crystal_vanishingLimOne (present A L.V) (present_surjective A L.V) F hF
  obtain ⟨e, -⟩ :=
    (AffineCris.chaoticH (present A L.V) (present_surjective A L.V) F hq hl I).exists
  exact ⟨Q.mapIso ((AffineCris.cechAlexander ModZ).mapIso (chartModules_iso L).some) ≪≫ e.symm⟩

end Charts

section Derived
attribute [local instance] first_sheafify

open HomologicalComplex
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

variable {Y : SmSch} (L : LabelledOpen Y)

/-- Transport a resolution of the labelled diagram to the GB module diagram. -/
private def gbResolution (T : InjectiveResolution (chartSections L)) :
    InjectiveResolution (gbSections L) := by
  let W := (Functor.whiskeringRight Idx _ _).obj integers.inverse
  have := quasiIso_map_of_preservesHomology T.ι W
  let a := (singleMapHomologicalComplex W upN 0).inv.app (chartSections L)
  let b := (W.mapHomologicalComplex upN).map T.ι
  have h : QuasiIso (a ≫ b) := quasiIso_comp a b
  exact {
    cocomplex := (W.mapHomologicalComplex upN).obj T.cocomplex
    injective j := W.injective_obj (T.cocomplex.X j)
    ι := (CochainComplex.single₀ _).map (chartModules_iso L).some.inv ≫
      (singleMapHomologicalComplex W upN 0).inv.app (chartSections L) ≫
        (W.mapHomologicalComplex upN).map T.ι
    quasiIso := quasiIso_comp ((CochainComplex.single₀ _).map (chartModules_iso L).some.inv) (a ≫ b) (hφ' := h) }

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. For each labelled affine, restriction
from crystalline sections to the derived limit over all simplices and
factorial precisions is a quasi-isomorphism of actual complexes. -/
theorem chart_derived (I : InjectiveResolution (structureOn L))
    (T : InjectiveResolution (chartSections L)) :
    ∃ f : AffineCris.derivedSections I ⟶ (integers.inverse.mapHomologicalComplex upN).obj
      ((lim.mapHomologicalComplex upN).obj T.cocomplex), QuasiIso f := by
  let A := affine L
  let F := AffineCris.structureModule (base A)
  have hF : AffineCris.IsCrystal F := AffineCris.structure_isCrystal _
  have hq : AffineCris.qcohaffine F := fun {_ _} f _ => hF f
  let D := gbResolution L T
  obtain ⟨g, hg⟩ := AffineCris.exists_resolutionMap (gbNerve A L.V) F hq I D
  have hr := AffineCris.chaoticH_derived (present A L.V) (present_surjective A L.V)
    F hq I D g hg
  obtain ⟨f, hf, -⟩ := resolved_restriction (AffineCris.derivedSections I) D.cocomplex D.injective
    (AffineCris.restriction (gbNerve A L.V) I ≫ g) hr
  let e := (NatIso.mapHomologicalComplex
    (preservesLimitNatIso (J := Idx) integers.inverse) upN).app T.cocomplex
  have he : QuasiIso e.inv := inferInstance
  exact ⟨f ≫ e.inv, quasiIso_comp f e.inv (hφ' := he)⟩

end Derived

section Strict

open HomologicalComplex
attribute [local instance] first_sheafify Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts
local notation "Pos(" Y ")" => ObjectProperty.FullSubcategory (positive Y)

variable {Y : SmSch} (L : LabelledOpen Y)

/-- The ordinary coefficient comparison works for any injective resolution
of the entire simplex-precision diagram. -/
private theorem gb_edge (T : InjectiveResolution (gbSections L)) :
    QuasiIso (AffineCris.coefficientEdge (gbSections L) T.cocomplex (T.ι.f 0)
      T.ι_f_zero_comp_complex_d) := by
  obtain ⟨I⟩ := structure_resolution L
  let A := affine L
  let F := AffineCris.structureModule (base A)
  let N := gbNerve A L.V
  let E := AffineCris.evaluate N
  have hF : AffineCris.IsCrystal F := AffineCris.structure_isCrystal _
  have hq : AffineCris.qcohaffine F := fun {_ _} f _ => hF f
  have hl := AffineCris.crystal_vanishingLimOne (present A L.V) (present_surjective A L.V) F hF
  obtain ⟨g, hg⟩ := AffineCris.exists_resolutionMap N F hq I T
  let r := AffineCris.restriction N I
  have hr : QuasiIso (AffineCris.sectionEdge (AffineCris.derivedSections I) _ r) :=
    AffineCris.restriction_quasiIso (present A L.V) (present_surjective A L.V) F hq I
  have ht : QuasiIso ((AffineCris.totalAlexander ModZ).map g) := by
    apply (quasiIso_iff_comp_left (AffineCris.sectionEdge (AffineCris.derivedSections I) _ r) _).mp
    erw [AffineCris.sectionEdge_natural r (r ≫ g) (𝟙 _) g
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp]), Category.id_comp]
    exact AffineCris.chaoticH_derived (present A L.V) (present_surjective A L.V) F hq I T g hg
  have hc : QuasiIso (AffineCris.ordinaryEdge N I) :=
    AffineCris.ordinary_quasiIso (present A L.V) (present_surjective A L.V) F hq hl I
  have h := AffineCris.coefficientEdge_natural (D := gbSections L) (E := gbSections L)
    (K := (E.mapHomologicalComplex upN).obj I.cocomplex)
    (L := T.cocomplex) (E.map (I.ι.f 0)) (T.ι.f 0)
    ((E.map_comp _ _).symm.trans ((congrArg E.map I.ι_f_zero_comp_complex_d).trans (E.map_zero _ _)))
    T.ι_f_zero_comp_complex_d (𝟙 (gbSections L)) g (hg.trans (Category.id_comp _).symm)
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  erw [← h]
  exact quasiIso_comp (AffineCris.ordinaryEdge N I) ((AffineCris.totalAlexander ModZ).map g)

private def viewAt : ((Pos(Y))ᵒᵖ ⥤ Ab) ⥤ Idx ⥤ ModZ :=
  (Functor.whiskeringLeft _ _ Ab).obj (fixed L) ⋙
    (Functor.whiskeringRight Idx _ _).obj integers.inverse

private instance viewAt_additive : (viewAt L).Additive := by
  unfold viewAt
  infer_instance

private def viewIso : (viewAt L).obj (coefficients Y) ≅ gbSections L :=
  Functor.isoWhiskerRight (chartSections_iso L).some integers.inverse ≪≫ (chartModules_iso L).some

variable (D : InjectiveResolution (coefficients Y))

private def onChart : InjectiveResolution (gbSections L) := by
  let W := (Functor.whiskeringLeft _ _ Ab).obj (fixed L)
  let U := (Functor.whiskeringRight Idx _ _).obj integers.inverse
  have h : QuasiIso (((viewAt L).mapHomologicalComplex upN).map D.ι) :=
    quasiIso_map_of_preservesHomology D.ι (W ⋙ U)
  let a := (singleMapHomologicalComplex (viewAt L) upN 0).inv.app (coefficients Y)
  let b := ((viewAt L).mapHomologicalComplex upN).map D.ι
  have ht : QuasiIso (a ≫ b) := quasiIso_comp a b
  exact {
    cocomplex := ((viewAt L).mapHomologicalComplex upN).obj D.cocomplex
    injective j := U.injective_obj_of_injective (fixed_injective Y L (D.cocomplex.X j))
    ι := (CochainComplex.single₀ _).map (viewIso L).inv ≫ a ≫ b
    quasiIso := quasiIso_comp _ _ (hφ' := ht) }

private theorem onChart_zero :
    (viewIso L).hom ≫ (onChart L D).ι.f 0 = (viewAt L).map (D.ι.f 0) := by
  dsimp only [onChart]
  erw [comp_f, comp_f, CochainComplex.single₀_map_f_zero, singleMapHomologicalComplex_inv_app_self]
  change (viewIso L).hom ≫ (viewIso L).inv ≫
    (𝟙 _ ≫ (viewAt L).map (𝟙 _)) ≫ (viewAt L).map (D.ι.f 0) = _
  rw [Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

private theorem view_edge (P : Idx ⥤ ModZ) (K : CochainComplex (Idx ⥤ ModZ) ℕ)
    (a : P ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0) (s : P ≅ gbSections L)
    (T : InjectiveResolution (gbSections L)) (e : K ≅ T.cocomplex)
    (he : a ≫ e.hom.f 0 = s.hom ≫ T.ι.f 0) :
    QuasiIso (AffineCris.coefficientEdge P K a h) := by
  have ht := gb_edge L T
  have eq := AffineCris.coefficientEdge_natural (D := P) (E := gbSections L) (K := K)
    (L := T.cocomplex) a (T.ι.f 0) h T.ι_f_zero_comp_complex_d s.hom e.hom he
  apply (quasiIso_iff_comp_right _ ((AffineCris.totalAlexander ModZ).map e.hom)).mp
  rw [eq]
  exact quasiIso_comp _ _ (hφ' := ht)

private def charts (Y : SmSch) : ((Pos(Y))ᵒᵖ ⥤ Ab) ⥤ LabelledOpen Y ⥤ Idx ⥤ ModZ :=
  (Functor.whiskeringLeft _ _ _).obj (assemble Y) ⋙ Functor.curry ⋙
    (Functor.whiskeringRight _ _ _).obj
      ((Functor.whiskeringRight Idx _ _).obj integers.inverse)

private instance charts_zero (Y : SmSch) : (charts Y).PreservesZeroMorphisms where
  map_zero X Z := NatTrans.ext (funext fun L => (viewAt L).map_zero X Z)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Ordinary chart cochains as a strict
diagram on all labelled affine opens. Its value at L is chartCochains L. -/
@[expose] def ordinary (Y : SmSch) : LabelledOpen Y ⥤ CochainComplex ModZ ℕ :=
  Functor.curry.obj (assemble Y ⋙ (indexSections Y).obj (additive Y) ⋙ integers.inverse) ⋙
    AffineCris.cechAlexander ModZ

private def towers := (((charts Y).mapHomologicalComplex upN).obj D.cocomplex).asFunctor

private def ordinaryIso (Y : SmSch) :
    ordinary Y ≅ (charts Y).obj (coefficients Y) ⋙ AffineCris.cechAlexander ModZ :=
  Functor.isoWhiskerRight (Functor.curry.mapIso
    (Functor.isoWhiskerLeft (assemble Y) (Functor.isoWhiskerRight
      (coefficients_iso Y).some.symm integers.inverse))) _

private def edgeOfDiagram (P : LabelledOpen Y ⥤ Idx ⥤ ModZ)
    (K : CochainComplex (LabelledOpen Y ⥤ Idx ⥤ ModZ) ℕ) (a : P ⟶ K.X 0)
    (ha : a ≫ K.d 0 1 = 0) :
    P ⋙ AffineCris.cechAlexander ModZ ⟶ K.asFunctor ⋙ AffineCris.totalAlexander ModZ where
  app M := AffineCris.coefficientEdge (P.obj M) (K.asFunctor.obj M)
    (a.app M) (NatTrans.congr_app ha M)
  naturality {M N} f :=
    (AffineCris.coefficientEdge_natural (K := K.asFunctor.obj M) (L := K.asFunctor.obj N)
      (a.app M) (a.app N) (NatTrans.congr_app ha M) (NatTrans.congr_app ha N)
      (P.map f) (K.asFunctor.map f) (a.naturality f).symm).symm

private def rightEdge :
    (charts Y).obj (coefficients Y) ⋙ AffineCris.cechAlexander ModZ ⟶
      towers D ⋙ AffineCris.totalAlexander ModZ :=
  edgeOfDiagram _ (((charts Y).mapHomologicalComplex upN).obj D.cocomplex)
    ((charts Y).map (D.ι.f 0)) (((charts Y).map_comp _ _).symm.trans
      ((congrArg (charts Y).map D.ι_f_zero_comp_complex_d).trans ((charts Y).map_zero _ _)))

private theorem rightEdge_quasiIso : QuasiIso ((rightEdge D).app L) := by
  let K := ((charts Y).mapHomologicalComplex upN).obj D.cocomplex
  let a : (charts Y).obj (coefficients Y) ⟶ K.X 0 := (charts Y).map (D.ι.f 0)
  have h : a ≫ K.d 0 1 = 0 := ((charts Y).map_comp _ _).symm.trans
    ((congrArg (charts Y).map D.ι_f_zero_comp_complex_d).trans ((charts Y).map_zero _ _))
  let e : K.asFunctor.obj L ≅ (onChart L D).cocomplex := Iso.refl _
  have he : a.app L ≫ e.hom.f 0 = (viewIso L).hom ≫ (onChart L D).ι.f 0 :=
    (Category.comp_id (a.app L)).trans (onChart_zero L D).symm
  exact view_edge L _ (K.asFunctor.obj L) (a.app L) (NatTrans.congr_app h L)
    (viewIso L) (onChart L D) e he

private def coneMap (K : CochainComplex (Idx ⥤ ModZ) ℕ) :
    ((Functor.const Idx).mapHomologicalComplex upN).obj
      ((lim.mapHomologicalComplex upN).obj K) ⟶ K where
  f p := (limit.cone (K.X p)).π
  comm' p q _ := NatTrans.ext (funext fun i => (limit.map_π (K.d p q) i).symm)

private def leftEdge : towers D ⋙ lim.mapHomologicalComplex upN ⟶
    towers D ⋙ AffineCris.totalAlexander ModZ where
  app M := AffineCris.sectionEdge _ _ (coneMap ((towers D).obj M))
  naturality {M N} f := by
    symm
    apply AffineCris.sectionEdge_natural
    apply HomologicalComplex.hom_ext
    intro p
    exact NatTrans.ext (funext fun i => (limit.map_π (((towers D).map f).f p) i).symm)

private theorem leftEdge_quasiIso : QuasiIso ((leftEdge D).app L) := by
  exact resolved_limit ((towers D).obj L) (fun j => (onChart L D).injective j)

private def innerIso :
    (((inner Y).mapHomologicalComplex upN).obj D.cocomplex).asFunctor ⋙
      integers.inverse.mapHomologicalComplex upN ≅ towers D ⋙ lim.mapHomologicalComplex upN :=
  NatIso.ofComponents (fun M =>
    (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := Idx) integers.inverse) upN).app
      ((((Functor.whiskeringLeft _ _ Ab).obj (fixed M)).mapHomologicalComplex upN).obj
        D.cocomplex)) (by
      intro M N f
      apply HomologicalComplex.hom_ext
      intro p
      exact (preservesLimitNatIso (J := Idx) integers.inverse).hom.naturality
        ((Functor.curry.obj (assemble Y ⋙ D.cocomplex.X p)).map f))

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The ordinary chart computation
compares to the single global resolution by natural cochain maps over
all labelled opens, using the resolved GB total complex as common target. -/
theorem chart_comparison :
    let K := ((inner Y).mapHomologicalComplex upN).obj D.cocomplex
    ∃ (Z : LabelledOpen Y ⥤ CochainComplex ModZ ℕ)
      (u : K.asFunctor ⋙ integers.inverse.mapHomologicalComplex upN ⟶ Z)
      (v : ordinary Y ⟶ Z), ∀ M, QuasiIso (u.app M) ∧ QuasiIso (v.app M) := by
  refine ⟨towers D ⋙ AffineCris.totalAlexander ModZ, (innerIso D).hom ≫ leftEdge D,
    (ordinaryIso Y).hom ≫ rightEdge D, fun M => ?_⟩
  exact ⟨quasiIso_comp ((innerIso D).hom.app M) _ (hφ' := leftEdge_quasiIso M D),
    quasiIso_comp ((ordinaryIso Y).hom.app M) _ (hφ' := rightEdge_quasiIso M D)⟩

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. A single complex on the entire category
of labelled opens computes the left hand side of the first-level comparison.
In each degree the diagram is injective. At every label, evaluation computes
the GB crystalline sections of its affine open. The comparison with the
ordinary chart cochains is natural on the entire category of labels. -/
theorem first_affine_sections (Y : SmSch) :
    let J := (firstLevel Y).ι.inducedTopology (zariski Y)
    letI : HasSheafify J Ab := first_sheafify Y
    let O : Sheaf J Ab := ⟨_, first_isSheaf Y⟩
    ∃ (I : CochainComplex (Sheaf J Ab) ℕ)
      (u : (CochainComplex.single₀ _).obj O ⟶ I), QuasiIso u ∧ (∀ j, Injective (I.X j)) ∧
      ∃ K : CochainComplex (LabelledOpen Y ⥤ Ab) ℕ,
        (∀ j, Injective (K.X j)) ∧
        Nonempty ((GlobalCris.toDerivedPlus _).obj
          (((sheafToPresheaf J Ab ⋙ lim).mapHomologicalComplex upN).obj I) ≅
          (GlobalCris.toDerivedPlus _).obj ((lim.mapHomologicalComplex upN).obj K)) ∧
        (∃ (Z : LabelledOpen Y ⥤ CochainComplex ModZ ℕ)
          (a : K.asFunctor ⋙ integers.inverse.mapHomologicalComplex upN ⟶ Z)
          (b : ordinary Y ⟶ Z), ∀ M, QuasiIso (a.app M) ∧ QuasiIso (b.app M)) ∧
        ∀ (L : LabelledOpen Y) (R : InjectiveResolution (structureOn L)),
          ∃ f : AffineCris.derivedSections R ⟶
            ((((evaluation _ Ab).obj L ⋙ integers.inverse).mapHomologicalComplex upN).obj K),
            QuasiIso f := by
  obtain ⟨I, D, hi, ⟨e⟩⟩ := first_iterated_limit Y
  refine ⟨I.cocomplex, I.ι, I.quasiIso, I.injective,
    ((inner Y).mapHomologicalComplex upN).obj D.cocomplex, hi,
    ⟨(GlobalCris.toDerivedPlus _).mapIso e⟩, chart_comparison D, ?_⟩
  intro L R
  obtain ⟨T, ht⟩ := chart_resolution Y L D
  have h := chart_derived L R T
  rw [ht] at h
  exact h

end Strict

end Masullo.ADII.Site.FirstComparison
