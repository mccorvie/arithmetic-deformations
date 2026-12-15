module

public import Masullo.AppendixA.SmallEtale.AugmentedRoofs
import Masullo.AppendixA.SmallEtale.RoofRestriction_Imports

/-! Complete, Appendix A.

ADI v1, §3.6. Restriction of the augmented comparison roofs between affine charts. -/

public section
noncomputable section
namespace Masullo.ADI.EtaleSite
open CategoryTheory AlgebraicGeometry Opposite
open Masullo.ADII (h)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

/-- Paper: Complete Proposition A.3.6.9, p. 503. Étale morphisms of schemes are closed under composition. -/
theorem etale_stable : MorphismProperty.IsStableUnderComposition (@AlgebraicGeometry.Etale.{0}) := by
  have : MorphismProperty.IsMultiplicative (@AlgebraicGeometry.Etale.{0}) := inferInstance
  exact this.toIsStableUnderComposition

/-- Paper: Complete Proposition A.3.6.9, p. 503. An étale object over V is viewed over U by
composing its structure map with the given étale arrow. -/
@[expose] def composeEtale {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) : V.Etale ⥤ U.Etale :=
  letI := etale_stable
  MorphismProperty.Over.map (P := @AlgebraicGeometry.Etale.{0}) ⊤ ha

section ComposeHelpers

/-- Membership in the small étale topology: every point of the target is hit by an
arrow of the sieve. -/
private theorem mem_smallEtale_iff {X : Scheme.{0}} (W : X.Etale) (R : Sieve W) :
    R ∈ X.smallEtaleTopology W ↔
      ∀ x : W.left, ∃ (Y : X.Etale) (f : Y ⟶ W) (y : Y.left), R f ∧ f.left y = x := by
  have := etale_stable
  have e : X.smallEtaleTopology =
      Pretopology.toGrothendieck (C := X.Etale) X.smallEtalePretopology :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X le_rfl
  have m := Scheme.mem_toGrothendieck_smallPretopology (P := @Etale) (Q := @Etale) W R
  rw [e]
  refine m.trans ⟨fun H x ↦ ?_, fun H x ↦ ?_⟩
  · obtain ⟨Y, f, y, h1, -, h3⟩ := H x
    exact ⟨Y, f, y, h1, h3⟩
  · obtain ⟨Y, f, y, h1, h3⟩ := H x
    exact ⟨Y, f, y, h1, inferInstance, h3⟩

private theorem composeEtale_obj_hom {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) (Y : V.Etale) :
    ((composeEtale a ha).obj Y).hom = Y.hom ≫ a := rfl

private theorem etale_hom_ext {X : Scheme.{0}} {Y Y' : X.Etale} {f g : Y ⟶ Y'}
    (h : f.left = g.left) : f = g :=
  MorphismProperty.Over.Hom.ext h

private theorem composeEtale_coverPreserving {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    CoverPreserving V.smallEtaleTopology U.smallEtaleTopology (composeEtale a ha) := by
  constructor
  intro W R hR
  rw [mem_smallEtale_iff] at hR ⊢
  intro x
  obtain ⟨Y, f, y, h1, h3⟩ := hR x
  exact ⟨(composeEtale a ha).obj Y, (composeEtale a ha).map f, y,
    Sieve.image_mem_functorPushforward _ _ h1, h3⟩

private theorem composeEtale_compatiblePreserving {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    CompatiblePreserving.{1} U.smallEtaleTopology (composeEtale a ha) := by
  have := etale_stable
  constructor
  intro F Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
  have h' : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := congrArg (fun k => k.left) h
  have hw : f₁.left ≫ Y₁.hom ≫ a = W.hom := MorphismProperty.Over.w f₁
  have e1 : Etale f₁.left :=
    MorphismProperty.of_postcomp _ (W' := @Etale) f₁.left (Y₁.hom ≫ a)
      (MorphismProperty.comp_mem _ _ _ Y₁.prop ha) (by rw [hw]; exact W.prop)
  let W' : V.Etale := MorphismProperty.Over.mk ⊤ (f₁.left ≫ Y₁.hom)
    (MorphismProperty.comp_mem _ _ _ e1 Y₁.prop)
  let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl
  have hw2 : f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom := by
    have a1 : g₁.left ≫ Z.hom = Y₁.hom := MorphismProperty.Over.w g₁
    have a2 : g₂.left ≫ Z.hom = Y₂.hom := MorphismProperty.Over.w g₂
    rw [← a1, ← a2]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.hom) h'.symm).trans (Category.assoc _ _ _)))
  let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left hw2
  let e : (composeEtale a ha).obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans hw.symm)
  have key := hx g₁' g₂' hg₁ hg₂ (etale_hom_ext h')
  have k1 : f₁ = e.inv ≫ (composeEtale a ha).map g₁' := etale_hom_ext rfl
  have k2 : f₂ = e.inv ≫ (composeEtale a ha).map g₂' := etale_hom_ext rfl
  rw [k1, k2, op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply,
    types_comp_apply]
  exact congrArg (F.obj.map e.inv.op) key

end ComposeHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. Composition preserves the small étale coverings. -/
theorem compose_continuous {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (composeEtale a ha).IsContinuous V.smallEtaleTopology U.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (composeEtale_compatiblePreserving a ha)
    (composeEtale_coverPreserving a ha)

/-- Paper: Complete Proposition A.3.6.9, p. 503. Inverse image of sheaves along an étale arrow
is restriction of the underlying presheaves by the étale composition functor. -/
def restrictSheaf {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh) ⥤ Sheaf V.smallEtaleTopology (ModuleCat.{0} Sh) :=
  letI := compose_continuous a ha
  (composeEtale a ha).sheafPushforwardContinuous (ModuleCat.{0} Sh) V.smallEtaleTopology U.smallEtaleTopology

/-- Paper: Complete Proposition A.3.6.9, p. 503. The restriction of module sheaves preserves zero maps. -/
theorem restrict_zero {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (restrictSheaf a ha).PreservesZeroMorphisms := by
  refine ⟨fun X Y ↦ ?_⟩
  apply Sheaf.hom_ext
  ext W : 2
  rfl

/-- Paper: Complete Proposition A.3.6.9, p. 503. Termwise small étale restriction on actual complexes. -/
def restrictComplex {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    CochainComplex (Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ ⥤
      CochainComplex (Sheaf V.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ :=
  letI := restrict_zero a ha
  (restrictSheaf a ha).mapHomologicalComplex (.up ℕ)

section FormsHelpers

/-- Composition with an étale arrow on the small affine étale sites. -/
private def affineCompose {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    V.AffineEtale ⥤ U.AffineEtale where
  obj W :=
    haveI := etale_stable
    (MorphismProperty.CostructuredArrow.mk ⊤ (W.hom ≫ a)
      (MorphismProperty.comp_mem _ _ _ W.prop ha) : U.AffineEtale)
  map {W₁ W₂} u := MorphismProperty.CostructuredArrow.homMk u.left trivial (by
    have hu : Scheme.Spec.map u.left ≫ W₂.hom = W₁.hom := u.w.trans (Category.comp_id _)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ a) hu)))
  map_id W := rfl
  map_comp u v := rfl

end FormsHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. Restriction of the ordinary de Rham augmentation
complex again represents ordinary de Rham forms. -/
theorem restrict_forms {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) (Ω : OrdinaryForms U) :
    ∃ Ω' : OrdinaryForms V, Nonempty ((restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) :=
  ⟨⟨(restrictComplex a ha).obj Ω.complex, fun W ↦ Ω.atAffine ((affineCompose a ha).obj W),
    fun W₁ W₂ u r ↦ Ω.natural _ _ ((affineCompose a ha).map u) r⟩, ⟨Iso.refl _⟩⟩

/-- Paper: Complete Proposition A.3.6.9, p. 503. The inverse image functor on augmented complexes
uses the identification of the restricted ordinary forms on V. -/
def restrictOver {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {Ω : OrdinaryForms U} {Ω' : OrdinaryForms V} (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) :
    Over Ω.complex ⥤ Over Ω'.complex :=
  Over.post (X := Ω.complex) (restrictComplex a ha) ⋙ Over.map e.hom

section LocalizationHelpers

/-- Composition with an étale arrow lifts coverings: it is cocontinuous. -/
private theorem composeEtale_isCocontinuous {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (composeEtale a ha).IsCocontinuous V.smallEtaleTopology U.smallEtaleTopology := by
  have := etale_stable
  constructor
  intro Y R hR
  rw [mem_smallEtale_iff] at hR ⊢
  intro x
  obtain ⟨W, f, w, hf, hx⟩ := hR x
  have hw : f.left ≫ Y.hom ≫ a = W.hom := MorphismProperty.Over.w f
  have e1 : Etale f.left :=
    MorphismProperty.of_postcomp _ (W' := @Etale) f.left (Y.hom ≫ a)
      (MorphismProperty.comp_mem _ _ _ Y.prop ha) (by rw [hw]; exact W.prop)
  let W' : V.Etale := MorphismProperty.Over.mk ⊤ (f.left ≫ Y.hom)
    (MorphismProperty.comp_mem _ _ _ e1 Y.prop)
  let g : W' ⟶ Y := MorphismProperty.Over.homMk f.left rfl
  let e : (composeEtale a ha).obj W' ≅ W := MorphismProperty.Over.isoMk (Iso.refl _)
    ((Category.id_comp _).trans hw.symm)
  refine ⟨W', g, w, ?_, hx⟩
  have hg : (composeEtale a ha).map g = e.hom ≫ f := etale_hom_ext (Category.id_comp _).symm
  change R.arrows ((composeEtale a ha).map g)
  rw [hg]
  exact R.downward_closed hf _

/-- Restriction of sheaves is additive. -/
private theorem restrictSheaf_additive {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (restrictSheaf a ha).Additive :=
  ⟨by
    intros
    apply Sheaf.hom_ext
    ext W : 2
    rfl⟩

/-- Restriction of sheaves preserves epimorphisms (local surjectivity is preserved by
the cocontinuous composition functor). -/
private theorem restrictSheaf_preservesEpis {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a) :
    (restrictSheaf a ha).PreservesEpimorphisms := by
  constructor
  intro X Y f hf
  have := composeEtale_isCocontinuous a ha
  rw [← Sheaf.isLocallySurjective_iff_epi'] at hf ⊢
  exact Presheaf.isLocallySurjective_whisker V.smallEtaleTopology U.smallEtaleTopology
    (composeEtale a ha) f.hom

/-- Restriction of sheaves preserves kernels (computed on presheaves). -/
private theorem restrictSheaf_preservesKernels {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {X Y : Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh)} (f : X ⟶ Y) :
    Limits.PreservesLimit (Limits.parallelPair f 0) (restrictSheaf a ha) := by
  have := compose_continuous a ha
  have : Limits.PreservesLimit (Limits.parallelPair f 0)
      (restrictSheaf a ha ⋙ sheafToPresheaf V.smallEtaleTopology (ModuleCat.{0} Sh)) :=
    Limits.preservesLimit_of_natIso _
      (Functor.sheafPushforwardContinuousCompSheafToPresheafIso (composeEtale a ha)
        (ModuleCat.{0} Sh) V.smallEtaleTopology U.smallEtaleTopology).symm
  exact Limits.preservesLimit_of_reflects_of_preserves _
    (sheafToPresheaf V.smallEtaleTopology (ModuleCat.{0} Sh))

/-- Restriction of complexes of sheaves preserves quasi-isomorphisms. -/
private theorem restrictComplex_quasiIso {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {K L : CochainComplex (Sheaf U.smallEtaleTopology (ModuleCat.{0} Sh)) ℕ} (f : K ⟶ L)
    (hf : QuasiIso f) : QuasiIso ((restrictComplex a ha).map f) := by
  have := restrict_zero a ha
  have := restrictSheaf_additive a ha
  have := restrictSheaf_preservesEpis a ha
  have := fun {X Y} (f : X ⟶ Y) ↦ restrictSheaf_preservesKernels a ha f
  have : (restrictSheaf a ha).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact HomologicalComplex.quasiIso_map_of_preservesHomology f (restrictSheaf a ha)

end LocalizationHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. Restriction descends to the localizations over
the two augmentations, with the natural comparison on unlocalized complexes. -/
theorem restrict_localization {V U : Scheme.{0}} (a : V ⟶ U) (ha : Etale a)
    {Ω : OrdinaryForms U} {Ω' : OrdinaryForms V} (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex) :
    ∃ F : (augmentedEquivalences Ω).Localization ⥤ (augmentedEquivalences Ω').Localization,
      Nonempty (localize Ω ⋙ F ≅ restrictOver a ha e ⋙ localize Ω') := by
  have hinv : (augmentedEquivalences Ω).IsInvertedBy (restrictOver a ha e ⋙ localize Ω') :=
    fun _ _ f hf ↦ (augmentedEquivalences Ω').Q_inverts _
      (restrictComplex_quasiIso a ha f.left hf)
  exact ⟨Localization.Construction.lift _ hinv,
    ⟨eqToIso (Localization.Construction.fac _ hinv)⟩⟩

/-- Paper: Complete Proposition A.3.6.9, p. 503. The localized frame change on U restricts to
the change between the inherited frames on V. Both horizontal maps represent the affine
changes on global sections via common augmented roofs. -/
theorem restrict_change {R R' : CommAlgCat.{0} S}
    (φ : R →ₐ[S] R') {d : Fin 2 → ℕ} (g : ∀ i, Chart S R (d i)) (g' : ∀ i, Chart S R' (d i))
    (hc : ∀ i, Inherited ⟨R,d i,g i⟩ ⟨R',d i,g' i⟩ φ) :
    let X := fun i ↦ (⟨R,d i,g i⟩ : AffineChart)
    let Y := fun i ↦ (⟨R',d i,g' i⟩ : AffineChart)
    let a := fibreMap (X := X 0) (Y := Y 0) φ
    let ha := etale_fibreMap (X := X 0) (Y := Y 0) φ (hc 0)
    let sectionsU := eval (Scheme.Etale.mk (𝟙 (fibre (X 0))))
    let sectionsV := eval (Scheme.Etale.mk (𝟙 (fibre (Y 0))))
    let Q := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh) ⋙ DerivedCategory.Q
    ∃ (Ω : OrdinaryForms (fibre (X 0))) (Ω' : OrdinaryForms (fibre (Y 0)))
      (e : (restrictComplex a ha).obj Ω.complex ≅ Ω'.complex)
      (L : ∀ i, AugmentedChart (X i) Ω) (M : ∀ i, AugmentedChart (Y i) Ω')
      (B : Over Ω.complex) (b : ∀ i, (L i).object ⟶ B)
      (c : ∀ i, (restrictOver a ha e).obj (L i).object ≅ (M i).object),
      (∀ i, augmentedEquivalences Ω (b i) ∧ augmentedEquivalences Ω' ((restrictOver a ha e).map (b i))) ∧
      (AffineChart.change (g 0) (g 1) ≫ Q.map (L 1).atGlobal.hom ≫ Q.map (sectionsU.map (b 1).left) =
        Q.map (L 0).atGlobal.hom ≫ Q.map (sectionsU.map (b 0).left)) ∧
      let b' := fun i ↦ (c i).inv ≫ (restrictOver a ha e).map (b i)
      AffineChart.change (g' 0) (g' 1) ≫ Q.map (M 1).atGlobal.hom ≫ Q.map (sectionsV.map (b' 1).left) =
        Q.map (M 0).atGlobal.hom ≫ Q.map (sectionsV.map (b' 0).left) := by sorry

section WitnessHelpers

/-- Composition with the identity étale arrow is isomorphic to the identity functor. -/
private def composeEtaleIdIso (X : Scheme.{0}) (ha : Etale (𝟙 X)) :
    composeEtale (𝟙 X) ha ≅ 𝟭 _ :=
  haveI := etale_stable
  MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale.{0}) ⊤ X

/-- Restriction of complexes along the identity étale arrow is isomorphic to the identity. -/
private def restrictComplexIdIso (X : Scheme.{0}) (ha : Etale (𝟙 X)) :
    restrictComplex (𝟙 X) ha ≅ 𝟭 _ :=
  letI := compose_continuous (𝟙 X) ha
  haveI : ((composeEtale (𝟙 X) ha).sheafPushforwardContinuous (ModuleCat.{0} Sh)
      X.smallEtaleTopology X.smallEtaleTopology).PreservesZeroMorphisms := restrict_zero (𝟙 X) ha
  NatIso.mapHomologicalComplex
      (Functor.sheafPushforwardContinuousId' (composeEtaleIdIso X ha) (ModuleCat.{0} Sh)
        X.smallEtaleTopology) (.up ℕ) ≪≫
    Functor.mapHomologicalComplexIdIso _ _

end WitnessHelpers

/-- Paper: Complete Proposition A.3.6.9, p. 503. On the identity neighborhood the actual
restriction has nonzero sections on the ordinary differential forms of the line. -/
theorem restriction_witness :
    let A := MvPolynomial (Fin 1) S
    let X : AffineChart := ⟨CommAlgCat.of S A,1,Graph.identityChart 1⟩
    let a := 𝟙 (fibre X)
    ∃ (ha : Etale a) (Ω : OrdinaryForms (fibre X)),
      Nonempty ((restrictComplex a ha).obj Ω.complex ≅ Ω.complex) ∧ Ω.complex.d 0 1 ≠ 0 ∧
      (composeEtale a ha).IsEquivalence := by
  intro A X a
  obtain ⟨Ω, hd, -⟩ := ordinary_line_witness
  have ha : Etale a := inferInstance
  refine ⟨ha, Ω, ⟨(restrictComplexIdIso (fibre X) ha).app Ω.complex⟩, hd, ?_⟩
  exact Functor.isEquivalence_of_iso (composeEtaleIdIso (fibre X) ha).symm

end Masullo.ADI.EtaleSite
