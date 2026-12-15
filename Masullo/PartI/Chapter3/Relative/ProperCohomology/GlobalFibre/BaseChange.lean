module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre.Charts
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre.Tensor
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.Homology.ExtendScalars.Flat

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, pp. 26–27. Derived reduction of étale sections
along a split quotient by a regular parameter. We restrict along the flat
section so the entire cone calculation takes place over the target ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.GlobalFibre

open CategoryTheory Limits Opposite AlgebraicGeometry HomologicalComplex DerivedCategory
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat

variable {A B : Type} [CommRing A] [CommRing B] (X : Scheme.{0}) (t : A)
  (ι : B →+* A) (π : A →+* B)

local notation "J₀" => X.smallEtaleTopology
local notation "J₁" => Scheme.AffineEtale.topology X

section Restriction

/-- Restricting scalars on étale sheaves along a flat map preserves
injectives, by exactness of the sheafified extension of scalars. -/
theorem restrict_injective (hι : ι.Flat)
    (I : Sheaf J₀ (ModuleCat.{0} A)) [Injective I] :
    Injective ((sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).obj I) := by
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} ι hι
  have : (Sheaf.composeAndSheafify J₀
      (ModuleCat.extendScalars.{0,0,0} ι)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  exact (Sheaf.adjunction J₀ (ModuleCat.extendRestrictScalarsAdj ι)).map_injective I inferInstance

private theorem restrict_left :
    (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).IsLeftAdjoint := by
  let U := (ModuleCat.restrictScalars.{0,0,0} ι)
  let e := asIso (sheafificationAdjunction J₀ (ModuleCat.{0} B)).counit
  exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J₀ U)
    (Functor.isoWhiskerLeft (sheafCompose J₀ U) e ≪≫ Functor.rightUnitor _)

/-- Restriction of scalars on diagrams of affine charts. -/
@[expose] def forgetChartScalars :=
  (Functor.whiskeringRight X.AffineEtaleᵒᵖ _ _).obj (ModuleCat.restrictScalars.{0,0,0} ι)

instance forgetChartZero : (forgetChartScalars X ι).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Restriction of scalars commutes with sheafification on the affine basis.
Check the comparison after the fully faithful restriction to that basis. -/
theorem restrict_compare :
    Nonempty (forgetChartScalars X ι ⋙ sheafify X B ≅
      sheafify X A ⋙ sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)) := by
  let U := (ModuleCat.restrictScalars.{0,0,0} ι)
  let D := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} A)
  let Z := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} B)
  let p := presheafToSheaf J₁ (ModuleCat.{0} A)
  let q := presheafToSheaf J₁ (ModuleCat.{0} B)
  let e := sheafComposeNatIso J₁ U (sheafificationAdjunction J₁ _) (sheafificationAdjunction J₁ _)
  let b : sheafCompose J₀ U ⋙ Z.inverse ≅ D.inverse ⋙ sheafCompose J₁ U := Iso.refl _
  refine ⟨Functor.fullyFaithfulCancelRight Z.inverse ?_⟩
  exact Functor.isoWhiskerLeft (forgetChartScalars X ι ⋙ q) Z.unitIso.symm ≪≫ e ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft p D.unitIso) (sheafCompose J₁ U) ≪≫
    Functor.isoWhiskerLeft (p ⋙ D.functor) b.symm

end Restriction

section Parameter

/-- Multiplication by a scalar on modules. -/
@[expose] def scalarNat : 𝟭 (ModuleCat.{0} A) ⟶ 𝟭 (ModuleCat.{0} A) where
  app X := t • 𝟙 X
  naturality X Y f := by
    change f ≫ (t • 𝟙 Y) = (t • 𝟙 X) ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]

/-- Multiplication by the parameter as an endomorphism of the identity on sheaves. -/
@[expose] def scalarOnSheaves :
    𝟭 (Sheaf J₀ (ModuleCat.{0} A)) ⟶ 𝟭 (Sheaf J₀ (ModuleCat.{0} A)) where
  app P := ⟨Functor.whiskerLeft P.obj (scalarNat t)⟩
  naturality P L f := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    exact (scalarNat t).naturality (f.hom.app X)

private theorem parameter_sheafify (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) :
    (sheafify X A).map (Functor.whiskerLeft P (scalarNat t)) =
      (scalarOnSheaves X t).app ((sheafify X A).obj P) := by
  let adj := chartAdj X A
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (adj.unit.naturality (Functor.whiskerLeft P (scalarNat t))).symm.trans ?_
  apply NatTrans.ext
  funext X
  exact ((scalarNat t).naturality ((adj.unit.app P).app X)).symm

private def chartParam (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) : P ⟶ P :=
  Functor.whiskerLeft P (scalarNat t)

private def chartAction (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ) :
    P ⟶ P where
  f n := chartParam X t (P.X n)
  comm' i j _ := by
    apply NatTrans.ext
    funext X
    exact ((scalarNat t).naturality ((P.d i j).app X)).symm

end Parameter

section RestrictResolution

private theorem restrict_resolution (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    (I : CochainComplex (Sheaf J₀ (ModuleCat.{0} A)) ℕ)
    (i : ((sheafify X A).mapHomologicalComplex upN).obj P ⟶ I) (hi : QuasiIso i) :
    let F := (sheafify X B).mapHomologicalComplex upN
    let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).mapHomologicalComplex upN
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    ∃ u : F.obj (W.obj P) ⟶ H.obj I, QuasiIso u ∧
      F.map (W.map (chartAction X t P)) ≫ u =
        u ≫ H.map (((scalarOnSheaves X t).mapHomologicalComplex upN).app I) := by
  intro F H W
  let L := (sheafify X A).mapHomologicalComplex upN
  obtain ⟨e⟩ := restrict_compare X ι
  let b : W ⋙ F ≅ L ⋙ H :=
    Functor.mapHomologicalComplexCompIso (Iso.refl _) upN ≪≫
      NatIso.mapHomologicalComplex e upN ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) upN).symm
  have := restrict_left X ι
  let U := sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)
  have : U.Additive := Functor.additive_of_preserves_binary_products _
  have hH : QuasiIso (H.map i) := quasiIso_map_of_preservesHomology i U
  refine ⟨b.hom.app P ≫ H.map i, inferInstance, ?_⟩
  have hc : L.map (chartAction X t P) =
      ((scalarOnSheaves X t).mapHomologicalComplex upN).app (L.obj P) := by
    ext n : 1
    exact parameter_sheafify X t (P.X n)
  have h : L.map (chartAction X t P) ≫ i =
      i ≫ ((scalarOnSheaves X t).mapHomologicalComplex upN).app I := by
    rw [hc]
    exact (((scalarOnSheaves X t).mapHomologicalComplex upN).naturality i).symm
  rw [← Category.assoc, show F.map (W.map (chartAction X t P)) ≫ b.hom.app P =
      b.hom.app P ≫ H.map (L.map (chartAction X t P)) from b.hom.naturality _,
    Category.assoc, Category.assoc, ← H.map_comp, h, H.map_comp]

end RestrictResolution

variable {X} {R : Type} [CommRing R]
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)

section Projection

private def chartProjection (hs : π.comp ι = RingHom.id B) :
    ((forgetChartScalars X ι).mapHomologicalComplex upN).obj (relChartComplex f G) ⟶
      relChartComplex f (G ⋙ (ModuleCat.extendScalars π).mapHomologicalComplex upN) where
  f n := Functor.whiskerLeft ((relChartComplex f G).X n) (projection ι π hs)
  comm' i j _ := by
    apply NatTrans.ext
    funext U
    exact ((projection ι π hs).naturality (((relChartComplex f G).d i j).app U)).symm

private theorem chart_zero (hs : π.comp ι = RingHom.id B)
    (hk : RingHom.ker π = Ideal.span {t}) :
    ((forgetChartScalars X ι).mapHomologicalComplex upN).map
      (chartAction X t (relChartComplex f G)) ≫ chartProjection ι π f G hs = 0 := by
  ext n : 1
  apply NatTrans.ext
  funext U
  exact action_projection t ι π hs hk (((relChartComplex f G).X n).obj U)

private theorem chart_desc (hs : π.comp ι = RingHom.id B) (hk : RingHom.ker π = Ideal.span {t})
    (hr : IsRegular t)
    (hc : ∀ U, IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app
      ((G.obj ((relChartRings f).obj U)).extend extN))) :
    let S := ShortComplex.mk _ _ (chart_zero t ι π f G hs hk)
    QuasiIso (CochainComplex.mappingCone.descShortComplex
      ((S.map ((sheafify X B).mapHomologicalComplex upN)).map ((extN).extendFunctor _))) := by
  intro S
  apply (desc_map_extend_iff S (sheafify X B)).mpr
  have := desc_of_evaluation S fun U =>
    desc_of_comparison t ι π hs hk hr (G.obj ((relChartRings f).obj U)) (hc U)
  exact quasiIso_map_of_preservesHomology _ (sheafify X B)

end Projection

open CochainComplex

/-- A resolution of the original sheaf complex gives a cone model for the
sheafification of the reduced diagram. The comparison is over the target
ring and uses only the comparison at individual charts. -/
theorem sheafCone (hs : π.comp ι = RingHom.id B) (hk : RingHom.ker π = Ideal.span {t})
    (hr : IsRegular t)
    (hc : ∀ U, IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app
      ((G.obj ((relChartRings f).obj U)).extend extN)))
    (I : CochainComplex (Sheaf J₀ (ModuleCat.{0} A)) ℕ)
    (i : ((sheafify X A).mapHomologicalComplex upN).obj (relChartComplex f G) ⟶ I)
    (hi : QuasiIso i) :
    let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).mapHomologicalComplex upN
    let g := H.map (((scalarOnSheaves X t).mapHomologicalComplex upN).app I)
    let L := relChartComplex f (G ⋙ (ModuleCat.extendScalars π).mapHomologicalComplex upN)
    Nonempty (Q.obj (mappingCone (extendMap g extN)) ≅
      Q.obj ((((sheafify X B).mapHomologicalComplex upN).obj L).extend extN)) := by
  intro H g L
  let F := (sheafify X B).mapHomologicalComplex upN
  let S := (ShortComplex.mk _ _ (chart_zero t ι π f G hs hk)).map F
  let D := (extN).extendFunctor (Sheaf J₀ (ModuleCat.{0} B))
  obtain ⟨u, hu, h⟩ := restrict_resolution X t ι (relChartComplex f G) I i hi
  have : QuasiIso (D.map u) := (quasiIso_extendMap_iff u extN).mpr hu
  have w : D.map S.f ≫ D.map u = D.map u ≫ D.map g :=
    (D.map_comp _ _).symm.trans ((congrArg D.map h).trans (D.map_comp _ _))
  have := quasiIso_coneMap _ _ (D.map u) (D.map u) w
  have : QuasiIso (mappingCone.descShortComplex (S.map D)) := chart_desc t ι π f G hs hk hr hc
  let a := asIso (Q.map (mappingCone.map (D.map S.f) (D.map g) (D.map u) (D.map u) w))
  let b := asIso (Q.map (mappingCone.descShortComplex (S.map D)))
  exact ⟨a.symm ≪≫ b⟩

/-- Base change for étale hypercohomology of a diagram along a split
principal quotient. The section is flat, and the generator is regular.
Only the chart complexes must compute reduction term by term. -/
theorem chartSections_baseChange (hs : π.comp ι = RingHom.id B)
    (hk : RingHom.ker π = Ideal.span {t}) (hr : IsRegular t) (hι : ι.Flat)
    (hc : ∀ U, IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app
      ((G.obj ((relChartRings f).obj U)).extend extN))) :
    Nonempty ((totalDerivedExtensionScalars.{0,0,0} π).functor.obj (chartSections f G) ≅
      chartSections f (G ⋙ (ModuleCat.extendScalars π).mapHomologicalComplex upN)) := by
  obtain ⟨I, i, hi, hI, ei⟩ := chartSections_resolution f G
  obtain ⟨J, j, hj, hJ, ej⟩ := chartSections_resolution f
    (G ⋙ (ModuleCat.extendScalars π).mapHomologicalComplex upN)
  let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).mapHomologicalComplex upN
  let g := H.map (((scalarOnSheaves X t).mapHomologicalComplex upN).app I)
  have : ∀ n, Injective ((H.obj I).X n) := fun n => restrict_injective X ι hι (I.X n)
  obtain ⟨a⟩ := sheafCone t ι π f G hs hk hr hc I i hi
  have : QuasiIso (extendMap j extN) := (quasiIso_extendMap_iff _ _).mpr hj
  obtain ⟨b⟩ := eval_injective_cone (sectionsFunctor X B) (I := H.obj I) (L := H.obj I)
    (J := J) g
    (a ≪≫ asIso (Q.map (extendMap j extN)))
  obtain ⟨c⟩ := tensor_cone t ι π hs hk hr (((sectionsFunctor X A).mapHomologicalComplex upN).obj I)
  rw [ei, ej]
  exact ⟨c ≪≫ b⟩

end Masullo.ADII.Scholze.GlobalFibre
