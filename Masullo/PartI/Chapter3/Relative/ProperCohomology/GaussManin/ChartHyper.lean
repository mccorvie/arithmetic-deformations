module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartChoices
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Charts

/-! The additive hypercohomology functor computes the specified relative
étale cohomology, with all scalar operators identified simultaneously. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre RelativeNerve
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat
variable {A : Type} [CommRing A] (X : Scheme.{0}) (ι : ℤ →+* A)
local notation "J₀" => X.smallEtaleTopology

/-- Additive étale hypercohomology on the affine basis. -/
@[expose] def chartH (j : ℤ) :=
  (sheafify X ℤ).mapHomologicalComplex upN ⋙ hyper (sectionsFunctor X ℤ) j

instance chartHAdditive (j : ℤ) : (chartH X j).Additive := by
  unfold chartH
  infer_instance

private theorem sheafify_scalar (P : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) (r : A) :
    (sheafify X A).map (Functor.whiskerLeft P (scalarNat r)) =
      (scalarOnSheaves X r).app ((sheafify X A).obj P) := by
  let adj := chartAdj X A
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (adj.unit.naturality (Functor.whiskerLeft P (scalarNat r))).symm.trans ?_
  apply NatTrans.ext
  funext V
  exact ((scalarNat r).naturality ((adj.unit.app P).app V)).symm

private def simultaneous_resolution
    (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    (I : CochainComplex (Sheaf J₀ (ModuleCat.{0} A)) ℕ)
    (i : ((sheafify X A).mapHomologicalComplex upN).obj P ⟶ I) (hi : QuasiIso i) :
    let F := (sheafify X ℤ).mapHomologicalComplex upN
    let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).mapHomologicalComplex upN
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    {u : F.obj (W.obj P) ⟶ H.obj I // QuasiIso u ∧ ∀ r : A,
      F.map (W.map (chartScalar X P r)) ≫ u =
        u ≫ H.map (((scalarOnSheaves X r).mapHomologicalComplex upN).app I)} := by
  intro F H W
  let L := (sheafify X A).mapHomologicalComplex upN
  let e := forgetSheafIso X ι
  let b : W ⋙ F ≅ L ⋙ H :=
    Functor.mapHomologicalComplexCompIso (Iso.refl _) upN ≪≫
      NatIso.mapHomologicalComplex e upN ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) upN).symm
  let U := ModuleCat.restrictScalars.{0,0,0} ι
  let V := sheafCompose J₀ U
  have : V.IsLeftAdjoint := by
    let a := asIso (sheafificationAdjunction J₀ (ModuleCat.{0} ℤ)).counit
    exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J₀ U)
      (Functor.isoWhiskerLeft V a ≪≫ Functor.rightUnitor _)
  have : V.Additive := Functor.additive_of_preserves_binary_products _
  have hH : QuasiIso (H.map i) := quasiIso_map_of_preservesHomology i V
  refine ⟨b.hom.app P ≫ H.map i, inferInstance, fun r => ?_⟩
  have hc : L.map (chartScalar X P r) =
      ((scalarOnSheaves X r).mapHomologicalComplex upN).app (L.obj P) := by
    ext n : 1
    exact sheafify_scalar X (P.X n) r
  have h : L.map (chartScalar X P r) ≫ i =
      i ≫ ((scalarOnSheaves X r).mapHomologicalComplex upN).app I := by
    rw [hc]
    exact (((scalarOnSheaves X r).mapHomologicalComplex upN).naturality i).symm
  rw [← Category.assoc, show F.map (W.map (chartScalar X P r)) ≫ b.hom.app P =
      b.hom.app P ≫ H.map (L.map (chartScalar X P r)) from b.hom.naturality _,
    Category.assoc, Category.assoc, ← H.map_comp, h, H.map_comp]

private def compare_resolution (hι : ι.Flat)
    (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    (I : CochainComplex (Sheaf J₀ (ModuleCat.{0} A)) ℕ)
    (i : ((sheafify X A).mapHomologicalComplex upN).obj P ⟶ I) (hi : QuasiIso i)
    (hI : ∀ n, Injective (I.X n)) (j : ℤ) :
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    let U := ModuleCat.restrictScalars.{0,0,0} ι
    let K := ((sectionsFunctor X A).mapHomologicalComplex upN).obj I
    let M := (K.extend extN).homology j
    {e : U.obj M ≅ (chartH X j).obj (W.obj P) // ∀ r : A,
      U.map (r • 𝟙 M) ≫ e.hom = e.hom ≫ (chartH X j).map (W.map (chartScalar X P r))} := by
  intro W U K M
  let F := (sheafify X ℤ).mapHomologicalComplex upN
  let H := (sheafCompose J₀ U).mapHomologicalComplex upN
  let B := hyper (sectionsFunctor X ℤ) j
  let t := simultaneous_resolution X ι P I i hi
  let u := t.val
  have hu : QuasiIso u := t.property.1
  have hr := t.property.2
  have : ∀ n, Injective ((H.obj I).X n) := fun n => restrict_injective X ι hι (I.X n)
  let e := (restrictHomologyIso ι K j).val
  have he := (restrictHomologyIso ι K j).property
  let a := comparison (sectionsFunctor X ℤ) j (H.obj I)
  let b := asIso (B.map u)
  refine ⟨e.symm ≪≫ a ≪≫ b.symm, fun r => ?_⟩
  let v := H.map (((scalarOnSheaves X r).mapHomologicalComplex upN).app I)
  let w := F.map (W.map (chartScalar X P r))
  have hw : B.map w ≫ b.hom = b.hom ≫ B.map v := by
    change B.map w ≫ B.map u = B.map u ≫ B.map v
    rw [← B.map_comp, hr r, B.map_comp]
  have ha : homologyMap (extendMap (((action r ι).mapHomologicalComplex upN).app K) extN) j ≫
      a.hom = a.hom ≫ B.map v := comparison_natural (sectionsFunctor X ℤ) j (I := H.obj I) (J := H.obj I) v
  change U.map (r • 𝟙 M) ≫ e.inv ≫ a.hom ≫ b.inv = (e.inv ≫ a.hom ≫ b.inv) ≫ B.map w
  apply (cancel_epi e.hom).mp
  apply (cancel_mono b.hom).mp
  simp only [Category.assoc, hw, Iso.hom_inv_id_assoc]
  erw [← Category.assoc, ← he r, Category.assoc, e.hom_inv_id_assoc, Category.assoc a.hom,
    Iso.inv_hom_id, Category.comp_id, ha, Category.assoc a.hom, Iso.inv_hom_id_assoc]


variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)

/-- The chart hypercohomology functor recovers the original cohomology
module, with all its scalar operators. -/
def chartH_comparison (hι : ι.Flat) (j : ℤ) :
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    let U := ModuleCat.restrictScalars.{0,0,0} ι
    let M := relCoh f G j
    let P := relChartComplex f G
    {e : U.obj M ≅ (chartH X j).obj (W.obj P) // ∀ r : A,
      U.map (r • 𝟙 M) ≫ e.hom = e.hom ≫ (chartH X j).map (W.map (chartScalar X P r))} := by
  intro W U M P
  let I := (exists_relResolution f G).choose
  let i := (exists_relResolution f G).choose_spec.choose
  have hi : QuasiIso i := (exists_relResolution f G).choose_spec.choose_spec.1
  have hI : ∀ n, Injective (I.X n) := (exists_relResolution f G).choose_spec.choose_spec.2
  let c := compare_resolution X ι hι P I ((universalIso f G).hom ≫ i) (by infer_instance) hI j
  let a := c.val
  have ha := c.property
  let K := (((sectionsFunctor X A).mapHomologicalComplex upN).obj I).extend extN
  have e : relEtaleSections f G ≅ DerivedCategory.Q.obj K :=
    eqToIso (relEtaleSections_choice f G)
  let b : M ≅ K.homology j := (DerivedCategory.homologyFunctor _ j).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ j).app K
  refine ⟨U.mapIso b ≪≫ a, fun r => ?_⟩
  have hb : (r • 𝟙 M) ≫ b.hom = b.hom ≫ (r • 𝟙 (K.homology j)) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  change _ ≫ U.map b.hom ≫ a.hom = (U.map b.hom ≫ a.hom) ≫ _
  rw [← Category.assoc, ← U.map_comp, hb, U.map_comp, Category.assoc, ha r, Category.assoc]

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
