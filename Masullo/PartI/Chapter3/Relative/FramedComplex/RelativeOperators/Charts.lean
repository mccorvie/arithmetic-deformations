module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Transfer

/-! Additive operations on affine étale charts act on cohomology. Use a
single comparison after restriction of scalars for all base coefficients.
The comparison and scalar transformations come from GlobalFibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex GlobalFibre
attribute [local instance] HasDerivedCategory.standard

local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat
variable {A : Type} [CommRing A] (X : Scheme.{0}) (ι : ℤ →+* A)
local notation "J₀" => X.smallEtaleTopology

/-- Simultaneous scalar action on the presheaf complex. -/
@[expose] def chartScalar (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ) (r : A) :
    P ⟶ P where
  f n := Functor.whiskerLeft (P.X n) (scalarNat r)
  comm' i j _ := by
    apply NatTrans.ext
    funext V
    exact ((scalarNat r).naturality ((P.d i j).app V)).symm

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

private theorem simultaneous_resolution
    (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    (I : CochainComplex (Sheaf J₀ (ModuleCat.{0} A)) ℕ)
    (i : ((sheafify X A).mapHomologicalComplex upN).obj P ⟶ I) (hi : QuasiIso i) :
    let F := (sheafify X ℤ).mapHomologicalComplex upN
    let H := (sheafCompose J₀ (ModuleCat.restrictScalars.{0,0,0} ι)).mapHomologicalComplex upN
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    ∃ u : F.obj (W.obj P) ⟶ H.obj I, QuasiIso u ∧ ∀ r : A,
      F.map (W.map (chartScalar X P r)) ≫ u =
        u ≫ H.map (((scalarOnSheaves X r).mapHomologicalComplex upN).app I) := by
  intro F H W
  let L := (sheafify X A).mapHomologicalComplex upN
  obtain ⟨e⟩ := restrict_compare X ι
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

/-- Apply all additive operators on the chart complex to hypercohomology
of the resolution. Compositions, sums, and every scalar are preserved. -/
theorem chart_actions (hι : ι.Flat)
    (P : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} A) ℕ)
    (I : CochainComplex (Sheaf J₀ (ModuleCat.{0} A)) ℕ)
    (i : ((sheafify X A).mapHomologicalComplex upN).obj P ⟶ I) (hi : QuasiIso i)
    (hI : ∀ n, Injective (I.X n)) (j : ℤ) :
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    let U := ModuleCat.restrictScalars.{0,0,0} ι
    let K := ((sectionsFunctor X A).mapHomologicalComplex upN).obj I
    let M := (K.extend extN).homology j
    ∃ T : (W.obj P ⟶ W.obj P) → (U.obj M ⟶ U.obj M),
      (∀ a b, T (a + b) = T a + T b) ∧ (∀ a b, T (a ≫ b) = T a ≫ T b) ∧
      ∀ r : A, T (W.map (chartScalar X P r)) = U.map (r • 𝟙 M) := by
  intro W U K M
  let F := (sheafify X ℤ).mapHomologicalComplex upN
  let H := (sheafCompose J₀ U).mapHomologicalComplex upN
  obtain ⟨u, hu, hr⟩ := simultaneous_resolution X ι P I i hi
  have : ∀ n, Injective ((H.obj I).X n) := fun n => restrict_injective X ι hι (I.X n)
  obtain ⟨B, hadd, hcomp, hnat⟩ := evaluate_actions (sectionsFunctor X ℤ) u hu j
  obtain ⟨e, he⟩ := restrict_homology ι K j
  refine ⟨fun a => e.inv ≫ B (F.map a) ≫ e.hom, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro a b
    erw [F.map_add, hadd, Preadditive.add_comp, Preadditive.comp_add]
  · intro a b
    erw [F.map_comp, hcomp]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  · intro r
    erw [hnat _ _ (hr r)]
    change e.inv ≫ homologyMap
      (extendMap (((action r ι).mapHomologicalComplex upN).app K) extN) j ≫ e.hom = _
    rw [he, Iso.inv_hom_id_assoc]

end Masullo.ADII.Scholze.RelativeNerve
