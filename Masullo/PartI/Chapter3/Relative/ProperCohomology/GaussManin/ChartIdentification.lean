module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartHyper

/-! Transport through a specified comparison of strict complexes.
All scalar identifications use one simultaneous chart comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory AlgebraicGeometry GlobalFibre RelativeNerve
local notation "upN" => ComplexShape.up ℕ
variable {A : Type} [CommRing A] {R : Type} [CommRing R] {X : Scheme.{0}}
  (ι : ℤ →+* A) (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  {G L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ}

/-- Isomorphisms of diagrams are isomorphisms of chart complexes. -/
def chartIso (u : G ≅ L) : relChartComplex f G ≅ relChartComplex f L where
  hom := chartMap f u.hom
  inv := chartMap f u.inv
  hom_inv_id := by
    ext n : 1
    apply NatTrans.ext
    funext V
    exact HomologicalComplex.congr_hom (u.hom_inv_id_app ((relChartRings f).obj V)) n
  inv_hom_id := by
    ext n : 1
    apply NatTrans.ext
    funext V
    exact HomologicalComplex.congr_hom (u.inv_hom_id_app ((relChartRings f).obj V)) n

theorem scalar_natural (v : relChartComplex f G ⟶ relChartComplex f L) (r : A) :
    chartScalar X (relChartComplex f G) r ≫ v =
      v ≫ chartScalar X (relChartComplex f L) r := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ((scalarNat r).naturality ((v.f n).app V)).symm

/-- Compare the given cohomology to additive chart hypercohomology of
a second model using the supplied isomorphism of diagrams. -/
def chartH_comparison_iso (hι : ι.Flat) (j : ℤ) (u : G ≅ L) :
    let W := (forgetChartScalars X ι).mapHomologicalComplex upN
    let U := ModuleCat.restrictScalars.{0,0,0} ι
    let M := relCoh f G j
    let P := relChartComplex f L
    {e : U.obj M ≅ (chartH X j).obj (W.obj P) // ∀ r : A,
      U.map (r • 𝟙 M) ≫ e.hom = e.hom ≫ (chartH X j).map (W.map (chartScalar X P r))} := by
  intro W U M P
  let e := (chartH_comparison ι f G hι j).val
  have he := (chartH_comparison ι f G hι j).property
  let a := W ⋙ chartH X j
  let b := chartIso f u
  refine ⟨e ≪≫ a.mapIso b, fun r => ?_⟩
  change _ ≫ e.hom ≫ a.map b.hom = (e.hom ≫ a.map b.hom) ≫ a.map _
  rw [← Category.assoc, he, Category.assoc, Category.assoc]
  erw [← a.map_comp (chartScalar X (relChartComplex f G) r), scalar_natural, a.map_comp]

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
