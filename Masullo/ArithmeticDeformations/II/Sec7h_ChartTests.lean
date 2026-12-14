module

public import Masullo.ArithmeticDeformations.II.Sec7g_HyperResolution
public import Masullo.ArithmeticDeformations.II.Sec7g_SiteTest
public import Masullo.ArithmeticDeformations.II.Sec7h_CechAffine
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic

/-!
# Affine hypercover tests on the small étale basis

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–955, especially 947 and 955).
For a chart `X` of `Y`, compose the charts of a hypercover of `Spec X.left.unop`
with `X.hom`. The Čech construction takes fibre products over the affine chart
`X`, so the ambient scheme `Y` need not be separated.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial

/-- Apply a functor to the components of each formal coproduct, keeping the
index types and index maps unchanged. -/
@[expose] def mapChartFamilies {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    FormalCoproduct.{0} C ⥤ FormalCoproduct.{0} D where
  obj V := ⟨V.I, fun i => F.obj (V.obj i)⟩
  map g := ⟨g.f, fun i => F.map (g.φ i)⟩
  map_id V := FormalCoproduct.hom_ext rfl fun i =>
    (Category.comp_id _).trans (F.map_id (V.obj i))
  map_comp g h := FormalCoproduct.hom_ext rfl fun i =>
    (Category.comp_id _).trans (F.map_comp (g.φ i) (h.φ (g.f i)))

/-- Composition with the structure morphism of an affine étale chart. -/
@[expose] def chartCompose {Z : Scheme.{0}} (X : Z.AffineEtale) :
    (Scheme.Spec.obj X.left).AffineEtale ⥤ Z.AffineEtale where
  obj V := MorphismProperty.CostructuredArrow.mk ⊤ (V.hom ≫ X.hom)
    (@Etale.etale_comp _ _ V.hom _ X.hom V.prop X.prop)
  map {_ W} g := MorphismProperty.CostructuredArrow.homMk g.left trivial
    ((Category.assoc _ W.hom X.hom).symm.trans (congrArg (· ≫ X.hom) g.w))
  map_id _ := MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp _ _ := MorphismProperty.CostructuredArrow.Hom.ext rfl

variable {Y : smoothSchemes.FullSubcategory} (X : Y.obj.AffineEtale)

section Test

variable (U : AffineHypercover (Scheme.Spec.obj (op ((chartRings Y).obj (op X)).obj)))

/-- The projection to the chart, as an arrow of the affine étale basis. -/
@[expose] def chartProjection (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (chartCompose X).obj ((chartFamily U (op a)).obj i) ⟶ X :=
  MorphismProperty.CostructuredArrow.homMk
    (componentMap ((chartRings Y).obj (op X)) (U.augmentation.app (op a)) i).hom.op trivial
    (congrArg (· ≫ X.hom) (componentMap_spec (A := (chartRings Y).obj (op X))
      (U.augmentation.app (op a)) i))

/-- Paper: Theorem 7.3.1, p. 16. An affine hypercover over a chart of the
small étale basis gives an augmented simplicial family on that same basis. -/
@[expose] def chartTest : SiteTest X where
  U := charts U ⋙ mapChartFamilies (chartCompose X)
  π := chartProjection X U
  comm {a b} θ i := by
    let R := (chartRings Y).obj (op X)
    have h : realizeFamily.map (U.U.map θ.op) ≫ U.augmentation.app (op a) =
        U.augmentation.app (op b) ≫ Scheme.Spec.map (𝟙 R : R ⟶ R).hom.op := by
      rw [show Scheme.Spec.map (𝟙 R : R ⟶ R).hom.op = 𝟙 _ from Scheme.Spec.map_id (op R.obj)]
      exact U.augmentation.naturality θ.op
    have e := componentMap_naturality (𝟙 R) _ h i
    rw [Category.id_comp] at e
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg (fun f : R ⟶ ((U.U.obj (op b)).obj i).unop => f.hom.op) e

/-- Forgetting the étale structure recovers the entire given simplicial
family of opposite smooth rings, including all simplicial operators. -/
theorem chartTest_chartRings :
    (chartTest X U).U ⋙ mapChartFamilies (chartRings Y).rightOp = U.U := rfl

/-- Each chart has exactly the coordinate ring of the original component. -/
theorem chartTest_obj (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (chartRings Y).obj (op (((chartTest X U).U.obj (op a)).obj i)) =
      ((U.U.obj (op a)).obj i).unop := rfl

/-- The pullback for a simplex operator is its given component ring map. -/
theorem chartTest_map {a b : SimplexCategory} (θ : a ⟶ b) (i : (U.U.obj (op b)).I) :
    (chartRings Y).map (((chartTest X U).U.map θ.op).φ i).op =
      ((U.U.map θ.op).φ i).unop := rfl

/-- The augmentation of the test acts on coordinate rings by the original
component map of the hypercover. -/
theorem chartTest_π (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (chartRings Y).map ((chartTest X U).π a i).op =
      componentMap ((chartRings Y).obj (op X)) (U.augmentation.app (op a)) i := rfl

/-- The structure map to `Y` is the composite of the chart over `X` with `X.hom`. -/
theorem chartTest_obj_hom (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (((chartTest X U).U.obj (op a)).obj i).hom =
      ((chartFamily U (op a)).obj i).hom ≫ X.hom := rfl

/-- On schemes, projection to `X` is the summand inclusion followed by
the augmentation of the realized hypercover. -/
theorem chartTest_π_spec (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    ((Scheme.AffineEtale.Spec Y.obj).map ((chartTest X U).π a i)).left =
      (chartι U (op a) i).left ≫ U.augmentation.app (op a) :=
  componentMap_spec (A := (chartRings Y).obj (op X)) (U.augmentation.app (op a)) i

section Slice

open Scheme.Etale

/-- The two routes from the affine étale basis of the chart to the small
étale site of `Y` give the same functor. -/
theorem chartCompose_spec :
    chartCompose X ⋙ Scheme.AffineEtale.Spec Y.obj =
      Scheme.AffineEtale.Spec (Scheme.Spec.obj X.left) ⋙
        smallEtaleCompose (X := Y.obj) X.hom (hj := X.prop) := rfl

/-- The identity object on the chart maps back to the given étale object of `Y`. -/
@[expose] def chartBaseIso :
    (smallEtaleCompose (X := Y.obj) X.hom (hj := X.prop)).obj
      (Scheme.Etale.mk (𝟙 (Scheme.Spec.obj X.left))) ≅ (Scheme.AffineEtale.Spec Y.obj).obj X :=
  MorphismProperty.Over.isoMk (Iso.refl _) rfl

/-- In the small étale site of `Y`, the projection is the image of the
summand inclusion and the map to the identity object on the chart. -/
theorem chartTest_π_over (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (Scheme.AffineEtale.Spec Y.obj).map ((chartTest X U).π a i) =
      (smallEtaleCompose (X := Y.obj) X.hom (hj := X.prop)).map
        (chartι U (op a) i ≫ levelToBase U a) ≫ (chartBaseIso X).hom := by
  apply MorphismProperty.Over.Hom.ext
  exact (chartTest_π_spec X U a i).trans (Category.comp_id _).symm

end Slice

section Products

attribute [local instance] cochainProducts
variable {B : Type} [CommRing B]

/-- For any complex of presheaves, the diagram of the test is obtained by
restricting to the chart and taking the products on the original hypercover. -/
theorem chartTest_levels_chartProducts
    (K : CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) ℕ) :
    (chartTest X U).levels K =
      (chartProducts U _).obj ((chartCompose X).op ⋙ sectionDiagram K) := rfl

variable (J : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ)

/-- For sheaf coefficients, the test uses the products on the chart after
restriction along the functor of small étale sites. -/
theorem chartTest_levels_restrictCharts :
    (chartTest X U).levels (((restrictCharts Y B).mapHomologicalComplex (.up ℕ)).obj J) =
      (chartProducts U _).obj ((Scheme.AffineEtale.Spec (Scheme.Spec.obj X.left)).op ⋙
        (Scheme.Etale.smallEtaleCompose (X := Y.obj) X.hom (hj := X.prop)).op ⋙
          (sectionSheaf J).obj) := rfl

/-- Restriction to a component factors through the identity object of
the chart, the realized level, and the summand inclusion. -/
theorem chartTest_restrictCharts_π (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    let P := (Scheme.Etale.smallEtaleCompose (X := Y.obj) X.hom (hj := X.prop)).op ⋙
      (sectionSheaf J).obj
    (sectionSheaf J).obj.map (chartBaseIso X).hom.op ≫ P.map (levelToBase U a).op ≫
        P.map (chartι U (op a) i).op =
      restrictAlong (((restrictCharts Y B).mapHomologicalComplex (.up ℕ)).obj J)
        ((chartTest X U).π a i) := by
  have h := congrArg (fun f => (sectionSheaf J).obj.map f.op) (chartTest_π_over X U a i)
  erw [op_comp, Functor.map_comp, Functor.map_comp, op_comp, Functor.map_comp] at h
  exact h.symm

variable (F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)

/-- On an affine diagram of complexes, evaluation on the test recovers
the original cosimplicial complex of products. -/
theorem chartTest_levels :
    (chartTest X U).levels (chartComplex Y F) = U.U.rightOp ⋙ onFamilies F := rfl

/-- Projection after any simplex operator selects the indicated summand
and applies its ring pullback. -/
@[reassoc]
theorem chartTest_levels_map_π {a b : SimplexCategory} (θ : a ⟶ b) (i : (U.U.obj (op b)).I) :
    ((chartTest X U).levels (chartComplex Y F)).map θ ≫
        Pi.π (fun j => F.obj ((U.U.obj (op b)).obj j).unop) i =
      Pi.π (fun j => F.obj ((U.U.obj (op a)).obj j).unop) ((U.U.map θ.op).f i) ≫
        F.map ((U.U.map θ.op).φ i).unop :=
  onFamilies_map_π F (U.U.map θ.op) i

/-- The augmentation of affine values projects to the restriction in the
definition of `SiteTest.Satisfies`, in every simplicial degree. -/
@[reassoc]
theorem chartTest_augmentation_π (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (augmentFamilies F ((chartRings Y).obj (op X)) U).app a ≫
        Pi.π (fun j => evalAt (chartComplex Y F) (((chartTest X U).U.obj (op a)).obj j)) i =
      restrictAlong (chartComplex Y F) ((chartTest X U).π a i) :=
  augmentFamilies_π F U a i

end Products

end Test

section Cover

/-- A covering sieve on the affine basis contains a chart above each point.
The covering family on the small étale site may first factor through the
image of the sieve. Taking the image of the lifted point suffices. -/
theorem exists_chart_over_point (S : Sieve X) (hS : S ∈ Scheme.AffineEtale.topology Y.obj X)
    (x : Scheme.Spec.obj X.left) :
    ∃ (V : Y.obj.AffineEtale) (f : V ⟶ X), S f ∧ x ∈ Set.range (Scheme.Spec.map f.left) := by
  have h := (Functor.IsDenseSubsite.coverPreserving (Scheme.AffineEtale.topology Y.obj)
    Y.obj.smallEtaleTopology (Scheme.AffineEtale.Spec Y.obj)).cover_preserve hS
  obtain ⟨W, _, _, hW⟩ := (Scheme.mem_smallGrothendieckTopology (P := @Etale) _ _).mp h
  obtain ⟨j, u, hu⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp W.mem₀).1 x
  let : Category.{0} (MorphismProperty.Over @Etale ⊤ Y.obj) :=
    inferInstanceAs (Category Y.obj.Etale)
  obtain ⟨V, f, a, hf, ha⟩ := hW _ _ ⟨j⟩
  have e : W.f j = a.left ≫ Scheme.Spec.map f.left :=
    (Scheme.Etale.forget Y.obj ⋙ Over.forget Y.obj).congr_map ha
  rw [e] at hu
  exact ⟨V, f, hf, a.left u, hu⟩

variable {I : Type} (V : I → Y.obj.AffineEtale)

/-- Regard a jointly surjective family of chart arrows as a prescribed
family of smooth affines over the spectrum of the chart ring. -/
@[expose] def chartCover (p : ∀ i, V i ⟶ X)
    (hc : ∀ x : Scheme.Spec.obj X.left, ∃ i, x ∈ Set.range (Scheme.Spec.map (p i).left)) :
    AffineEtaleCover ((chartRings Y).obj (op X)) I where
  B i := (chartRings Y).obj (op (V i))
  f i := Scheme.Spec.map (p i).left
  etale i := inferInstanceAs (Etale ((Scheme.AffineEtale.Spec Y.obj).map (p i)).left)
  cover := hc

/-- Each vertex of this Čech test is isomorphic over `X` to the prescribed chart. -/
theorem chartCover_zero (p : ∀ i, V i ⟶ X)
    (hc : ∀ x : Scheme.Spec.obj X.left, ∃ i, x ∈ Set.range (Scheme.Spec.map (p i).left))
    (s : ((chartCover X V p hc).hypercover.U.obj (op ⦋0⦌)).I) :
    let C := chartCover X V p hc
    let T := chartTest X C.hypercover
    ∃ e : (T.U.obj (op ⦋0⦌)).obj s ≅ V (C.zeroEquiv s),
      e.hom ≫ p (C.zeroEquiv s) = T.π ⦋0⦌ s := by
  let C := chartCover X V p hc
  let T := chartTest X C.hypercover
  let f := p (C.zeroEquiv s)
  let g := T.π ⦋0⦌ s
  let k := (smoothRings.ι.mapIso (C.zeroIso s)).op.symm
  have h : (chartRings Y).map g.op ≫ (C.zeroIso s).hom = (chartRings Y).map f.op :=
    C.componentMap_zero_eq s _ rfl
  have he : k.hom ≫ f.left = g.left :=
    congrArg (fun t => (smoothRings.ι.map t).op)
      ((Iso.comp_inv_eq (C.zeroIso s)).mpr h.symm)
  have hw : Scheme.Spec.map k.hom ≫ (V (C.zeroEquiv s)).hom =
      ((T.U.obj (op ⦋0⦌)).obj s).hom := by
    erw [← show Scheme.Spec.map f.left ≫ X.hom = (V (C.zeroEquiv s)).hom from f.w,
      ← Category.assoc, ← Scheme.Spec.map_comp, he]
    exact g.w
  exact ⟨MorphismProperty.CostructuredArrow.isoMk k trivial trivial hw,
    MorphismProperty.CostructuredArrow.Hom.ext he⟩

/-- The test from a prescribed family refines any sieve containing its arrows. -/
theorem chartCover_refines (p : ∀ i, V i ⟶ X)
    (hc : ∀ x : Scheme.Spec.obj X.left, ∃ i, x ∈ Set.range (Scheme.Spec.map (p i).left))
    (S : Sieve X) (hp : ∀ i, S (p i)) :
    (chartTest X (chartCover X V p hc).hypercover).Refines S := by
  intro s
  obtain ⟨e, he⟩ := chartCover_zero X V p hc s
  rw [← he]
  exact S.downward_closed (hp _) e.hom

/-- Paper: Theorem 7.3.1, p. 16. Every covering sieve of an affine étale
chart admits a refining affine hypercover test. The points of the chart
index a small family, including the empty family when the chart is empty. -/
theorem exists_chartTest_refines (S : Sieve X) (hS : S ∈ Scheme.AffineEtale.topology Y.obj X) :
    ∃ U : AffineHypercover (Scheme.Spec.obj (op ((chartRings Y).obj (op X)).obj)),
      (chartTest X U).Refines S := by
  choose V p hp hcov using exists_chart_over_point X S hS
  have hc : ∀ x : Scheme.Spec.obj X.left, ∃ i, x ∈ Set.range (Scheme.Spec.map (p i).left) :=
    fun x => ⟨x, hcov x⟩
  exact ⟨(chartCover X V p hc).hypercover, chartCover_refines X V p hc S hp⟩

end Cover

end Masullo.ADII.Descent.EtaleNerve
