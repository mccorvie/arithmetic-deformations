module

public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleNerve
public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleSums
public import Masullo.ArithmeticDeformations.II.Sec7g_Additive
public import Masullo.ArithmeticDeformations.II.Sec7h_Charts

/-!
# Evaluating étale sheaves on an affine hypercover

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–955, especially 947 and 951).
The maps between the given families specify maps of summands. The sheaf condition
on the actual scheme coproduct identifies its sections with a product, including
for an empty or infinite family. `chartEvaluationIso` gives the comparison for any
sheaf with values in a category with small products. For modules on a smooth base,
`evaluationIso` incorporates a specified identification on the affine étale basis.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine

variable {X : Scheme.{0}}

section Charts

local notation "spec" => (smoothRings.ι.op ⋙ Scheme.Spec)

/-- Paper: Theorem 7.3.1, p. 16. The components of a level with their
structure morphisms to the base, as objects of the affine étale site. -/
@[expose] def chartFamily (U : AffineHypercover X) (a : SimplexCategoryᵒᵖ) :
    FormalCoproduct.{0} X.AffineEtale where
  I := (U.U.obj a).I
  obj i := MorphismProperty.CostructuredArrow.mk ⊤
    (Sigma.ι (fun j => (spec).obj ((U.U.obj a).obj j)) i ≫ U.augmentation.app a)
    (component_etale U a.unop i)

/-- The inclusion of a single chart into the entire level on the étale site. -/
@[expose] def chartι (U : AffineHypercover X) (a : SimplexCategoryᵒᵖ) (i : (U.U.obj a).I) :
    (Scheme.AffineEtale.Spec X).obj ((chartFamily U a).obj i) ⟶ (levels U).obj a :=
  MorphismProperty.Over.homMk (Sigma.ι (fun j => (spec).obj ((U.U.obj a).obj j)) i) rfl

variable {U V : AffineHypercover X} {a b : SimplexCategoryᵒᵖ}

/-- A map of levels given by a map of families over the base acts on the
affine charts by its specified index function and component ring maps. -/
@[expose] def chartFamilyMap (g : U.U.obj a ⟶ V.U.obj b)
    (hg : realizeFamily.map g ≫ V.augmentation.app b = U.augmentation.app a) :
    chartFamily U a ⟶ chartFamily V b where
  f := g.f
  φ i := MorphismProperty.CostructuredArrow.homMk (smoothRings.ι.op.map (g.φ i)) trivial (by
    change (spec).map (g.φ i) ≫
        Sigma.ι (fun j => (spec).obj ((V.U.obj b).obj j)) (g.f i) ≫ V.augmentation.app b =
      Sigma.ι (fun j => (spec).obj ((U.U.obj a).obj j)) i ≫ U.augmentation.app a
    erw [← Category.assoc, ← ι_realizeFamily, Category.assoc, hg])

private theorem chartFamilyMap_congr {f g : U.U.obj a ⟶ V.U.obj b}
    (h : f = g) (hf : realizeFamily.map f ≫ V.augmentation.app b = U.augmentation.app a) :
    chartFamilyMap f hf = chartFamilyMap g (h ▸ hf) := by
  subst g
  rfl

/-- Paper: Theorem 7.3.1, p. 16. The simplicial family of affine étale
charts underlying the realized simplicial scheme. -/
@[expose] def charts (U : AffineHypercover X) :
    SimplicialObject (FormalCoproduct.{0} X.AffineEtale) where
  obj := chartFamily U
  map f := chartFamilyMap (U.U.map f)
    ((U.augmentation.naturality f).trans (Category.comp_id _))
  map_id a := by exact chartFamilyMap_congr (U.U.map_id a) _
  map_comp f g := by exact chartFamilyMap_congr (U.U.map_comp f g) _

/-- Refinement over the base induces a simplicial map of the chart families. -/
@[expose] def chartsMap (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    charts U ⟶ charts V where
  app a := chartFamilyMap (f.app a) (NatTrans.congr_app hf a)
  naturality a b g := by
    refine chartFamilyMap_congr (f.naturality g) ?_
    have h : realizeFamily.map (f.app b) ≫ V.augmentation.app b = U.augmentation.app b :=
      NatTrans.congr_app hf b
    rw [Functor.map_comp, Category.assoc, h]
    exact (U.augmentation.naturality g).trans (Category.comp_id _)

end Charts

section Evaluation

variable {U V : AffineHypercover X}

/-- Paper: Theorem 7.3.1, p. 16. Take products of a presheaf's values on
the affine charts, with pullbacks given by the simplicial family. -/
@[expose] def chartProducts (U : AffineHypercover X) (D : Type*) [Category* D] [HasProducts.{0} D] :
    (X.AffineEtaleᵒᵖ ⥤ D) ⥤ (SimplexCategory ⥤ D) :=
  FormalCoproduct.evalOp X.AffineEtale D ⋙ (Functor.whiskeringLeft _ _ D).obj (charts U).rightOp

/-- The pullback on chart products for a refinement is natural in the presheaf. -/
@[expose] def chartProductsMap (D : Type*) [Category* D] [HasProducts.{0} D] (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    chartProducts V D ⟶ chartProducts U D :=
  Functor.whiskerLeft (FormalCoproduct.evalOp X.AffineEtale D)
    ((Functor.whiskeringLeft _ _ D).map (chartsMap f hf).rightOp)

variable {D : Type*} [Category* D] [HasProducts.{0} D]

private def chartCoproduct (U : AffineHypercover X) (a : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk ((levels U).obj a).left (fun i => (chartι U a i).left)) :=
  coproductIsCoproduct (fun i => (smoothRings.ι.op ⋙ Scheme.Spec).obj ((U.U.obj a).obj i))

private theorem chartLevel_naturality (F : Sheaf X.smallEtaleTopology D)
    {a b : SimplexCategoryᵒᵖ} (g : U.U.obj a ⟶ V.U.obj b)
    (hg : realizeFamily.map g ≫ V.augmentation.app b = U.augmentation.app a) :
    let k : (levels U).obj a ⟶ (levels V).obj b :=
      MorphismProperty.Over.homMk (realizeFamily.map g) hg
    F.obj.map k.op ≫ (etaleCoproductSectionsIso F (chartι U a) (chartCoproduct U a)).hom =
      (etaleCoproductSectionsIso F (chartι V b) (chartCoproduct V b)).hom ≫
        ((FormalCoproduct.evalOp X.AffineEtale D).obj
          ((Scheme.AffineEtale.Spec X).op ⋙ F.obj)).map (chartFamilyMap g hg).op :=
  etaleCoproductSectionsIso_naturality F (chartι U a) (chartCoproduct U a)
    (chartι V b) (chartCoproduct V b) g.f
    (fun i => (Scheme.AffineEtale.Spec X).map ((chartFamilyMap g hg).φ i))
    (MorphismProperty.Over.homMk (realizeFamily.map g) hg)
    (fun i => MorphismProperty.Over.Hom.ext (ι_realizeFamily g i))

/-- Paper: Theorem 7.3.1, p. 16. Sections over the entire levels identify
cosimplicially with the products of the sections over their affine charts. -/
def chartEvaluationIso (U : AffineHypercover X) (F : Sheaf X.smallEtaleTopology D) :
    (levels U).rightOp ⋙ F.obj ≅
      (chartProducts U D).obj ((Scheme.AffineEtale.Spec X).op ⋙ F.obj) :=
  NatIso.ofComponents
    (fun a => etaleCoproductSectionsIso F (chartι U (op a)) (chartCoproduct U (op a)))
    (fun f => chartLevel_naturality F (U.U.map f.op)
      ((U.augmentation.naturality f.op).trans (Category.comp_id _)))

/-- Each projection is restriction along the corresponding summand inclusion. -/
@[reassoc]
theorem chartEvaluationIso_hom_π (U : AffineHypercover X)
    (F : Sheaf X.smallEtaleTopology D) (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (chartEvaluationIso U F).hom.app a ≫
        Pi.π (fun j => F.obj.obj (op ((Scheme.AffineEtale.Spec X).obj
          ((chartFamily U (op a)).obj j)))) i =
      F.obj.map (chartι U (op a) i).op :=
  etaleCoproductSectionsIso_hom_π F (chartι U (op a)) (chartCoproduct U (op a)) i

/-- Naturality in refinements over the same base scheme. -/
@[reassoc]
theorem chartEvaluationIso_refinement (F : Sheaf X.smallEtaleTopology D)
    (f : U.U ⟶ V.U) (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    Functor.whiskerRight (levelsMap f hf).rightOp F.obj ≫ (chartEvaluationIso U F).hom =
      (chartEvaluationIso V F).hom ≫
        (chartProductsMap D f hf).app ((Scheme.AffineEtale.Spec X).op ⋙ F.obj) := by
  apply NatTrans.ext
  funext a
  exact chartLevel_naturality F (f.app (op a)) (NatTrans.congr_app hf (op a))

/-- Morphisms of sheaves act by their maps on each affine chart. -/
@[reassoc]
theorem chartEvaluationIso_naturality (U : AffineHypercover X)
    {F G : Sheaf X.smallEtaleTopology D} (α : F ⟶ G) :
    Functor.whiskerLeft (levels U).rightOp α.hom ≫ (chartEvaluationIso U G).hom =
      (chartEvaluationIso U F).hom ≫
        (chartProducts U D).map (Functor.whiskerLeft (Scheme.AffineEtale.Spec X).op α.hom) := by
  apply NatTrans.ext
  funext a
  exact etaleCoproductSectionsIso_sheaf_naturality F α (chartι U (op a)) (chartCoproduct U (op a))

end Evaluation

section SmoothBase

variable {Y : smoothSchemes.FullSubcategory} {B : Type} [CommRing B]
    {F G : Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)}
    {E H : smoothRings.FullSubcategory ⥤ ModuleCat.{0} B}

/-- Paper: Theorem 7.3.1, p. 16. The isomorphism of functors from sheaves
of modules to cosimplicial modules, using restriction to the affine basis. -/
@[expose] def chartEvaluationNatIso (Y : smoothSchemes.FullSubcategory)
    (U : AffineHypercover Y.obj) (B : Type) [CommRing B] :
    sheafToPresheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B) ⋙
        (Functor.whiskeringLeft _ _ _).obj (levels U).rightOp ≅
      restrictCharts Y B ⋙ chartProducts U (ModuleCat.{0} B) :=
  NatIso.ofComponents (chartEvaluationIso U) (fun α => chartEvaluationIso_naturality U α)

/-- Paper: Theorem 7.3.1, p. 16. Given the identification on the affine
étale basis, evaluating the sheaf on whole levels gives the cosimplicial
module of products for the original smooth-ring diagram. Applying `chartRings`
to the charts recovers the given rings and component maps definitionally. -/
def evaluationIso (U : AffineHypercover Y.obj)
    (e : (restrictCharts Y B).obj F ≅ chartRings Y ⋙ E) :
    (levels U).rightOp ⋙ F.obj ≅ U.U.rightOp ⋙ onFamilies E :=
  (chartEvaluationNatIso Y U B).app F ≪≫ (chartProducts U _).mapIso e

/-- In each degree the comparison restricts to the chart, then applies
the given identification on that chart. -/
@[reassoc]
theorem evaluationIso_hom_π (U : AffineHypercover Y.obj)
    (e : (restrictCharts Y B).obj F ≅ chartRings Y ⋙ E)
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (evaluationIso U e).hom.app a ≫ Pi.π (fun j => E.obj ((U.U.obj (op a)).obj j).unop) i =
      F.obj.map (chartι U (op a) i).op ≫ e.hom.app (op ((chartFamily U (op a)).obj i)) := by
  change ((chartEvaluationIso U F).hom.app a ≫
    Limits.Pi.map (fun j => e.hom.app (op ((chartFamily U (op a)).obj j)))) ≫ _ = _
  erw [Category.assoc, Pi.map_π, ← Category.assoc]
  exact (chartEvaluationIso_hom_π U F a i) =≫ e.hom.app (op ((chartFamily U (op a)).obj i))

/-- Paper: Theorem 7.3.1, p. 16. The comparison intertwines pullback along
a refinement over the fixed base with the map on products of affine values. -/
@[reassoc]
theorem evaluationIso_refinement {U V : AffineHypercover Y.obj}
    (e : (restrictCharts Y B).obj F ≅ chartRings Y ⋙ E)
    (f : U.U ⟶ V.U) (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    Functor.whiskerRight (levelsMap f hf).rightOp F.obj ≫ (evaluationIso U e).hom =
      (evaluationIso V e).hom ≫ Functor.whiskerRight f.rightOp (onFamilies E) := by
  refine (chartEvaluationIso_refinement_assoc F f hf ((chartProducts U _).map e.hom)).trans ?_
  exact ((chartEvaluationIso V F).hom ≫= ((chartProductsMap _ f hf).naturality e.hom).symm).trans
    (Category.assoc _ _ _).symm

/-- Paper: Theorem 7.3.1, p. 16. A map of sheaves and a map of smooth-ring
diagrams agreeing under the affine identifications give the same map of
cosimplicial modules under the comparison. -/
@[reassoc]
theorem evaluationIso_naturality (U : AffineHypercover Y.obj)
    (e : (restrictCharts Y B).obj F ≅ chartRings Y ⋙ E)
    (e' : (restrictCharts Y B).obj G ≅ chartRings Y ⋙ H) (α : F ⟶ G) (τ : E ⟶ H)
    (h : (restrictCharts Y B).map α ≫ e'.hom = e.hom ≫ Functor.whiskerLeft (chartRings Y) τ) :
    Functor.whiskerLeft (levels U).rightOp α.hom ≫ (evaluationIso U e').hom =
      (evaluationIso U e).hom ≫ Functor.whiskerLeft U.U.rightOp (onFamiliesMap τ) := by
  have hc := congrArg (chartProducts U _).map h
  rw [Functor.map_comp, Functor.map_comp] at hc
  refine (chartEvaluationIso_naturality_assoc U α ((chartProducts U _).map e'.hom)).trans ?_
  exact ((chartEvaluationIso U F).hom ≫= hc).trans (Category.assoc _ _ _).symm

end SmoothBase

end Masullo.ADII.Descent.EtaleNerve
