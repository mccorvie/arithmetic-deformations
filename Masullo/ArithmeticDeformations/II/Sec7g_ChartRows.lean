module

public import Masullo.ArithmeticDeformations.II.Sec7g_EtaleEvaluation
public import Masullo.ArithmeticDeformations.II.Sec7h_Charts

/-!
# Chart sections and the augmented cosimplicial module of affine values

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–955, especially 947 and 951).
`EtaleNerve.evaluationIso U e` applies the affine comparison `e` after restriction
to each summand. Its projections determine the comparison for all hypercovers
and compute pullbacks along simplicial maps and refinements.

Over `Spec R` the identity chart identifies the source of the augmentation.
Naturality of `e` for each chart's structure map then identifies the entire
augmentation with `augmentFamilies`, including degree zero of `rowAugmentation`.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine EtaleNerve
open scoped Simplicial

section Rows

variable {Y : smoothSchemes.FullSubcategory} {B : Type} [CommRing B]
    {F : Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)}
    {A : smoothRings.FullSubcategory ⥤ ModuleCat.{0} B}
    (e : (restrictCharts Y B).obj F ≅ chartRings Y ⋙ A)

/-- Paper: Theorem 7.3.1, p. 16. There is a unique family of cosimplicial
isomorphisms given on each projection by restriction followed by `e` and
commuting with pullback along every refinement over the base. -/
theorem existsUnique_chartRowsIso :
    ∃! E : ∀ U : AffineHypercover Y.obj, (levels U).rightOp ⋙ F.obj ≅ U.U.rightOp ⋙ onFamilies A,
      (∀ (U : AffineHypercover Y.obj) (a : SimplexCategory) (i : (U.U.obj (op a)).I),
        (E U).hom.app a ≫ Pi.π (fun j => A.obj ((U.U.obj (op a)).obj j).unop) i =
          F.obj.map (chartι U (op a) i).op ≫ e.hom.app (op ((chartFamily U (op a)).obj i))) ∧
      ∀ {U V : AffineHypercover Y.obj} (f : U.U ⟶ V.U)
        (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation),
        Functor.whiskerRight (levelsMap f hf).rightOp F.obj ≫ (E U).hom =
          (E V).hom ≫ Functor.whiskerRight f.rightOp (onFamilies A) := by
  refine ⟨fun U => evaluationIso U e,
    ⟨fun U => evaluationIso_hom_π U e, fun f hf => evaluationIso_refinement e f hf⟩, ?_⟩
  rintro E ⟨hE, _⟩
  funext U
  apply Iso.ext
  apply NatTrans.ext
  funext a
  refine Pi.hom_ext (f := fun j => A.obj ((U.U.obj (op a)).obj j).unop) _ _ fun i => ?_
  exact (hE U a i).trans (evaluationIso_hom_π U e a i).symm

/-- Restricting the inverse comparison to one summand recovers the
corresponding projection followed by the inverse chart identification. -/
@[reassoc]
theorem evaluationIso_inv_ι (U : AffineHypercover Y.obj)
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    (evaluationIso U e).inv.app a ≫ F.obj.map (chartι U (op a) i).op =
      Pi.π (fun j => A.obj ((U.U.obj (op a)).obj j).unop) i ≫
        e.inv.app (op ((chartFamily U (op a)).obj i)) := by
  erw [← cancel_epi ((evaluationIso U e).hom.app a), Iso.hom_inv_id_app_assoc,
    ← Category.assoc, evaluationIso_hom_π, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

variable {U V : AffineHypercover Y.obj}

/-- Paper: Theorem 7.3.1, p. 16. Pullback along a refinement selects the
specified target chart, then acts by the component ring map. -/
@[reassoc]
theorem evaluationIso_refinement_π (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    F.obj.map ((levelsMap f hf).app (op a)).op ≫ (evaluationIso U e).hom.app a ≫
        Pi.π (fun j => A.obj ((U.U.obj (op a)).obj j).unop) i =
      F.obj.map (chartι V (op a) ((f.app (op a)).f i)).op ≫
        e.hom.app (op ((chartFamily V (op a)).obj ((f.app (op a)).f i))) ≫
          A.map ((f.app (op a)).φ i).unop := by
  have h : F.obj.map ((levelsMap f hf).app (op a)).op ≫ (evaluationIso U e).hom.app a =
      (evaluationIso V e).hom.app a ≫ (onFamilies A).map (f.app (op a)).op :=
    NatTrans.congr_app (evaluationIso_refinement e f hf) a
  erw [← Category.assoc, h, Category.assoc, onFamilies_map_π, ← Category.assoc,
    evaluationIso_hom_π, Category.assoc]

/-- Paper: Theorem 7.3.1, p. 16. The same projection formula for every
simplex operator computes both cofaces and codegeneracies. -/
@[reassoc]
theorem evaluationIso_map_π (U : AffineHypercover Y.obj) {a b : SimplexCategory}
    (f : a ⟶ b) (i : (U.U.obj (op b)).I) :
    F.obj.map ((levels U).map f.op).op ≫ (evaluationIso U e).hom.app b ≫
        Pi.π (fun j => A.obj ((U.U.obj (op b)).obj j).unop) i =
      F.obj.map (chartι U (op a) ((U.U.map f.op).f i)).op ≫
        e.hom.app (op ((chartFamily U (op a)).obj ((U.U.map f.op).f i))) ≫
          A.map ((U.U.map f.op).φ i).unop := by
  have h : F.obj.map ((levels U).map f.op).op ≫ (evaluationIso U e).hom.app b =
      (evaluationIso U e).hom.app a ≫ (onFamilies A).map (U.U.map f.op).op :=
    (evaluationIso U e).hom.naturality f
  erw [← Category.assoc, h, Category.assoc, onFamilies_map_π, ← Category.assoc,
    evaluationIso_hom_π, Category.assoc]

end Rows

section Augmentation

variable {X : Scheme.{0}} {B : Type} [CommRing B]

/-- The given augmentation viewed over the identity object of the small étale site. -/
@[expose] def levelsToBase (U : AffineHypercover X) :
    levels U ⟶ (SimplicialObject.const X.Etale).obj (Scheme.Etale.mk (𝟙 X)) where
  app a := MorphismProperty.Over.homMk (U.augmentation.app a) (Category.comp_id _)
  naturality _ _ f := MorphismProperty.Over.Hom.ext (U.augmentation.naturality f)

/-- Paper: Theorem 7.3.1, p. 16. Restrict sections on the base to all
realized levels of the hypercover. -/
def augmentSections (U : AffineHypercover X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) :
    (Functor.const SimplexCategory).obj (F.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) ⟶
      (levels U).rightOp ⋙ F.obj where
  app a := F.obj.map ((levelsToBase U).app (op a)).op
  naturality a b f := by
    have h : (levels U).map f.op ≫ (levelsToBase U).app (op a) =
        (levelsToBase U).app (op b) :=
      ((levelsToBase U).naturality f.op).trans (Category.comp_id _)
    change 𝟙 _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map ((levels U).map f.op).op
    rw [Category.id_comp, ← F.obj.map_comp, ← op_comp, h]

/-- Each component is restriction along the given structure morphism. -/
@[simp]
theorem augmentSections_app (U : AffineHypercover X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) (a : SimplexCategory) :
    (augmentSections U F).app a = F.obj.map ((levelsToBase U).app (op a)).op := by rfl

/-- Refinements over the base preserve the augmentation of sections. -/
@[reassoc]
theorem augmentSections_refinement (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} B))
    {U V : AffineHypercover X} (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation) :
    augmentSections V F ≫ Functor.whiskerRight (levelsMap f hf).rightOp F.obj =
      augmentSections U F := by
  apply NatTrans.ext
  funext a
  have h : (levelsMap f hf).app (op a) ≫ (levelsToBase V).app (op a) =
      (levelsToBase U).app (op a) :=
    MorphismProperty.Over.Hom.ext (NatTrans.congr_app hf (op a))
  change F.obj.map ((levelsToBase V).app (op a)).op ≫
    F.obj.map ((levelsMap f hf).app (op a)).op = F.obj.map ((levelsToBase U).app (op a)).op
  rw [← F.obj.map_comp, ← op_comp, h]

end Augmentation

section Affine

variable (R : smoothRings.FullSubcategory)

/-- The smooth scheme underlying the affine case of the comparison. -/
@[expose] def affineBase : smoothSchemes.FullSubcategory :=
  ⟨Spec R.obj, by
    change Smooth _
    rw [show specZIsTerminal.from (Spec R.obj) = Spec.map (CommRingCat.ofHom (algebraMap ℤ R.obj))
      from specZIsTerminal.hom_ext _ _]
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr R.property)⟩

/-- The identity chart, whose ring under `chartRings (affineBase R)` is `R`. -/
@[expose] def affineBaseChart : (Spec R.obj).AffineEtale :=
  Scheme.AffineEtale.mk (𝟙 (Spec R.obj))

variable {B : Type} [CommRing B]
    {F : Sheaf (Spec R.obj).smallEtaleTopology (ModuleCat.{0} B)}
    {A : smoothRings.FullSubcategory ⥤ ModuleCat.{0} B}
    (U : AffineHypercover (Spec R.obj))
    (e : (restrictCharts (affineBase R) B).obj F ≅ chartRings (affineBase R) ⋙ A)

/-- Paper: Theorem 7.3.1, p. 16. The augmentation projected to one chart
is the action of its ring map after identifying sections on the base via `e`. -/
@[reassoc]
theorem evaluationIso_augmentation_π (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    F.obj.map ((levelsToBase U).app (op a)).op ≫ (evaluationIso U e).hom.app a ≫
        Pi.π (fun j => A.obj ((U.U.obj (op a)).obj j).unop) i =
      e.hom.app (op (affineBaseChart R)) ≫ A.map (componentMap R (U.augmentation.app (op a)) i) := by
  let g : (chartFamily U (op a)).obj i ⟶ affineBaseChart R :=
    MorphismProperty.CostructuredArrow.homMk (componentMap R (U.augmentation.app (op a)) i).hom.op
      trivial ((Category.comp_id _).trans (componentMap_spec _ _))
  have hg : chartι U (op a) i ≫ (levelsToBase U).app (op a) =
      (Scheme.AffineEtale.Spec (Spec R.obj)).map g :=
    MorphismProperty.Over.Hom.ext (componentMap_spec (A := R) (U.augmentation.app (op a)) i).symm
  erw [evaluationIso_hom_π, ← Category.assoc, ← F.obj.map_comp, ← op_comp, hg]
  exact e.hom.naturality g.op

/-- Paper: Theorem 7.3.1, p. 16. The comparison carries the cosimplicial
augmentation of sections to the canonical augmentation on families. -/
@[reassoc]
theorem evaluationIso_augmentation :
    augmentSections U F ≫ (evaluationIso U e).hom =
      (Functor.const SimplexCategory).map (e.hom.app (op (affineBaseChart R))) ≫
        augmentFamilies A R U := by
  apply NatTrans.ext
  funext a
  refine Pi.hom_ext (f := fun j => A.obj ((U.U.obj (op a)).obj j).unop) _ _ fun i => ?_
  erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc, augmentFamilies_π]
  exact evaluationIso_augmentation_π R U e a i

/-- Paper: Theorem 7.3.1, p. 16. The map into zeroth cochains agrees
with the degree-zero map of the affine augmentation. -/
@[reassoc]
theorem evaluationIso_augmentation_zero :
    F.obj.map ((levelsToBase U).app (op ⦋0⦌)).op ≫ (evaluationIso U e).hom.app ⦋0⦌ =
      e.hom.app (op (affineBaseChart R)) ≫ (augmentFamilies A R U).app ⦋0⦌ :=
  NatTrans.congr_app (evaluationIso_augmentation R U e) ⦋0⦌

attribute [local instance] cochainProducts

/-- Paper: Theorem 7.3.1, p. 16. For degree `q` of a complex of coefficients,
the same square computes the degree-zero component of `rowAugmentation`
after comparing evaluation of the product with the product of evaluations. -/
@[reassoc]
theorem evaluationIso_rowAugmentation_zero
    (K : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ) (q : ℕ)
    (e : (restrictCharts (affineBase R) B).obj F ≅
      chartRings (affineBase R) ⋙ K ⋙ HomologicalComplex.eval _ _ q) :
    F.obj.map ((levelsToBase U).app (op ⦋0⦌)).op ≫ (evaluationIso U e).hom.app ⦋0⦌ =
      e.hom.app (op (affineBaseChart R)) ≫ (rowAugmentation (augmentFamilies K R U) q).f 0 ≫
        (onFamiliesComparison K (HomologicalComplex.eval _ _ q)).app (op (U.U.obj (op ⦋0⦌))) := by
  erw [rowAugmentation_f_zero]
  exact (evaluationIso_augmentation_zero R U e).trans
    (e.hom.app (op (affineBaseChart R)) ≫=
      (augmentFamilies_comparison K (HomologicalComplex.eval _ _ q) R U ⦋0⦌).symm)

end Affine

end Masullo.ADII.Descent
