module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Core
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Masullo.PartI.Chapter3.EtaleDescent.Global.AlgebraCone
import Masullo.PartI.Chapter3.EtaleDescent.Global.Imports
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
import Masullo.PartI.Chapter3.EtaleDescent.Products.LocalizedLimits
import Masullo.PartI.Chapter3.EtaleDescent.Products.NormalizedProducts
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Completeness
import Masullo.PartI.Chapter3.EtaleDescent.Global.Restriction

/-! Theorem I.3.2.1.4, p. 84. Multiplicative hyperdescent on the smooth site,
restriction to the small étale site, and direct image from the special fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmSch" => smoothSchemes.FullSubcategory
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Theorem I.3.2.1.4, p. 84. A smooth scheme together with an affine
étale hypercover for computing its sections. -/
structure Covered where
  base : SmSch
  cover : AffineHypercover base.obj

/-- Paper: Theorem I.3.2.1.4, p. 84. A map of augmented hypercovers over an
arbitrary morphism of smooth schemes. -/
@[ext] structure Covered.Hom (X Y : Covered) where
  base : X.base ⟶ Y.base
  levels : X.cover.U ⟶ Y.cover.U
  over : Functor.whiskerRight levels realizeFamily ≫ Y.cover.augmentation =
    X.cover.augmentation ≫ (SimplicialObject.const Scheme).map base.hom

instance instCategoryCoveredSec7i : Category Covered where
  Hom := Covered.Hom
  id X := { base := 𝟙 _, levels := 𝟙 _, over := by simp }
  comp f g := {
    base := f.base ≫ g.base
    levels := f.levels ≫ g.levels
    over := by
      rw [Functor.whiskerRight_comp, Category.assoc, g.over, ← Category.assoc, f.over, Category.assoc]
      rfl }

/-- Paper: Theorem I.3.2.1.4, p. 84. Forget the hypercover while retaining its base map. -/
@[expose] def baseScheme : Covered ⥤ SmSch where
  obj := Covered.base
  map := Covered.Hom.base

/-- Paper: Theorem I.3.2.1.4, p. 84. The identity of a hypercover fixes every
coefficient on its diagonal. -/
theorem diagonal_id (X : Covered) : diagonalMap (𝟙 X.cover.U) = 𝟙 _ := by
  ext a : 2
  simp [diagonalMap, diagonal]
  rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. Actual coefficient pullbacks on hypercover
diagonals compose contravariantly. -/
theorem diagonal_comp {X Y Z : Covered} (f : X ⟶ Y) (g : Y ⟶ Z) :
    diagonalMap (f.levels ≫ g.levels) = diagonalMap g.levels ≫ diagonalMap f.levels := by
  ext a : 2
  simp [diagonalMap, diagonal]
  rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. The diagonal algebra, strictly functorial for
all maps of the chosen hypercovers. -/
@[expose] def coverDiagram : Coveredᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{0} Sh where
  obj X := diagonal X.unop.cover.U
  map f := diagonalMap f.unop.levels
  map_id X := diagonal_id X.unop
  map_comp f g := diagonal_comp g.unop f.unop

/-- Paper: Theorem I.3.2.1.4, p. 84. On an affine hypercover, taking the
algebra totalization of the diagonal computes the homotopy limit of the
algebra totalizations in the outer simplex degree. -/
theorem iterated_limit {M : DiscreteModel} (T : Totalization M) (X : Covered) :
    IsHomotopyLimit weakEquivalences (X.cover.U.rightOp ⋙ onFamilies commonFunctor ⋙ T.total)
      (T.total.obj (diagonal X.cover.U)) := by
  exact totalization_diagonal_limit T (X.cover.U.rightOp ⋙ onFamilies commonFunctor)

/-- Paper: Theorem I.3.2.1.4, p. 84. The augmentation on a smooth affine is a
limit cone of algebras. Its projection to every component is induced by the
structure morphism of that component. The cone is tested after localizing
whole cosimplicial diagrams at componentwise weak equivalences. -/
theorem algebra_hyperdescent {M : DiscreteModel} (T : Totalization M)
    (A : smoothRings.FullSubcategory) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))) :
    let D := U.U.rightOp ⋙ onFamilies commonFunctor
    ∃ aug : (Functor.const SimplexCategory).obj (common A) ⟶ D,
      (∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
        let V := U.U.obj (op a)
        let inc := Sigma.ι (fun j => (smoothRings.ι.op ⋙ Scheme.Spec).obj (V.obj j)) i
        ∃ f : A ⟶ (V.obj i).unop, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
          aug.app a ≫ Pi.π (fun j => common (V.obj j).unop) i = commonMap f) ∧
      IsHomotopyLimitCone weakEquivalences
        ((Functor.constComp SimplexCategory (common A) T.total).inv ≫ Functor.whiskerRight aug T.total) :=
  algebra_hyperdescent_of_diagonal_quasiIso T A U
    ((affine_hyperdescent_iff A U).mp (affine_hyperdescent A U))

/-- Paper: Theorem I.3.2.1.4, p. 84. The individual coefficient projections
give the universal cone on the algebra values of a disjoint union. -/
theorem product_limit {M : DiscreteModel} (T : Totalization M)
    (U : FormalCoproduct.{0} smoothRings.FullSubcategoryᵒᵖ) :
    let W := weakEquivalences
    let D := Discrete.functor fun i : U.I => (algebraFunctor T).obj (U.obj i).unop
    let A := T.total.obj ((onFamilies commonFunctor).obj (op U))
    let π : (Functor.const (Discrete U.I)).obj A ⟶ D := Discrete.natTrans fun i =>
      T.total.map (Pi.π (fun k => common (U.obj k).unop) i.as)
    IsHomotopyLimitCone W π := by
  intro W D A π
  let := normalization_preservesProducts U.I fun Y i => normalizeMap_apply_val (Pi.π Y i)
  refine IsHomotopyLimitCone.of_limit_lift W (c := π) (fun _ _ f hf => weakEquivalences_limMap f hf) ?_
  exact T.weakEquivalences_product_lift (fun i : U.I => common (U.obj i).unop)

/-- Paper: Theorem I.3.2.1.4, p. 84. A two-component cover of the integral point
has a universal algebra augmentation and nonzero underlying derived sections. -/
theorem algebra_hyperdescent_witness :
    ∃ (M : DiscreteModel) (T : Totalization M) (A : smoothRings.FullSubcategory)
      (_ : A.obj ≃+* ℤ) (U : AffineHypercover (Scheme.Spec.obj (op A.obj))),
      Nonempty ((U.U.obj (op (SimplexCategory.mk 0))).I ≃ Fin 2) ∧
      ¬ IsZero (DerivedCategory.Q.obj (underlying.obj ((algebraFunctor T).obj A))) ∧
      ∃ aug : (Functor.const SimplexCategory).obj (common A) ⟶ U.U.rightOp ⋙ onFamilies commonFunctor,
        IsHomotopyLimitCone weakEquivalences
          ((Functor.constComp SimplexCategory (common A) T.total).inv ≫ Functor.whiskerRight aug T.total) := by
  obtain ⟨M, T, A₀, φ, hA₀, -⟩ := totalization_point_witness
  obtain ⟨U, hU, -, -⟩ := point_hypercover_witness
  let A : smoothRings.FullSubcategory := ⟨CommRingCat.of ℤ, (inferInstance : Algebra.Smooth ℤ ℤ)⟩
  let e : A₀ ≅ A := smoothRings.fullyFaithfulι.preimageIso φ.toCommRingCatIso
  obtain ⟨aug, -, haug⟩ := algebra_hyperdescent T A U
  refine ⟨M, T, A, RingEquiv.refl ℤ, U, hU, ?_, aug, haug⟩
  intro hz
  exact hA₀ (hz.of_iso (DerivedCategory.Q.mapIso (underlying.mapIso ((algebraFunctor T).mapIso e))))

/-- Paper: Theorem I.3.2.1.4, p. 84. A model of the global hypersheaf. Its
values and maps agree with the multiplicative hypercover calculation by
natural weak equivalences on the entire category of covered schemes.
On affine schemes the agreement is with the original affine algebra functor. -/
structure GlobalModel {M : DiscreteModel} (T : Totalization M) where
  value : SmSchᵒᵖ ⥤ IAlgebra
  on_covers : ∃ (W : Coveredᵒᵖ ⥤ IAlgebra) (l : baseScheme.op ⋙ value ⟶ W)
    (r : coverDiagram ⋙ T.total ⟶ W),
    diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r
  affineAgreement : ∃ (spec : smoothRings.FullSubcategoryᵒᵖ ⥤ SmSch)
    (_ : spec ⋙ smoothSchemes.ι ≅ smoothRings.ι.op ⋙ Scheme.Spec)
    (W : smoothRings.FullSubcategory ⥤ IAlgebra) (l : spec.rightOp ⋙ value ⟶ W)
    (r : algebraFunctor T ⟶ W),
    diagramEquivalences weakEquivalences _ l ∧ diagramEquivalences weakEquivalences _ r
  sections_iso (Y : SmSch) : Nonempty (DerivedCategory.Q.obj (underlying.obj (value.obj (op Y))) ≅
    etaleSections Y cochains)

end Masullo.ADII.Descent
