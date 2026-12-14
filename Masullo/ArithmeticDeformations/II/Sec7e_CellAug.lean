module

public import Masullo.ArithmeticDeformations.II.Sec7e_CellProducts

/-! ADII v1, Theorem 7.2.1, pp. 14–15 (`thm:infty`, TeX lines 838–855).
The augmentation of the cell resolution respects the product on disjoint unions. -/

public section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory

section BlockOrder

variable (R : Type) [CommRing R] {I J : Type} [Fintype I] [Fintype J]
  (r : LinearOrder I) (s : LinearOrder J) (a : SimplexCategory)

private theorem bilinear_ext_zero
    {f g : ((cellWeight R r).X 0).obj a →ₗ[R] ((cellWeight R s).X 0).obj a →ₗ[R] R}
    (h : ∀ (x : Cells I a 0) (y : Cells J a 0),
      f (cellWeightGen R r x) (cellWeightGen R s y) =
      g (cellWeightGen R r x) (cellWeightGen R s y)) : f = g := by
  have h₁ : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply cellWeight_gen_ext R r (n := 0)
    intro x
    have h₂ : ModuleCat.ofHom (f (cellWeightGen R r x)) =
        ModuleCat.ofHom (g (cellWeightGen R r x)) :=
      cellWeight_gen_ext R s (n := 0) (fun y ↦ h x y)
    exact congrArg ModuleCat.Hom.hom h₂
  exact congrArg ModuleCat.Hom.hom h₁

/-- Joining two degree-zero cells gives a cell whose augmentation is again one. -/
private theorem weightAugmentation_mulAt :
    ((pairing R r s).mulAt a 0 0 0 rfl).compr₂
      (((weightAugmentation R (sumLexOrder r s)).f 0).app a).hom =
    (LinearMap.mul R R).compl₁₂ (((weightAugmentation R r).f 0).app a).hom
      (((weightAugmentation R s).f 0).app a).hom := by
  apply bilinear_ext_zero R r s a
  intro x y
  have hj : (pairing R r s).mulAt a 0 0 0 rfl (cellWeightGen R r x) (cellWeightGen R s y) =
      cellWeightGen R (sumLexOrder r s) (join (k := 0) rfl x y) :=
    pairing_mulAt_gen R r s rfl x y
  change (show R from ((weightAugmentation R (sumLexOrder r s)).f 0).app a
    ((pairing R r s).mulAt a 0 0 0 rfl (cellWeightGen R r x) (cellWeightGen R s y))) =
    (show R from ((weightAugmentation R r).f 0).app a (cellWeightGen R r x)) *
      (show R from ((weightAugmentation R s).f 0).app a (cellWeightGen R s y))
  rw [hj, weightAugmentation_gen, weightAugmentation_gen, weightAugmentation_gen, one_mul]

end BlockOrder

attribute [local instance] FintypeCat.fintype
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)

variable (B : CommRingCat.{0}) (o : Orders)

/-- Paper: ADII v1, Theorem 7.2.1, pp. 14–15.
Reconstruction: the cell product preserves the augmentation for every choice of
orders, including when either index set is empty. This is the defining formula
of `WeightDiagram.Products.Augmented`, whose body is hidden outside its module. -/
theorem products_augmented :
    ∀ (I J : FintypeCat.{0}) (a : SimplexCategory)
      (u : (((diagram B o).K I).X 0).obj a) (v : (((diagram B o).K J).X 0).obj a),
    (show B from (((diagram B o).ε sumI(I,J)).f 0).app a
      (((products B o).pair I J).mul a 0 0 u v)) =
    (show B from (((diagram B o).ε I).f 0).app a u) *
      (show B from (((diagram B o).ε J).f 0).app a v) := by
  intro I J a u v
  -- The identity embedding changes from the sum enumeration to the diagram's enumeration.
  have h : (blockIso B o I J).hom ≫ (diagram B o).ε sumI(I,J) =
      weightAugmentation B (sumLexOrder (o I) (o J)) :=
    @restrictWeight_augmentation (Sum I J) (Sum I J) (FintypeCat.fintype (X := sumI(I,J)))
      inferInstance B _ (o sumI(I,J)) (sumLexOrder (o I) (o J)) (.refl _)
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f ↦ f.f 0) h) a)
    ((pairing B (o I) (o J)).mulAt a 0 0 0 rfl u v)
  have hm := weightAugmentation_mulAt B (o I) (o J) a
  exact he.trans (LinearMap.congr_fun (LinearMap.congr_fun hm u) v)

end Masullo.ADII.Higher.Weighted.Cell
