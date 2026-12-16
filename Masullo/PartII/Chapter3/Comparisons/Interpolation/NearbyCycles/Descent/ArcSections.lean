module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcYoneda
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcExact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-! Complete II.3.8.4.1. The sheafification adjunction identifies Hom
from the free sheaves in the Čech resolution with actual sections. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

variable {q : ℕ} [HasSheafify (topology.{u} q) AddCommGrpCat.{u+1}]
  (J : Sheaf (topology.{u} q) AddCommGrpCat.{u+1})

/-- Sections of J at a ring by evaluation at the universal element. -/
public def sectionsEquiv (B : CommRingCat.{u}) :
    ((presheafToSheaf (topology q) AddCommGrpCat.{u+1}).obj (ab B) ⟶ J) ≃+
      J.obj.obj (op (op B)) :=
  ((sheafificationAdjunction _ _).homAddEquiv (ab B) J).trans (evaluationEquiv B J.obj)

/-- A morphism of rings acts by the prescribed restriction on sections. -/
public theorem sections_pre {B D : CommRingCat.{u}} (g : B ⟶ D)
    (f : (presheafToSheaf (topology q) AddCommGrpCat.{u+1}).obj (ab B) ⟶ J) :
    sectionsEquiv J D ((presheafToSheaf (topology q) _).map (abMap g) ≫ f) =
      J.obj.map g.op.op (sectionsEquiv J B f) := by
  let a := sheafificationAdjunction (topology q) AddCommGrpCat.{u+1}
  refine (congrArg (evaluationEquiv D J.obj) (a.homEquiv_naturality_left (abMap g) f)).trans ?_
  exact evaluation_pre B J.obj g (a.homEquiv (ab B) J f)

/-- The two cosimplicial diagrams of abelian groups are naturally isomorphic. -/
public def sectionsIso (f : Arrow CommRingCat.{u}) :
    (sheafNerve q f).left.rightOp ⋙ preadditiveYoneda.obj J ≅
      f.cechConerve ⋙ opOp _ ⋙ J.obj :=
  NatIso.ofComponents (fun a ↦ (sectionsEquiv J (f.cechConerve.obj a)).toAddCommGrpIso) (by
    intro a b θ
    exact ConcreteCategory.hom_ext _ _ fun g ↦ sections_pre J (f.cechConerve.map θ) g)

/-- The augmented term is the value of the sheaf at the base. -/
@[expose] public def origin (f : Arrow CommRingCat.{u}) :
    J.obj.obj (op (op f.left)) ≅ (preadditiveYoneda.obj J).obj (op (sheafNerve q f).right) :=
  (sectionsEquiv J f.left).toAddCommGrpIso.symm

/-- The augmentation corresponds to restriction from the base ring. -/
public theorem restrict (f : Arrow CommRingCat.{u}) (a : SimplexCategory) :
    (origin J f).hom ≫ (preadditiveYoneda.obj J).map
      ((sheafNerve q f).hom.app (op a)).op ≫ (sectionsIso J f).hom.app a =
    J.obj.map (f.augmentedCechConerve.hom.app a).op.op := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine (sections_pre J (f.augmentedCechConerve.hom.app a)
    ((sectionsEquiv J f.left).symm x)).trans ?_
  exact congrArg (J.obj.map (f.augmentedCechConerve.hom.app a).op.op)
    ((sectionsEquiv J f.left).apply_symm_apply x)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
