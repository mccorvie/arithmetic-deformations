module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCollect
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete II.3.8.4.1. Collecting an extended cochain complex objectwise
agrees with extending the complex of presheaves. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
universe u

open CategoryTheory HomologicalComplex GenericZero
variable {C V : Type*} [Category* C] [Category* V] [Abelian V]
local notation "N" => ComplexShape.embeddingUpNat

private def evaluated (M : CochainComplex (C ⥤ V) ℕ) (X : C) :
    ((M.extend N).asFunctor.obj X) ≅ (M.asFunctor.obj X).extend N :=
  (mapHomologicalComplexExtendIso ((evaluation C V).obj X) M N).symm

private theorem natural (M : CochainComplex (C ⥤ V) ℕ) {X Y : C} (f : X ⟶ Y) :
    (M.extend N).asFunctor.map f ≫ (evaluated M Y).hom =
      (evaluated M X).hom ≫ extendMap (M.asFunctor.map f) N :=
  mapHomologicalComplexExtendIso_inv_naturality_functor ((evaluation C V).obj X)
    M ((evaluation C V).map f) N

private def terms (M : CochainComplex (C ⥤ V) ℕ) (i : ℤ) :
    (M.extend N).X i ≅ (collect M.asFunctor).X i :=
  NatIso.ofComponents (fun X ↦ Hom.isoApp (evaluated M X) i) (fun f ↦
    congrArg (fun g ↦ g.f i) (natural M f))

/-- Evaluation is compatible with extension by zero, simultaneously
in the object of the test category and in the cochain degree. -/
public def collectIso (M : CochainComplex (C ⥤ V) ℕ) :
    M.extend N ≅ collect M.asFunctor :=
  Hom.isoOfComponents (terms M) (fun i j _ ↦ NatTrans.ext (funext fun X ↦
    (evaluated M X).hom.comm i j))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedCover
