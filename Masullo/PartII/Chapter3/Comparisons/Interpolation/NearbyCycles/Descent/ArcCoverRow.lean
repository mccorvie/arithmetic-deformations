module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoverRowExact
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDescent

/-! Complete II.3.8.4.1. Descent for actual sections on an arbitrary
single affine arc cover at p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology Generic
open scoped Simplicial
universe u

attribute [local instance] AffineCris.cochainSigns

variable {p : ℕ} [HasSheafify (topology.{u} p) AddCommGrpCat.{u+1}]
    (f : Arrow CommRingCat.{u})

/-- For an injective arc sheaf the augmented Čech cochains are exact. -/
public theorem coverRow (hf : IsArcAt p f.hom.hom)
    (J : Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) [Injective J]
    (a : (CochainComplex.single₀ _).obj (J.obj.obj (op (op f.left))) ⟶
      (alternatingCofaceMapComplex _).obj (f.cechConerve ⋙ opOp _ ⋙ J.obj))
    (ha : a.f 0 = J.obj.map (f.augmentedCechConerve.hom.app ⦋0⦌).op.op) : QuasiIso a :=
  cochains J (sheafNerve p f) (coverExact f hf) (origin J f) (sectionsIso J f) a
    (ha.trans (restrict J f ⦋0⦌).symm)

variable (I : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ)

/-- Apply sections to the augmentation, identifying the constant source. -/
@[expose] public def coverAugmentation :
    (Functor.const SimplexCategory).obj ((sections I).obj f.left) ⟶
      f.cechConerve ⋙ sections I where
  app a := (sections I).map (f.augmentedCechConerve.hom.app a)
  naturality a b θ := by
    have h := f.augmentedCechConerve.hom.naturality θ
    change 𝟙 _ ≫ _ = _ at h
    rw [Category.id_comp] at h
    change 𝟙 _ ≫ _ = _ ≫ (sections I).map (f.cechConerve.map θ)
    rw [Category.id_comp]
    exact (congrArg (sections I).map h).trans ((sections I).map_comp _ _)

/-- This is the whiskered Čech augmentation with its constant source transported
by the canonical functor isomorphism. -/
public theorem coverAugmentation_eq :
    coverAugmentation f I = (Functor.constComp SimplexCategory f.left (sections I)).inv ≫
      Functor.whiskerRight f.augmentedCechConerve.hom (sections I) := by
  apply NatTrans.ext
  funext a
  exact (Category.id_comp ((sections I).map (f.augmentedCechConerve.hom.app a))).symm

/-- The horizontal augmentation is a quasi-isomorphism in each injective degree. -/
public theorem coverRows (hf : IsArcAt p f.hom.hom) (n : ℕ) [Injective (I.X n)] :
    QuasiIso (rowAugmentation (coverAugmentation f I) n) := by
  let a := coverAugmentation f I
  let u := evaluateRow (f.cechConerve ⋙ sections I) n
  apply (quasiIso_iff_comp_right (rowAugmentation a n) u.hom).mp
  exact coverRow f hf (I.X n) (rowAugmentation a n ≫ u.hom) (evaluateRow_zero a n)

/-- Sections of a nonnegative complex of injective arc sheaves satisfy
Čech descent along any single arc cover at p. -/
public theorem coverDescent (hf : IsArcAt p f.hom.hom)
    (K : CochainComplex (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) ℕ)
    [∀ n, Injective (K.X n)] :
    QuasiIso (totalAugmentation (coverAugmentation f K)) :=
  totalAugmentation_quasiIso _ (fun n ↦ coverRows f K hf n)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
