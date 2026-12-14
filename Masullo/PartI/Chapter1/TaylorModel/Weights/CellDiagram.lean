module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.WeightDiagrams
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellAugmentation
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellPull
public import Masullo.PartI.Chapter1.TaylorModel.Weights.CellProjective

/-! Theorem I.1.6.4.3, p. 46. The ordered cell complexes
with their signed restriction maps form a diagram of projective
resolutions at the nonempty indices. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.Cell

open CategoryTheory HomologicalComplex

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  (R : Type) [CommRing R] (r : LinearOrder I) (s : LinearOrder J) (t : LinearOrder L)
  (u : I ↪ J) (v : J ↪ L)

theorem pull_augmentation :
    pull R r s u ≫ augmentation R r = augmentation R s := by
  apply to_single_hom_ext
  refine NatTrans.ext (funext fun b => ?_)
  apply gen_ext R
  intro x
  erw [comp_f, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
    pull_gen_zero, augmentation_gen, augmentation_gen]

/-- Signed restriction in cohomological grading. -/
@[expose] def restrictWeight : cellWeight R s ⟶ cellWeight R r :=
  extendMap (pull R r s u) ComplexShape.embeddingDownNat

@[simp] theorem restrictWeight_id :
    restrictWeight R r r (.refl I) = 𝟙 _ := by
  unfold restrictWeight
  rw [pull_id, extendMap_id]
  rfl

theorem restrictWeight_comp :
    restrictWeight R s t v ≫ restrictWeight R r s u = restrictWeight R r t (u.trans v) := by
  unfold restrictWeight
  erw [← extendMap_comp, pull_comp]

/-- The augmentation of the cell complex in cohomological grading. -/
@[expose] def weightAugmentation :
    cellWeight R r ⟶ (CochainComplex.singleFunctor _ 0).obj (simplexUnit R) :=
  extendMap (augmentation R r) ComplexShape.embeddingDownNat ≫
    (extendSingleIso ComplexShape.embeddingDownNat (simplexUnit R) 0 0 (by simp)).hom

theorem restrictWeight_augmentation :
    restrictWeight R r s u ≫ weightAugmentation R r = weightAugmentation R s := by
  unfold restrictWeight weightAugmentation
  erw [← Category.assoc, ← extendMap_comp, pull_augmentation]

theorem quasiIso_weightAugmentation : QuasiIso (weightAugmentation R r) := by
  let e := extendSingleIso ComplexShape.embeddingDownNat (simplexUnit R) 0 0 (by simp)
  have hε : QuasiIso (extendMap (augmentation R r) ComplexShape.embeddingDownNat) :=
    (quasiIso_extendMap_iff _ _).mpr (quasiIso_augmentation R r)
  exact (quasiIso_iff_comp_right _ e.hom).mpr hε

theorem weightAugmentation_gen {b : SimplexCategory} (x : Cells I b 0) :
    (show R from ((weightAugmentation R r).f 0).app b (cellWeightGen R r x)) = 1 := by
  unfold weightAugmentation
  erw [comp_f, extendMap_f _ _ (i := 0) (by simp), extendSingleIso_hom_f]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  change (((augmentation R r).f 0).app b).hom
    (((cellWeightXIso R r 0).hom.app b).hom (cellWeightGen R r x)) = (1 : R)
  rw [cellWeightXIso_gen, augmentation_gen]

theorem restrictWeight_gen {b : SimplexCategory} {n : ℕ} (x : Cells J b n)
    (h : Supported u x.1.val) :
    (((restrictWeight R r s u).f (-(n : ℤ))).app b).hom (cellWeightGen R s x) =
      (koszul (restrictOrder u s) r (x.1.val ∘ u) : R) •
        cellWeightGen R r (restrictCell u x h) := by
  unfold restrictWeight
  erw [extendMap_f _ _ (i := n) (by simp)]
  change ((cellWeightXIso R r n).inv.app b).hom ((((pull R r s u).f n).app b).hom
    (((cellWeightXIso R s n).hom.app b).hom (cellWeightGen R s x))) = _
  rw [cellWeightXIso_gen, pull_gen_of_supported R r s u x h, map_smul]
  rfl

theorem restrictWeight_gen_zero {b : SimplexCategory} {n : ℕ} (x : Cells J b n)
    (h : ¬ Supported u x.1.val) :
    (((restrictWeight R r s u).f (-(n : ℤ))).app b).hom (cellWeightGen R s x) = 0 := by
  unfold restrictWeight
  erw [extendMap_f _ _ (i := n) (by simp)]
  change ((cellWeightXIso R r n).inv.app b).hom ((((pull R r s u).f n).app b).hom
    (((cellWeightXIso R s n).hom.app b).hom (cellWeightGen R s x))) = 0
  rw [cellWeightXIso_gen, pull_gen_of_not_supported R r s u x h]
  exact map_zero _

/-- Changing the order is an isomorphism, also when the two enumerations
of the same finite type are given by different instances. -/
@[expose] def orderIso (s : LinearOrder I) (a b : Fintype I) :
    @cellWeight I a R _ r ≅ @cellWeight I b R _ s where
  hom := @restrictWeight I I b a R _ s r (.refl I)
  inv := @restrictWeight I I a b R _ r s (.refl I)
  hom_inv_id := by
    have e : b = a := Subsingleton.elim _ _
    subst b
    erw [restrictWeight_comp]
    exact @restrictWeight_id I a R _ r
  inv_hom_id := by
    have e : b = a := Subsingleton.elim _ _
    subst b
    erw [restrictWeight_comp]
    exact @restrictWeight_id I a R _ s

section Diagram

attribute [local instance] FintypeCat.fintype

/-- A presentation of each finite set by a linear order. -/
abbrev Orders := ∀ I : FintypeCat.{0}, LinearOrder I

variable (B : CommRingCat.{0}) (o : Orders)

/-- The cell diagram works for any choice of orders. No compatibility
of the choices with disjoint unions or injections is necessary. -/
@[expose] def diagram : WeightDiagram B where
  K I := cellWeight B (o I)
  pull {I J} f := restrictWeight B (o I) (o J) f
  pull_id I := restrictWeight_id B (o I)
  pull_comp {I J L} f g := (restrictWeight_comp B (o I) (o J) (o L) f g).symm
  ε I := weightAugmentation B (o I)
  pull_ε {I J} f := restrictWeight_augmentation B (o I) (o J) f
  bounded I _ := cellWeight_isStrictlyLE B (o I)
  projective I _hI n := cellWeight_projective B (o I) n
  quasiIso_ε I _ := quasiIso_weightAugmentation B (o I)

theorem diagram_bounded (I : FintypeCat.{0}) : ((diagram B o).K I).IsStrictlyLE 0 :=
  cellWeight_isStrictlyLE B (o I)

end Diagram

end Masullo.ADII.Higher.Weighted.Cell
