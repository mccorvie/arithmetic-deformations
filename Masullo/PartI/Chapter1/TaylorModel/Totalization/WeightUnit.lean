module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.WeightSymmetry
import Masullo.PartI.Chapter1.TaylorModel.Weights.ConstWeight_Imports

/-! Theorem I.1.6.4.3, p. 46. The units of the input algebras
give a cocycle on the empty weight by precomposition with its augmentation. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.Weighted.WeightDiagram

open CategoryTheory CochainComplex.HomComplex HomologicalComplex

local notation "Δ" => SimplexCategory
local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "coeff" => SimplexWeights.coefficients

variable {R : CommRingCat.{0}} (D : WeightDiagram R)

private def units (X : Δ ⥤ ChainAlgebra R) :
    simplexUnit R ⟶ ((transpose R).obj (X ⋙ coeff emptyI)).X 0 where
  app a := ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf R R _).symm (X.obj a).unit)
  naturality a b f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (r : R) => ?_)
    change r • (X.obj b).unit = ((X.map f).app emptyI).f 0 (r • (X.obj a).unit)
    rw [map_smul, (X.map f).unit]

private def unitCochain (X : Δ ⥤ ChainAlgebra R) :=
  Cochain.fromSingleMk (units X) (show (0:ℤ) + 0 = 0 from rfl)

/-- The unit at the empty index, pulled back from the scalar weight. -/
def unit (X : Δ ⥤ ChainAlgebra R) :
    ((D.toSimplexWeights.level emptyI).obj X).X 0 :=
  ((precomp (D.ε emptyI)).app (X ⋙ coeff emptyI)).f 0 (unitCochain X)

theorem unit_closed (X : Δ ⥤ ChainAlgebra R) :
    ((D.toSimplexWeights.level emptyI).obj X).d 0 1 (D.unit X) = 0 := by
  let t := (precomp (D.ε emptyI)).app (X ⋙ coeff emptyI)
  change ((total _).obj _).d 0 1 (t.f 0 (unitCochain X)) = 0
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
  suffices h : δ 0 1 (unitCochain X) = 0 by
    rw [total_obj_d_apply, h, map_zero]
  unfold unitCochain
  rw [Cochain.δ_fromSingleMk _ _ 1 1 (zero_add 1)]
  have e : units X ≫ ((transpose R).obj (X ⋙ coeff emptyI)).d 0 1 = 0 := by
    refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun (r : R) => ?_))
    change ((X.obj a).level emptyI).d 0 1 (r • (X.obj a).unit) = 0
    rw [map_smul, (X.obj a).laws.unit_closed, smul_zero]
  rw [e]
  exact map_zero (Cochain.fromSingleLinearEquiv (R := R) (zero_add (1:ℤ))).symm

theorem projection_unit (X : Δ ⥤ ChainAlgebra R) (a : Δ)
    (w : ((D.K emptyI).X 0).obj a) :
    projection (D.K emptyI) (X ⋙ coeff emptyI) 0 0 0 rfl a (D.unit X) w =
      (show R from ((D.ε emptyI).f 0).app a w) • (X.obj a).unit := by
  unfold unit
  rw [projection_precomp, ModuleCat.comp_apply, projection_apply, unitCochain,
    Cochain.fromSingleMk_v]
  rfl

private theorem projection_unit_ne (X : Δ ⥤ ChainAlgebra R) (a : Δ)
    (i : ℤ) (hi : i ≠ 0) (w : ((D.K emptyI).X i).obj a) :
    projection (D.K emptyI) (X ⋙ coeff emptyI) 0 i (i+0) rfl a (D.unit X) w = 0 := by
  unfold unit
  rw [projection_precomp, ModuleCat.comp_apply]
  have h := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (simplexUnit R) i hi
  have e := h.eq_of_tgt ((D.ε emptyI).f i) 0
  rw [e]
  exact map_zero _

theorem map_unit {X Y : Δ ⥤ ChainAlgebra R} (f : X ⟶ Y) :
    ((D.toSimplexWeights.level emptyI).map f).f 0 (D.unit X) = D.unit Y := by
  apply total_ext (K := D.K emptyI) (X := Y ⋙ coeff emptyI)
  intro a i w
  change projection (D.K emptyI) (Y ⋙ coeff emptyI) 0 i (i+0) rfl a
    (((total (D.K emptyI)).map (Functor.whiskerRight f (coeff emptyI))).f 0 (D.unit X)) w = _
  erw [projection_total_map, ModuleCat.comp_apply]
  by_cases hi : i = 0
  · subst i
    erw [projection_unit, projection_unit, map_smul]
    exact congrArg ((show R from ((D.ε emptyI).f 0).app a w) • ·) (f.app a).unit
  erw [projection_unit_ne D X a i hi, projection_unit_ne D Y a i hi, map_zero]

theorem constant_unit (A : ChainAlgebra R) :
    (D.constantLevel A emptyI).f 0 A.unit = D.unit ((Functor.const Δ).obj A) := by
  apply total_ext (K := D.K emptyI) (X := (Functor.const Δ).obj A ⋙ coeff emptyI)
  intro a i w
  by_cases hi : i = 0
  · subst i
    erw [projection_unit]
    exact constComparison_app_f_zero (D.ε emptyI) (A.level emptyI) 0 A.unit a w
  rw [projection_unit_ne D _ a i hi]
  have e := constComparison_app_f_ne (D.ε emptyI) (A.level emptyI) 0 A.unit i (i+0) rfl hi
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e a)) w

namespace Products

variable {D} (W : D.Products)

/-- Adjoining the unique empty block is pullback along the unit
bijection. The weight of this block augments to one. -/
def Unital : Prop :=
  ∀ a : Δ, ∃ e : ((D.K emptyI).X 0).obj a,
    (show R from ((D.ε emptyI).f 0).app a e) = 1 ∧
    ∀ (I : FintypeCat.{0}) (i : ℤ) (w : ((D.K I).X i).obj a),
    HEq (((D.pull (I := sumI(emptyI,I)) (J := I) (Equiv.emptySum (Fin 0) I).toEmbedding).f i).app a w)
      ((W.pair emptyI I).mul a 0 i e w) ∧
    HEq (((D.pull (I := sumI(I,emptyI)) (J := I) (Equiv.sumEmpty I (Fin 0)).toEmbedding).f i).app a w)
      ((W.pair I emptyI).mul a i 0 w e)

/-- The defining identity for use with an explicit family of pairings. -/
theorem unital_iff : W.Unital ↔
  ∀ a : Δ, ∃ e : ((D.K emptyI).X 0).obj a,
    (show R from ((D.ε emptyI).f 0).app a e) = 1 ∧
    ∀ (I : FintypeCat.{0}) (i : ℤ) (w : ((D.K I).X i).obj a),
    HEq (((D.pull (I := sumI(emptyI,I)) (J := I) (Equiv.emptySum (Fin 0) I).toEmbedding).f i).app a w)
      ((W.pair emptyI I).mul a 0 i e w) ∧
    HEq (((D.pull (I := sumI(I,emptyI)) (J := I) (Equiv.sumEmpty I (Fin 0)).toEmbedding).f i).app a w)
      ((W.pair I emptyI).mul a i 0 w e) := Iff.rfl

theorem left_unit (hu : W.Unital) (X : Δ ⥤ ChainAlgebra R)
    (I : FintypeCat.{0}) (p : ℤ) (x : ((D.toSimplexWeights.level I).obj X).X p) :
    HEq (((D.toSimplexWeights.rename (I := sumI(emptyI,I)) (J := I)
      (Equiv.emptySum (Fin 0) I).toEmbedding).app X).f _
      (W.mul X emptyI I 0 p (D.unit X) x)) x := by
  apply total_hext (K := D.K I) (X := X ⋙ coeff I) (zero_add p)
  intro a i w
  obtain ⟨e, he, hw⟩ := hu a
  refine (rename_heq (D := D) X (I := sumI(emptyI,I)) (J := I)
    (Equiv.emptySum (Fin 0) I).toEmbedding a (0+p) i (0+i) _ (0+0+(i+p)) rfl
    (by omega) (by omega) (W.mul X emptyI I 0 p (D.unit X) x) _ _ (hw I i w).1).trans ?_
  unfold mul
  erw [projection_totalMul, projection_unit, he, one_smul, mul_zero, Int.negOnePow_zero, one_smul]
  exact (X.obj a).laws.left_unit I (i+p) _

theorem right_unit (hu : W.Unital) (X : Δ ⥤ ChainAlgebra R)
    (I : FintypeCat.{0}) (p : ℤ) (x : ((D.toSimplexWeights.level I).obj X).X p) :
    HEq (((D.toSimplexWeights.rename (I := sumI(I,emptyI)) (J := I)
      (Equiv.sumEmpty I (Fin 0)).toEmbedding).app X).f _
      (W.mul X I emptyI p 0 x (D.unit X))) x := by
  apply total_hext (K := D.K I) (X := X ⋙ coeff I) (add_zero p)
  intro a i w
  obtain ⟨e, he, hw⟩ := hu a
  refine (rename_heq (D := D) X (I := sumI(I,emptyI)) (J := I)
    (Equiv.sumEmpty I (Fin 0)).toEmbedding a (p+0) i (i+0) _ (i+p+(0+0)) rfl
    (by omega) (by omega) (W.mul X I emptyI p 0 x (D.unit X)) _ _ (hw I i w).2).trans ?_
  unfold mul
  erw [projection_totalMul, projection_unit, he, one_smul, zero_mul, Int.negOnePow_zero, one_smul]
  exact (X.obj a).laws.right_unit I (i+p) _

/-- The algebra laws on weighted totals require only identities of the weights. -/
def operations (hn : W.Compatible) (hu : W.Unital) (hc : W.Symmetric) (ha : W.Associative) :
    D.toSimplexWeights.Operations where
  unit := D.unit
  mul := W.mul
  laws X := {
    unit_closed := D.unit_closed X
    natural := W.natural hn X
    left_unit := W.left_unit hu X
    right_unit := W.right_unit hu X
    assoc := W.assoc ha X
    comm := W.comm hc X
    leibniz := W.mul_leibniz X }
  map_unit := D.map_unit
  map_mul := W.map_mul

theorem preservesConstants (hn : W.Compatible) (hu : W.Unital) (hc : W.Symmetric)
    (ha : W.Associative) (hK : ∀ I, (D.K I).IsStrictlyLE 0) (he : W.Augmented) :
    D.PreservesConstants (W.operations hn hu hc ha) :=
  ⟨D.constant_unit, W.constant_mul hK he⟩

end Products

open IAlgebra Masullo.ADII.Affine
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

/-- Paper: Theorem I.1.6.4.3, p. 46. Reduction to identities on the
projective resolutions of the constant scalar diagram. -/
theorem totalization_of_pairings (E : WeightDiagram (CommRingCat.of Sh)) (P : E.Products)
    (hn : P.Compatible) (hu : P.Unital) (hc : P.Symmetric) (ha : P.Associative)
    (hK : ∀ I, (E.K I).IsStrictlyLE 0) (he : P.Augmented) (M : DiscreteModel) :
    Nonempty (Totalization M) :=
  E.totalization_of_constant_laws _ (P.preservesConstants hn hu hc ha hK he) M

end Masullo.ADII.Higher.Weighted.WeightDiagram

namespace Masullo.ADII.Higher.Weighted.WeightDiagram.Products

/-- The operations assembled from a universal pairing use precisely the
weight unit and paired multiplication, for every coefficient diagram. -/
theorem operations_values {R : CommRingCat.{0}} {D : WeightDiagram R} (W : D.Products)
    (hn : W.Compatible) (hu : W.Unital) (hc : W.Symmetric) (ha : W.Associative) :
    (W.operations hn hu hc ha).unit = D.unit ∧ (W.operations hn hu hc ha).mul = W.mul :=
  ⟨rfl, rfl⟩

end Masullo.ADII.Higher.Weighted.WeightDiagram.Products
