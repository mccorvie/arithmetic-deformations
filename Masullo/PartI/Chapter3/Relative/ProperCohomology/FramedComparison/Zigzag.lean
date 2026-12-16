module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Total
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Expanded
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Column

/-! Complete I.3.5.5.1. The two strict maps over the original completed
base into the same first quadrant total. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory RelativeNerve Hab
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" T ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] T) h}) (S ⊗[ℤ] T)
variable {d : ℕ} {R : Type} [CommRing R]
variable (E : (smoothAlgebras R).FullSubcategory)

variable {e : ℕ} (L : RelFrame d e R E.obj)
local notation "F" => RelFrame.base L
local notation "G" => RelFrame.total L
local notation "B" => baseObject E.obj
local notation "A" => Ah(R)

open HomologicalComplex HomologicalComplex₂ Limits
attribute [local instance] AffineCris.cochainSigns HasDerivedCategory.standard
local notation "M" => Functor.obj (relativeModules F) E
local notation "Z" => Functor.obj (relativeModules G) (B)
local notation "N(" a ")" => (Functor.obj (Functor.obj (relativeNerve F) E) a : CommAlgCat A)
local notation "N'(" a ")" => (Functor.obj (Functor.obj (relativeNerve G) (B)) a : CommAlgCat Ah(E.obj))
local notation "upN" => ComplexShape.up ℕ
local notation "row" => Functor.mapHomologicalComplex (CochainComplex.single₀ (ModuleCat (A))) upN
local notation "res" => ModuleCat.restrictScalars (AlgHom.toRingHom (baseMap R E.obj))
local notation "emb" => ComplexShape.embeddingUpNat

private theorem insert_mem (n : ℕ) (x : term M n) :
    insertExpanded E L ⦋n⦌ x.val ∈ term (Z) n := by
  cases n with
  | zero => exact Submodule.mem_top (R := Ah(E.obj)) («M» := (Z).obj ⦋0⦌)
  | succ n =>
    refine (mem_term (Z) n _).mpr fun j => ?_
    exact (insert_simplex E L (SimplexCategory.σ j) x.val).symm.trans
      ((congrArg (insertExpanded E L _) ((mem_term M n _).mp x.property j)).trans (map_zero _))

private def insertLinear (n : ℕ) : (normalized M).X n ⟶ (horizontal L).X n :=
  ModuleCat.ofHom (X := (normalized M).X n) (Y := (horizontal L).X n)
    { toFun := fun x : term M n => (⟨insertExpanded E L ⦋n⦌ x.val, insert_mem E L n x⟩ : term (Z) n)
      map_add' := fun x y => Subtype.ext (map_add (insertExpanded E L ⦋n⦌) x.val y.val)
      map_smul' := fun r x => by
        apply Subtype.ext
        change insertExpanded E L ⦋n⦌ (algebraMap (A) N(⦋n⦌) r * (show N(⦋n⦌) from x.val)) =
          algebraMap Ah(E.obj) N'(⦋n⦌) (baseMap R E.obj r) * insertExpanded E L ⦋n⦌ x.val
        erw [map_mul, insert_scalar] }

private theorem insert_step (n : ℕ) (x : term M n) :
    insertExpanded E L ⦋n+1⦌ (step M n x).val =
      (step (Z) n ⟨insertExpanded E L ⦋n⦌ x.val, insert_mem E L n x⟩).val := by
  erw [step_val, step_val, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul]
  exact congrArg ((-1 : ℤ)^j.val • ·)
    (insert_simplex E L (SimplexCategory.δ j) x.val)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Insert the common
fibre coordinates on the normalized Taylor complexes. -/
def insertNormalized : normalized M ⟶ horizontal L := by
  refine CochainComplex.ofHom (insertLinear E L) (fun n => ?_)
  change (normalized M).d n (n+1) ≫ insertLinear E L (n+1) =
    insertLinear E L n ≫ (res).map ((normalized (Z)).d n (n+1))
  rw [normalized_d, normalized_d]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => Subtype.ext (insert_step E L n x)

theorem insertNormalized_val (n : ℕ) (x : term M n) :
    (show term (Z) n from (insertNormalized E L).f n x).val =
      insertExpanded E L ⦋n⦌ x.val := by rfl

theorem insertNormalized_zero (j : Fin e) :
    insertNormalized E L ≫ fibreOp L j = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (fibreOp_apply L j n ((insertNormalized E L).f n x)).trans
    ((congrArg (derivative G (B) ⦋n⦌ (Fin.natAdd d j)) (insertNormalized_val E L n x)).trans
      (insert_derivative E L ⦋n⦌ j x.val))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The augmentation of the
columns for the exact normalized presentation nerve. -/
def verticalComparison : (row).obj (normalized M) ⟶ (doubleComplex L).flip :=
  columns (fibreOp L) (insertNormalized E L) (fibreOp_commute L) (insertNormalized_zero E L)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The arrow from the
original strict expanded nerve to the total with the enlarged block. -/
def fromNerve : (relativeComplex F).obj E ⟶ totalComplex L :=
  (relativeNormalizationIso F).inv.app E ≫ columnEdge (verticalComparison E L)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The concrete comparison
in the derived category over the completed base. -/
@[expose] def comparison :
    DerivedCategory.Q.obj (((relativeComplex F).obj E).extend emb) ⟶
      DerivedCategory.Q.obj (L.relComplex.extend emb) :=
  DerivedCategory.Q.map (extendMap (fromNerve E L) emb) ≫ (totalIso L).hom

/-- For each normalized degree the arrow in exterior degree zero
sends a coefficient to its image under the inclusion of labels. -/
theorem verticalComparison_val (n : ℕ) (x : term M n) (I : Fin 0 ↪o Fin e) :
    (show term (Z) n from ((verticalComparison E L).f n).f 0 x I).val =
      insertExpanded E L ⦋n⦌ x.val := by
  exact (congrArg (fun y : term (Z) n => y.val)
    (column_f (fibreOp L) (insertNormalized E L) (fibreOp_commute L)
      (insertNormalized_zero E L) n x I)).trans (insertNormalized_val E L n x)

/-- The remaining comparison follows from exactness in the fibre
directions separately at each fixed normalized degree. -/
theorem fromNerve_quasiIso_of_columns (h : ∀ n, QuasiIso ((verticalComparison E L).f n)) :
    QuasiIso (fromNerve E L) := by
  exact (quasiIso_iff_comp_left ((relativeNormalizationIso F).inv.app E)
    (columnEdge (verticalComparison E L))).mpr (columnEdge_quasiIso (verticalComparison E L) h)

end Masullo.ADII.Scholze.RelativeTotal.Framed
