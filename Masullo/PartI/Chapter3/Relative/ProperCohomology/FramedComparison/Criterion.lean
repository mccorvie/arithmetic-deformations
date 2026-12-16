module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Zigzag
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Test
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Projection

/-! Complete I.3.5.5.1. Lift an unnormalized fibre computation at
h = 0 to the comparison of the precise expanded, normalized complexes. -/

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
local notation "emb" => ComplexShape.embeddingUpNat

local notation "hA" => algebraMap S (A) h
local notation "hB" => algebraMap S Ah(E.obj) h

section
variable (P : ZFrame d R)

/-- Completeness of the actual normalized modules for the base parameter. -/
theorem normalized_complete (n : ℕ) :
    IsAdicComplete (Ideal.span {hA}) (term ((relativeModules P).obj E) n) := by
  apply term_complete
  let U := (nerve P E).obj ⦋n⦌
  let H := algebraMap S Habiro h
  refine @complete_transfer Habiro (A) _ _ (((relativeModules P).obj E).obj ⦋n⦌)
    _ (inferInstance : Module Habiro (completeAlgebra.obj U)) _ H hA (fun x => ?_)
    (completeAlgebra_complete U)
  exact (relativeNerve_h_smul P E ⦋n⦌ x).symm

end

theorem horizontal_complete (n : ℕ) :
    IsAdicComplete (Ideal.span {hA}) ((horizontal L).X n) := by
  refine @complete_transfer Ah(E.obj) (A) _ _ ((horizontal L).X n) _
    (inferInstance : Module Ah(E.obj) (term (Z) n)) _ hB hA (fun x => ?_)
    (normalized_complete (B) G n)
  change hB • (show term (Z) n from x) = baseMap R E.obj hA • (show term (Z) n from x)
  rw [AlgHom.commutes]

theorem horizontal_regular (n : ℕ) : IsSMulRegular ((horizontal L).X n) hA := by
  intro x y he
  apply Subtype.ext
  apply relativeNerve_regular G (B) ⦋n⦌
  change baseMap R E.obj hA • (show term (Z) n from x) =
    baseMap R E.obj hA • (show term (Z) n from y) at he
  rw [AlgHom.commutes] at he
  exact congrArg Subtype.val he

/-- The unnormalized fibre test concerns the map of completed rings
on one simplex and the last e derivatives on the common block. -/
@[expose] def simplexTest (a : SimplexCategory) : Prop :=
  FibreExact (X := (M).obj a) (Y := (Z).obj a) (insertExpanded E L a)
    (fun i => derivative G (B) a (Fin.natAdd d i)) (hA • ·) (hB • ·)

section
variable (n : ℕ)

private theorem project_insert (x : (M).obj ⦋n⦌) :
    normProj (Z) n (insertExpanded E L ⦋n⦌ x) =
      (insertNormalized E L).f n (normProj M n x) := by
  apply Subtype.ext
  exact (normProj_natural M (Z) n (insertExpanded E L ⦋n⦌).toAddMonoidHom
    (fun φ z => insert_simplex E L φ z) x).trans
      (insertNormalized_val E L n (normProj M n x)).symm

private theorem project_derivative (i : Fin e) (x : (Z).obj ⦋n⦌) :
    normProj (Z) n (derivative G (B) ⦋n⦌ (Fin.natAdd d i) x) =
      (fibreOp L i).f n (normProj (Z) n x) := by
  apply Subtype.ext
  exact (normProj_natural (Z) (Z) n (derivative G (B) ⦋n⦌ (Fin.natAdd d i))
    (fun φ z => (derivative_natural G (B) φ _ z).symm) x).trans
      (fibreOp_apply L i n (normProj (Z) n x)).symm

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. An unnormalized
primitive modulo h gives exactness of the full completed normalized column. -/
theorem vertical_quasiIso (htest : simplexTest E L ⦋n⦌) :
    QuasiIso ((verticalComparison E L).f n) := by
  refine exterior_lift («M» := (normalized M).X n) (fibreOp L) hA (fibreOp_commute L) n
    ((verticalComparison E L).f n) ((insertNormalized E L).f n) ?_
    (normalized_complete E F n) (horizontal_complete E L n) (horizontal_regular E L n) ?_
  · intro x i
    exact Subtype.ext ((verticalComparison_val E L n x i).trans (insertNormalized_val E L n x).symm)
  · refine fibreExact_retract (normProj M n).toAddMonoidHom (normProj (Z) n).toAddMonoidHom
      (term M n).subtype.toAddMonoidHom (term (Z) n).subtype.toAddMonoidHom
      (normProj_fixed M n) (normProj_fixed (Z) n) (fun x => map_smul (normProj M n) hA x)
      ?_ ?_ (project_insert E L n) (insertNormalized_val E L n) (project_derivative E L n)
      (fun i x => fibreOp_apply L i n x) htest
    · intro x
      exact (map_smul (normProj (Z) n) hB x).trans
        (congrArg (· • normProj (Z) n x) ((baseMap R E.obj).commutes h).symm)
    · intro x
      exact congrArg (· • (show term (Z) n from x).val) ((baseMap R E.obj).commutes h)

end

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Passing from the
single-simplex test to the strict comparison and the derived category. -/
theorem comparison_isIso (h : ∀ n : ℕ, simplexTest E L ⦋n⦌) :
    IsIso (comparison E L) := by
  have := fromNerve_quasiIso_of_columns E L (fun n => vertical_quasiIso E L n (h n))
  have hu : IsIso (DerivedCategory.Q.map (extendMap (fromNerve E L) emb)) := by infer_instance
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (extendMap (fromNerve E L) emb) ≫ (totalIso L).hom))

end Masullo.ADII.Scholze.RelativeTotal.Framed
