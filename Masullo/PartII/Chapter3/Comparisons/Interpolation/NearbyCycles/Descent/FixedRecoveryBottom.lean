module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete II.3.8.4.1. Natural inclusion of alternating cochains
into the total complex of a degree-zero diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits HomologicalComplex₂ CochainComplex AlgebraicTopology
open Preadditive Generic
attribute [local instance] AffineCris.cochainSigns
universe u

local notation "upN" => ComplexShape.up ℕ
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
local notation "bottomRow" => Functor.mapHomologicalComplex (single₀ V) upN

private def includeRow (G : CochainComplex V ℕ) : G ⟶ total ((bottomRow).obj G) upN := by
  let B : HomologicalComplex₂ V upN upN := (bottomRow).obj G
  refine CochainComplex.ofHom (fun n ↦ B.ιTotal upN n 0 n rfl) (fun n ↦ ?_)
  symm
  have hd : (B.X n).d 0 1 = 0 := HomologicalComplex.single_obj_d upN 0 (G.X n) 0 1
  rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel n (n+1) from rfl) 0 (n+1) rfl,
    B.d₂_eq upN n (show (upN).Rel 0 1 from rfl) (n+1) rfl, hd,
    zero_comp, smul_zero, add_zero, show ComplexShape.ε₁ upN upN upN (n,0) = 1 from rfl,
    one_smul]
  exact congrArg (· ≫ _) (single₀_map_f_zero (G.d n (n+1)))

private theorem includeRow_natural {G H : CochainComplex V ℕ} (f : G ⟶ H) :
    f ≫ includeRow H = includeRow G ≫ total.map ((bottomRow).map f) upN := by
  apply HomologicalComplex.hom_ext
  intro n
  refine Eq.trans ?_ (ιTotal_map _ _ ((bottomRow).map f) upN n 0 n rfl).symm
  exact congrArg (· ≫ _) (single₀_map_f_zero (f.f n)).symm

private theorem includeRow_quasiIso (G : CochainComplex V ℕ) : QuasiIso (includeRow G) := by
  apply AffineCris.quasiIso_of_rowEdge G (𝟙 ((bottomRow).obj G)) (fun _ ↦ by
    rw [HomologicalComplex.id_f]
    infer_instance)
  intro n
  rw [HomologicalComplex.id_f, HomologicalComplex.id_f, Category.id_comp]
  rfl

private def commute :
    alternatingCofaceMapComplex V ⋙ (bottomRow) ⋙ totalFunctor V upN upN upN ≅
      (CosimplicialObject.whiskering _ _).obj (single₀ V) ⋙ totalCochains V :=
  Functor.isoWhiskerRight
    (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (single₀ V)) (totalFunctor V upN upN upN)

/-- Natural transformation into total cochains for single coefficients. -/
public def bottom :
    alternatingCofaceMapComplex V ⟶
      (CosimplicialObject.whiskering _ _).obj (single₀ V) ⋙ totalCochains V where
  app A := includeRow _ ≫ commute.hom.app A
  naturality A B f := by
    erw [← Category.assoc, includeRow_natural, Category.assoc, Category.assoc]
    exact congrArg (includeRow _ ≫ ·) (commute.hom.naturality f)

/-- This inclusion is an equivalence for each cosimplicial object. -/
public theorem bottom_quasi (A : CosimplicialObject V) : QuasiIso (bottom.app A) := by
  have := includeRow_quasiIso ((alternatingCofaceMapComplex V).obj A)
  exact (quasiIso_iff_comp_right _ (commute.hom.app A)).mpr this

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
