module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionCoproduct
public import StacksFrontier.Algebra.Homology.MapTotalComplex
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete II.3.8.4.1. The finite sums in each total degree
commute with taking torsion, functorially in a cosimplicial diagram. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u

open HomologicalComplex₂ Preadditive Generic
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

/-- Additivity on the category of cochain complexes. -/
public instance part_additive (m : ℕ) : (part m C).Additive := by
  unfold part
  infer_instance

private theorem finite_fibre (n : ℕ) :
    Finite ↥(ComplexShape.π upN upN upN ⁻¹' {n}) := by
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_Iic (n, n)).subset
  rintro ⟨i, j⟩ (h : i + j = n)
  exact show i ≤ n ∧ j ≤ n from by omega

private def permute (m : ℕ) :
    (part m C).mapHomologicalComplex upN ⋙ totalFunctor C upN upN upN ≅
      totalFunctor C upN upN upN ⋙ part m C := by
  have h (n : ℕ) : Finite ↥(ComplexShape.π upN upN upN ⁻¹' {n}) := finite_fibre n
  exact NatIso.ofComponents (fun B ↦ TotalMap.totalIso (c₁₂ := upN) (torsion m C) B)
    (fun {B _} f ↦ TotalMap.totalMap_naturality (c₁₂ := upN) (torsion m C) B f)

/-- One can totalize before or after taking degreewise torsion. -/
public def interchange (m : ℕ) :
    totalCochains C ⋙ part m C ≅
      (Functor.whiskeringRight SimplexCategory _ _).obj (part m C) ⋙ totalCochains C :=
  Functor.isoWhiskerLeft (AlgebraicTopology.alternatingCofaceMapComplex _) (permute m).symm ≪≫
    Functor.isoWhiskerRight
      (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso (part m C))
      (totalFunctor _ upN upN upN)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
