module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Tests

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite ChartDescent ModuleCat
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth
universe u

variable {B : CrystalSpace.{u}} {C : DiagonalChart B.toBase}
variable {S : CrisBase (botDPRing (B.ring ⧸ B.prism.I))} {ρ : S.R ≃+* Γ(B.scheme, C.U)}
variable [Algebra.FiniteType (botDPRing (B.ring ⧸ B.prism.I)) S.R]
  {F : ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)} {E : Crystal S}

/-- Express the prescribed evaluations on lists indexed directly by the
given crystal space. -/
def values (d : AffineReduction (C := C) (S := S) F ρ E) :
    AffineCharts.Values (R := PrismaticOpen.crystalRings B.toBase B.normalization)
      (S := S) (fun t : FibreTest B C S ρ => t.tuple.thick) FibreTest.site FibreTest.scalar F.obj E := by
  cases B with
  | mk A G N X f =>
    cases A
    exact d

end Masullo.ADIV.FibreConnection
