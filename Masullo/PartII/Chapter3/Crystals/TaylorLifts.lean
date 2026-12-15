module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Core
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Taylor

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4. The Taylor fibre of a connection. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory Crystalline Opposite
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth HasDerivedCategory.standard
universe u
variable {B : CrystalSpace.{u}} (D : AdicCharts B)
local notation "Sp" => specialFibreSituation B

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. A locally free integrable pd quasi-nilpotent
connection determines a Taylor stratification over the first adic level. -/
theorem taylorFibre_exists (_hc : B.prism.IsICrystalline)
    (M : (Sp).X.Modules) (conn : GlobalCris.ZariskiConnection (H := Sp) M)
    (_qc : M.IsQuasicoherent) (_int : GlobalCris.Integrable conn) (_qn : GlobalCris.QuasiNilpotent M conn)
    (_lf : ∀ C, let c := specialFibreChart B C
      Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M)) :
    ∃ T, IsTaylorFibre D M conn T :=
  taylorFibre_of_connection D _hc M conn _qc _int _qn _lf

end Masullo.ADIV
