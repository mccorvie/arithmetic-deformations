module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCriterion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInjective
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionTransfer

/-! Complete II.3.8.4.1. Divisibility on both sites and the
corresponding test on each ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
open CategoryTheory Limits HomologicalComplex
universe u

open AlgebraicGeometry Opposite Generic Points ArcResolution

/-- Integral étale cochains have divisible terms on every generic fibre. -/
public theorem generic_divisible (q m : ℕ) (hm : m ≠ 0) (B : CommRingCat.{u}) :
    Divisible m ((cochains q).obj B) := by
  intro i
  change Epi (m • 𝟙 (((Big.evaluate integers.cocomplex).obj
    (op (Spec ((Big.punctured q).obj B)))).X i))
  rw [Big.evaluate_X]
  exact epi_sections.{_,_,u+1} Scheme.etaleTopology m hm (integers.cocomplex.X i)
    (Spec ((Big.punctured q).obj B))

variable {q : ℕ} {I : CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℕ}
  [∀ n, Injective (I.X n)]

/-- An arc-injective complex also has divisible terms on every ring. -/
public theorem arc_divisible (m : ℕ) (hm : m ≠ 0) (B : CommRingCat.{u}) :
    Divisible m ((sections I).obj B) := by
  intro i
  exact epi_sections.{_,_,u+1} (topology q) m hm (I.X i) (op B)

/-- Recovery at a ring modulo m can be tested on m-torsion cochains. -/
public theorem recovery_iff (m : ℕ) (hm : m ≠ 0) (t : sheaves q ⟶ I) (B : CommRingCat.{u}) :
    QuasiIso ((modCoefficients m).map ((recovery t).app B)) ↔
      QuasiIso ((part m _).map ((recovery t).app B)) :=
  reduction_iff m _ (generic_divisible q m hm B) (arc_divisible (I := I) m hm B)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
