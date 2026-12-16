module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecovery

import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage

/-! Complete II.3.8.4.1. A concrete test for mixed-characteristic
descent by comparison with derived arc sections. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open Generic PrimeComparison FiniteFixed Points HomologicalComplex
attribute [local instance] AffineCris.cochainSigns

/-- Extend by zero, then take derived reduction modulo m. -/
@[expose] public def modCoefficients (m : ℕ) :
    CochainComplex AddCommGrpCat.{u+1} ℕ ⥤ CochainComplex AddCommGrpCat.{u+1} ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor _ ⋙ reduction m

private theorem preserve (m : ℕ) {K L : CochainComplex AddCommGrpCat.{u+1} ℕ}
    (f : K ⟶ L) (h : QuasiIso f) : QuasiIso ((modCoefficients m).map f) :=
  quasiIso_reduction m _ ((quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr h)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
  (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
  {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- If the comparison recovers the total cochains modulo p then
the missing descent test is equivalent to recovery at the affine base.
The chosen resolution can be obtained from `exists_injective`. -/
public theorem edge_iff (he : P.ideal = Ideal.span {e}) (D : RelativeCech p R)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    [∀ n, Injective (I.X n)] (t : sheaves p.val ⟶ I)
    (h : QuasiIso ((modCoefficients p.val).map
      ((totalCochains _).map (Functor.whiskerLeft (rings he D) (recovery t))))) :
    QuasiIso ((reduction p.val).map (edge he D)) ↔
      QuasiIso ((modCoefficients p.val).map ((recovery t).app (CommRingCat.of R))) := by
  let M := modCoefficients.{u} p.val
  have g := preserve p.val _ (descent P he D hp I)
  have s := congrArg M.map (square P he D t)
  rw [Functor.map_comp, Functor.map_comp] at s
  change QuasiIso (M.map (totalAugmentation (Generic.augmentation he D))) ↔ _
  refine (quasiIso_iff_comp_right _
    (M.map ((totalCochains _).map (Functor.whiskerLeft (rings he D) (recovery t))))).symm.trans ?_
  erw [s]
  exact quasiIso_iff_comp_right _ _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
