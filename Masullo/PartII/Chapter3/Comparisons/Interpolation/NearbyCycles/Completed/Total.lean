module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.QuasiIso
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonTest

/-! Complete II.3.8.4.1. The derived reduction of the actual Laurent fibre
is the étale total complex on the punctured completed perfection. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed

open CategoryTheory AlgebraicGeometry PrimeComparison ArtinSchreier TauCeti
open DerivedCategory EtaleCoefficients CochainComplex
attribute [local instance] HasDerivedCategory.standard

universe u

private def totalIso (p : Nat.Primes) (X : CosimplicialObject CommRingCat.{u}) :
    FiniteFixed.lift.{u}.obj ((alternatingFibre p).obj X) ≅ Q.obj ((etaleTotal p).obj X) :=
  FiniteFixed.lift.{u}.mapIso ((alternatingFibreIso p).app X) ≪≫
    Q.mapIso ((liftedTotalIso p).app X)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {e : T} (P : Prism p.val T)
    {Y : CommAlgCat.{u} (T ⧸ P.ideal)} [Algebra.Smooth (T ⧸ P.ideal) Y]
    {A : RelativeCech p Y} (L : RelativeLaurent A e)

local notation "Yhat" => AdicCompletion (Ideal.span {((p : ℕ) : Y)}) Y
local notation "η" => Spec (CommRingCat.of (Localization.Away ((p : ℕ) : Yhat)))
local notation "red" => FiniteFixed.derivedReduction (p : ℕ)
local notation "X" => RelativeCech.rings A ⋙ perfectOpen p e

/-- Derived reduction of the Frobenius fibre, with the same cochain model
and shift as in the nearby cycle comparison. -/
public def perfectedReductionIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (red).obj (FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - cochains.map L.frob))) ≅
      Q.obj ((etaleTotal p).obj (X)) := by
  let U := AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)
  let f := (alternatingFibre p).map (toCompleted L)
  have h : QuasiIso (U.map f) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).mpr (quasiIso_toCompleted L he)
  have : IsIso (Q.map (U.map f)) := (isIso_Q_map_iff_quasiIso _ _).mpr h
  exact FiniteFixed.liftedReductionIso (cochains.map L.frob) p.val ≪≫
    modPFibreEtaleIso P L he hb perf ≪≫ (totalIso p L.rings).symm ≪≫
    asIso (Q.map (U.map f)) ≪≫ totalIso p (X)

/-- The common-target test now uses only the completed perfect diagram on
the characteristic-p side. The comparison maps themselves are integral. -/
public theorem common_iff_completed (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    L.HasCommonTarget ↔
      ∃ (Z : DerivedCategory AddCommGrpCat.{u+1}) (a : integralSections (η) ⟶ Z)
        (b : FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - cochains.map L.frob)) ⟶ Z),
        IsIso ((integralReductionIso (η) p.val).inv ≫ (red).map a) ∧
        IsIso ((perfectedReductionIso P L he hb perf).inv ≫ (red).map b) := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.target, w.left, w.right, ?_, ?_⟩
    · rw [isIso_comp_left_iff]
      exact w.left_iso
    · rw [isIso_comp_left_iff]
      exact w.right_iso
  · rintro ⟨Z, a, b, ha, hb'⟩
    rw [isIso_comp_left_iff] at ha hb'
    exact ⟨⟨Z, a, b, ha, hb'⟩⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
