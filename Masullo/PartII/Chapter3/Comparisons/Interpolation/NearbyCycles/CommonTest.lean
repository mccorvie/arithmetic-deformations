module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonTransport
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.ArtinSchreier

/-! Complete II.3.8.4.1. The two mod-p comparisons required of a common target. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open AlgebraicGeometry CategoryTheory PrimeComparison ArtinSchreier FiniteFixed TauCeti
open DerivedCategory EtaleCoefficients CochainComplex
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {e : T} (P : Prism p.val T)
    {Y : CommAlgCat.{u} (T ⧸ P.ideal)} [Algebra.Smooth (T ⧸ P.ideal) Y]
    {A : RelativeCech p Y} (L : RelativeLaurent A e)

local notation "Yhat" => AdicCompletion (Ideal.span {(p.val : Y)}) Y
local notation "η" => Spec (CommRingCat.of (Localization.Away (p.val : Yhat)))
local notation "red" => FiniteFixed.derivedReduction p.val

/-- The common-target condition is precisely a pair of integral maps whose
reductions identify the same complex with generic-fibre étale cohomology
and the characteristic-p Artin–Schreier totalization, respectively. -/
public theorem common_iff_etale (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    L.HasCommonTarget ↔
      ∃ (Z : DerivedCategory AddCommGrpCat.{u+1}) (a : integralSections (η) ⟶ Z) (b : FiniteFixed.lift.{u}.obj
          (mappingCocone (𝟙 _ - cochains.map L.frob)) ⟶ Z),
        IsIso ((integralReductionIso (η) p.val).inv ≫ (red).map a) ∧
        IsIso (((liftedReductionIso (cochains.map L.frob) p.val) ≪≫
          modPFibreEtaleIso P L he hb perf).inv ≫ (red).map b) := by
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

end Masullo.ADIV.Interpolation.NearbyCycles
