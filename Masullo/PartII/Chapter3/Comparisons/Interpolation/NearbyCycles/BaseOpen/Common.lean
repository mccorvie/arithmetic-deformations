module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.Etale
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.CommonTransport
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Site
import Masullo.PartII.Chapter3.PrimewiseComparison.Bounded

/-! Complete II.3.8.4.1. The remaining comparison on the base open uses
only one Laurent ring and the uncompleted presentation of the base. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen

open AlgebraicGeometry CategoryTheory CochainComplex PrimeComparison ArtinSchreier
open EtaleCoefficients TauCeti FiniteFixed
attribute [local instance] HasDerivedCategory.standard
universe u

private def completeOpen (p : ℕ) (B : Type u) [CommRing B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] :
    let W := AdicCompletion (Ideal.span {(p : B)}) B
    Spec (CommRingCat.of (Localization.Away (p : W))) ≅
      Spec (CommRingCat.of (Localization.Away (p : B))) := by
  intro W
  let i := (AdicCompletion.ofAlgEquiv (Ideal.span {(p : B)})).toRingEquiv
  let b := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (p : B))
    (Localization.Away (p : B)) (T := Submonoid.powers (p : W))
    (Localization.Away (p : W)) i (by
      rw [Submonoid.map_powers]
      exact congrArg Submonoid.powers (map_natCast i p))
  exact asIso (Spec.map b.toCommRingCatIso.hom)

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {e : T} (E : Type u) [CommRing E] [Algebra T E]
    [IsLocalization (orbit p e) E]
    {A : RelativeCech p (CommAlgCat.of (T ⧸ P.ideal) (T ⧸ P.ideal))}
    (L : RelativeLaurent A e)

local notation "R" => CommRingCat.of E
local notation "F" => CommRingCat.ofHom (frobenius p e E)
local notation "B" => T ⧸ P.ideal
local notation "η" => Spec (CommRingCat.of (Localization.Away (p.val : B)))

/-- For the base algebra, comparing any relative presentation is exactly
comparing integral sections of Spec(B[1/p]) and the single integral
two-term complex E → E by a common target invertible modulo p. -/
public theorem common_iff_single (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded) :
    L.HasCommonTarget ↔ Nonempty
      (CommonTarget p.val (integralSections (η)) (FiniteFixed.lift.{u}.obj (singleFibre R (F)))) := by
  have := boundedPrism_residue_complete P hb ⟨e, he⟩
  obtain ⟨i⟩ := sections_iso (completeOpen p.val (B))
  let j := integralIso P E L hb
  constructor
  · rintro ⟨w⟩
    exact ⟨(w.pre i.symm).post j.symm⟩
  · rintro ⟨w⟩
    exact ⟨(w.pre i).post j⟩

/-- The single integral complex reduces to actual étale sections on
the characteristic-p open. The empty Čech presentation is internal to
the construction and does not appear in the result. -/
public def singleReductionIso (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    (FiniteFixed.derivedReduction p.val).obj (FiniteFixed.lift.{u}.obj (singleFibre R (F))) ≅
      value (Spec (CommRingCat.of (E ⧸ Ideal.span {(p.val : E)}))) p.val :=
  liftedReductionIso (singleGroup.map (F)) p.val ≪≫ singleModPIso P E he hb perf ≪≫
    (reducedEtaleIso p R).symm

/-- A mod-p comparison of the two opens suffices when induced by the
two integral arrows to a common target. Both tests are stated purely
in terms of the ordinary étale cohomology of single affine schemes. -/
public theorem common_iff_opens (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p.val T)) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    L.HasCommonTarget ↔
      ∃ (Z : DerivedCategory AddCommGrpCat.{u+1}) (a : integralSections (η) ⟶ Z)
        (b : FiniteFixed.lift.{u}.obj (singleFibre R (F)) ⟶ Z),
        IsIso ((integralReductionIso (η) p.val).inv ≫ (FiniteFixed.derivedReduction p.val).map a) ∧
        IsIso ((singleReductionIso P E he hb perf).inv ≫ (FiniteFixed.derivedReduction p.val).map b) := by
  rw [common_iff_single P E L he hb]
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

end Masullo.ADIV.Interpolation.NearbyCycles.BaseOpen
