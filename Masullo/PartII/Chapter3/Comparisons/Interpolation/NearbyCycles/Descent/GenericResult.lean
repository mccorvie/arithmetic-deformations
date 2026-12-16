module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericEdge
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericFinite
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowResult
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Zigzag

/-! Complete II.3.8.4.1. Separate cohomological descent on the
mixed-characteristic side from the integral comparison on perfect tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open TauCeti CategoryTheory PrimeComparison FiniteFixed DerivedCategory AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {e : T}

section
variable {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

/-- Under mod-p descent the original étale side may be replaced by the
assembled diagram in either direction, retaining all coefficient maps. -/
public theorem common_iff (he : H = Ideal.span {e})
    (D : RelativeCech p R) (h : QuasiIso ((reduction p.val).map (edge he D)))
    (Z : DerivedCategory AddCommGrpCat.{u+1}) :
    let W := AdicCompletion (Ideal.span {(p.val : R)}) R
    let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
    Nonempty (CommonTarget p.val (EtaleCoefficients.integralSections Y) Z) ↔
      Nonempty (CommonTarget p.val (Q.obj (assembled he D)) Z) := by
  intro W Y
  rw [← isIso_derivedReduction_map_iff] at h
  let w := (CommonTarget.ofMap _ h).pre (integralIso p.val (CommRingCat.of R)).symm
  exact ⟨fun ⟨v⟩ ↦ w.reverse.join v, fun ⟨v⟩ ↦ w.join v⟩

end

variable (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)}
    [Algebra.Smooth (T ⧸ P.ideal) R]

/-- Sufficient inputs for both smooth-affine reductions. Use one Čech
presentation, test the explicit descent map modulo p, and compare the
two integral objects calculated on its perfected terms. -/
public theorem presentation (he : P.ideal = Ideal.span {e}) (hb : P.IsBounded)
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (h : let W := AdicCompletion (Ideal.span {(p.val : R)}) R
         let Y := Spec (CommRingCat.of (Localization.Away (p.val : W)))
         Nonempty Y → ∃ A : RelativeCech p R,
           QuasiIso ((reduction p.val).map (edge he A)) ∧ Nonempty
             (CommonTarget p.val (Q.obj (assembled he A)) (Reflection.fixed he A))) :
    let W := AdicCompletion (Ideal.span {(p.val : R)}) R
    Nonempty (Spec (CommRingCat.of (Localization.Away (p.val : W)))) →
      ∃ (A : RelativeCech p R) (E : RelativeLaurent A e), E.HasCommonTarget := by
  apply Reflection.common_presentation P he hb hp
  intro W Y hY
  obtain ⟨A, hd, hc⟩ := h hY
  exact ⟨A, (common_iff he A hd _).mpr hc⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
