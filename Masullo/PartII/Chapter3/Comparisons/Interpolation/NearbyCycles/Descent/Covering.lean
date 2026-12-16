module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import TauCeti.RingTheory.Perfectoid.PadicTest.Covering
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ClosedPoint
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.Extension

/-! Complete II.3.8.4.1. A single product of absolutely integrally closed
valuation rings covers the punctured p-adic site. The generic ring is
formed only after taking the product. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti PadicTest
universe u

variable (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B]

private theorem cell {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W]
    [IsAbsolutelyIntegrallyClosed W] (ht : IsAdicComplete (Ideal.span {(p : W)}) W)
    (hne : (p : W) ≠ 0) : IsCell p W where
  p_ne_zero := hne

/-- A nonempty generic fibre supplies a cell. In particular this also
applies before discarding any p-power torsion in the input ring. -/
public theorem nonempty_index [IsAdicComplete (Ideal.span {(p : B)}) B]
    [Nontrivial (Localization.Away (p : B))] : Nonempty (CoveringCellIndex p B) := by
  obtain ⟨m, hm, hp, hn⟩ := closed_point (p : B)
  obtain ⟨W, _, _, _, _, f, hc, hne, _⟩ :=
    exists_isAdicComplete_valuationRing_of_not_isNilpotent hp hn
  rw [map_natCast] at hc hne
  have := cell p hc hne
  exact nonempty_coveringCellIndex_of_ringHom f

private theorem lift_cell {W : Type u} [CommRing W] [IsCell p W] (φ : B →+* W) :
    ∃ ψ : (∀ I : CoveringCellIndex p B, MvPolynomial (TestRing.SolutionName B) B ⧸ I.val) →+* W,
      ψ.comp (coveringRingHom p B) = φ := by
  obtain ⟨g,hg,hgc⟩ := TestRing.exists_isSolutionClosed φ
  let i : CoveringCellIndex p B := ⟨RingHom.ker g, hgc.isCell⟩
  refine ⟨g.kerLift.comp (Pi.evalRingHom
    (fun I : CoveringCellIndex p B => MvPolynomial (TestRing.SolutionName B) B ⧸ I.val) i), ?_⟩
  ext x
  rw [RingHom.comp_apply, RingHom.comp_apply, Pi.evalRingHom_apply, coveringRingHom_apply,
    RingHom.kerLift_mk]
  exact RingHom.congr_fun hg x

/-- The universal cell product map satisfies the arc lifting criterion
at p. The extension to a complete cell need not preserve the rank.
A final change of valuation ring restores rank one. -/
public theorem covering_arc : IsArcAt p (coveringRingHom p B) := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨W, _, _, _, _, j, hc, hne, hj⟩ :=
    exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn) hu
  have hinj := injective_at_parameter j (p : V) hu hne
  rw [map_natCast] at hc hne
  have := cell p hc hne
  obtain ⟨ψ, hψ⟩ := lift_cell p B (j.comp φ)
  obtain ⟨U, i, d, v, r, k, hk, hkl⟩ := j.exists_krullDimLE_one_injective_isLocalHom_comp hinj
  refine ⟨U, i, d, v, r, k.comp j, k.comp ψ, hk, hkl, ?_⟩
  rw [RingHom.comp_assoc, hψ, RingHom.comp_assoc]

/-- The actual nonempty p-adic test over B carries the preceding cover. -/
public theorem test_arc (hne : Nonempty (CoveringCellIndex p B)) :
    IsArcAt p (coveringTest p B hne).structureMap := by
  rw [coveringTest_structureMap, Algebra.algebraMap_self, RingHom.comp_id]
  exact covering_arc p B

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
