module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectComplete
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectBound

/-! Complete II.3.8.4.1. Universal property of completion for δ-maps
into complete perfect targets. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] {I : Ideal A}
    {B : Type*} [CommRing B] [DeltaRing p B] {J : Ideal B}

local notation "Ā" => AdicCompletion I A
local notation "ι" => algebraMap A (AdicCompletion I A)

/-- The canonical map into the completion is a δ-map. -/
public theorem adic_delta (h : (p : A) ∈ I) :
    letI := adicCompletion h
    IsDeltaMap p ι := by
  let := adicCompletion h
  exact ⟨fun x ↦ (delta_adicCompletion_algebraMap h x).symm⟩

private theorem unique_extension (fg : I.FG) [IsHausdorff J B]
    {f : A →+* B} (hf : I.map f ≤ J) {g k : Ā →+* B}
    (hg : g.comp ι = f) (hk : k.comp ι = f) : g = k := by
  apply AdicCompletion.ringHom_ext (J := J) fg
  · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, hg]
  · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, hk]
  · exact hg.trans hk.symm

private theorem frob_le (h : (p : B) ∈ J) : J.map (DeltaRing.frobenius p B) ≤ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap, frobenius_apply]
  exact add_mem (J.pow_mem_of_mem hb p (Fact.out : p.Prime).pos)
    (Ideal.mul_mem_right _ _ h)

/-- A δ-map extends uniquely. Comparing the two composites with
Frobenius proves that the extension respects δ. -/
public theorem adic_lift (h : (p : A) ∈ I) (fg : I.FG) (hb : IsPerfect p B)
    (hj : (p : B) ∈ J) [IsAdicComplete J B] {f : A →+* B} (hf : IsDeltaMap p f)
    (hle : I.map f ≤ J) :
    letI := adicCompletion h
    ∃! g : Ā →+* B, IsDeltaMap p g ∧ g.comp ι = f := by
  let := adicCompletion h
  let g := AdicCompletion.liftOfComplete f hle
  have hg : g.comp ι = f := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap f hle)
  refine ⟨g, ⟨?_, hg⟩, fun k hk ↦ unique_extension fg hle hk.2 hg⟩
  rw [isDeltaMap_iff_comp_frobenius hb.isRegular_natCast]
  have hF : I.map ((DeltaRing.frobenius p B).comp f) ≤ J := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hle).trans (frob_le hj)
  apply unique_extension fg hF
  · rw [RingHom.comp_assoc, ← (adic_delta h).comp_frobenius, ← RingHom.comp_assoc, hg,
      hf.comp_frobenius]
  · rw [RingHom.comp_assoc, hg]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
