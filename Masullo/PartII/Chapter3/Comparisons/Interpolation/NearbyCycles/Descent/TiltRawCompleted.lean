module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRawPower
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.4.1. Mapping property of the ring completion at
the image of the parameter. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    {n : ℕ}

local notation "J(" d ")" => Ideal.map (algebraMap R A) (Ideal.span (singleton d : Set R))
local notation "ι(" d ")" => algebraMap A (AdicCompletion J(d) A)

/-- Completion gives exactly the same relative mapping property on
complete targets. A map under R automatically respects the ideals. -/
public theorem RawPower.completed (d : R) {l : Fin n → S →+* A} (h : RawPower R l) :
    CompletedPower d (algebraMap R S) ((ι(d)).comp (algebraMap R A))
      (fun j ↦ (ι(d)).comp (l j)) := by
  refine ⟨fun i ↦ by rw [RingHom.comp_assoc, h.1], ?_⟩
  intro D inst b hc t ht
  obtain ⟨m, ⟨hm, hm'⟩, hun⟩ := h.2 D b t ht
  have hmJ : (J(d)).map m ≤ Ideal.span {b d} := by
    rw [Ideal.map_map, hm, Ideal.map_span, Set.image_singleton]
  let w := AdicCompletion.liftOfComplete m hmJ
  have hw : w.comp ι(d) = m := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap m hmJ)
  refine ⟨w, ⟨by rw [← RingHom.comp_assoc, hw, hm], fun i ↦ ?_⟩, ?_⟩
  · rw [← RingHom.comp_assoc, hw, hm']
  rintro g ⟨hg, hg'⟩
  have eq : g.comp ι(d) = m := hun _ ⟨hg, fun i ↦ hg' i⟩
  refine AdicCompletion.liftOfComplete_unique
    (Ideal.FG.map (Submodule.fg_span_singleton d) _) _ hmJ ?_ eq
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, eq]
  exact hmJ

/-- The ideal defining the completed universal property is the
extension of the principal ideal along the two successive maps. -/
public theorem completed_algebra
    (d : R) : IsAdicComplete (Ideal.span {ι(d) (algebraMap R A d)}) (AdicCompletion J(d) A) := by
  have hfg : (J(d)).FG := Ideal.FG.map (Submodule.fg_span_singleton d) _
  have h {D : Type u} [CommRing D] (f : A →+* D) :
      (J(d)).map f = Ideal.span {f (algebraMap R A d)} := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
  rw [← h ι(d)]
  exact Reflection.complete hfg

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
