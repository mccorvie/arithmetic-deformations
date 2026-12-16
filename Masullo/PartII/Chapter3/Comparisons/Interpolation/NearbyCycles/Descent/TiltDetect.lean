module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltStage

/-! Complete II.3.8.4.1. From pairwise detection to a single
pivot for finitely many elements of the base ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

variable {p : ℕ} {X : Stage.{u} p} {P : Stage.{u} p → Prop}

/-- Choose a pivot dividing every member of a finite family after a
specialization that preserves the given failure of approximation. -/
public theorem Detects.pivot (H : Detects P) (hX : P X) {z : X.A} (hz : ¬ Approx p X.d X.U z)
    (b : X.R) (s : Finset X.R) :
    ∃ (Y : Stage.{u} p) (h : Change X Y), P Y ∧ ¬ Approx p Y.d Y.U (h.g z) ∧
      ∃ w : X.R, (w = b ∨ w ∈ s) ∧ h.i w ∣ h.i b ∧ ∀ a ∈ s, h.i w ∣ h.i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨X, Change.refl X, hX, hz, b, Or.inl rfl, dvd_refl _,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨Y, h, hY, hl, w, hw, hwb, hws⟩ := ih
    obtain ⟨Z, k, hZ, hu, hd⟩ := H Y hY _ hl (h.i w) (h.i a)
    refine ⟨Z, h.trans k, hZ, hu, ?_⟩
    rcases hd with hwa | haw
    · refine ⟨w, hw.imp_right (fun t ↦ Finset.mem_insert_of_mem t), map_dvd k.i hwb, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hwa
      · exact map_dvd k.i (hws v hvs)
    · refine ⟨a, Or.inr (Finset.mem_insert_self _ _), haw.trans (map_dvd k.i hwb), ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact dvd_refl _
      · exact haw.trans (map_dvd k.i (hws v hvs))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
