module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBranch

/-! Complete II.3.8.4.1. Finite pivot selection in a class of changes of rings
where one can compare any pair of coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
universe u


attribute [local instance] Problem.base Problem.target
open TiltSpread

variable {P : Problem.{u} → Prop} {X : Problem.{u}}

/-- A finite set of possible pivots, together with b, admits
one dividing the entire list after a change inside P. -/
public theorem Refines.pivot (h : Refines P) (hx : P X) (b : X.R) (s : Finset X.R) :
    ∃ (Y : Problem.{u}) (e : Step X Y), P Y ∧ ∃ w : X.R,
      (w = b ∨ w ∈ s) ∧ e.i w ∣ e.i b ∧ ∀ a ∈ s, e.i w ∣ e.i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨X, ⟨RingHom.id _, RingHom.id _, rfl, rfl, rfl⟩, hx, b, Or.inl rfl, dvd_refl _,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨Y, e, hy, w, hw, hwb, hws⟩ := ih
    obtain ⟨Z, g, hz, hd⟩ := h Y hy (e.i w) (e.i a)
    refine ⟨Z, e.comp g, hz, ?_⟩
    rcases hd with hwa | haw
    · refine ⟨w, hw.imp_right (fun t ↦ Finset.mem_insert_of_mem t), map_dvd g.i hwb, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hwa
      · exact map_dvd g.i (hws v hvs)
    · refine ⟨a, Or.inr (Finset.mem_insert_self _ _), haw.trans (map_dvd g.i hwb), ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact dvd_refl _
      · exact haw.trans (map_dvd g.i (hws v hvs))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
