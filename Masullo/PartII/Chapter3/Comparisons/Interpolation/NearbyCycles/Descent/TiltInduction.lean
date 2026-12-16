module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltColumn

/-! Complete II.3.8.4.1. Induction on the finite linear relations
reduces approximation to detection by two ratio charts. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

variable {p : ℕ} {X Y : Stage.{u} p} {I J : Type*} [Fintype I] {s : Finset J}
    {z : X.A} {M : I → J → X.R} {b : I → X.R} {x : I → X.A} {w : J → X.S}

local notation "j₀" => algebraMap X.R X.A

private theorem solve [Fact p.Prime] {P : Stage.{u} p → Prop} (hP : Detects P)
    (I : Type*) [Fintype I] {J : Type*} (s : Finset J) :
    ∀ (X : Stage.{u} p), P X → ∀ (z : X.A) (M : I → J → X.R)
      (b : I → X.R) (x : I → X.A) (w : J → X.S),
      Relations X z s M b x w → Approx p X.d X.U z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro X hX z M b x w H
    by_contra hz
    let entries := ((Finset.univ : Finset I) ×ˢ s).image (fun q ↦ M q.1 q.2)
    obtain ⟨Y, h, hY, hl, a, ha, had, ham⟩ := hP.pivot hX hz (X.d^3) entries
    have H' := H.map h
    have hd (row : I) (col : J) (hc : col ∈ s) : h.i a ∣ h.i (M row col) :=
      ham _ (Finset.mem_image.mpr ⟨(row, col), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, hc⟩, rfl⟩)
    rcases ha with rfl | ha
    · apply hl
      apply H'.small
      intro row col hc
      rw [← h.param, ← map_pow]
      exact hd row col hc
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp ha
    have hv : v ∈ s := (Finset.mem_product.mp huv).2
    rw [map_pow, h.param] at had
    obtain ⟨z', M', b', hsys, hbad⟩ := H'.eliminate hl u v hv had hd
    exact hbad (ih _ (Finset.erase_ssubset hv) Y hY z' M' b' _ _ hsys)

/-- A finite system suffices as soon as failure of approximation can
be detected on changes of base comparing two arbitrary coefficients. -/
public theorem Relations.approx [Fact p.Prime] {P : Stage.{u} p → Prop}
    (H : Relations X z s M b x w) (hP : Detects P) (hX : P X) :
    Approx p X.d X.U z := solve hP I s X hX z M b x w H

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
