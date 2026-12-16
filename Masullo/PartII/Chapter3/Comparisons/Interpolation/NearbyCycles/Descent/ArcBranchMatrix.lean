module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBranchColumn

/-! Complete II.3.8.4.1. A common numerator on some comparison chart.
The class P records additional properties of the original problem. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
universe u


attribute [local instance] Problem.base Problem.target
open TiltSpread

variable {P : Problem.{u} → Prop} {X : Problem.{u}}

private theorem small {I J : Type*} [Fintype I] {z : X.S} {s : Finset J}
    {M : I → J → X.R} {b : I → X.R} {x : I → X.S} {w : J → X.S}
    (H : TiltSpread.System X.d X.f z s M b x w) (h : ∀ i, ∀ j ∈ s, X.d ^ 3 ∣ M i j) :
    Close X z := by
  have hd : X.f X.d ^ 3 ∣ z := by
    rw [H.value, ← map_pow]
    exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (H.row_dvd i (h i)) _
  refine ⟨0, ?_⟩
  rw [map_zero, zero_sub, dvd_neg, show 6 = 3+3 by rfl, pow_add]
  exact mul_dvd_mul_left _ hd

/-- Eliminate the finite system in a descendant which still belongs to P.
The fixed denominator works through all depths of the induction. -/
public theorem Refines.solve (h : Refines P) (hX : P X)
    {I J : Type*} [Fintype I] {z : X.S} {s : Finset J}
    {M : I → J → X.R} {b : I → X.R} {x : I → X.S} {w : J → X.S}
    (H : TiltSpread.System X.d X.f z s M b x w) :
    ∃ (Y : Problem.{u}) (e : Step X Y), P Y ∧ Close Y (e.l z) := by
  classical
  induction s using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    let entries := ((Finset.univ : Finset I) ×ˢ s).image (fun q ↦ M q.1 q.2)
    obtain ⟨Y, e, hy, a, ha, had, ham⟩ := h.pivot hX (X.d^3) entries
    have H' := H.map e.comm
    rw [e.scale] at H'
    have hd (row : I) (col : J) (hc : col ∈ s) : e.i a ∣ e.i (M row col) :=
      ham _ (Finset.mem_image.mpr ⟨(row, col), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, hc⟩, rfl⟩)
    rcases ha with rfl | ha
    · refine ⟨Y, e, hy, small H' ?_⟩
      intro row col hc
      rw [← e.scale, ← map_pow]
      exact hd row col hc
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp ha
    have hv : v ∈ s := (Finset.mem_product.mp huv).2
    rw [map_pow, e.scale] at had
    obtain ⟨z', M', b', hsys, he⟩ := eliminate H' u v hv had hd
    obtain ⟨Z, g, hZ, hg⟩ := ih _ (Finset.erase_ssubset hv) hy hsys
    refine ⟨Z, e.comp g, hZ, ?_⟩
    have hh := (he.map g).add hg
    rw [map_sub, sub_add_cancel] at hh
    exact hh


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
