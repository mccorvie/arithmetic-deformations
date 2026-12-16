module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltEliminate

/-! Complete II.3.8.4.1. Finite linear systems of the indicated
type always give approximations, with no rank or flatness hypothesis. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u


private theorem solve (p : ℕ) [Fact p.Prime] (I : Type*) [Fintype I] {J : Type*} (s : Finset J) :
    ∀ (R S : Type u) [CommRing R] [CommRing S] (d : R) (f : R →+* S) (z : S)
      (M : I → J → R) (b : I → R) (x : I → S) (w : J → S),
      System d f z s M b x w → (p : R) = 0 → ArcUntilt.Covers d f → Good p d f z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro R S _ _ d f z M b x w H hr hf
    by_contra hz
    let entries := ((Finset.univ : Finset I) ×ˢ s).image (fun q ↦ M q.1 q.2)
    obtain ⟨A, T, _, _, i, g, l, he, hg, hl, a, ha, had, ham⟩ := pivot hf hr hz (d^3) entries
    have H' := H.map he
    have hd (row : I) (col : J) (hc : col ∈ s) : i a ∣ i (M row col) :=
      ham _ (Finset.mem_image.mpr ⟨(row, col), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, hc⟩, rfl⟩)
    rcases ha with rfl | ha
    · apply hl
      apply H'.small p
      intro row col hc
      rw [← map_pow]
      exact hd row col hc
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp ha
    have hv : v ∈ s := (Finset.mem_product.mp huv).2
    have hpA : (p : A) = 0 := by rw [← map_natCast i, hr, map_zero]
    have hpT : (p : T) = 0 := by rw [← map_natCast g, hpA, map_zero]
    rw [map_pow] at had
    obtain ⟨z', M', b', hsys, hbad⟩ := H'.eliminate hg hpT hl u v hv had hd
    exact hbad (ih _ (Finset.erase_ssubset hv) A T (i d) g z' M' b' _ _ hsys hpA hg)

variable {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

variable {I J : Type*} [Fintype I] {s : Finset J} {M : I → J → R}
    {b : I → R} {x : I → S} {w : J → S}

/-- Every finite linear witness gives a sufficiently precise lift
over the original ring. Each pivot removes a column after a change of
base, and the two-chart calculation descends the result. -/
public theorem System.good {p : ℕ} [Fact p.Prime] (H : System d f z s M b x w)
    (hr : (p : R) = 0) (hf : ArcUntilt.Covers d f) : Good p d f z :=
  solve p I s R S d f z M b x w H hr hf

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
