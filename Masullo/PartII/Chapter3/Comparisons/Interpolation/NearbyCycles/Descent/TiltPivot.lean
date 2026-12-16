module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCharts

/-! Complete II.3.8.4.1. Selecting a pivot in a finite list of
coefficients by repeatedly passing to the two ratio charts. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {z : S}

open ArcUntilt

include hp in
private theorem branch (hf : Covers d f) (hr : (p : R) = 0) (hz : ¬ Good p d f z) (a b : R) :
    ∃ (A T : Type u) (_ : CommRing A) (_ : CommRing T) (i : R →+* A)
      (g : A →+* T) (l : S →+* T), l.comp f = g.comp i ∧ Covers (i d) g ∧
      ¬ Good p (i d) g (l z) ∧ (i a ∣ i b ∨ i b ∣ i a) := by
  obtain ⟨A, B, D, _, _, _, i, j, u, v, ch, ha, hb⟩ := pair a b
  obtain ⟨T, _, g, l, s⟩ := square f i
  obtain ⟨U, _, h, r, t⟩ := square f j
  by_cases e : Good p (i d) g (l z)
  · exact ⟨B, U, inferInstance, inferInstance, j, h, r, t.comm, t.cover hf,
      fun h' ↦ hz (ch.descend s t hf hr e h'), Or.inl hb⟩
  · exact ⟨A, T, inferInstance, inferInstance, i, g, l, s.comm, s.cover hf, e, Or.inr ha⟩

include hp in
/-- Any failure of approximation persists over some covered change of
base on which one of a specified nonempty finite family of coefficients
divides all the others. The distinguished element b is a candidate too. -/
public theorem pivot (hf : Covers d f) (hr : (p : R) = 0) (hz : ¬ Good p d f z)
    (b : R) (s : Finset R) :
    ∃ (A T : Type u) (_ : CommRing A) (_ : CommRing T) (i : R →+* A)
      (g : A →+* T) (l : S →+* T), l.comp f = g.comp i ∧ Covers (i d) g ∧
      ¬ Good p (i d) g (l z) ∧ ∃ w : R, (w = b ∨ w ∈ s) ∧ i w ∣ i b ∧
        ∀ a ∈ s, i w ∣ i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨R, S, inferInstance, inferInstance, RingHom.id R, f, RingHom.id S,
      rfl, hf, hz, b, Or.inl rfl, dvd_refl _, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨A, T, _, _, i, g, l, he, hg, hl, w, hw, hwb, hws⟩ := ih
    have hA : (p : A) = 0 := by rw [← map_natCast i, hr, map_zero]
    obtain ⟨B, U, _, _, j, h, r, he', hh, hu, hd⟩ := branch hg hA hl (i w) (i a)
    refine ⟨B, U, inferInstance, inferInstance, j.comp i, h, r.comp l, ?_, hh, hu, ?_⟩
    · rw [RingHom.comp_assoc, he, ← RingHom.comp_assoc, he', RingHom.comp_assoc]
    · rcases hd with hwa | haw
      · refine ⟨w, hw.imp_right (fun t ↦ Finset.mem_insert_of_mem t), map_dvd j hwb, ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact hwa
        · exact map_dvd j (hws v hvs)
      · refine ⟨a, Or.inr (Finset.mem_insert_self _ _), haw.trans (map_dvd j hwb), ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact dvd_refl _
        · exact haw.trans (map_dvd j (hws v hvs))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
