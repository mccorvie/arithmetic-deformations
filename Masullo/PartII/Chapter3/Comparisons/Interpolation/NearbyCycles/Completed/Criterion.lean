module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Contract

/-! Complete II.3.8.4.1. An open additive subgroup on which Artin–Schreier
is invertible can be removed from both sides of a comparison. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed

variable {p : ℕ} {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

/-- The image of the principal ideal in the Laurent ring, allowing torsion. -/
@[expose] public def small (j : R →+* A) (t : R) (x : A) : Prop :=
  ∃ a, x = j (t * a)

private theorem small_sub {j : R →+* A} {t : R} {x y : A}
    (hx : small j t x) (hy : small j t y) : small j t (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by rw [mul_sub, map_sub]⟩

private theorem small_as (hp : p.Prime) {j : R →+* A} {t : R} {x : A}
    (hx : small j t x) : small j t (x - x^p) := by
  apply small_sub hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a * (t * a)^(p-1), by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos, map_pow]⟩

private theorem solve {t : R} (hc : Contracts p t) {j : R →+* A} {x : A}
    (hx : small j t x) : ∃ y, small j t y ∧ x = y - y^p := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, h⟩ := hc.1 a
  exact ⟨_, ⟨b, rfl⟩, (congrArg j h).trans (by rw [map_sub, map_pow])⟩

private theorem unique (hp : p.Prime) {t : R} (hc : Contracts p t) {j : R →+* A}
    {x : A} (hx : small j t x) (h : x - x^p = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  apply ((hc.2 a).map j).mul_left_inj.mp
  rw [zero_mul, map_sub, map_one, map_pow, mul_sub, mul_one,
    ← pow_succ', Nat.sub_add_cancel hp.pos, h]

private theorem difference (hp : p.Prime) (hz : (p : A) = 0) (x y : A) :
    x - y - (x - y)^p = (x - x^p) - (y - y^p) := by
  rw [power_sub hp hz, sub_sub_sub_comm]

/-- If the map identifies the quotients by the small subgroups, then the
three exactness conditions of the Artin–Schreier comparison hold. -/
public theorem exact_row (hp : p.Prime) (ha : (p : A) = 0) (hb : (p : B) = 0)
    {t : R} {s : S} (hr : Contracts p t) (hs : Contracts p s)
    (j : R →+* A) (k : S →+* B) (g : A →+* B)
    (hsml : ∀ x, small j t x ↔ small k s (g x))
    (hd : ∀ y, ∃ x, small k s (y - g x)) :
    (∀ y, ∃ x z, y = g x + (z - z^p)) ∧
    (∀ x y, g x = y - y^p → ∃ z, x = z - z^p ∧ y = g z) ∧
    (∀ x, x - x^p = 0 → g x = 0 → x = 0) := by
  refine ⟨fun y => ?_, fun x y h => ?_, fun x hx h => ?_⟩
  · obtain ⟨x, hx⟩ := hd y
    obtain ⟨z, _, hz⟩ := solve hs hx
    exact ⟨x, z, by rw [← hz, add_sub_cancel]⟩
  · obtain ⟨a, hy⟩ := hd y
    have hx : small j t (x - (a - a^p)) := by
      rw [hsml, map_sub, map_sub, map_pow, h, ← difference hp hb]
      exact small_as hp hy
    obtain ⟨b, hsmall, he⟩ := solve hr hx
    have he' : x = a + b - (a + b)^p := by
      have e := difference hp ha (a + b) b
      rw [add_sub_cancel_right] at e
      exact (sub_eq_iff_eq_add.mp he).trans (by rw [e, add_sub_cancel])
    refine ⟨a+b, he', ?_⟩
    have hzero : y - g a - g b = 0 := by
      apply unique hp hs (small_sub hy ((hsml b).mp hsmall))
      rw [difference hp hb, difference hp hb, ← h,
        ← map_pow g a, ← map_sub, ← map_sub, he, map_sub, map_pow, sub_self]
    rw [map_add, ← sub_eq_zero, ← sub_sub, hzero]
  · refine unique hp hr (j := j) ?_ hx
    rw [hsml, h]
    exact ⟨0, by rw [mul_zero, map_zero]⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
