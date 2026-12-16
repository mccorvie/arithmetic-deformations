module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltLower

/-! Complete II.3.8.4.1. Matching the corrected primitives
exactly on a two-chart overlap. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action
attribute [local instance] Row.ring

variable {p : ℕ} [hp : Fact p.Prime] {X Y Z W : Row.{u} p}
    {z : X.X.A} {t q : ℕ} {x : X.B}

variable {i : Link X Y} {j : Link X Z} {a : Link Y W} {b : Link Z W}

/-- Data for one binary patch. In the term containing primitives the
charts split differences and glue equal pairs. In the target term only
joint valuation lifting is required. -/
public structure Patch (i : Link X Y) (j : Link X Z) (a : Link Y W) (b : Link Z W) :
    Prop where
  source : TiltSpread.Charts i.l j.l a.l b.l
  target : TiltSpread.Joint i.h.g j.h.g
  comm : ∀ z, a.h.g (i.h.g z) = b.h.g (j.h.g z)
  lower : Lower a b

include hp in
private theorem rescale (a : Link Y W) (b : Link Z W) (y : Y.B) (w : Z.B) (r s : ℕ) :
    W.b^s * (a.l y - b.l w)^p^r =
      a.l (Y.b^s * y^p^r) - b.l (Z.b^s * w^p^r) := by
  rcases subsingleton_or_nontrivial W.B with h | h
  · exact Subsingleton.elim _ _
  let : CharP W.B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr W.charB
  rw [sub_pow_char_pow, mul_sub, map_mul, map_mul, map_pow a.l, map_pow b.l,
    a.param, b.param, map_pow, map_pow]

private theorem adjust (ch : Patch i j a b) {y u : Y.B} {w v : Z.B}
    (hy : Solves Y (i.h.g z) t q y) (hw : Solves Z (j.h.g z) t q w)
    (hu : Y.δ u = 0) (hv : Z.δ v = 0)
    (he : W.b^(3*q) ∣ (a.l u - b.l v) - (a.l y - b.l w)) :
    ∃ x, Solves Y (i.h.g z) t q (i.l x) ∧ Solves Z (j.h.g z) t q (j.l x) := by
  obtain ⟨c, hc⟩ := dvd_neg.mpr he
  rw [neg_sub] at hc
  obtain ⟨c₁, c₂, rfl⟩ := ch.source.split c
  have eq : a.l (y - u - Y.b^(3*q)*c₁) = b.l (w - v - Z.b^(3*q)*c₂) := by
    rw [map_sub, map_sub, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow,
      a.param, b.param, ← sub_eq_zero, sub_sub_sub_comm, sub_sub_sub_comm (a.l y),
      hc, mul_sub, sub_self]
  obtain ⟨x, hx, hx'⟩ := ch.source.glue _ _ eq
  refine ⟨x, ?_, ?_⟩
  · rw [hx]
    exact hy.adjust hu _
  · rw [hx']
    exact hw.adjust hv _

include hp in
/-- Comparing two local solutions and invoking the preceding degree
produces a common representative after a controlled increase in scale. -/
public theorem Patch.patch (ch : Patch i j a b) {y : Y.B} {w : Z.B}
    (hy : Solves Y (i.h.g z) t q y) (hw : Solves Z (j.h.g z) t q w)
    (hq : 0 < q) (K : ℕ) :
    ∃ (r s : ℕ) (x : X.B), s*K < p^r ∧
      Solves Y (i.h.g z) (s+t*p^r) (q*p^r) (i.l x) ∧
      Solves Z (j.h.g z) (s+t*p^r) (q*p^r) (j.l x) := by
  have h := hy.map a
  rw [ch.comm] at h
  have he := h.diff (hw.map b)
  obtain ⟨r, s, u, v, hs, hu, hv, hc⟩ := ch.lower q hq _ he K
  rw [rescale] at hc
  obtain ⟨x, hi, hj⟩ := adjust ch (hy.scale r s) (hw.scale r s) hu hv hc
  exact ⟨r, s, x, hs, hi, hj⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
