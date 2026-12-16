module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltSpanSquare

/-! Complete II.3.8.4.1. Binary charts and their additive exactness
after an arbitrary change of base. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TiltSpread
open scoped Polynomial
open Polynomial (X toLaurent)
open LaurentPolynomial

variable {R A B D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
    {i : R →+* A} {j : R →+* B} {l : A →+* D} {r : B →+* D}
    {a b : R} {x : A} {y : B}
variable {S U V W : Type u} [CommRing S] [CommRing U] [CommRing V] [CommRing W]
    {f : R →+* S} {g : A →+* U} {h : B →+* V} {k : D →+* W}
    {I : S →+* U} {J : S →+* V} {L : U →+* W} {M : V →+* W}

/-- The valuation condition also holds on the horizontal arrows. -/
public theorem joint_base (c : Joint i j) (s : Square f i g I) (t : Square f j h J) :
    Joint I J := by
  intro E _ _ _ _ ρ
  rcases c E (ρ.comp f) with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨q, _, eq⟩ := s.extend E a ρ ha.symm
    exact Or.inl ⟨q, eq⟩
  · obtain ⟨q, _, eq⟩ := t.extend E a ρ ha.symm
    exact Or.inr ⟨q, eq⟩

private theorem split_base (c : ∀ w, ∃ u v, l u - r v = w)
    (d : SpanSquare f (l.comp i) k (L.comp I)) (hc : L.comp I = M.comp J)
    (hl : L.comp g = k.comp l) (hr : M.comp h = k.comp r) :
    ∀ w, ∃ u v, L u - M v = w := by
  apply d.span (fun w ↦ ∃ u v, L u - M v = w)
  · intro s w
    obtain ⟨u, v, rfl⟩ := c w
    refine ⟨I s * g u, J s * h v, ?_⟩
    have e : L (I s) = M (J s) := RingHom.congr_fun hc s
    have e₁ : L (g u) = k (l u) := RingHom.congr_fun hl u
    have e₂ : M (h v) = k (r v) := RingHom.congr_fun hr v
    rw [map_mul, map_mul, RingHom.comp_apply, e, e₁, e₂, map_sub, mul_sub]
  · rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a+c, b+d, by rw [map_add, map_add, add_sub_add_comm]⟩

/-- A model gives exact charts over every term algebra. We use three
ordinary pushout squares and the two comparison maps on their overlap.
No flatness is needed even at the equality step. -/
public theorem Model.base (c : Model i j l r a b x y)
    (s : SpanSquare f i g I) (t : SpanSquare f j h J)
    (d : SpanSquare f (l.comp i) k (L.comp I)) (hc : L.comp I = M.comp J)
    (hl : L.comp g = k.comp l) (hr : M.comp h = k.comp r) :
    Model I J L M (f a) (f b) (g x) (h y) := by
  refine ⟨c.left.base s, c.right.base t, hc, joint_base c.joint s.toSquare t.toSquare,
    split_base c.split d hc hl hr, ?_⟩
  intro E _ ρ v hv
  obtain ⟨q, hq, hx, hy⟩ := c.eval E (ρ.comp f) v hv
  obtain ⟨w, hw, hw'⟩ := d.extend E q ρ hq.symm
  refine ⟨w, hw', ?_, ?_⟩
  · rw [show L (g x) = k (l x) from RingHom.congr_fun hl x,
      show w (k (l x)) = q (l x) from RingHom.congr_fun hw _, hx]
  · rw [show M (h y) = k (r y) from RingHom.congr_fun hr y,
      show w (k (r y)) = q (r y) from RingHom.congr_fun hw _, hy]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
