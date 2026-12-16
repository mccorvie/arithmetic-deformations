module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRatio

/-! Complete II.3.8.4.1. The two universal ratio charts give
a binary cover, even when both denominators are zero divisors. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u

open LaurentPolynomial
open Polynomial (toLaurent X)
open scoped Polynomial

variable {R : Type u} [CommRing R]

local notation "I" a:arg b:arg => Ideal.span ({ratio a b} : Set R[X])
local notation "Q" a:arg b:arg => Ideal.Quotient.mk (I a b)

private def chart (a b : R) : R →+* R[X] ⧸ I a b := (Q a b).comp Polynomial.C

private theorem divides (a b : R) : chart a b b ∣ chart a b a := by
  refine ⟨(Q a b) X, ?_⟩
  change (Q a b) (Polynomial.C a) = (Q a b) (Polynomial.C b) * _
  rw [← map_mul, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton_self _

private def descend {D : Type u} [CommRing D] (a b : R) (l : R[X] →+* D)
    (hl : l (ratio a b) = 0) : (R[X] ⧸ I a b) →+* D :=
  Ideal.Quotient.lift _ l (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hl, zero_mul])

private theorem factor {V : Type u} [CommRing V] (a b : R) (ρ : R →+* V)
    (h : ρ b ∣ ρ a) : ∃ k : (R[X] ⧸ I a b) →+* V, k.comp (chart a b) = ρ := by
  obtain ⟨v, hv⟩ := h
  let g := Polynomial.eval₂RingHom ρ v
  have hg : g (ratio a b) = 0 := by
    simp only [g, ratio, map_sub, map_mul, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X, hv, sub_self]
  refine ⟨descend a b g hg, RingHom.ext fun x ↦ ?_⟩
  change (Polynomial.C x).eval₂ ρ v = _
  rw [Polynomial.eval₂_C]

private theorem family (a b : R) : Joint (chart a b) (chart b a) := by
  intro V _ _ _ _ ρ
  exact (ValuationRing.dvd_total (ρ b) (ρ a)).imp (factor a b ρ) (factor b a ρ)

/-- One may test either direction of divisibility of two arbitrary
elements, with the full algebraic gluing property on the overlap. -/
public theorem pair (a b : R) :
    ∃ (A B D : Type u) (_ : CommRing A) (_ : CommRing B) (_ : CommRing D)
      (i : R →+* A) (j : R →+* B) (l : A →+* D) (r : B →+* D),
      Charts i j l r ∧ i b ∣ i a ∧ j a ∣ j b := by
  let J := Ideal.span ({toLaurent (ratio a b)} : Set R[T;T⁻¹])
  let m := Ideal.Quotient.mk J
  have h₁ : m (toLaurent (ratio a b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h₂ : m (invert (toLaurent (ratio b a))) = 0 := by
    have he := congrArg m (swap a b)
    rw [map_mul, h₁, zero_mul, map_neg, eq_comm, neg_eq_zero] at he
    exact he
  let l := descend a b (m.comp toLaurent) h₁
  let r := descend b a (m.comp (invert.toRingHom.comp toLaurent)) h₂
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, chart a b, chart b a, l, r,
    ⟨?_, family a b, ?_, ?_⟩, divides a b, divides b a⟩
  · refine RingHom.ext fun x ↦ ?_
    change m (toLaurent (Polynomial.C x)) = m (invert (toLaurent (Polynomial.C x)))
    rw [Polynomial.toLaurent_C, invert_C]
  · intro w
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨x, y, hw⟩ := parts w
    refine ⟨(Q a b) x, (Q b a) (-(y * X)), ?_⟩
    change m (toLaurent x) - m (invert (toLaurent (-(y * X)))) = m w
    rw [hw, map_neg, map_neg, map_neg, map_mul, map_mul, Polynomial.toLaurent_X,
      invert_T, sub_neg_eq_add, map_add]
  · intro x y h
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    change m (toLaurent u) = m (invert (toLaurent v)) at h
    have hw := Ideal.Quotient.eq.mp h
    obtain ⟨c, hc, hc'⟩ := common_mod a b u v (Ideal.mem_span_singleton.mp hw)
    exact ⟨c, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hc)).symm,
      (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hc')).symm⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
