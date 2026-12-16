module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltBase

/-! Complete II.3.8.4.1. Realizing a pair of ratio charts, retaining
the generators and all unit evaluations for later base changes. -/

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

private def quotientMap {E V : Type u} [CommRing E] [CommRing V] (c : E)
    (f : E →+* V) (hf : f c = 0) : (E ⧸ Ideal.span {c}) →+* V :=
  Ideal.Quotient.lift _ f (by
    intro z hz
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul, hf, zero_mul])

local notation "Q" a:arg b:arg => Ideal.Quotient.mk (Ideal.span {ratio a b})
local notation "F" a:arg b:arg => RingHom.comp (Q a b) Polynomial.C

private theorem generate (a b : R) : Generator (F a b) a b ((Q a b) X) := by
  constructor
  · change (Q a b) (Polynomial.C a) = (Q a b) (Polynomial.C b) * _
    rw [← map_mul, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _
  · have e : Polynomial.eval₂RingHom (F a b) ((Q a b) X) = Q a b := by
      apply Polynomial.ringHom_ext
      · intro t
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; rfl
      · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [e]
    exact Ideal.Quotient.mk_surjective

private theorem solution {V : Type u} [CommRing V] (a b : R) (ρ : R →+* V)
    (h : ρ b ∣ ρ a) : ∃ k : (R[X] ⧸ Ideal.span {ratio a b}) →+* V, k.comp (F a b) = ρ := by
  obtain ⟨v, hv⟩ := h
  have he : (Polynomial.eval₂RingHom ρ v) (ratio a b) = 0 := by
    rw [ratio, map_sub, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_C, Polynomial.eval₂_X, ← hv, sub_self]
  refine ⟨quotientMap _ _ he, RingHom.ext fun t ↦ ?_⟩
  change (Polynomial.C t).eval₂ ρ v = ρ t
  rw [Polynomial.eval₂_C]

/-- Universal ratio charts carrying the generators and evaluations.
The overlap is the Laurent quotient, including when both parameters
vanish. -/
public theorem model (a b : R) :
    ∃ (A B D : Type u) (_ : CommRing A) (_ : CommRing B) (_ : CommRing D)
      (i : R →+* A) (j : R →+* B) (l : A →+* D) (r : B →+* D) (x : A) (y : B),
      Model i j l r a b x y := by
  let J := Ideal.span ({toLaurent (ratio a b)} : Set R[T;T⁻¹])
  let m := Ideal.Quotient.mk J
  have h₁ : m (toLaurent (ratio a b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h₂ : m (invert (toLaurent (ratio b a))) = 0 := by
    have he := congrArg m (swap a b)
    rw [map_mul, h₁, zero_mul, map_neg, eq_comm, neg_eq_zero] at he
    exact he
  let l := quotientMap (ratio a b) (m.comp toLaurent) h₁
  let r := quotientMap (ratio b a) (m.comp (invert.toRingHom.comp toLaurent)) h₂
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, F a b, F b a, l, r,
    (Q a b) X, (Q b a) X, ⟨generate a b, generate b a, ?_, ?_, ?_, ?_⟩⟩
  · refine RingHom.ext fun z ↦ ?_
    change m (toLaurent (Polynomial.C z)) = m (invert (toLaurent (Polynomial.C z)))
    rw [Polynomial.toLaurent_C, invert_C]
  · intro V _ _ _ _ ρ
    exact (ValuationRing.dvd_total (ρ b) (ρ a)).imp (solution a b ρ) (solution b a ρ)
  · intro w
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨u, v, hw⟩ := parts w
    refine ⟨(Q a b) u, (Q b a) (-(v * X)), ?_⟩
    change m (toLaurent u) - m (invert (toLaurent (-(v * X)))) = m w
    rw [hw, map_neg, map_neg, map_neg, map_mul, map_mul, Polynomial.toLaurent_X,
      invert_T, sub_neg_eq_add, map_add]
  · intro V _ ρ v hv
    have hv' : eval₂ ρ v (toLaurent (ratio a b)) = 0 := by
      rw [eval₂_toLaurent, ratio, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, ← hv, sub_self]
    refine ⟨quotientMap _ _ hv', RingHom.ext fun z ↦ ?_, ?_, ?_⟩
    · change eval₂ ρ v (toLaurent (Polynomial.C z)) = ρ z
      rw [Polynomial.toLaurent_C, eval₂_C]
    · change eval₂ ρ v (toLaurent X) = ↑v
      rw [eval₂_toLaurent, Polynomial.eval₂_X]
    · change eval₂ ρ v (invert (toLaurent X)) = ↑(v⁻¹)
      rw [Polynomial.toLaurent_X, invert_T, eval₂_T, zpow_neg_one]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
