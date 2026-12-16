module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRadical
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Pow

/-! Complete II.3.8.4.1. Testing a matching numerator on arbitrary rings
where the image of the parameter is nilpotent. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
universe u

open TiltPair
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type u} [CommRing R] [CommRing S]
    {d : R} {f : R →+* S} {y : S}

/-- Agreement after multiplying by the parameter, for maps to arbitrary
nilpotent thickenings of the closed fibre. -/
@[expose] public def Infinitesimal {R S : Type u} [CommRing R] [CommRing S]
    (d : R) (f : R →+* S) (y : S) : Prop :=
  ∀ (D : Type u) [CommRing D] (a b : S →+* D), a.comp f = b.comp f →
    IsNilpotent (a (f d)) → a (f d * y) = b (f d * y)

private theorem cancel {W : Type u} [CommRing W] [IsReduced W] (d x z : W) (k : ℕ)
    (h : d ^ k * x = d ^ k * z) : d * x = d * z := by
  rw [← sub_eq_zero, ← mul_sub]
  refine IsReduced.eq_zero _ ⟨k+1, ?_⟩
  rw [mul_pow, pow_succ d, pow_succ' (_ - _), mul_mul_mul_comm, mul_sub, h, sub_self, zero_mul]

private theorem complete {D : Type u} [CommRing D] [CharP D p] (w : Perfection D p)
    (h : IsNilpotent (Perfection.coeff D p 0 w)) :
    IsAdicComplete (Ideal.span {w}) (Perfection D p) := by
  obtain ⟨n, hn⟩ := h
  have hz : Perfection.coeff D p 0 (w ^ (n+1)) = 0 := by
    rw [map_pow, pow_succ, hn, zero_mul]
  have := Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero hz
  exact IsAdicComplete.of_span_singleton_pow_eq (a := w ^ (n+1)) n.succ_ne_zero rfl

/-- A pair of maps agreeing over the base lifts to a pair agreeing in
the inverse limit under Frobenius. Testing there and taking the zeroth
coordinate works even when the original target is nonreduced. -/
public theorem infinitesimal [CharP R p] [PerfectRing R p] [CharP S p] [PerfectRing S p]
    (h : Matches p d f y) : Infinitesimal d f y := by
  intro D _ a b hab hd
  rcases subsingleton_or_nontrivial D with ht | ht
  · exact Subsingleton.elim _ _
  have hD : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast a, CharP.cast_eq_zero, map_zero]
  let A := Perfection.lift p S D a
  let B := Perfection.lift p S D b
  let c := Perfection.coeff D p 0
  have ha (x : S) : c (A x) = a x := rfl
  have hb (x : S) : c (B x) = b x := rfl
  have he : A.comp f = B.comp f :=
    Perfection.hom_ext p fun x ↦ RingHom.congr_fun hab x
  have hc := complete (A (f d)) (show IsNilpotent (c (A (f d))) from hd)
  have hnt : Nontrivial (Perfection D p) := c.domain_nontrivial
  obtain ⟨k, hk⟩ := h (Perfection D p) A B he hc
  have hr : IsReduced (Perfection D p) := by
    apply (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr
    intro x hx
    exact (PerfectRing.bijective_frobenius (R := Perfection D p) (p := p)).injective
      (hx.trans (zero_pow hp.out.ne_zero).symm)
  have hu : A (f d * y) = B (f d * y) := by
    rw [map_mul, map_mul, ← show A (f d) = B (f d) from RingHom.congr_fun he d]
    exact cancel _ _ _ k hk
  exact (ha _).symm.trans ((congrArg c hu).trans (hb _))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltFinite
