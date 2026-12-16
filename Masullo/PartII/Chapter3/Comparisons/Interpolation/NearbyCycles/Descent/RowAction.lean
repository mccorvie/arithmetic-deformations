module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectFixed
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowStages
import Mathlib.RingTheory.Flat.Localization

/-! Complete II.3.8.4.1. The perfected terms have regular p, and
their integral Frobenius reduces to the absolute Frobenius. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti CategoryTheory PrimeComparison ArtinSchreier Coherent Choices
universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}

/-- Localization preserves regularity of p on a perfect δ-ring. -/
public theorem local_regular {A : Type u} [CommRing A] [DeltaRing p.val A]
    (s : Submonoid A) (ha : DeltaRing.IsPerfect p.val A) :
    IsLeftRegular (p.val : Localization s) := by
  have := IsLocalization.flat (Localization s) s
  have hr : IsSMulRegular A (p.val : A) := ha.isRegular_natCast.left
  have h : IsSMulRegular (Localization s) (algebraMap A _ (p.val : A)) := hr.of_flat
  rw [map_natCast] at h
  exact h

/-- The localized Frobenius on a marked test reduces to the power map. -/
public theorem local_power (X : Test p R) (e : T)
    (x : Localization (Completed.orbit p e X.ring)) :
    let q := Ideal.Quotient.mk (Ideal.span {(p.val : Localization (Completed.orbit p e X.ring))})
    q ((canonical X.point e).frob x) = q x ^ p.val := by
  intro q
  let := X.point.delta
  let r := canonical X.point e
  have h (y : X.ring) : q (r.frob (r.loc y)) = q (r.loc y) ^ p.val := by
    rw [r.comm, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast,
      map_add, map_pow, map_mul, map_natCast, prime_zero, zero_mul, add_zero]
  obtain ⟨⟨y, s⟩, he⟩ := IsLocalization.surj (Completed.orbit p e X.ring) x
  change x * r.loc s = r.loc y at he
  have hs : IsUnit (q (r.loc s)) := (r.units s).map q
  apply (hs.pow p.val).mul_right_cancel
  change q (r.frob x) * q (r.loc s) ^ p.val = q x ^ p.val * q (r.loc s) ^ p.val
  rw [← h s, ← map_mul, ← map_mul, he, h y, h s, ← mul_pow, ← map_mul, he]

/-- Regularity comes from the perfect test itself at each degree. -/
public theorem regular_rings (he : H = Ideal.span {e}) (D : RelativeCech p R)
    (a : SimplexCategory) :
    IsLeftRegular (p.val : (rings he D).obj a) := by
  let X := (perfected he D).obj a
  let := X.point.delta
  exact local_regular (p := p) (Completed.orbit p e X.ring) (perfect_obj he D a)

/-- The reduction of the reflected action is the p-th power map. -/
public theorem action_power (he : H = Ideal.span {e}) (D : RelativeCech p R) :
    (reduced p).map (action he D) = power p (rings he D) := by
  refine NatTrans.ext (funext fun a ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := Ideal.span {(p.val : (rings he D).obj a)}) x
  exact local_power ((perfected he D).obj a) e z

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
