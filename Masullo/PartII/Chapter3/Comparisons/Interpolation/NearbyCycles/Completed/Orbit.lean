module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Functor
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Complete II.3.8.4.1. A prism term of a relative Čech presentation
gives the required derived completeness without a flatness hypothesis. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory TauCeti PrimeComparison.ArtinSchreier

universe u
variable (p : Nat.Primes) [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (e : T) (A : CommAlgCat.{u} T)
local notation "U" => forget₂ (CommAlgCat T) CommRingCat
local notation "π" => Ideal.Quotient.mk (Ideal.span (singleton ((p : ℕ) : A)))
local notation "z" => π (algebraMap T A e)

/-- Forward orbit of the base parameter in a T-algebra. -/
@[expose] public def orbit : Submonoid A :=
  Submonoid.closure (Set.range (fun n : ℕ =>
    algebraMap T A ((DeltaRing.frobenius p.val T)^[n] e)))

private theorem reduce_orbit : (orbit p e A).map π = Submonoid.powers (z) := by
  refine le_antisymm (Submonoid.map_le_iff_le_comap.mpr (Submonoid.closure_le.mpr ?_))
    (Submonoid.powers_le.mpr ⟨algebraMap T A e, Submonoid.subset_closure ⟨0, rfl⟩, rfl⟩)
  rintro _ ⟨n, rfl⟩
  change π (algebraMap T A ((DeltaRing.frobenius p.val T)^[n] e)) ∈ Submonoid.powers (z)
  induction n with
  | zero => exact Submonoid.mem_powers _
  | succ n ih =>
    have hz : π ((p : ℕ) : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [Function.iterate_succ_apply', DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
      map_natCast, map_add, map_pow, map_mul, hz, zero_mul, add_zero]
    exact pow_mem ih p.val

/-- The map to the completed generic ring inverts every orbit denominator. -/
public theorem orbit_units (a : orbit p e A) : IsUnit (toOpen p e A a) := by
  have hm : π a.val ∈ Submonoid.powers (z) := by
    rw [← reduce_orbit]
    exact ⟨_, a.property, rfl⟩
  obtain ⟨n, hn⟩ := hm
  change (z) ^ n = π a.val at hn
  let f := (into (parameter p e A)).comp (((Perfection.stage p 0).app ((U).obj A)).hom)
  change IsUnit (f (π a.val))
  have he : f ((z) ^ n) = (f (z)) ^ n := map_pow f _ _
  rw [← hn, he]
  exact (unit_into (parameter p e A)).pow n

/-- After reduction, any relative Laurent ring is just the localization
away from the single parameter of this term. -/
public theorem reduced_localizes (B : CommRingCat.{u}) (l : A →+* B)
    (hl : letI := l.toAlgebra; IsLocalization (orbit p e A) B) :
    letI := (Ideal.quotientMap (Ideal.span {(p.val : B)}) l
      (Ideal.span_natCast_le_comap (n := p.val))).toAlgebra
    IsLocalization.Away (z) (B ⧸ Ideal.span {(p.val : B)}) := by
  let := l.toAlgebra
  let := (Ideal.quotientMap (Ideal.span {(p.val : B)}) l
    (Ideal.span_natCast_le_comap (n := p.val))).toAlgebra
  change IsLocalization (Submonoid.powers (z)) (B ⧸ Ideal.span {(p.val : B)})
  rw [← reduce_orbit]
  apply IsLocalization.of_surjective (orbit p e A) B π Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (Ideal.span {(p.val : B)})) Ideal.Quotient.mk_surjective rfl
  simp only [Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast, le_refl]

/-- Derived completeness on the reduction of any prism at the specified equation. -/
public theorem reduction_complete [DeltaRing p.val A] (Q : Prism p.val A)
    (he : Q.ideal = Ideal.span {algebraMap T A e}) :
    TauCeti.IsDerivedComplete (Ideal.span {(z)}) (A ⧸ Ideal.span {(p.val : A)}) := by
  let S := A ⧸ Ideal.span {((p : ℕ) : A)}
  have hd : TauCeti.IsDerivedComplete Q.ideal A := Q.isDerivedComplete.of_le le_sup_right
  have hd' : TauCeti.IsDerivedComplete Q.ideal S := by
    let l := LinearMap.toSpanSingleton A A ((p : ℕ) : A)
    have hh : LinearMap.range l = Ideal.span {((p : ℕ) : A)} := LinearMap.range_toSpanSingleton _
    dsimp only [S]
    rw [← hh]
    exact hd.quotient_range hd l
  rw [he] at hd'
  apply TauCeti.isDerivedComplete_span_singleton_iff.mpr
  have h := TauCeti.isDerivedComplete_span_singleton_iff.mp hd'
  convert h using 1
  ext x n
  simp only [TauCeti.telescope_apply, Algebra.smul_def]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
