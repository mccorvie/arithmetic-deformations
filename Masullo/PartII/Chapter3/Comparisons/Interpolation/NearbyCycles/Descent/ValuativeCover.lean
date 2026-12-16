module

public import TauCeti.RingTheory.RingHom.VCover
public import StacksFrontier.RingTheory.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Valuation.AbsolutelyIntegrallyClosed
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Auxiliary algebra for Complete II.3.8.4.1, p. 211. Each valuation test factors
through a valuation subring of the fraction field of a prime quotient. This gives
a family of tests in the universe of the base ring. -/

public section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeCover

open scoped QuotientGroup

universe u

section

private theorem factor {R V K : Type u} [CommRing R] [CommRing V] [IsDomain V]
    [ValuationRing V] [Field K] (φ : R →+* V) (g : R →+* K) (j : K →+* FractionRing V)
    (hj : ∀ r, j (g r) = algebraMap V (FractionRing V) (φ r)) :
    ∃ (W : ValuationSubring K) (f : R →+* W) (h : W →+* V), h.comp f = φ := by
  let v := ValuationRing.valuation V (FractionRing V)
  let W := v.valuationSubring.comap j
  have hW : ∀ r, g r ∈ W := by
    intro r
    change j (g r) ∈ v.integer
    rw [hj]
    exact (ValuationRing.mem_integer_iff _ _ _).mpr ⟨_, rfl⟩
  let e := ValuationRing.equivInteger V (FractionRing V)
  let h : W →+* v.integer := j.restrict W v.integer (fun _ hx => hx)
  refine ⟨W, g.codRestrict W hW, e.symm.toRingHom.comp h, ?_⟩
  ext r
  exact e.symm_apply_eq.mpr (Subtype.ext (hj r))

private theorem factor_prime {R V : Type u} [CommRing R] [CommRing V] [IsDomain V]
    [ValuationRing V] (φ : R →+* V) :
    ∃ (p : PrimeSpectrum R) (W : ValuationSubring (FractionRing (R ⧸ p.asIdeal)))
      (f : R →+* W) (h : W →+* V), h.comp f = φ := by
  let p : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have : p.asIdeal.IsPrime := p.isPrime
  let D := R ⧸ p.asIdeal
  have : IsDomain (R ⧸ p.asIdeal) := Ideal.Quotient.isDomain _
  have hi : Function.Injective ((algebraMap V (FractionRing V)).comp φ.kerLift) :=
    (IsFractionRing.injective V _).comp φ.kerLift_injective
  refine ⟨p, factor φ ((algebraMap D (FractionRing D)).comp (Ideal.Quotient.mk p.asIdeal))
    (IsFractionRing.lift (K := FractionRing D) hi) ?_⟩
  intro r
  exact IsFractionRing.lift_algebraMap hi (Ideal.Quotient.mk p.asIdeal r)

private theorem extend (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (_ : IsAbsolutelyIntegrallyClosed A) (e : V →+* A), e.IsVCover := by
  obtain ⟨A, _, _, _, _, e, he, _⟩ :=
    TauCeti.exists_injective_isLocalHom_isAbsolutelyIntegrallyClosed V
  exact ⟨A, inferInstance, inferInstance, inferInstance,
    (isAbsolutelyIntegrallyClosed_iff_isAlgClosed_fractionRing A (FractionRing A)).mpr
      (TauCeti.IsAbsolutelyIntegrallyClosed.isAlgClosed (A := A) _),
    e, RingHom.IsVCover.of_injective_of_isLocalHom he⟩

end

/-- Every commutative ring admits a v-cover by a product of absolutely integrally
closed valuation domains, all in the universe of the original ring. -/
theorem exists_cover (R : Type u) [CommRing R] :
    ∃ (ι : Type u) (A : ι → Type u) (_ : ∀ i, CommRing (A i)) (_ : ∀ i, IsDomain (A i))
      (_ : ∀ i, ValuationRing (A i)) (_ : ∀ i, IsAbsolutelyIntegrallyClosed (A i))
      (f : R →+* ∀ i, A i), f.IsVCover := by
  -- Including the map in the index avoids choosing a presentation for each test.
  let ι := Σ p : PrimeSpectrum R, Σ W : ValuationSubring (FractionRing (R ⧸ p.asIdeal)), R →+* W
  choose A c d v a e he using fun i : ι => extend i.2.1
  let f : R →+* ∀ i, A i := RingHom.pi fun i => (e i).comp i.2.2
  refine ⟨ι, A, c, d, v, a, f, ?_⟩
  apply (RingHom.isVCover_iff f).mpr
  intro V _ _ _ φ
  obtain ⟨p, W, g, h, hg⟩ := factor_prime φ
  -- Lift through this single coordinate, then precompose with evaluation.
  let i : ι := ⟨p, W, g⟩
  obtain ⟨B, cB, dB, vB, j, k, hj, hj', hk⟩ := (RingHom.isVCover_iff _).mp (he i) V h
  refine ⟨B, cB, dB, vB, j, k.comp (Pi.evalRingHom A i), hj, hj', ?_⟩
  show (k.comp (e i)).comp g = j.comp φ
  rw [hk, RingHom.comp_assoc, hg]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeCover
