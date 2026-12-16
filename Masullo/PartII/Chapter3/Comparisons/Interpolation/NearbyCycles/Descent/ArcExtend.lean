module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcUntilt
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoarsen
public import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime

/-! Complete II.3.8.4.1. A valuation at the equation gives a mixed
characteristic test. It also extends across a p-adic arc cover after coarsening. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
universe u

open TauCeti Perfectoid
variable {p : ℕ} [hp : Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [CharP V p] {T : Type u} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)

/-- Embed the input test into a complete perfect valuation ring to untilt it.
We only require preservation of the parameter at this stage. -/
public theorem realize (hf : Function.Bijective (DeltaRing.frobenius p T))
    (ρ : T →+* V) (hn : ρ D.gen ≠ 0) (hu : ¬ IsUnit (ρ D.gen)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (_ : IsAdicComplete (Ideal.span {(p : A)}) A) (_ : Fact (¬ IsUnit (p : A)))
      (g : (T ⧸ P.ideal) →+* A) (j : V →+* PreTilt A p),
      (p : A) ≠ 0 ∧ Associated (j (ρ D.gen)).untilt (p : A) ∧
      ∀ x, PreTilt.coeff 0 (j (ρ x)) = Ideal.Quotient.mk _ (g (Ideal.Quotient.mk P.ideal x)) := by
  obtain ⟨W, _, _, _, _, i, hc, hi, hl⟩ :=
    exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn) hu
  have hW : CharP W p := (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast i, CharP.cast_eq_zero, map_zero]
  have hperf : PerfectRing W p := .ofSurjective W p fun x ↦
    IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq x hp.out.pos
  have hc' : IsAdicComplete (Ideal.span {(i.comp ρ) D.gen}) W := hc
  obtain ⟨A, c, d, v, hA, ha, hb, g, e, hn', he, hs⟩ :=
    transport_valuation P D hf (i.comp ρ) hi (fun h ↦ hu (isUnit_of_map_unit i _ h))
  refine ⟨A, c, d, v, inferInstance, ha, g, e.toRingHom.comp i, hn', he, fun x ↦ ?_⟩
  change PreTilt.coeff 0 (e ((i.comp ρ) x)) = _
  rw [← hs x, PreTilt.coeff_map, PrismTilt.coeff_equiv, ModP.map_mk]

variable {B C A : Type u} [CommRing B] [CommRing C] [CommRing A] [IsDomain A]
    [ValuationRing A] [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- An arc cover lifts even from a separated higher-rank valuation,
provided we allow coarsening and only track nonvanishing and noninvertibility
of p. The resulting ring is complete, so it can be tilted. -/
public theorem extend (f : B →+* C) (hf : IsArcAt p f) (g : B →+* A)
    (hn : (p : A) ≠ 0) (hu : ¬ IsUnit (p : A)) :
    ∃ (K : Type u) (_ : CommRing K) (_ : IsDomain K) (_ : ValuationRing K)
      (_ : IsAdicComplete (Ideal.span {(p : K)}) K) (_ : Fact (¬ IsUnit (p : K)))
      (k : A →+* K) (l : C →+* K), (p : K) ≠ 0 ∧ l.comp f = k.comp g := by
  obtain ⟨W, _, _, _, _, j, _, hj, hju⟩ := coarsen (p : A) hn hu
  rw [map_natCast] at hj hju
  obtain ⟨U, _, _, _, _, a, b, hi, hl, he⟩ := hf W hj hju (j.comp g)
  have hn' : (p : U) ≠ 0 := by rw [← map_natCast a, map_ne_zero_iff a hi]; exact hj
  have hu' : ¬ IsUnit (p : U) := by
    rw [← map_natCast a]
    exact fun h ↦ hju (isUnit_of_map_unit a _ h)
  obtain ⟨K, c, d, v, _, i, hc, hne, hli⟩ :=
    exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn') hu'
  have hnu : ¬ IsUnit (i (p : U)) := fun h ↦ hu' (isUnit_of_map_unit i _ h)
  rw [map_natCast] at hc hne hnu
  refine ⟨K, c, d, v, hc, ⟨hnu⟩, i.comp (a.comp j), i.comp b, hne, ?_⟩
  rw [RingHom.comp_assoc, he, RingHom.comp_assoc, RingHom.comp_assoc]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
