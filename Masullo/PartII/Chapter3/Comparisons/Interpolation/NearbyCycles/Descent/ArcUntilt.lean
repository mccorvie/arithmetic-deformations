module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ThetaLift
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.Perfectoid.Integral.ValuationRing
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-! Complete II.3.8.4.1, p. 211. Untilting a rank-one valuation test on
a perfect prism, with control of the prism equation and the residue map. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
open TauCeti TauCeti.Perfectoid TauCeti.Perfectoid.IsIntegralPerfectoid

universe u

variable {p : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Ring.KrullDimLE 1 V]

section

-- Every nonunit of a rank-one valuation domain belongs to the radical
-- of each nonzero principal ideal.
private theorem cofinal {a b : V} (ha : a ≠ 0) (hb : ¬ IsUnit b) :
    ∃ n : ℕ, a ∣ b ^ n := by
  by_cases hu : IsUnit a
  · exact ⟨0, hu.dvd⟩
  let I := (Ideal.span {a}).radical
  have hI : I.IsPrime := Ideal.IsRadical.isPrime_of_ne_top (Ideal.radical_isRadical _) <| by
    rw [Ne, Ideal.radical_eq_top, Ideal.span_singleton_eq_top]
    exact hu
  have hn : I ≠ ⊥ := fun h => ha <| Ideal.mem_bot.mp <| h ▸
    (show a ∈ I from Ideal.le_radical (Ideal.mem_span_singleton_self _))
  have he := IsLocalRing.eq_maximalIdeal (I.isMaximal_of_isPrime_of_ne_bot hn)
  have hm : b ∈ I := he.symm ▸ (IsLocalRing.mem_maximalIdeal b).mpr hb
  obtain ⟨n, h⟩ := hm
  exact ⟨n, Ideal.mem_span_singleton.mp h⟩

variable {A : Type u} [CommRing A] [IsIntegralPerfectoid p A] [Fact (¬ IsUnit (p : A))]

omit [Ring.KrullDimLE 1 V] in
private theorem valuation (e : V ≃+* PreTilt A p) :
    ∃ _ : IsDomain (PreTilt A p), ValuationRing (PreTilt A p) := by
  have hd := Function.Injective.isDomain e.symm e.symm.injective
  refine ⟨hd, ValuationRing.iff_dvd_total.mpr ⟨fun x y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  exact (ValuationRing.dvd_total a b).imp (map_dvd e) (map_dvd e)

private theorem rank_one [IsDomain A] [ValuationRing A] (e : V ≃+* PreTilt A p) :
    Ring.KrullDimLE 1 A := by
  obtain ⟨_, _⟩ := valuation e
  refine Ring.KrullDimLE.mk₁' fun I hn hi => ?_
  obtain ⟨x, hx, hx0⟩ := I.ne_bot_iff.mp hn
  obtain ⟨a, ha⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p) x
  obtain ⟨a, rfl⟩ := e.surjective a
  have ha0 : a ≠ 0 := fun h => hx0 (ha.eq_zero_iff.mpr (by rw [h, map_zero, PreTilt.untilt_zero]))
  suffices I = IsLocalRing.maximalIdeal A from this.symm ▸ IsLocalRing.maximalIdeal.isMaximal A
  refine le_antisymm (IsLocalRing.le_maximalIdeal hi.ne_top) fun y hy => ?_
  obtain ⟨b, hb⟩ := exists_associated_untilt_of_preValuationRing_preTilt (p := p) y
  obtain ⟨b, rfl⟩ := e.surjective b
  have hu : ¬IsUnit b := fun h => ((IsLocalRing.mem_maximalIdeal _).mp hy)
    (hb.isUnit_iff.mpr ((h.map e).map PreTilt.untilt))
  obtain ⟨n, h⟩ := cofinal ha0 hu
  have hd := map_dvd PreTilt.untilt (map_dvd e h)
  rw [map_pow, map_pow] at hd
  exact I.mem_of_dvd hb.symm.dvd (hi.mem_of_pow_mem n (I.mem_of_dvd (ha.dvd.trans hd) hx))

end

variable [CharP V p] [PerfectRing V p]

section
variable {ξ : WittVector p V}
local notation "J" => Ideal.span (singleton ξ)
local notation "A" => WittVector p V ⧸ J

-- Under the canonical identification of the tilt the distinguished
-- element still generates the kernel of Fontaine's homomorphism.
omit [Ring.KrullDimLE 1 V] in
private theorem parameter [IsAdicComplete ((J).map WittVector.constantCoeff) V]
    [IsIntegralPerfectoid p (A)] [Fact (¬ IsUnit (p : A))] :
    Associated (((J).equivPreTiltQuotient (ξ.coeff 0)).untilt) (p : A) := by
  have hk := (J).ker_fontaineTheta_quotient_eq_map
  rw [Ideal.map_span, Set.image_singleton] at hk
  have h := associated_untilt_coeff_zero hk
  rw [WittVector.map_coeff] at h
  exact h

omit [Ring.KrullDimLE 1 V] in
private theorem coordinate [IsAdicComplete ((J).map WittVector.constantCoeff) V]
    [IsIntegralPerfectoid p (A)] [Fact (¬ IsUnit (p : A))] (w : WittVector p V) :
    PreTilt.coeff 0 ((J).equivPreTiltQuotient (w.coeff 0)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk (J) w) := by
  rw [← (J).equivPreTiltQuotient_fontaineTheta_map, WittVector.mk_fontaineTheta,
    WittVector.map_coeff]
  rfl

end

variable {T : Type u} [CommRing T] [DeltaRing p T] (P : Prism p T) (D : P.Orientation)

local notation "B" => T ⧸ P.ideal
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})
local notation "q" => Ideal.Quotient.mk P.ideal

section
variable {A : Type u} [CommRing A] [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : T ⧸ P.ideal))]

omit [Ring.KrullDimLE 1 V] in
private theorem commute (hf : Function.Bijective (DeltaRing.frobenius p T))
    (ρ : T →+* V) (g : (B) →+* A) (e : V ≃+* PreTilt A p)
    (h : ∀ x, PreTilt.coeff 0 (e (ρ x)) = Ideal.Quotient.mk _ (g (q x))) (x : T) :
    PreTilt.map p g (PrismTilt.equiv P D hf (π x)) = e (ρ x) := by
  have he : (PreTilt.map p g).comp ((PrismTilt.equiv P D hf).toRingHom.comp (π)) =
      e.toRingHom.comp ρ := by
    refine (unique_pretilt_lift hf (g.comp (q))).unique ?_ h
    intro y
    change PreTilt.coeff 0 (PreTilt.map p g (PrismTilt.equiv P D hf (π y))) = _
    rw [PreTilt.coeff_map, PrismTilt.coeff_equiv, ModP.map_mk]
    rfl
  exact RingHom.congr_fun he x

end

omit [Ring.KrullDimLE 1 V] in
/-- Untilting with no rank restriction on the input valuation. This form
also applies after extending the test to a complete valuation ring. -/
public theorem transport_valuation (hf : Function.Bijective (DeltaRing.frobenius p T))
    (ρ : T →+* V) (hn : ρ D.gen ≠ 0) (hu : ¬ IsUnit (ρ D.gen))
    [IsAdicComplete (Ideal.span {ρ D.gen}) V] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (_ : IsIntegralPerfectoid p A)
      (_ : Fact (¬ IsUnit (p : A))) (_ : Fact (¬ IsUnit (p : B)))
      (g : (B) →+* A) (e : V ≃+* PreTilt A p),
      (p : A) ≠ 0 ∧ Associated (e (ρ D.gen)).untilt (p : A) ∧
      ∀ x, PreTilt.map p g (PrismTilt.equiv P D hf (π x)) = e (ρ x) := by
  obtain ⟨f, hρ, _⟩ := unique_witt_lift hf ρ
  let ξ := f D.gen
  let J := Ideal.span {ξ}
  let A := WittVector p V ⧸ J
  have hξ : ξ.IsDistinguished := (DeltaRing.isDistinguished_iff_isDistinguished_wittVector ξ).mp
    (D.isDistinguished.map (delta_of_witt hf.surjective f))
  have h0 : ξ.coeff 0 = ρ D.gen := hρ _
  have hc : IsAdicComplete (Ideal.span {ξ.coeff 0}) V := by rw [h0]; infer_instance
  have hcm : IsAdicComplete (J.map WittVector.constantCoeff) V := by
    rw [show J = Ideal.span {ξ} from rfl, Ideal.map_span, Set.image_singleton,
      WittVector.constantCoeff_apply]
    exact hc
  have hp : IsIntegralPerfectoid p A := hξ.isIntegralPerfectoid_quotient
  have hnt : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun h => hu <| by
    rw [← h0, ← WittVector.constantCoeff_apply]
    exact (Ideal.span_singleton_eq_top.mp h).map WittVector.constantCoeff
  have hpu : Fact (¬ IsUnit (p : A)) := ⟨not_isUnit_natCast⟩
  let e : V ≃+* PreTilt A p := J.equivPreTiltQuotient
  have hh : Associated (e (ρ D.gen)).untilt (p : A) := by
    rw [← h0]
    exact parameter
  obtain ⟨hd, hv⟩ := valuation e
  obtain ⟨ha, hva⟩ := (valuationRing_iff_preTilt p A).mpr ⟨hd, hv⟩
  have hm : P.ideal ≤ RingHom.ker ((Ideal.Quotient.mk J).comp f) := by
    rw [D.ideal_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let g := Ideal.Quotient.lift P.ideal ((Ideal.Quotient.mk J).comp f) hm
  have hbu : Fact (¬ IsUnit (p : B)) := ⟨fun h => hpu.out <| by
    simpa only [map_natCast] using h.map g⟩
  refine ⟨A, inferInstance, ha, hva, hp, hpu, hbu, g, e, ?_, hh, ?_⟩
  · intro h
    exact hn ((map_eq_zero_iff e e.injective).mp (untilt_eq_zero_iff.mp (hh.eq_zero_iff.mpr h)))
  · apply commute P D hf ρ g e
    intro x
    rw [← hρ]
    exact coordinate (ξ := ξ) (f x)

/-- A complete rank-one valuation test of a perfect prism at its equation
untilts to a complete integral perfectoid valuation test at p. The induced
map from the residue ring recovers the given test on tilting, and the
sharp of the equation is associated to p. -/
public theorem transport (hf : Function.Bijective (DeltaRing.frobenius p T))
    (ρ : T →+* V) (hn : ρ D.gen ≠ 0) (hu : ¬ IsUnit (ρ D.gen))
    [IsAdicComplete (Ideal.span {ρ D.gen}) V] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (_ : Ring.KrullDimLE 1 A) (_ : IsIntegralPerfectoid p A)
      (_ : Fact (¬ IsUnit (p : A))) (_ : Fact (¬ IsUnit (p : B)))
      (g : (B) →+* A) (e : V ≃+* PreTilt A p),
      (p : A) ≠ 0 ∧ Associated (e (ρ D.gen)).untilt (p : A) ∧
      ∀ x, PreTilt.map p g (PrismTilt.equiv P D hf (π x)) = e (ρ x) := by
  obtain ⟨A, i, hd, hv, hp, hu', hb, g, e, h, ha, hc⟩ :=
    transport_valuation P D hf ρ hn hu
  exact ⟨A, i, hd, hv, rank_one e, hp, hu', hb, g, e, h, ha, hc⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
