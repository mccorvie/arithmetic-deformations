module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcExtend
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ThetaLift
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ClosedPoint
import TauCeti.RingTheory.Valuation.Extension

/-! Complete II.3.8.4.1. Tilting a compatible square of residue maps
back to the original valuation test. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
universe u

open TauCeti Perfectoid

variable {p : ℕ} [Fact p.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p T] [DeltaRing p S]
    {V A K : Type u} [CommRing V] [CommRing A] [CommRing K]
    [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : K))]

private theorem coordinate_map (ht : Function.Bijective (DeltaRing.frobenius p T))
    (hs : Function.Bijective (DeltaRing.frobenius p S))
    (f : T →+* S) (g : T →+* A) (l : S →+* K) (k : A →+* K)
    (he : l.comp f = k.comp g) (ρ : T →+* V) (j : V →+* PreTilt A p)
    (hj : ∀ x, PreTilt.coeff 0 (j (ρ x)) = Ideal.Quotient.mk _ (g x)) :
    ∃ ψ : S →+* PreTilt K p, ψ.comp f = ((PreTilt.map p k).comp j).comp ρ := by
  obtain ⟨ψ, hψ, _⟩ := unique_pretilt_lift hs l
  refine ⟨ψ, (unique_pretilt_lift ht (k.comp g)).unique ?_ ?_⟩
  · intro x
    rw [RingHom.comp_apply, hψ, ← he, RingHom.comp_apply]
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, PreTilt.coeff_map, hj, ModP.map_mk]
    rfl

variable [IsAdicComplete (Ideal.span {(p : A)}) A] [IsAdicComplete (Ideal.span {(p : K)}) K]

private theorem parameter_map (k : A →+* K) (x : PreTilt A p) (hx : Associated x.untilt (p : A))
    (hne : (p : K) ≠ 0) :
    PreTilt.map p k x ≠ 0 ∧ ¬ IsUnit (PreTilt.map p k x) := by
  have h : Associated (PreTilt.map p k x).untilt (p : K) := by
    rw [PreTilt.untilt_natural, ← map_natCast k]
    exact hx.map k
  constructor
  · intro hz
    apply hne
    exact h.eq_zero_iff.mp (by rw [hz, PreTilt.untilt_zero])
  · intro hu
    exact Fact.out (p := ¬ IsUnit (p : K)) (h.isUnit_iff.mp (hu.map PreTilt.untilt))

variable [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V] [IsDomain K] [ValuationRing K]

private theorem local_at {W : Type u} [CommRing W] [IsDomain W] [ValuationRing W]
    (j : V →+* W) (t : V) (hn : t ≠ 0) (hu : ¬IsUnit (j t)) : IsLocalHom j := by
  let I := (IsLocalRing.maximalIdeal W).comap j
  have hi : I.IsPrime := Ideal.comap_isPrime _ _
  have hI : I ≠ ⊥ := fun h ↦ hn <| Ideal.mem_bot.mp <| h ▸
    (show t ∈ I from (IsLocalRing.mem_maximalIdeal _).mpr hu)
  have he := IsLocalRing.eq_maximalIdeal (hi.isMaximal_of_ne_bot hI)
  exact ⟨fun x hx ↦ by_contra fun h ↦ (IsLocalRing.mem_maximalIdeal _).mp
    (show x ∈ I from he.symm ▸ (IsLocalRing.mem_maximalIdeal _).mpr h) hx⟩

variable [CharP V p] (P : Prism p T) (D : P.Orientation) {C : Type u} [CommRing C]

/-- Every rank-one characteristic-p test at the equation lifts across a
map of perfect prisms whose map on residues is a p-adic arc cover. -/
public theorem lift (ht : Function.Bijective (DeltaRing.frobenius p T))
    (hs : Function.Bijective (DeltaRing.frobenius p S))
    (f : T →+* S) (q : S →+* C) (g : (T ⧸ P.ideal) →+* C)
    (he : q.comp f = g.comp (Ideal.Quotient.mk P.ideal)) (hg : IsArcAt p g)
    (ρ : T →+* V) (hn : ρ D.gen ≠ 0) (hu : ¬ IsUnit (ρ D.gen)) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : Ring.KrullDimLE 1 W) (j : V →+* W) (ψ : S →+* W),
      Function.Injective j ∧ IsLocalHom j ∧ ψ.comp f = j.comp ρ := by
  obtain ⟨A, _, _, _, _, ha, b, a, hp, hd, hc⟩ := realize P D ht ρ hn hu
  obtain ⟨K, _, _, _, _, _, k, l, hne, hkl⟩ := extend g hg b hp ha.out
  have hq : (l.comp q).comp f = k.comp (b.comp (Ideal.Quotient.mk P.ideal)) := by
    rw [RingHom.comp_assoc, he, ← RingHom.comp_assoc, hkl, RingHom.comp_assoc]
  obtain ⟨ψ, hψ⟩ := coordinate_map ht hs f _ _ k hq ρ a hc
  let j := (PreTilt.map p k).comp a
  obtain ⟨hj, hju⟩ := parameter_map k _ hd hne
  have hi := injective_at_parameter j _ hu hj
  have hl := local_at j _ hn hju
  obtain ⟨W, c, d, v, r, i, hinj, hloc⟩ := j.exists_krullDimLE_one_injective_isLocalHom_comp hi
  refine ⟨W, c, d, v, r, i.comp j, i.comp ψ, hinj, hloc, ?_⟩
  rw [RingHom.comp_assoc, hψ, RingHom.comp_assoc]
  rfl


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcUntilt
