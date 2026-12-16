module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.WittRigidity
public import TauCeti.RingTheory.Prismatic.Orientation
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.Integral.Untilt

/-! Complete II.3.8.4.1. A pair of compatible maps from a perfect prism
to a perfect characteristic-p ring gives a pair with a common untilt. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
universe u

open TauCeti Perfectoid IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {W : Type u} [CommRing W] [CharP W p] [PerfectRing W p]
    {S T : Type u} [CommRing S] [DeltaRing p S] [CommRing T] [DeltaRing p T]

private theorem factor (D : S) (I : Ideal S) (he : I = Ideal.span {D})
    (a : S →+* WittVector p W) (J : Ideal (WittVector p W)) (ha : a D ∈ J) :
    ∃ g : (S ⧸ I) →+* (WittVector p W ⧸ J),
      ∀ x, g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (a x) := by
  have hi : I ≤ J.comap a := by rw [he, Ideal.span_singleton_le_iff_mem]; exact ha
  exact ⟨Ideal.quotientMap J a hi, fun x ↦ rfl⟩

private theorem coordinate {J : Ideal (WittVector p W)}
    [IsAdicComplete (J.map WittVector.constantCoeff) W]
    [IsIntegralPerfectoid p (WittVector p W ⧸ J)] [Fact (¬ IsUnit (p : WittVector p W ⧸ J))]
    (x : WittVector p W) :
    PreTilt.coeff 0 (J.equivPreTiltQuotient (x.coeff 0)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk J x) := by
  rw [← J.equivPreTiltQuotient_fontaineTheta_map, WittVector.mk_fontaineTheta,
    WittVector.map_coeff]
  rfl

/-- Agreement on a perfect source makes the two Witt lifts agree on
the common equation, so both maps descend to the very same untilt. -/
public theorem common (P : Prism p S) (D : P.Orientation) {I : Ideal S} (hi : P.ideal = I)
    (ht : Function.Bijective (DeltaRing.frobenius p T))
    (hs : Function.Bijective (DeltaRing.frobenius p S))
    (f : T →+* S) (t : T) (hd : f t = D.gen)
    (a b : S →+* W) (h : a.comp f = b.comp f)
    (hu : ¬ IsUnit (a D.gen)) [IsAdicComplete (Ideal.span {a D.gen}) W] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsIntegralPerfectoid p A)
      (_ : Fact (¬ IsUnit (p : A))) (e : W ≃+* PreTilt A p)
      (g k : (S ⧸ I) →+* A),
      (∀ x, g (Ideal.Quotient.mk I (f x)) = k (Ideal.Quotient.mk I (f x))) ∧
      (∀ y, PreTilt.coeff 0 (e (a y)) = Ideal.Quotient.mk _ (g (Ideal.Quotient.mk I y))) ∧
      (∀ y, PreTilt.coeff 0 (e (b y)) = Ideal.Quotient.mk _ (k (Ideal.Quotient.mk I y))) := by
  obtain ⟨i, ha, _⟩ := unique_witt_lift hs a
  obtain ⟨j, hb, _⟩ := unique_witt_lift hs b
  have hf : i.comp f = j.comp f := hom_ext_witt ht.2 fun x ↦
    (ha (f x)).trans ((RingHom.congr_fun h x).trans (hb (f x)).symm)
  let ξ := i D.gen
  let J := Ideal.span {ξ}
  let A := WittVector p W ⧸ J
  have hξ : ξ.IsDistinguished := (DeltaRing.isDistinguished_iff_isDistinguished_wittVector ξ).mp
    (D.isDistinguished.map (delta_of_witt hs.surjective i))
  have h0 : ξ.coeff 0 = a D.gen := ha _
  have hc : IsAdicComplete (Ideal.span {ξ.coeff 0}) W := by rw [h0]; infer_instance
  have hcm : IsAdicComplete (J.map WittVector.constantCoeff) W := by
    rw [show J = Ideal.span {ξ} from rfl, Ideal.map_span, Set.image_singleton,
      WittVector.constantCoeff_apply]
    exact hc
  have hp : IsIntegralPerfectoid p A := hξ.isIntegralPerfectoid_quotient
  have hnt : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun hj ↦ hu <| by
    rw [← h0, ← WittVector.constantCoeff_apply]
    exact (Ideal.span_singleton_eq_top.mp hj).map WittVector.constantCoeff
  have hpu : Fact (¬ IsUnit (p : A)) := ⟨not_isUnit_natCast⟩
  have hh : I = Ideal.span {D.gen} := hi.symm.trans D.ideal_eq
  have hmem : i D.gen ∈ J := Ideal.mem_span_singleton_self _
  obtain ⟨g, hg⟩ := factor _ I hh i J hmem
  obtain ⟨k, hk⟩ := factor _ I hh j J (by
    rw [← hd, ← RingHom.comp_apply, ← hf, RingHom.comp_apply, hd]
    exact hmem)
  refine ⟨A, inferInstance, hp, hpu, J.equivPreTiltQuotient, g, k, ?_, ?_, ?_⟩
  · intro x
    rw [hg, hk, show i (f x) = j (f x) from RingHom.congr_fun hf x]
  · intro y
    rw [hg, ← ha]
    exact coordinate _
  · intro y
    rw [hk, ← hb]
    exact coordinate _


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltPair
