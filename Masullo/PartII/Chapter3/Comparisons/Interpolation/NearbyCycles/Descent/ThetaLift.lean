module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.WittRigidity
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.PrismTilt

/-! Complete II.3.8.4.1. Unique lifting along Fontaine's θ for
perfect δ-rings. The given ring map need not respect any δ-structure. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
  {A : Type*} [CommRing A] [hn : Fact (¬ IsUnit (p : A))]

private def reduce {B : Type*} [CommRing B] [CharP B p] (g : T →+* B) :
    ModP T p →+* B :=
  Ideal.Quotient.lift _ g (show Ideal.span {(p : T)} ≤ RingHom.ker g from by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero])

/-- A map into A gives a unique map into its pretilt with prescribed
zeroth coordinate if the source has bijective Frobenius. -/
public theorem unique_pretilt_lift (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : T →+* A) : ∃! r : T →+* PreTilt A p, ∀ x, PreTilt.coeff 0 (r x) =
      Ideal.Quotient.mk _ (g x) := by
  have : Fact (¬ IsUnit (p : T)) :=
    ⟨fun h ↦ hn.out (by simpa only [map_natCast] using h.map g)⟩
  have := PrismTilt.perfect hf
  let d := reduce (p := p) ((Ideal.Quotient.mk (Ideal.span {(p : A)})).comp g)
  let v := Perfection.lift p (ModP T p) (ModP A p)
  let r : T →+* PreTilt A p := (v d).comp (Ideal.Quotient.mk _)
  refine ⟨r, fun x ↦ rfl, fun s hs ↦ ?_⟩
  have h : reduce (p := p) s = v d := by
    apply v.symm.injective
    rw [Equiv.symm_apply_apply]
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hs x
  exact RingHom.ext fun x ↦ RingHom.congr_fun h (Ideal.Quotient.mk _ x)

variable [IsAdicComplete (Ideal.span {(p : A)}) A]

/-- A map to a p-complete ring from a perfect δ-ring lifts uniquely
through Fontaine's θ. No completeness of the source is required. -/
public theorem unique_theta_lift (hf : Function.Bijective (DeltaRing.frobenius p T))
    (g : T →+* A) : ∃! f : T →+* WittVector p (PreTilt A p),
      (WittVector.fontaineTheta A p).comp f = g := by
  obtain ⟨r, hr, hur⟩ := unique_pretilt_lift hf g
  obtain ⟨f, he, huf⟩ := unique_witt_lift hf r
  refine ⟨f, hom_ext_mod_p hf.2 fun x ↦ ?_, fun s hs ↦ huf s ?_⟩
  · rw [RingHom.comp_apply, WittVector.mk_fontaineTheta, he, hr]
  · have h : WittVector.constantCoeff.comp s = r := by
      apply hur
      intro x
      rw [← hs, RingHom.comp_apply, RingHom.comp_apply, WittVector.mk_fontaineTheta]
      rfl
    exact RingHom.congr_fun h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
