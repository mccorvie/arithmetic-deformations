module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltMarkedExact

/-! Complete II.3.8.4.1. The Witt presentation of a perfect,
p-adically complete delta ring. Maps will subsequently be lifted out
of any perfect source. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {A S : Type u} [CommRing A] [CommRing S]
    [DeltaRing p A] [DeltaRing p S] [IsAdicComplete (Ideal.span {(p : A)}) A]

local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : A)})
local notation "W" => WittVector p (ModP A p)

/-- The unique Witt lift of reduction is an isomorphism. Surjectivity
uses completeness and injectivity uses regularity of p in the target. -/
public theorem witt_model [CharP (ModP A p) p]
    (h : Function.Bijective (DeltaRing.frobenius p A)) :
    ∃ e : A ≃+* W, ∀ x, (e x).coeff 0 = π x := by
  let := PrismTilt.perfect h
  obtain ⟨f, hf, _⟩ := unique_witt_lift h π
  have hin : Function.Injective f := by
    refine inj_of_mod (q := p) f WittVector.isRegular_natCast ?_
    intro x hx
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← hf, hx]
    exact WittVector.zero_coeff p _ 0
  have hsur : Function.Surjective f := by
    apply surj_of_mod (q := p)
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (y.coeff 0)
    refine ⟨x, ?_⟩
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker,
      map_sub, sub_eq_zero, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, hf, hx]
  exact ⟨RingEquiv.ofBijective f ⟨hin, hsur⟩, hf⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
