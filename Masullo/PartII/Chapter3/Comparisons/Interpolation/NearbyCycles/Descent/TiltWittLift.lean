module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltWittModel
import TauCeti.RingTheory.AdicCompletion.Basic

/-! Complete II.3.8.4.1. Lifting maps to a perfect prism from
its characteristic-p reduction, including the trivial target. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open TauCeti

variable {p : ℕ} [hp : Fact p.Prime] {A S : Type u} [CommRing A] [CommRing S]
    [DeltaRing p A] [DeltaRing p S] [IsAdicComplete (Ideal.span {(p : A)}) A]

local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : A)})
local notation "W" => WittVector p (ModP A p)

private theorem nontrivial_reduction [Nontrivial A] : Nontrivial (ModP A p) := by
  have h := (inferInstance : IsHausdorff (Ideal.span {(p : A)}) A).not_isUnit_of_span_singleton
  exact Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp h)

/-- Any map from a perfect delta ring to the reduction of a p-complete
perfect delta ring lifts uniquely before reduction. -/
public theorem unique_mod_lift (ha : Function.Bijective (DeltaRing.frobenius p A))
    (hs : Function.Bijective (DeltaRing.frobenius p S))
    (u : S →+* ModP A p) : ∃! f : S →+* A, (π).comp f = u := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · rcases subsingleton_or_nontrivial A with h | h
    · let f : S →+* A :=
        { toFun := fun _ ↦ 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ ↦ Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
      have := (π).codomain_trivial
      exact ⟨f, RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
    have := nontrivial_reduction (A := A) (p := p)
    let : CharP (ModP A p) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast π]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    let := PrismTilt.perfect ha
    obtain ⟨e, he⟩ := witt_model ha
    obtain ⟨g, hg, _⟩ := unique_witt_lift hs u
    refine ⟨e.symm.toRingHom.comp g, RingHom.ext fun x ↦ ?_⟩
    change π (e.symm (g x)) = u x
    rw [← he, RingEquiv.apply_symm_apply, hg]
  · intro f g hf hg
    exact hom_ext_mod_p hs.2 (RingHom.congr_fun (hf.trans hg.symm))

/-- A ring map between such perfect rings commutes with delta. -/
public theorem delta_of_perfect (ha : Function.Bijective (DeltaRing.frobenius p A))
    (hs : Function.Bijective (DeltaRing.frobenius p S)) (f : S →+* A) :
    DeltaRing.IsDeltaMap p f := by
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have := nontrivial_reduction (A := A) (p := p)
  let : CharP (ModP A p) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let := PrismTilt.perfect ha
  obtain ⟨e, _⟩ := witt_model ha
  have h₁ := delta_of_witt ha.2 e.toRingHom
  have h₂ := delta_of_witt hs.2 (e.toRingHom.comp f)
  exact ⟨fun s ↦ e.injective ((h₂.map_delta s).trans (h₁.map_delta (f s)).symm)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
