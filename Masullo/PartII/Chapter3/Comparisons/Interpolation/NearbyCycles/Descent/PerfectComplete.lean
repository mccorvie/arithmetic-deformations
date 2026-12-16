module

public import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.AdicCompletion.Pow
import Mathlib.RingTheory.Finiteness.Ideal

/-! Complete II.3.8.4.1. Completion of a perfect δ-ring at a
finitely generated ideal containing the prime preserves perfectness. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    {I : Ideal A}

local notation "Ā" => AdicCompletion I A
local notation "ι" => algebraMap A (AdicCompletion I A)

/-- The extended ideal is an ideal of definition on the completed ring. -/
public theorem complete (fg : I.FG) : IsAdicComplete (I.map ι) Ā :=
  (IsAdicComplete.map_algebraMap_iff I _).mpr (AdicCompletion.isAdicComplete fg)

/-- Any ring endomorphism of the completion that fixes the input is the identity. -/
public theorem end_ext (fg : I.FG) (g : Ā →+* Ā) (h : ∀ a, g (ι a) = ι a) :
    g = RingHom.id Ā := by
  have := complete fg
  have e : g.comp ι = ι := RingHom.ext h
  apply AdicCompletion.ringHom_ext (J := I.map ι) fg
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, e]
  · exact le_rfl
  · exact e

private theorem inverse_continuous (hf : IsPerfect p A) (h : (p : A) ∈ I) :
    I.map ((ι).comp hf.frobeniusEquiv.symm.toRingHom) ≤ (I.map ι).radical := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  let b := hf.frobeniusEquiv.symm a
  have hb : b ^ p ∈ I := by
    have he : b ^ p + p * delta p b = a :=
      (DeltaRing.frobenius_apply b).symm.trans (hf.frobenius_frobeniusEquiv_symm a)
    rw [eq_sub_of_add_eq he]
    exact sub_mem ha (Ideal.mul_mem_right _ _ h)
  exact ⟨p, by
    change ι b ^ p ∈ I.map ι
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hb⟩

private theorem inverse_exists (hf : IsPerfect p A) (fg : I.FG) (h : (p : A) ∈ I) :
    ∃ g : Ā →+* Ā, ∀ a, g (ι a) = ι (hf.frobeniusEquiv.symm a) := by
  let f := (ι).comp hf.frobeniusEquiv.symm.toRingHom
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (inverse_continuous hf h)
    (Ideal.FG.map fg f)
  have := complete fg
  have : IsAdicComplete (I.map ι ⊔ I.map f) Ā := IsAdicComplete.sup_of_pow_le hn
  have he : I.map f ≤ I.map ι ⊔ I.map f := le_sup_right
  exact ⟨AdicCompletion.liftOfComplete f he, AdicCompletion.liftOfComplete_algebraMap f he⟩

/-- Frobenius and its inverse both extend. To extend the inverse we allow
a larger ideal with equivalent powers in the target. -/
public theorem completion_perfect (hf : IsPerfect p A) (fg : I.FG) (h : (p : A) ∈ I) :
    letI := adicCompletion h
    IsPerfect p Ā := by
  let := adicCompletion h
  obtain ⟨g, hg⟩ := inverse_exists hf fg h
  let F := DeltaRing.frobenius p Ā
  have hF (a : A) : F (ι a) = ι (DeltaRing.frobenius p A a) :=
    (DeltaRing.map_frobenius ι (fun x ↦ (delta_adicCompletion_algebraMap h x).symm) a).symm
  have h₁ : g.comp F = RingHom.id Ā := end_ext fg _ fun a ↦ by
    rw [RingHom.comp_apply, hF, hg, hf.frobeniusEquiv_symm_frobenius]
  have h₂ : F.comp g = RingHom.id Ā := end_ext fg _ fun a ↦ by
    rw [RingHom.comp_apply, hg, hF, hf.frobenius_frobeniusEquiv_symm]
  apply isPerfect_iff.mpr
  exact ⟨Function.LeftInverse.injective (f := F) (g := g) (fun a ↦ RingHom.congr_fun h₁ a),
    Function.RightInverse.surjective (f := F) (g := g) (fun a ↦ RingHom.congr_fun h₂ a)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
