module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPowerTest
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Pow
import Mathlib.RingTheory.Finiteness.Ideal

/-! Complete II.3.8.4.1. Frobenius powers on the termwise ring completion. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u


variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {I : Ideal A}

local notation "Ā" => AdicCompletion I A
local notation "ι" => algebraMap A (AdicCompletion I A)

private theorem extend_root (fg : I.FG) {n : ℕ} (e : A ≃+* A) (he : ∀ a, e a = a ^ n) :
    ∃ g : Ā →+* Ā, ∀ a, g (ι a) = ι (e.symm a) := by
  let f := (ι).comp e.symm.toRingHom
  have h : I.map f ≤ (I.map ι).radical := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    refine ⟨n, ?_⟩
    change ι (e.symm a) ^ n ∈ I.map ι
    rw [← map_pow, ← he, RingEquiv.apply_symm_apply]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (Ideal.FG.map fg f)
  have := Reflection.complete fg
  have : IsAdicComplete (I.map ι ⊔ I.map f) Ā := IsAdicComplete.sup_of_pow_le hm
  have le : I.map f ≤ I.map ι ⊔ I.map f := le_sup_right
  exact ⟨AdicCompletion.liftOfComplete f le, AdicCompletion.liftOfComplete_algebraMap f le⟩

/-- Completing a perfect algebra in characteristic p preserves
perfectness, even if the algebra has torsion for the ideal. -/
public theorem Powers.complete (h : Powers p A) (hz : (p : A) = 0) (fg : I.FG) :
    Powers p (AdicCompletion I A) := by
  intro k
  rcases subsingleton_or_nontrivial Ā with ht | ht
  · exact ⟨RingEquiv.refl _, fun _ ↦ Subsingleton.elim _ _⟩
  have : CharP Ā p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast ι, hz, map_zero])
  obtain ⟨e, he⟩ := h k
  obtain ⟨g, hg⟩ := extend_root fg e he
  let F := iterateFrobenius Ā p k
  have hF (a : A) : F (ι a) = ι (e a) := by
    rw [he, map_pow]
    exact iterateFrobenius_def ..
  have h₁ : g.comp F = RingHom.id Ā := Reflection.end_ext fg _ fun a ↦ by
    rw [RingHom.comp_apply, hF, hg, RingEquiv.symm_apply_apply]
  have h₂ : F.comp g = RingHom.id Ā := Reflection.end_ext fg _ fun a ↦ by
    rw [RingHom.comp_apply, hg, hF, RingEquiv.apply_symm_apply]
  have hb : Function.Bijective F := ⟨Function.LeftInverse.injective (g := g)
    (fun a ↦ RingHom.congr_fun h₁ a), Function.RightInverse.surjective (g := g)
    (fun a ↦ RingHom.congr_fun h₂ a)⟩
  exact ⟨RingEquiv.ofBijective F hb, fun _ ↦ iterateFrobenius_def ..⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
