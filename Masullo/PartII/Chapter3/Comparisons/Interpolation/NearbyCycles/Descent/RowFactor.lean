module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectEnvelope

/-! Complete II.3.8.4.1. Comparing the unit of reflection with
the explicit completion of the direct limit along Frobenius. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing
universe u

variable {p : ℕ} [Fact p.Prime] {A S : Type u} [CommRing A] [DeltaRing p A]
    [CommRing S] [DeltaRing p S] {d : A} {v : A →+* S}

/-- The universal marked unit factors through the direct limit.
The second factor is itself universal for perfect complete targets. -/
public theorem through_direct (hf : IsPerfect p S) (hv : IsDeltaMap p v)
    (hu : Universal p d v) :
    ∃ w : ColimPerfection p A →+* S, IsDeltaMap p w ∧ w.comp (initial p A) = v ∧
      Universal p (initial p A d) w := by
  obtain ⟨w, ⟨hw, he⟩, _⟩ := colimit_lift hf hv
  refine ⟨w, hw, he, ?_⟩
  intro B _ _ hb f hδ hc
  obtain ⟨g, ⟨hg, hgf⟩, hgu⟩ := hu B hb (f.comp (initial p A)) (hδ.comp initial_delta) hc
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · apply (colimit_lift hb (hδ.comp initial_delta)).unique
    · exact ⟨hg.comp hw, by rw [RingHom.comp_assoc, he, hgf]⟩
    · exact ⟨hδ, rfl⟩
  · intro k hk
    exact hgu k ⟨hk.1, by rw [← he, ← RingHom.comp_assoc, hk.2]⟩

local notation "Ĉ" => AdicCompletion (joint p d) A
local notation "j" => algebraMap A (AdicCompletion (joint p d) A)

/-- The completion map out of a perfect ring is universal even
among δ-maps to perfect rings with no fixed base. -/
private theorem completion_universal :
    letI := adicCompletion (prime_mem p d)
    Universal p d j := by
  let := adicCompletion (prime_mem p d)
  intro B _ _ hb f hf hc
  exact adic_lift (prime_mem p d) (joint_fg p d) hb (prime_mem p (f d)) hf
    (joint_map p d f).le

private theorem under_id (ha : IsPerfect p S) (hv : IsDeltaMap p v)
    (hu : Universal p d v) (hc : IsAdicComplete (joint p (v d)) S)
    {k : S →+* S} (hk : IsDeltaMap p k) (he : k.comp v = v) : k = RingHom.id S :=
  (hu S ha v hv hc).unique ⟨hk, he⟩ ⟨isDeltaMap_id p S, rfl⟩

/-- A universal map out of a perfect δ-ring is the joint completion
of that ring. The isomorphism identifies the original structural maps. -/
public theorem completion_model (ha : IsPerfect p A) (hf : IsPerfect p S)
    (hv : IsDeltaMap p v) (hu : Universal p d v) (hc : IsAdicComplete (joint p (v d)) S) :
    ∃ b : Ĉ ≃+* S, ∀ a, b (j a) = v a := by
  let := adicCompletion (prime_mem p d)
  have hF : IsPerfect p Ĉ :=
    completion_perfect ha (joint_fg p d) (prime_mem p d)
  have hj : IsDeltaMap p j := adic_delta (prime_mem p d)
  have ht : IsAdicComplete (joint p (j d)) Ĉ := by
    rw [← joint_map]
    exact complete (joint_fg _ _)
  obtain ⟨g, ⟨hg, hgv⟩, _⟩ := hu _ hF j hj ht
  obtain ⟨f, ⟨hh, hfj⟩, _⟩ := completion_universal S hf v hv hc
  have h₁ : g.comp f = RingHom.id Ĉ :=
    end_ext (joint_fg _ _) _ (fun a ↦ RingHom.congr_fun
      (show (g.comp f).comp j = j by rw [RingHom.comp_assoc, hfj, hgv]) a)
  have h₂ : f.comp g = RingHom.id S :=
    under_id hf hv hu hc (hh.comp hg) (by rw [RingHom.comp_assoc, hgv, hfj])
  exact ⟨{ f with
      invFun := g
      left_inv := RingHom.congr_fun h₁
      right_inv := RingHom.congr_fun h₂ }, RingHom.congr_fun hfj⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
