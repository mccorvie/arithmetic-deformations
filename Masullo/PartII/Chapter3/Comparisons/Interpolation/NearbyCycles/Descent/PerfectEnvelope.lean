module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectExtension
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.PerfectDirect

/-! Complete II.3.8.4.1. The completed direct perfection of an oriented
δ-ring. This step does not require a boundedness assumption on the input. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing
universe u

variable {p : ℕ} [Fact p.Prime] {A C S : Type u} [CommRing A] [DeltaRing p A]
    [CommRing C] [DeltaRing p C] [CommRing S] [DeltaRing p S]

/-- The ideal for the joint completion. -/
@[expose] public def joint (p : ℕ) (d : A) : Ideal A :=
  Ideal.span {(p : A)} ⊔ Ideal.span {d}

public theorem joint_map (p : ℕ) (d : A) (f : A →+* S) :
    (joint p d).map f = joint p (f d) := by
  rw [joint, joint, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, map_natCast]

public theorem prime_mem (p : ℕ) (d : A) : (p : A) ∈ joint p d :=
  Ideal.mem_sup_left (Ideal.subset_span rfl)

public theorem joint_fg (p : ℕ) (d : A) : (joint p d).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)

/-- Factorization through the completed perfection on every perfect,
jointly complete δ-ring in the same universe. -/
@[expose] public def Universal (p : ℕ) [Fact p.Prime] [DeltaRing p A] [DeltaRing p S]
    (d : A) (v : A →+* S) : Prop :=
  ∀ (B : Type u) [CommRing B] [DeltaRing p B], IsPerfect p B →
    ∀ f : A →+* B, IsDeltaMap p f → IsAdicComplete (joint p (f d)) B →
      ∃! g : S →+* B, IsDeltaMap p g ∧ g.comp v = f

private theorem combine (d : A) (v : A →+* C) (w : C →+* S)
    (hw : IsDeltaMap p w)
    (hv : ∀ (B : Type u) [CommRing B] [DeltaRing p B], IsPerfect p B →
      ∀ f : A →+* B, IsDeltaMap p f →
        ∃! g : C →+* B, IsDeltaMap p g ∧ g.comp v = f)
    (hl : Universal p (v d) w) : Universal p d (w.comp v) := by
  intro B _ _ hb f hf hc
  obtain ⟨g, ⟨hg, he⟩, hu⟩ := hv B hb f hf
  have hs : IsAdicComplete (joint p (g (v d))) B := by
    rw [show g (v d) = f d from RingHom.congr_fun he d]
    exact hc
  obtain ⟨k, ⟨hk, he'⟩, hu'⟩ := hl B hb g hg hs
  refine ⟨k, ⟨hk, by rw [← RingHom.comp_assoc, he', he]⟩, ?_⟩
  intro j hj
  exact hu' j ⟨hj.1, hu _ ⟨hj.1.comp hw, by rw [RingHom.comp_assoc, hj.2]⟩⟩

private theorem complete_universal (d : C) :
    letI := adicCompletion (prime_mem p d)
    Universal p d (algebraMap C (AdicCompletion (joint p d) C)) := by
  let := adicCompletion (prime_mem p d)
  intro B _ _ hb f hf hc
  exact adic_lift (prime_mem p d) (joint_fg p d) hb (prime_mem p (f d)) hf
    (joint_map p d f).le

/-- A perfect, jointly complete universal target exists. Its structural
map is the composition of stage zero and the completion map. -/
public theorem exists_complete (p : ℕ) [Fact p.Prime] [DeltaRing p A] (d : A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : DeltaRing p S) (v : A →+* S),
      IsDeltaMap p v ∧ IsPerfect p S ∧ IsAdicComplete (joint p (v d)) S ∧
      Universal p d v := by
  let v := initial p A
  let I := joint p (v d)
  let w := algebraMap (ColimPerfection p A) (AdicCompletion I (ColimPerfection p A))
  let := adicCompletion (prime_mem p (v d))
  have hw : IsDeltaMap p w := adic_delta (prime_mem p (v d))
  have hc : IsAdicComplete (joint p (w (v d))) (AdicCompletion I (ColimPerfection p A)) := by
    rw [← joint_map]
    exact complete (joint_fg _ _)
  refine ⟨_, inferInstance, inferInstance, w.comp v, hw.comp initial_delta,
    completion_perfect (ColimPerfection.isPerfect p A) (joint_fg _ _) (prime_mem _ _),
    hc, combine d v w hw ?_ (complete_universal (p := p) (v d))⟩
  intro B _ _ hb f hf
  exact colimit_lift hb hf

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
