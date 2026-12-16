module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RestrictionIdeal

/-! Complete I.3.5.7, p. 112. A distinguished ideal compatible
with all prescribed specializations of the relative presentation. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti DeltaRing
variable {p : ℕ} [Fact p.Prime] (W : PDTest p) (S : Set W.B)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- Retain elements respected by every δ-specialization sending S
into the distinguished ideal. -/
@[expose] def tested : Ideal W.B where
  carrier := {x | x ∈ W.J ∧ ∀ (U : PDTest p) (g : W.B →+* U.B), IsDeltaMap p g →
    g W.q = U.q → (∀ y ∈ S, g y ∈ U.J) → g x ∈ U.J}
  zero_mem' := ⟨W.J.zero_mem,fun U g _ _ _ => by rw [map_zero]; exact U.J.zero_mem⟩
  add_mem' := fun {x y} hx hy => ⟨W.J.add_mem hx.1 hy.1,fun U g hd hq hs => by
    rw [map_add]; exact U.J.add_mem (hx.2 U g hd hq hs) (hy.2 U g hd hq hs)⟩
  smul_mem' := fun r x hx => ⟨W.J.mul_mem_left _ hx.1,fun U g hd hq hs => by
    rw [smul_eq_mul,map_mul]; exact U.J.mul_mem_left _ (hx.2 U g hd hq hs)⟩

theorem tested_closed :
    (⨅ n : ℕ, tested W S ⊔ I(W) ^ n) = tested W S := by
  apply le_antisymm _ (le_iInf fun _ => le_sup_left)
  intro x hx
  have mono (J : Ideal W.B) (hj : tested W S ≤ J) : x ∈ ⨅ n : ℕ, J ⊔ I(W) ^ n :=
    (iInf_mono fun n => sup_le_sup hj (le_refl (I(W) ^ n))) hx
  refine ⟨?_,fun U g hd hq hs => ?_⟩
  · exact W.closed ▸ mono W.J (fun _ hz => hz.1)
  · have h := mono (W.J ⊓ U.J.comap g) (fun _ hz => ⟨hz.1,hz.2 U g hd hq hs⟩)
    rw [closed_inf g hq] at h
    exact h.2

/-- The test with its distinguished ideal restricted simultaneously
along all the relevant specializations. -/
@[expose] def tighten : PDTest p :=
  { W with
    J := tested W S
    base := ⟨W.base,fun U g _ hq _ => by rw [map_sub,map_one,hq]; exact U.base⟩
    closed := tested_closed W S
    pre := fun _ hx => W.pre hx.1
    gamma := fun x hx => ⟨W.gamma _ hx.1,fun U g hd hq hs => by
      rw [← gamma_map g hd hq hx.1]; exact U.gamma _ (hx.2 U g hd hq hs)⟩ }

theorem tested_mem {x : W.B} (hx : x ∈ W.J) (hs : x ∈ S) : x ∈ (tighten W S).J :=
  ⟨hx,fun _ _ _ _ h => h _ hs⟩

end Masullo.ADII.Scholze.TaylorCrystal.Relative
