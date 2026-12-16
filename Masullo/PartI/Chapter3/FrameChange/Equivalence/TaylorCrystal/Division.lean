module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Filtration

/-! Complete I.3.5.7, p. 112. Control of division by a regular element
and closedness of its principal ideal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
variable {B : Type} [CommRing B] (I : Ideal B) (b : B)

/-- A uniform loss of precision for division by a scalar. -/
@[expose] def DivisionBound : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, ∀ x : B, b * x ∈ I ^ (n+k) → x ∈ I ^ n

theorem divisionBound_noetherian [IsNoetherianRing B] (hb : IsRegular b) :
    DivisionBound I b := by
  obtain ⟨k,hk⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {b})
  refine ⟨k, fun n x hx => ?_⟩
  have h : b * x ∈ I ^ (n+k) • (⊤ : Ideal B) ⊓ Ideal.span {b} := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact ⟨hx, Ideal.mem_span_singleton.mpr (dvd_mul_right ..)⟩
  rw [hk _ (Nat.le_add_left ..), Nat.add_sub_cancel, Ideal.smul_eq_mul, mul_comm] at h
  have h' : b * x ∈ Ideal.span {b} * I ^ n := Ideal.mul_mono_left inf_le_right h
  obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp h'
  exact (hb.left he) ▸ hz

theorem closed_of_divisionBound [IsAdicComplete I B] (h : DivisionBound I b) :
    (⨅ n : ℕ, Ideal.span {b} ⊔ I ^ n) = Ideal.span {b} := by
  apply le_antisymm _ (le_iInf fun _ => le_sup_left)
  intro x hx
  obtain ⟨k,hk⟩ := h
  have hs (n : ℕ) : ∃ y, x - b * y ∈ I ^ (n+k) := by
    obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp ((Ideal.mem_iInf.mp hx) (n+k))
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨y,by rw [← he, add_sub_cancel_left]; exact hw⟩
  choose f hf using hs
  obtain ⟨z,hz⟩ := (isPrecomplete_iff (I := I) (M := B)).mp inferInstance f (by
    intro m n hm
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    apply hk
    rw [mul_sub, ← sub_sub_sub_cancel_left _ _ x]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (Nat.add_le_add_right hm _) (hf n)) (hf m))
  apply Ideal.mem_span_singleton.mpr
  refine ⟨z, ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro m
  have hh := hz m
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hh ⊢
  rw [← sub_add_sub_cancel _ (b * f m) _, ← mul_sub]
  exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_add_right ..) (hf m))
    (Ideal.mul_mem_left _ b hh)

open AdicCompletion in
theorem divisionBound_completion (hf : I.FG) (h : DivisionBound I b) :
    DivisionBound (I.map (algebraMap B (AdicCompletion I B)))
      (algebraMap B (AdicCompletion I B) b) := by
  obtain ⟨k,hk⟩ := h
  let a := algebraMap B (AdicCompletion I B)
  refine ⟨k, fun n x hx => ?_⟩
  rw [← Ideal.map_pow] at hx ⊢
  obtain ⟨y,hy⟩ := exists_sub_algebraMap_mem_map_pow hf (n+k) x
  have he : a (b*y) ∈ (I ^ (n+k)).map a := by
    have hh := Ideal.mul_mem_left _ (a b) hy
    rw [mul_sub] at hh
    rw [map_mul]
    change a b * x - a b * a y ∈ (I ^ (n+k)).map a at hh
    change a b * x ∈ (I ^ (n+k)).map a at hx
    simpa only [sub_sub_cancel] using Ideal.sub_mem _ hx hh
  have hb := hk n y ((algebraMap_mem_map_pow_iff (n+k)).mp he)
  have hw := Ideal.map_mono (f := a) (Ideal.pow_le_pow_right (Nat.le_add_right n k)) hy
  change x - a y ∈ (I ^ n).map a at hw
  simpa only [sub_add_cancel] using Ideal.add_mem _ hw (Ideal.mem_map_of_mem a hb)

end Masullo.ADII.Scholze.TaylorCrystal.Relative
