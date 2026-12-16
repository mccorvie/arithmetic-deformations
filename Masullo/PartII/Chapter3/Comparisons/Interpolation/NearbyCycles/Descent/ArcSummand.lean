module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatch

/-! Complete II.3.8.4.1, p. 211. Restriction to a summand containing
the punctured completion. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSummand

open Completed
universe u

section
variable {C D : Type u} [CommRing C] [CommRing D]

local notation:max "K(" A "," p ")" => AdicCompletion (Ideal.span {((p : ℕ) : A)}) A
local notation:max "η(" A "," p ")" => algebraMap A K(A,p)
local notation:max "α(" g "," p ")" => adicHom g (map_natCast g p)

private theorem complete (C : Type u) [CommRing C] (p : ℕ) :
    IsAdicComplete (Ideal.span {(p : K(C,p))}) K(C,p) := by
  have hc : IsAdicComplete ((Ideal.span {(p : C)}).map η(C,p)) K(C,p) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hc

private theorem separated (p : ℕ) {x : K(C,p)} (hx : ∀ n : ℕ, (p : K(C,p))^n ∣ x) :
    x = 0 := by
  have := complete C p
  apply IsHausdorff.haus' (I := Ideal.span {(p : K(C,p))})
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hx n

private theorem project (p n : ℕ) (g : C →+* D) (z : C) (hid : IsIdempotentElem z)
    (hz : g z = 1) (hs : Function.Surjective g)
    (hk : ∀ x, g x = 0 → z*x = 0) {x : C} (hx : (p : K(D,p))^n ∣ η(D,p) (g x)) :
    (p : K(C,p))^n ∣ η(C,p) (z*x) := by
  obtain ⟨y, hy⟩ := ArcPatch.reflect p n hx
  obtain ⟨a, rfl⟩ := hs y
  have h := hk (z*x - (p : C)^n * a) (by
    rw [map_sub, map_mul, hz, one_mul, map_mul, map_pow, map_natCast, hy, sub_self])
  rw [mul_sub, sub_eq_zero, ← mul_assoc z z, hid.eq, mul_left_comm z] at h
  rw [h, map_mul, map_pow, map_natCast]
  exact dvd_mul_right _ _

private theorem kernel (p : ℕ) (g : C →+* D) (z : C) (hid : IsIdempotentElem z)
    (hz : g z = 1) (hs : Function.Surjective g)
    (hk : ∀ x, g x = 0 → z*x = 0) (x : K(C,p)) (hx : α(g,p) x = 0) :
    η(C,p) z * x = 0 := by
  apply separated p
  intro n
  obtain ⟨a, ha⟩ := ArcPatch.approximate p n x
  have h := ArcPatch.transport g ha
  rw [hx, zero_sub, dvd_neg] at h
  have h' := dvd_mul_of_dvd_right ha (η(C,p) z)
  rw [mul_sub, ← map_mul] at h'
  simpa only [sub_add_cancel] using dvd_add h' (project p n g z hid hz hs hk h)

private theorem surj (p : ℕ) (g : C →+* D) (z : C) (hid : IsIdempotentElem z)
    (hz : g z = 1) (hs : Function.Surjective g) (hk : ∀ x, g x = 0 → z*x = 0) :
    Function.Surjective α(g,p) := by
  intro y
  have := complete C p
  have approx (n : ℕ) : ∃ a : C, (p : K(D,p))^n ∣ y - η(D,p) (g a) := by
    obtain ⟨b, hb⟩ := ArcPatch.approximate p n y
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨a, hb⟩
  choose a ha using approx
  let b := fun n ↦ η(C,p) (z * a n)
  let I := Ideal.span {(p : K(C,p))}
  have hc : ∀ {m n : ℕ}, m ≤ n → b m ≡ b n [SMOD (I ^ m • ⊤ : Submodule K(C,p) K(C,p))] := by
    intro m n hmn
    dsimp only [I, b]
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← map_sub, ← mul_sub]
    apply project p m g z hid hz hs hk
    rw [map_sub, map_sub]
    simpa only [sub_sub_sub_cancel_left] using
      dvd_sub ((pow_dvd_pow _ hmn).trans (ha n)) (ha m)
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) b hc
  refine ⟨x, (sub_eq_zero.mp (separated p ?_)).symm⟩
  intro n
  have h := hx n
  dsimp only [I, b] at h
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h
  have h' := map_dvd α(g,p) h
  rw [map_pow, map_natCast, map_sub, adicHom_of, map_mul g, hz, one_mul] at h'
  simpa only [sub_add_sub_cancel] using dvd_add (ha n) h'

end

private theorem away {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (t : A) (s : B) (ht : f t = s)
    (F : Localization.Away t →+* Localization.Away s)
    (hf : ∀ x, F (algebraMap A _ x) = algebraMap B _ (f x))
    (hs : Function.Surjective f)
    (hk : ∀ x, f x = 0 → algebraMap A (Localization.Away t) x = 0) :
    Function.Bijective F := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t
  constructor
  · apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
    have h := congrArg F ha
    rw [map_mul, hx, zero_mul, hf, ← map_zero (algebraMap B (Localization.Away s))] at h
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq s h.symm
    rw [mul_zero] at hm
    have he := hk (t^m * a) (by rw [map_mul, map_pow, ht, hm])
    rw [map_mul, map_pow, ← ha] at he
    apply (hu.pow n).mul_right_cancel
    apply (hu.pow m).mul_left_cancel
    rw [he, zero_mul, mul_zero]
  · intro y
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj s y
    obtain ⟨a, rfl⟩ := hs b
    obtain ⟨x, hx⟩ := (show algebraMap A (Localization.Away t) t ^ n ∣
      algebraMap A (Localization.Away t) a from (hu.pow n).dvd)
    refine ⟨x, ?_⟩
    apply ((hu.pow n).map F).mul_left_cancel
    rw [← map_mul, ← hx, hf, map_pow, hf, ht, ← hb, mul_comm]

/-- Paper: Complete II.3.8.4.1, p. 211. A projection onto an idempotent
summand induces a bijection after completion and inversion of the parameter
if the idempotent becomes one there. -/
public theorem bijective (p : ℕ) {C D : Type u} [CommRing C] [CommRing D]
    (g : C →+* D) (z : C) (hid : IsIdempotentElem z) (hz : g z = 1)
    (hs : Function.Surjective g) (hk : ∀ x, g x = 0 → z*x = 0)
    (he : Completed.into (p : C) z = 1) :
    Function.Bijective (Completed.punctureMap g (map_natCast g p)) := by
  refine away (adicHom g (map_natCast g p)) _ _ ?_ _
    (punctureMap_apply g (map_natCast g p)) (surj p g z hid hz hs hk) ?_
  · rw [adicHom_of, map_natCast g]
  · intro x hx
    have h := congrArg (algebraMap _ (Localization.Away (algebraMap C
      (AdicCompletion (Ideal.span {(p : C)}) C) (p : C)))) (kernel p g z hid hz hs hk x hx)
    rw [map_mul, map_zero] at h
    rw [into, RingHom.comp_apply] at he
    rwa [he, one_mul] at h

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcSummand
