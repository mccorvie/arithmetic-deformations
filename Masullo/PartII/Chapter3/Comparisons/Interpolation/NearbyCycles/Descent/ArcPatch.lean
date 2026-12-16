module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCharts
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcClopensDetection
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.4.1. Gluing numerators on a pair of ratio charts modulo an
arbitrary power of the parameter. No assumption on p-torsion is used. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
universe u

open Completed TiltSpread
variable {p : ℕ} {R S A B C T U : Type u}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
    [CommRing T] [CommRing U]
    {i : R →+* A} {j : R →+* B} {a : A →+* C} {b : B →+* C}
    {f : R →+* S} {g : A →+* T} {h : B →+* U} {l : S →+* T} {r : S →+* U}

local notation:max "K(" D "," q ")" => AdicCompletion (Ideal.span {((q : ℕ) : D)}) D
local notation:max "η(" D "," q ")" => algebraMap D K(D,q)
local notation:max "α(" v "," q ")" => adicHom v (map_natCast v q)
local notation:max "π(" v "," q ")" => punctureMap v (map_natCast v q)


/-- Approximation at an arbitrary order on a principal completion. -/
public theorem approximate (p n : ℕ) (x : K(R,p)) : ∃ y : R, (p : K(R,p)) ^ n ∣ x - η(R,p) y := by
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : R)) n x
  refine ⟨y, ?_⟩
  simpa only [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] using hy

/-- Divisibility of an original element at a fixed order is detected
on the completion. -/
public theorem reflect (p n : ℕ) {x : R} (h : (p : K(R,p)) ^ n ∣ η(R,p) x) :
    (p : R) ^ n ∣ x := by
  have e := AdicCompletion.algebraMap_mem_map_pow_iff (I := Ideal.span {(p : R)}) (x := x) n
  simp only [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at e
  exact e.mp h

private theorem split (ch : Charts i j a b) (x : A) (y : B) (n : ℕ)
    (ht : (p : C) ^ n ∣ a x - b y) :
    ∃ w, (p : A) ^ n ∣ x - i w ∧ (p : B) ^ n ∣ y - j w := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨u, v, rfl⟩ := ch.split c
  have he : a (x - (p : A)^n * u) = b (y - (p : B)^n * v) := by
    rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast,
      ← sub_eq_zero, sub_sub_sub_comm, hc, mul_sub, sub_self]
  obtain ⟨w, hi, hj⟩ := ch.glue _ _ he
  exact ⟨w, ⟨u, by rw [hi, sub_sub_cancel]⟩, ⟨v, by rw [hj, sub_sub_cancel]⟩⟩

/-- The approximation is preserved by a map to another ring. -/
public theorem transport (f : R →+* S) {x : K(R,p)} {y : R} {n : ℕ}
    (ho : (p : K(R,p)) ^ n ∣ x - η(R,p) y) :
    (p : K(S,p)) ^ n ∣ α(f,p) x - η(S,p) (f y) := by
  have hc := map_dvd α(f,p) ho
  rw [map_pow, map_natCast, map_sub, adicHom_of] at hc
  exact hc

/-- A compatible pair in the completions admits a common approximation
in the original ring to any specified precision. -/
public theorem glue (ch : Charts i j a b) (x : K(A,p)) (y : K(B,p))
    (he : α(a,p) x = α(b,p) y) (n : ℕ) :
    ∃ w, (p : K(A,p)) ^ n ∣ x - η(A,p) (i w) ∧ (p : K(B,p)) ^ n ∣ y - η(B,p) (j w) := by
  obtain ⟨u, hu⟩ := approximate p n x
  obtain ⟨v, hv⟩ := approximate p n y
  have h₁ := transport a hu
  rw [he] at h₁
  have h₂ := dvd_sub (transport b hv) h₁
  rw [sub_sub_sub_cancel_left, ← map_sub] at h₂
  obtain ⟨w, hi, hj⟩ := split ch u v n (reflect p n h₂)
  have h₃ := map_dvd η(A,p) hi
  have h₄ := map_dvd η(B,p) hj
  rw [map_pow, map_natCast, map_sub] at h₃ h₄
  exact ⟨w, by simpa only [sub_add_sub_cancel] using dvd_add hu h₃,
    by simpa only [sub_add_sub_cancel] using dvd_add hv h₄⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
