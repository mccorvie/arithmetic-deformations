module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatch

/-! Complete II.3.8.4.1. Clearing the denominators and torsion in the three
equalities needed for a binary patch. -/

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

local notation:max "L(" D "," q ")" => Localization.Away (η(D,q) (q : D))
local notation:max "λ₀(" D "," q ")" => algebraMap K(D,q) L(D,q)

private theorem rep (p : ℕ) (x : L(A,p)) :
    ∃ (n : ℕ) (u : K(A,p)), λ₀(A,p) u = (p : L(A,p)) ^ n * x := by
  obtain ⟨n, u, hu⟩ := IsLocalization.Away.surj (η(A,p) (p:A)) x
  have hj : λ₀(A,p) (η(A,p) (p : A)) = (p : L(A,p)) := map_natCast (into (p:A)) p
  rw [hj] at hu
  exact ⟨n, u, hu.symm.trans (mul_comm _ _)⟩

private theorem eventually_eq {u v : K(A,p)} (h : λ₀(A,p) u = λ₀(A,p) v) :
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k → (p : K(A,p)) ^ k * u = (p : K(A,p)) ^ k * v := by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (η(A,p) (p:A)) h
  rw [map_natCast] at hn
  refine ⟨n, ?_⟩
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, mul_assoc, hn, mul_assoc]

private theorem leg {e : L(A,p)} {x : K(A,p)} {n m : ℕ} {z : T}
    (hx : λ₀(A,p) x = (p : L(A,p)) ^ n * e)
    (he : (p : L(T,p)) ^ m * π(g,p) e = into (p:T) z) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      (p : K(T,p)) ^ m * α(g,p) ((p:K(A,p)) ^ k * x) =
        (p : K(T,p)) ^ (k+n) * η(T,p) z := by
  have h₀ : λ₀(T,p) ((p:K(T,p))^m * α(g,p) x) =
      λ₀(T,p) ((p:K(T,p))^n * η(T,p) z) := by
    rw [map_mul, map_pow, map_natCast λ₀(T,p), ← punctureMap_apply g (map_natCast g p), hx,
      map_mul, map_pow, map_natCast π(g,p),
      mul_left_comm, he, map_mul, map_pow, map_natCast λ₀(T,p)]
    rfl
  obtain ⟨c, hc⟩ := eventually_eq h₀
  refine ⟨c, fun k hk ↦ ?_⟩
  rw [map_mul, map_pow, map_natCast, mul_left_comm, hc k hk, pow_add, mul_assoc]

/-- Simultaneous integral representatives on the two charts.
The extra common power clears torsion on the overlap and both targets. -/
public theorem clear {e : L(A,p)} {e' : L(B,p)} {m : ℕ} {z : T} {w : U}
    (he : (p : L(T,p)) ^ m * π(g,p) e = into (p:T) z)
    (he' : (p : L(U,p)) ^ m * π(h,p) e' = into (p:U) w)
    (heq : π(a,p) e = π(b,p) e') :
    ∃ (n : ℕ) (x : K(A,p)) (y : K(B,p)), α(a,p) x = α(b,p) y ∧
      (p : K(T,p)) ^ m * α(g,p) x = (p : K(T,p)) ^ n * η(T,p) z ∧
      (p : K(U,p)) ^ m * α(h,p) y = (p : K(U,p)) ^ n * η(U,p) w := by
  obtain ⟨s, u, hu⟩ := rep p e
  obtain ⟨t, v, hv⟩ := rep p e'
  let x := (p : K(A,p)) ^ t * u
  let y := (p : K(B,p)) ^ s * v
  have hx : λ₀(A,p) x = (p : L(A,p)) ^ (s+t) * e := by
    unfold x
    rw [map_mul, map_pow, map_natCast λ₀(A,p), hu, add_comm, pow_add, mul_assoc]
  have hy : λ₀(B,p) y = (p : L(B,p)) ^ (s+t) * e' := by
    unfold y
    rw [map_mul, map_pow, map_natCast λ₀(B,p), hv, pow_add, mul_assoc]
  have he₀ : λ₀(C,p) (α(a,p) x) = λ₀(C,p) (α(b,p) y) := by
    rw [← punctureMap_apply, ← punctureMap_apply, hx, hy, map_mul, map_mul, map_pow, map_pow,
      map_natCast π(a,p), map_natCast π(b,p), heq]
  obtain ⟨c, hc⟩ := eventually_eq he₀
  obtain ⟨d, hd⟩ := leg hx he
  obtain ⟨q, hq⟩ := leg hy he'
  let k := c+d+q
  refine ⟨k+(s+t), _, _, ?_, hd k (by unfold k; omega), hq k (by unfold k; omega)⟩
  rw [map_mul α(a,p), map_mul α(b,p), map_pow α(a,p), map_pow α(b,p),
    map_natCast α(a,p), map_natCast α(b,p)]
  exact hc k (by unfold k; omega)


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
