module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatchLeg

/-! Complete II.3.8.4.1. Valuation covers and comparison on the punctured overlap. -/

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


/-- The parameter is invertible on every punctured completion. -/
public theorem unit (p : ℕ) (A : Type u) [CommRing A] : IsUnit (p : L(A,p)) := by
  have he := unit_into (p:A)
  rwa [map_natCast (into (p:A))] at he

/-- Idempotents agreeing on the covering ring agree already in the base. -/
public theorem detect (hf : IsArcAt p f) {x y : L(R,p)}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (he : π(f,p) x = π(f,p) y) : x = y := by
  have h₁ := ArcClopen.puncture_zero f hf _ (hx.mul hy.one_sub) (by
    rw [map_mul, map_sub, map_one, he, mul_sub, mul_one, (hy.map _).eq, sub_self])
  have h₂ := ArcClopen.puncture_zero f hf _ (hy.mul hx.one_sub) (by
    rw [map_mul, map_sub, map_one, he, mul_sub, mul_one, (hy.map _).eq, sub_self])
  change x * (1-y) = (0 : L(R,p)) at h₁
  change y * (1-x) = (0 : L(R,p)) at h₂
  rw [mul_sub, mul_one, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((mul_comm _ _).trans h₂.symm)

private theorem nat_iff : IsArcAt p f ↔ ArcUntilt.Covers (p:R) f := by
  constructor
  · intro hf V _ _ _ _ φ hn hu
    rw [map_natCast] at hn hu
    exact hf V hn hu φ
  · intro hf V _ _ _ _ hn hu φ
    exact hf V φ (by rwa [map_natCast]) (by rwa [map_natCast])

/-- The punctured arc condition passes to a square. -/
public theorem base (s : Square f i g l) (hf : IsArcAt p f) : IsArcAt p g := by
  have h := s.cover (nat_iff.mp hf)
  rw [map_natCast] at h
  exact nat_iff.mpr h

/-- A pair of ratio charts jointly covers the target as well. -/
public theorem joint (p : ℕ) (ch : Charts i j a b) (s : Square f i g l) (t : Square f j h r) :
    IsArcAt p (l.prod r) := nat_iff.mpr (ch.joint.cover s t _)

/-- The puncture maps commute on a square. -/
public theorem comm (p : ℕ) (he : l.comp f = g.comp i) (z : L(R,p)) :
    π(l,p) (π(f,p) z) = π(g,p) (π(i,p) z) := by
  have e (a : R →+* S) (b : S →+* T) :
      π(b,p) (π(a,p) z) = π(b.comp a,p) z :=
    DFunLike.congr_fun (punctureMap_comp (map_natCast a p) (map_natCast b p)
      (map_natCast (b.comp a) p)).symm z
  rw [e, show π(g,p) (π(i,p) z) = π(g.comp i,p) z from
    DFunLike.congr_fun (punctureMap_comp (map_natCast i p) (map_natCast g p)
      (map_natCast (g.comp i) p)).symm z, he]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
