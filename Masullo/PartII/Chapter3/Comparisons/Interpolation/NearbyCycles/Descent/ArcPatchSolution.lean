module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatchOverlap
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPowerLift
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBranchTensor

/-! Complete II.3.8.4.1. Binary descent for scaled idempotents. -/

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

/-- Existence of a generic idempotent inducing the given
scaled numerator on the cover. -/
@[expose] public def Solution (p : ℕ) (f : R →+* S) (m : ℕ) (z : S) : Prop :=
  ∃ e : L(R,p), IsIdempotentElem e ∧ (p:L(S,p))^m * π(f,p) e = into (p:S) z

/-- Effective descent on two ratio charts implies effective
descent on the original affine. -/
public theorem patch (ch : Charts i j a b) (s : Square f i g l) (t : Square f j h r)
    (hf : IsArcAt p f) {m : ℕ} {z : S} (hz : z*z = (p:S)^m * z)
    (hx : Solution p g m (l z)) (hy : Solution p h m (r z)) : Solution p f m z := by
  obtain ⟨e, h₁, he⟩ := hx
  obtain ⟨e', h₂, he'⟩ := hy
  have heq := overlap ch s t hf h₁ h₂ he he'
  obtain ⟨n, w, hw⟩ := simultaneous ch s t he he' heq
  let q := l.prod r
  have hq := joint p ch s t
  have hmq : q z * q z = (p:T × U)^m * q z := by
    rw [← map_mul, hz, map_mul, map_pow, map_natCast]
  obtain ⟨u, hu, h⟩ := lift_approx (q.comp f) (hf.comp hq) m (q z) hmq n w hw
  refine ⟨u, hu, descend hq hz (hu.map _) ?_⟩
  rw [punctureMap_comp (map_natCast f p) (map_natCast q p) (map_natCast (q.comp f) p)] at h
  exact h


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
