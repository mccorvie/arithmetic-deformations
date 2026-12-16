module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatchSolution
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcNumerator

/-! Complete II.3.8.4.1. An obstruction to effective idempotent descent persists
through choices of binary pivot charts. Finite elimination rules it out. -/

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


open ArcBranch
open scoped TensorProduct
attribute [local instance] Problem.base Problem.target

private def obstruction (p m N : ℕ) (X : Problem.{u}) : Prop :=
  IsArcAt p X.f ∧ X.d = (p:X.R)^N ∧ X.z * X.z = (p:X.S)^m * X.z ∧ ¬ Solution p X.f m X.z

private theorem preserves {m : ℕ} {z : S} (hz : z*z = (p:S)^m * z) (l : S →+* T) :
    l z * l z = (p:T)^m * l z := by
  rw [← map_mul, hz, map_mul, map_pow, map_natCast]

private theorem refines (p m N : ℕ) : Refines (obstruction.{u} p m N) := by
  rintro X ⟨hf, hd, hz, bad⟩ c d
  obtain ⟨A,B,C,_,_,_,i,j,a,b,ch,hi,hj⟩ := pair c d
  obtain ⟨T, _, g, l, s⟩ := square X.f i
  obtain ⟨U, _, h, r, t⟩ := square X.f j
  by_cases hu : Solution p g m (l X.z)
  · let Y : Problem.{u} := { R := B, S := U, f := h, d := j X.d, z := r X.z }
    refine ⟨Y, ⟨j, r, t.comm, rfl, rfl⟩,
      ⟨base t hf, ?_, preserves hz r, fun hv ↦ bad (patch ch s t hf hz hu hv)⟩, Or.inl hj⟩
    change j X.d = (p:B)^N
    rw [hd, map_pow, map_natCast]
  · let Y : Problem.{u} := { R := A, S := T, f := g, d := i X.d, z := l X.z }
    refine ⟨Y, ⟨i, l, s.comm, rfl, rfl⟩, ⟨base s hf, ?_, preserves hz l, hu⟩, Or.inr hi⟩
    change i X.d = (p:A)^N
    rw [hd, map_pow, map_natCast]

private theorem solve (f : R →+* S) (hf : IsArcAt p f) (m N : ℕ) (z : S)
    (hz : z*z = (p:S)^m * z) (hm : m+3 ≤ 3*N)
    (ht : letI := f.toAlgebra
          algebraMap R (S ⊗[R] S) ((p:R)^N) ^ 3 ∣ z ⊗ₜ[R] (1:S) - (1:S) ⊗ₜ[R] z) :
    Solution p f m z := by
  by_contra h
  let X : Problem.{u} := { R := R, S := S, f := f, d := (p:R)^N, z := z }
  obtain ⟨Y, ⟨ha, hd, he, bad⟩, x, hx⟩ :=
    (refines p m N).tensor X ⟨hf, rfl, hz, h⟩ ht
  rw [hd, map_pow, map_natCast, ← pow_mul, ← pow_mul, Nat.mul_comm N 6, Nat.mul_comm N 3] at hx
  exact bad (lift_close Y.f ha m Y.z he N hm x hx)

/-- Matching idempotents on the punctured completion of a covering
algebra descend to the punctured completion of the original ring. -/
public theorem effective (p : ℕ) (f : R →+* S) (hf : IsArcAt p f)
    (z : puncture (p : S)) (hz : IsIdempotentElem z)
    (hm : ∀ {T : Type u} [CommRing T] (a b : S →+* T), a.comp f = b.comp f →
      π(a,p) z = π(b,p) z) :
    ∃ w : puncture (p : R), IsIdempotentElem w ∧ π(f,p) w = z :=
  descent p (fun _ hf m N z hz hn ht ↦ solve _ hf m N z hz hn ht) f hf z hz hm


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
