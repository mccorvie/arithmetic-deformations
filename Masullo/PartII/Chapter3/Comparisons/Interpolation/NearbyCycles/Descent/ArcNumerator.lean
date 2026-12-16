module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture
public import Mathlib.RingTheory.TensorProduct.Maps
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcPatch
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ClosedPoint
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.Extension

/-! Complete II.3.8.4.1, p. 211. Clearing denominators of matching
idempotents for the arc topology at p. -/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
open Completed
open scoped TensorProduct
universe u

variable {p : ℕ} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

local notation:max "K(" D "," q ")" => AdicCompletion (Ideal.span {((q : ℕ) : D)}) D
local notation:max "η(" D "," q ")" => algebraMap D K(D,q)
local notation:max "L(" D "," q ")" => Localization.Away (η(D,q) ((q : ℕ) : D))
local notation:max "π(" v "," q ")" => punctureMap v (map_natCast v q)

private theorem completion_cover (p : ℕ) (S : Type u) [CommRing S] :
    IsArcAt p η(S,p) := by
  intro V _ _ _ _ hn hu φ
  obtain ⟨W, _, _, _, _, j, hc, hne, _⟩ :=
    TauCeti.exists_isAdicComplete_of_isLocalRing (IsRegular.of_ne_zero hn) hu
  have hinj := injective_at_parameter j (p : V) hu hne
  rw [map_natCast] at hc
  obtain ⟨ψ, hψ, _⟩ := completion_tests p W (j.comp φ)
  obtain ⟨U, i, d, v, r, k, hk, hkl⟩ := j.exists_krullDimLE_one_injective_isLocalHom_comp hinj
  refine ⟨U, i, d, v, r, k.comp j, k.comp ψ, hk, hkl, ?_⟩
  rw [RingHom.comp_assoc, hψ, RingHom.comp_assoc]

private theorem detect (f : R →+* S) (ha : IsArcAt p f) {x y : L(R,p)}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (he : π(f,p) x = π(f,p) y) :
    x = y := by
  have h₁ := ArcClopen.puncture_zero f ha _ (hx.mul hy.one_sub) (by
    rw [map_mul, map_sub, map_one, he, mul_sub, mul_one, (hy.map π(f,p)).eq, sub_self])
  have h₂ := ArcClopen.puncture_zero f ha _ (hy.mul hx.one_sub) (by
    rw [map_mul, map_sub, map_one, ← he, mul_sub, mul_one, (hx.map π(f,p)).eq, sub_self])
  change x * (1 - y) = (0 : L(R,p)) at h₁
  change y * (1 - x) = (0 : L(R,p)) at h₂
  rw [mul_sub, mul_one, sub_eq_zero] at h₁ h₂
  exact h₁.trans ((mul_comm _ _).trans h₂.symm)

private theorem torsion {x y : S} (h : into (p : S) x = into (p : S) y) :
    ∃ m : ℕ, (p : K(S,p)) ^ m * η(S,p) x = (p : K(S,p)) ^ m * η(S,p) y := by
  obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (η(S,p) p)
    (a := η(S,p) x) (b := η(S,p) y) (S := Localization.Away (η(S,p) p)) h
  rw [map_natCast] at hm
  exact ⟨m, hm⟩

private theorem scale {l m : ℕ} {x : S}
    (h : (p : S)^m * (x*x) = (p : S)^m * ((p : S)^l * x)) :
    ((p : S)^m * x) * ((p : S)^m * x) = (p : S)^(m+l) * ((p : S)^m * x) := by
  rw [mul_mul_mul_comm, mul_assoc, h, pow_add]
  ac_rfl

private theorem numerator [IsAdicComplete (Ideal.span {(p : S)}) S]
    (z : L(S,p)) (hz : IsIdempotentElem z) :
    ∃ (l : ℕ) (x : S), x*x = (p : S)^l*x ∧ into (p : S) x = (p : L(S,p))^l * z := by
  let i := AdicCompletion.ofAlgEquiv (Ideal.span {(p : S)})
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (η(S,p) p)
    (S := Localization.Away (η(S,p) p)) z
  obtain ⟨x, rfl⟩ := i.surjective a
  have hx : into (p : S) x = (p : L(S,p))^n * z := by
    change z * (into (p : S) p)^n = into (p : S) x at ha
    rw [map_natCast (into (p : S)), mul_comm] at ha
    exact ha.symm
  have e : into (p : S) (x*x) = into (p : S) ((p : S)^n*x) := by
    rw [map_mul, map_mul, map_pow, map_natCast (into (p : S)), hx, mul_mul_mul_comm, hz.eq, mul_assoc]
  obtain ⟨m, hm⟩ := torsion e
  have h : (p : S)^m * (x*x) = (p : S)^m * ((p : S)^n*x) := by
    apply i.injective
    rw [map_mul, map_mul i ((p : S)^m), map_pow, map_natCast]
    exact hm
  refine ⟨m+n, (p : S)^m*x, scale h, ?_⟩
  rw [map_mul, map_pow, map_natCast (into (p : S)), hx, pow_add, mul_assoc]

private theorem overlap (a b : S →+* T) (z : L(S,p))
    (he : π(a,p) z = π(b,p) z) {l : ℕ} {x : S}
    (hx : into (p : S) x = (p : L(S,p))^l * z) :
    ∃ m : ℕ, ∀ n : ℕ, (p : T)^n ∣ a ((p : S)^m*x) - b ((p : S)^m*x) := by
  have e : into (p : T) (a x) = into (p : T) (b x) := by
    rw [← punctureMap_into a (map_natCast a p), ← punctureMap_into b (map_natCast b p),
      hx, map_mul, map_mul, map_pow, map_pow, map_natCast π(a,p), map_natCast π(b,p), he]
  obtain ⟨m, hm⟩ := torsion e
  refine ⟨m, fun n ↦ reflect p n ?_⟩
  rw [map_sub, map_mul a, map_mul b, map_pow a, map_pow b, map_natCast a, map_natCast b,
    map_mul, map_mul, map_pow, map_natCast η(T,p), hm, sub_self]
  exact dvd_zero _

private theorem prepare (f : R →+* S) [IsAdicComplete (Ideal.span {(p : S)}) S]
    (z : L(S,p)) (hz : IsIdempotentElem z)
    (hm : ∀ {T : Type u} [CommRing T] (a b : S →+* T), a.comp f = b.comp f →
      π(a,p) z = π(b,p) z) :
    ∃ (l N : ℕ) (y : S), y*y = (p : S)^l*y ∧ l+3 ≤ 3*N ∧
      (letI := f.toAlgebra
       algebraMap R (S ⊗[R] S) ((p : R)^N) ^ 3 ∣ y ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] y) ∧
      into (p : S) y = (p : L(S,p))^l * z := by
  let := f.toAlgebra
  let a : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let b : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  have he : a.toRingHom.comp f = b.toRingHom.comp f :=
    RingHom.ext fun r ↦ (a.commutes r).trans (b.commutes r).symm
  obtain ⟨l, x, hx, e⟩ := numerator z hz
  obtain ⟨m, hd⟩ := overlap _ _ z (hm _ _ he) e
  let N := m+l+3
  refine ⟨m+l, N, (p : S)^m*x, scale (by rw [hx]), by unfold N; omega, ?_, ?_⟩
  · rw [map_pow, map_natCast (algebraMap R (S ⊗[R] S)), ← pow_mul]
    exact hd (N*3)
  · rw [map_mul, map_pow, map_natCast (into (p : S)), e, pow_add, mul_assoc]

private theorem comp_apply (p : ℕ) (a : R →+* S) (b : S →+* T) (z : L(R,p)) :
    π(b,p) (π(a,p) z) = π(b.comp a,p) z :=
  RingHom.congr_fun (punctureMap_comp (map_natCast a p) (map_natCast b p)
    (map_natCast (b.comp a) p)).symm z

private theorem complete (p : ℕ) (S : Type u) [CommRing S] :
    IsAdicComplete (Ideal.span {(p : K(S,p))}) K(S,p) := by
  have h : IsAdicComplete ((Ideal.span {(p : S)}).map η(S,p)) K(S,p) :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

private theorem unit_p (p : ℕ) (S : Type u) [CommRing S] : IsUnit (p : L(S,p)) := by
  have h := unit_into (p : S)
  rw [map_natCast (into (p : S))] at h
  exact h

/-- Matching idempotents descend along arc covers if scaled numerators
descend whenever their two pullbacks agree to the specified precision.
The extra powers of p absorb torsion before the precision is chosen. -/
public theorem descent (p : ℕ)
    (h : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S),
      IsArcAt p f → ∀ (l N : ℕ) (y : S), y*y = (p : S)^l*y → l+3 ≤ 3*N →
      (letI := f.toAlgebra
       algebraMap R (S ⊗[R] S) ((p : R)^N) ^ 3 ∣ y ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] y) →
      ∃ z : puncture (p : R), IsIdempotentElem z ∧
        (p : L(S,p))^l * π(f,p) z = into (p : S) y)
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (ha : IsArcAt p f)
    (z : puncture (p : S)) (hz : IsIdempotentElem z)
    (hm : ∀ {T : Type u} [CommRing T] (a b : S →+* T), a.comp f = b.comp f →
      π(a,p) z = π(b,p) z) :
    ∃ w : puncture (p : R), IsIdempotentElem w ∧ π(f,p) w = z := by
  have := complete p S
  let j := η(S,p)
  have hj := completion_cover p S
  obtain ⟨l, N, y, hy, hn, hd, he⟩ :=
    prepare (j.comp f) (π(j,p) z) (hz.map π(j,p)) (by
      intro T _ a b hab
      refine (comp_apply p j a z).trans (Eq.trans ?_ (comp_apply p j b z).symm)
      exact hm (a.comp j) (b.comp j) (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hab]))
  obtain ⟨w, hw, hw'⟩ := h (j.comp f) (ha.comp hj) l N y hy hn hd
  refine ⟨w, hw, detect j hj (hw.map π(f,p)) hz ?_⟩
  refine (comp_apply p f j w).trans ?_
  exact ((unit_p p K(S,p)).pow l).mul_right_inj.mp (hw'.trans he)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcPatch
