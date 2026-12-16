module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Data.Nat.Prime.Defs
import TauCeti.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Coprime.Lemmas

/-! Complete I.3.5.7, pp. 114–115. Approximation on the arithmetic square.
A single prime contributes a fraction integral at every other prime. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
local notation "pI(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "L(" A "," p ")" => AdicCompletion (pI(p,A)) A
local notation "C(" A "," p ")" => Localization.Away (p : L(A,p))
local notation "ι(" A "," p ")" => algebraMap L(A,p) C(A,p)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem unit_at_other (A : Type) [CommRing A] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : IsUnit (p : L(A,q)) := by
  have hc : IsAdicComplete (pI(q,L(A,q))) L(A,q) := by
    have hm : (pI(q,A)).map (algebraMap A L(A,q)) = pI(q,L(A,q)) := by
      rw [Ideal.map_span,Set.image_singleton,map_natCast]
    rw [← hm,IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have h := (Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_primes hp hq).mpr hne)).map (Int.castRingHom L(A,q))
  simp only [map_natCast] at h
  obtain ⟨a,b,he⟩ := h
  apply isUnit_of_mul_isUnit_right (x := a)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  rw [show a * (p : L(A,q)) - 1 = -(b * q) by rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]]
  exact IsAdicComplete.le_jacobson (pI(q,L(A,q)))
    (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

/-- The fractional part of a local element has a representative with
global numerator and a denominator supported at the given prime. -/
theorem principal_part (p : ℕ) (hp : IsUnit (p : B))
    (k : B →ₐ[A] C(A,p)) (z : C(A,p)) :
    ∃ (x : B) (a : A) (n : ℕ), x * (p : B) ^ n = algebraMap A B a ∧
      z - k x ∈ Set.range (ι(A,p)) := by
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (p : L(A,p)) z
  obtain ⟨a,ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : A)) n y
  rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at ha
  obtain ⟨r,hr⟩ := ha
  obtain ⟨x,hx⟩ := ((hp.pow n).dvd : (p : B) ^ n ∣ algebraMap A B a)
  rw [mul_comm] at hx
  have hx := hx.symm
  refine ⟨x,a,n,hx,r,?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (p : L(A,p)) (S := C(A,p))).pow n).mul_right_cancel
  rw [sub_mul,hy,← map_pow,← map_mul,mul_comm r,← hr,map_sub]
  have ht := congrArg k hx
  rw [map_mul,map_pow,map_natCast,k.commutes] at ht
  rw [map_pow,map_natCast,ht,← IsScalarTower.algebraMap_apply A L(A,p) C(A,p)]

theorem other_integral {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (k : B →ₐ[A] C(A,q)) (x : B) (a : A) (n : ℕ)
    (hx : x * (p : B) ^ n = algebraMap A B a) : k x ∈ Set.range (ι(A,q)) := by
  have hu := (unit_at_other A hp hq hne).pow n
  obtain ⟨y,hy⟩ := (hu.dvd : (p : L(A,q)) ^ n ∣ algebraMap A L(A,q) a)
  rw [mul_comm] at hy
  have hy := hy.symm
  refine ⟨y,(hu.map (ι(A,q))).mul_right_cancel ?_⟩
  rw [← map_mul,hy,← IsScalarTower.algebraMap_apply A L(A,q) C(A,q),map_pow,map_natCast]
  have ht := congrArg k hx
  rw [map_mul,map_pow,map_natCast,k.commutes] at ht
  exact ht.symm

end Masullo.ADII.Scholze.Patching
