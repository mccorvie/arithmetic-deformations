module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Lemmas

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. A first-order test on the
closed fibre. Extend a tangent vector to a path modulo Xᵖ, differentiate
along the path, then extract the coefficient of X^(p-1). This annihilates
exact differentials and detects the inverse Cartier symbol. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Polynomial TrivSqZeroExt

universe u

section Coefficients

variable {R T : Type u} [CommRing R] [CommRing T] (p : ℕ) [hp : Fact p.Prime]

private theorem pow_add (ht : (p : T) = 0) (x y : T) :
    (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨a, ha⟩ := exists_add_pow_prime_eq hp.out x y
  rwa [ht, zero_mul, zero_mul, zero_mul, add_zero] at ha

private theorem coeff_power (ht : (p : T) = 0) (z : T[X]) :
    (z ^ p).coeff p = z.coeff 1 ^ p := by
  have hp' := hp.out.pos
  have ht' : (p : T[X]) = 0 := by rw [← C_eq_natCast, ht, C_0]
  induction z using Polynomial.induction_on' with
  | add a b ha hb => rw [pow_add p ht', coeff_add, ha, hb, coeff_add, pow_add p ht]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
    by_cases h : n = 1
    · simp only [h, one_mul, ↓reduceIte]
    have h' : p ≠ n * p := fun e => h (Nat.eq_of_mul_eq_mul_right hp' (e.symm.trans
      (one_mul p).symm))
    simp only [h', Ne.symm h, ↓reduceIte, zero_pow hp.out.ne_zero]

/-- The X^(p-1) coefficient of z^(p-1) dz is the p-th power of the
linear coefficient. Cancel p before reduction on a polynomial lift. -/
theorem cartier_coefficient (q : R →+* T) (hq : Function.Surjective q)
    (hr : IsLeftRegular (p : R)) (ht : (p : T) = 0) (z : T[X]) :
    (z ^ (p-1) * derivative z).coeff (p-1) = z.coeff 1 ^ p := by
  rw [← coeff_power p ht]
  obtain ⟨f,rfl⟩ := Polynomial.map_surjective q hq z
  have he : (f ^ (p-1) * derivative f).coeff (p-1) = (f ^ p).coeff p := by
    have h := coeff_derivative (f ^ p) (p-1)
    rw [derivative_pow, mul_assoc, coeff_C_mul, ← Nat.cast_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.out.pos, mul_comm _ (p : R)] at h
    exact hr h
  rw [derivative_map, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map, he,
    ← Polynomial.map_pow, coeff_map]

local notation "P" => Ideal.span {(X : T[X]) ^ p}
local notation "U" => T[X] ⧸ P
local notation "q" => Ideal.Quotient.mk P

private def tangent (ht : (p : T) = 0) : U →+* DualNumber U := by
  let f : T[X] →+* DualNumber U :=
    { toFun := fun z => ⟨q z, q (derivative z)⟩
      map_zero' := TrivSqZeroExt.ext (map_zero _) (by
        change q (derivative 0) = 0
        rw [map_zero, map_zero])
      map_one' := TrivSqZeroExt.ext (map_one _) (by
        change q (derivative 1) = 0
        rw [derivative_one, map_zero])
      map_add' := fun x y => TrivSqZeroExt.ext (map_add _ _ _) (by
        change q (derivative (x+y)) = q (derivative x) + q (derivative y)
        rw [map_add, map_add])
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul _ _ _) (by
        change q (derivative (x*y)) = q x * q (derivative y) + q (derivative x) * q y
        rw [derivative_mul, map_add, map_mul, map_mul]
        ac_rfl) }
  refine Ideal.Quotient.lift P f ((Ideal.span_singleton_le_iff_mem _).mpr
    (RingHom.mem_ker.mpr ?_))
  apply TrivSqZeroExt.ext
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  change q (derivative (X ^ p)) = 0
  rw [derivative_X_pow, ht, C_0, zero_mul, map_zero]

private theorem tangent_mk (ht : (p : T) = 0) (z : T[X]) :
    tangent p ht (q z) = ⟨q z, q (derivative z)⟩ := rfl

private def readCoeff (i : ℕ) (hi : i < p) : U →ₗ[T] T :=
  ((P).restrictScalars T).liftQ (lcoeff T i) (by
    intro f hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [LinearMap.mem_ker, lcoeff_apply, coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)])

private theorem readCoeff_mk (i : ℕ) (hi : i < p) (z : T[X]) :
    readCoeff p i hi (q z) = z.coeff i := rfl

end Coefficients

section Path

variable {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
    [Algebra k R] [Algebra.Smooth k R]

private theorem lift_path {V : Type u} [CommRing V] (b : R →+* V)
    (δ : Derivation k R R) (t : V) (ht : IsNilpotent t) :
    ∃ F : R →+* V, (∀ a, F (algebraMap k R a) = b (algebraMap k R a)) ∧
      ∀ x, t ^ 2 ∣ F x - (b x + b (δ x) * t) := by
  let I := Ideal.span {t ^ 2}
  let Q := Ideal.Quotient.mk I
  let := (b.comp (algebraMap k R)).toAlgebra
  have ht' : Q t ^ 2 = 0 := (map_pow Q _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let F : R →ₐ[k] V ⧸ I :=
    { toFun := fun x => Q (b x + b (δ x) * t)
      map_zero' := by simp only [map_zero, zero_mul, zero_add]
      map_one' := by simp only [map_one, Derivation.map_one_eq_zero, map_zero, zero_mul, add_zero]
      map_add' := by
        intro x y
        simp only [map_add, add_mul]
        abel
      map_mul' := by
        intro x y
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
        have aux (a b c d z : V ⧸ I) (hz : z^2 = 0) :
            a*c + (a*d + c*b)*z = (a + b*z)*(c + d*z) := by
          linear_combination -b*d*hz
        exact aux _ _ _ _ _ ht'
      commutes' := fun a => by
        rw [Derivation.map_algebraMap, map_zero, zero_mul, add_zero]
        rfl }
  have hn : IsNilpotent I := by
    obtain ⟨n, hn⟩ := ht
    exact ⟨n, by rw [show I = _ from rfl, Ideal.span_singleton_pow, ← pow_mul, mul_comm,
      pow_mul, hn, zero_pow (by decide : 2 ≠ 0), Ideal.span_singleton_zero]; rfl⟩
  let G := Algebra.FormallySmooth.lift I hn F
  exact ⟨G.toRingHom, G.commutes, fun x => Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (Algebra.FormallySmooth.mk_lift I hn F x))⟩

variable (p : ℕ) [hp : Fact p.Prime]
local notation "P" => Ideal.span {(X : T[X]) ^ p}
local notation "U" => T[X] ⧸ P
local notation "q" => Ideal.Quotient.mk P
local notation "c" => RingHom.comp (q) (C : T →+* T[X])

private theorem path (δ : Derivation k R R) (r : R →+* T) (ht : (p : T) = 0) :
    ∃ F : R →+* U, (∀ a, F (algebraMap k R a) = c (r (algebraMap k R a))) ∧
      ∀ x, F x ^ p = c (r x ^ p) ∧
        ∀ z, F x = q z → z.coeff 1 = r (δ x) := by
  have hx : q X ^ p = 0 := (map_pow (q) _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨F,hb,hf⟩ := lift_path ((c).comp r) δ (q X) ⟨p,hx⟩
  have hu : (p : U) = 0 := (map_natCast (c) p).symm.trans (by rw [ht, map_zero])
  refine ⟨F, hb, fun x => ?_⟩
  obtain ⟨y,hy⟩ := hf x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : F x = q (C (r x) + C (r (δ x)) * X + X ^ 2 * v) := by
    rw [map_add, map_add, map_mul, map_mul, map_pow, add_comm _ (q X ^ 2 * q v)]
    exact sub_eq_iff_eq_add.mp hy
  constructor
  · rw [he, map_add, map_add, map_mul, map_mul, map_pow, pow_add p hu, pow_add p hu,
      mul_pow, mul_pow, ← pow_mul, mul_comm 2, pow_mul, hx, mul_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, add_zero, map_pow (c)]
    rfl
  intro z hz
  rw [he] at hz
  have h := congrArg (readCoeff p 1 hp.out.one_lt) hz
  rw [readCoeff_mk, readCoeff_mk, coeff_add, coeff_add, coeff_C, coeff_mul_X,
    coeff_C_zero, coeff_X_pow_mul', ite_eq_right (by decide : ¬ 2 ≤ 1), add_zero,
    ite_eq_right (by decide : 1 ≠ 0), zero_add] at h
  exact h.symm

/-- A tangent vector on R determines a dual-number test after passing to
R/p. Its residue functional kills derivatives, is linear over constants
and takes x^(p-1) dx to the p-th power of the given tangent vector on x. -/
theorem tangent_test (δ : Derivation k R R) (r : R →+* T)
    (hs : Function.Surjective r) (hr : RingHom.ker r = Ideal.span {(p : R)})
    (hpR : IsLeftRegular (p : R)) :
    ∃ (V : Type u) (_ : CommRing V) (b : T →+* V) (f : T →+* DualNumber V) (l : V →+ T),
      (∀ a, f (r (algebraMap k R a)) = inlHom V V (b (r (algebraMap k R a)))) ∧
      (∀ x, (f x).fst ^ p = b (x ^ p)) ∧
      (∀ x z, l (b x * z) = x * l z) ∧
      (∀ x, l (f x).snd = 0) ∧
      ∀ x, l ((f (r x)).fst ^ (p-1) * (f (r x)).snd) = r (δ x) ^ p := by
  have ht : (p : T) = 0 := (map_natCast r p).symm.trans
    (RingHom.mem_ker.mp (hr.symm ▸ Ideal.mem_span_singleton_self _))
  obtain ⟨F,hb,hf⟩ := path p δ r ht
  have hu : (p : U) = 0 := (map_natCast (c) p).symm.trans (by rw [ht, map_zero])
  have hk : RingHom.ker r ≤ RingHom.ker F := by
    rw [hr, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hu]
  let g := RingHom.liftOfSurjective r hs ⟨F, hk⟩
  have hg : ∀ x, g (r x) = F x := RingHom.liftOfSurjective_comp_apply r hs ⟨F,hk⟩
  let l := readCoeff (T := T) p (p-1) (Nat.sub_lt hp.out.pos Nat.one_pos)
  let f := (tangent p ht).comp g
  have ev (x : T) (z : T[X]) (hz : g x = q z) :
      (f x).fst = g x ∧ (f x).snd = q (derivative z) := by
    dsimp only [f, RingHom.comp_apply]
    rw [hz, tangent_mk]
    exact ⟨rfl, rfl⟩
  refine ⟨U, inferInstance, c, f, l.toAddMonoidHom, ?_, ?_, fun x z => ?_, ?_, ?_⟩
  · intro a
    dsimp only [f, RingHom.comp_apply]
    rw [hg, hb, RingHom.comp_apply, tangent_mk, derivative_C, map_zero]
    rfl
  · intro x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (g x)
    rw [(ev x z hz.symm).1]
    obtain ⟨x,rfl⟩ := hs x
    rw [hg, (hf x).1]
  · change l (algebraMap T (U) x * z) = x * l z
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (g x)
    change l (f x).snd = 0
    rw [(ev x z hz.symm).2, readCoeff_mk, coeff_derivative, ← Nat.cast_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.pos, ht, mul_zero]
  · intro x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (g (r x))
    change l _ = _
    rw [(ev _ z hz.symm).1, (ev _ z hz.symm).2, ← hz, ← map_pow, ← map_mul, readCoeff_mk,
      cartier_coefficient p r hs hpR ht, (hf x).2 _ ((hg x).symm.trans hz.symm)]

end Path

end Masullo.ADIV.PrimeComparison.HodgeTateForms
