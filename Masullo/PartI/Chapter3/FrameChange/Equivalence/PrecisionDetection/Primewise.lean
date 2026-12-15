module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PrecisionDetection.Modules
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Diagonal
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1, pp. 31–32, and Complete I.3.5.6.1, pp. 114–115.
In the arithmetic gluing square at a fixed order, membership in the image
of an integral module can be checked on the completed factors at the primes
dividing the denominator. This is the assertion on sections needed to lift
the open composition comparison. -/

public section
noncomputable section

namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))

variable {R : Type} [CommRing R] {d : ℕ}

local notation "Lp(" A "," p ")" => AdicCompletion (Ideal.span {(p : A)}) A
local notation "Cp(" A "," p ")" => Localization.Away (p : Lp(A, p))

section Denominators

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- Regularity of `p` permits cancellation before reducing the completed
identity modulo `p`. -/
private theorem prime_dvd_of_completed (p : ℕ) (hp : IsRegular (p : A))
    (a : A) (y : Lp(A, p))
    (he : algebraMap Lp(A, p) Cp(A, p) (algebraMap A Lp(A, p) a) =
      algebraMap Lp(A, p) Cp(A, p) ((p : Lp(A, p)) * y)) : (p : A) ∣ a := by
  have hr : IsRegular (p : Lp(A, p)) := by
    simpa only [map_natCast] using hp.adicCompletion
  have hi : Function.Injective (algebraMap Lp(A, p) Cp(A, p)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr
      (isRegular_iff_mem_nonZeroDivisors.mp hr))
  let I : Ideal A := Ideal.span {(p : A)}
  have h := congrArg (AdicCompletion.evalₐ I 1) (hi he)
  have h0 : Ideal.Quotient.mk (I ^ 1) (p : A) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact Ideal.mem_span_singleton_self _
  have ep : AdicCompletion.evalₐ I 1 (p : Lp(A, p)) = 0 := by
    rw [map_natCast]
    rwa [map_natCast] at h0
  rw [map_mul, ep, zero_mul] at h
  have ha : Ideal.Quotient.mk (I ^ 1) a = 0 := (AdicCompletion.evalₐ_of I 1 a).symm.trans h
  rwa [Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton] at ha

private theorem cancel_prime_denominator (hAB : Function.Injective (algebraMap A B))
    (p : ℕ) (hp : IsUnit (p : B)) (x : B)
    (k : B →+* Cp(A, p))
    (hk : ∀ a, k (algebraMap A B a) = algebraMap Lp(A, p) Cp(A, p) (algebraMap A Lp(A, p) a))
    (y : Lp(A, p)) (hy : k x = algebraMap Lp(A, p) Cp(A, p) y)
    (n : ℕ) (a : A) (ha : algebraMap A B a = ((p * n : ℕ) : B) * x) :
    ∃ b : A, algebraMap A B b = (n : B) * x := by
  have hr : IsRegular (p : A) := by
    apply (Commute.isRegular_iff fun _ => Commute.all _ _).mpr
    intro u v he
    apply hAB
    apply hp.mul_left_cancel
    simpa only [map_mul, map_natCast] using congrArg (algebraMap A B) he
  obtain ⟨b, rfl⟩ := prime_dvd_of_completed p hr a ((n : Lp(A, p)) * y) (by
    rw [← hk, ha, map_mul, hy, Nat.cast_mul, map_mul, map_natCast, map_natCast, map_mul,
      map_mul, map_natCast, map_natCast, mul_assoc])
  refine ⟨b, hp.mul_left_cancel ?_⟩
  rwa [map_mul, map_natCast, Nat.cast_mul, mul_assoc] at ha

/-- Strip a prime from any nontrivial denominator dividing a power of `N`. -/
private theorem integral_of_completed (N : ℕ) (hN : N ≠ 0) [IsLocalization.Away (N : A) B]
    (hAB : Function.Injective (algebraMap A B)) (x : B)
    (hx : ∀ p : ℕ, p.Prime → p ∣ N → ∃ k : B →+* Cp(A, p),
      (∀ a, k (algebraMap A B a) = algebraMap Lp(A, p) Cp(A, p) (algebraMap A Lp(A, p) a)) ∧
      ∃ y : Lp(A, p), k x = algebraMap Lp(A, p) Cp(A, p) y) :
    ∃ a : A, algebraMap A B a = x := by
  obtain ⟨r, a, ha⟩ := IsLocalization.Away.surj (N : A) x
  suffices ∀ n : ℕ, n ≠ 0 → n ∣ N ^ r → ∀ b : A, algebraMap A B b = (n : B) * x →
      ∃ z : A, algebraMap A B z = x by
    exact this _ (pow_ne_zero r hN) dvd_rfl a (by rw [← ha, map_natCast, Nat.cast_pow, mul_comm])
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hd b hb
    by_cases h1 : n = 1
    · exact ⟨b, by rwa [h1, Nat.cast_one, one_mul] at hb⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
    have hpN := hp.dvd_of_dvd_pow (dvd_trans hpn hd)
    obtain ⟨k, hk, y, hy⟩ := hx p hp hpN
    obtain ⟨s, rfl⟩ := hpn
    have hs : s ≠ 0 := right_ne_zero_of_mul hn
    have hunit : IsUnit (p : B) := by
      rw [← map_natCast (algebraMap A B)]
      exact IsLocalization.Away.isUnit_of_dvd (N : A) (Nat.cast_dvd_cast hpN)
    obtain ⟨z, hz⟩ := cancel_prime_denominator hAB p hunit x k hk y hy s b hb
    exact ih s (by simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hs)) hs
      (dvd_trans (dvd_mul_left s p) hd) z hz

end Denominators

section Coordinates

variable {A B C M : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  [Algebra A C] [AddCommGroup M] [Module A M]

private def coord (B : Type) [CommRing B] [Algebra A B] (l : M →ₗ[A] A) :
    B ⊗[A] M →ₗ[A] B :=
  (TensorProduct.rid A B).toLinearMap ∘ₗ l.lTensor B

private theorem coord_map (k : B →ₐ[A] C) (l : M →ₗ[A] A) (x : B ⊗[A] M) :
    coord C l (k.toLinearMap.rTensor M x) = k (coord B l x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [coord, LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, map_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem coord_pi {n : ℕ} (g : M →ₗ[A] Fin n → A) (i : Fin n) (x : B ⊗[A] M) :
    TensorProduct.rid A B ((TensorProduct.piRight A A B (fun _ : Fin n => A)
        (g.lTensor B x)) i) = coord B ((LinearMap.proj i) ∘ₗ g) x := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, map_add, map_add, hx, hy]

private theorem integral_of_coords [Module.Finite A M] [Module.Projective A M] (x : B ⊗[A] M)
    (hx : ∀ l : M →ₗ[A] A, ∃ a : A, algebraMap A B a = coord B l x) :
    ∃ v : M, (1 : B) ⊗ₜ[A] v = x := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  choose y hy using fun i : Fin n => hx ((LinearMap.proj i) ∘ₗ g)
  have he : (1 : B) ⊗ₜ[A] y = g.lTensor B x := by
    apply (TensorProduct.piRight A A B (fun _ : Fin n => A)).injective
    funext i
    apply (TensorProduct.rid A B).injective
    rw [coord_pi, ← hy, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
      TensorProduct.rid_tmul, Algebra.smul_def, mul_one]
  refine ⟨f y, ?_⟩
  rw [← LinearMap.lTensor_tmul, he, ← LinearMap.lTensor_comp_apply, hfg,
    LinearMap.lTensor_id_apply]

end Coordinates

namespace QObj

variable {F : ZFrame d R}

private theorem injective_of_kernel {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (h : ∀ a, f a = 0 → a = 0) : Function.Injective f :=
  (injective_iff_map_eq_zero f).mpr h

private theorem trunc_injective (F : ZFrame d R) (m : ℕ) :
    Function.Injective (algebraMap Am(R, m) Bm(R, m)) := by
  apply injective_of_kernel
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((precMap_eq_zero_iff F m b).mp ha)

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, (I.3.5.7.7). An open vector is integral
if its image on each rational overlap agrees with a vector over the
corresponding completed ring. Only the primes dividing the factorial enter.
All maps to the overlaps are over the completed constant lift. -/
theorem exists_precOf_of_completed (X : QObj F) (m : ℕ) (x : precTensor R m X.M)
    (hx : ∀ p : ℕ, p.Prime → p ∣ (m + 1).factorial →
      ∃ (k : Bm(R, m) →ₐ[Ah(R)] Cp(Am(R, m), p)) (y : Lp(Am(R, m), p) ⊗[Ah(R)] X.M),
        k.toLinearMap.rTensor X.M x =
          (IsScalarTower.toAlgHom Ah(R) Lp(Am(R, m), p) Cp(Am(R, m), p)).toLinearMap.rTensor X.M y) :
    ∃ v : X.M, precOf m v = x := by
  have := X.finite
  have := X.projective
  refine integral_of_coords (A := Ah(R)) (B := Bm(R, m)) (M := X.M) x fun l => ?_
  have h : ∃ a : Am(R, m), algebraMap Am(R, m) Bm(R, m) a = coord Bm(R, m) l x := by
    refine integral_of_completed (m + 1).factorial (Nat.factorial_ne_zero _)
      (trunc_injective F m) _ ?_
    intro p hp hd
    obtain ⟨k, y, hy⟩ := hx p hp hd
    refine ⟨k.toRingHom, ?_, coord Lp(Am(R, m), p) l y, ?_⟩
    · intro a
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact k.commutes a
    · let ι := IsScalarTower.toAlgHom Ah(R) Lp(Am(R, m), p) Cp(Am(R, m), p)
      exact (coord_map k l x).symm.trans ((congrArg (coord Cp(Am(R, m), p) l) hy).trans
        (coord_map ι l y))
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨b, ha⟩

/-- Paper: Complete Theorem I.3.5.6.1, p. 110. Membership in the image of `precOf`
is equivalent to integrality on the finitely many completed factors of
(9.5.2). The overlap ring maps exist even at zero precision. -/
theorem exists_precOf_iff_completed (X : QObj F) (m : ℕ) (x : precTensor R m X.M) :
    (∃ v : X.M, precOf m v = x) ↔
    ∀ p : ℕ, p.Prime → p ∣ (m + 1).factorial →
      ∃ (k : Bm(R, m) →ₐ[Ah(R)] Cp(Am(R, m), p)) (y : Lp(Am(R, m), p) ⊗[Ah(R)] X.M),
        k.toLinearMap.rTensor X.M x =
          (IsScalarTower.toAlgHom Ah(R) Lp(Am(R, m), p) Cp(Am(R, m), p)).toLinearMap.rTensor X.M y := by
  refine ⟨?_, X.exists_precOf_of_completed m x⟩
  rintro ⟨v, rfl⟩ p hp _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, _, _, _, k, -, hk, -⟩ := exists_self_diagonal_test F p m
  let f : Bm(R, m) →ₐ[Ah(R)] Cp(Am(R, m), p) :=
    { k with commutes' := fun a => RingHom.congr_fun hk a }
  refine ⟨f, (1 : Lp(Am(R, m), p)) ⊗ₜ[Ah(R)] v, ?_⟩
  rw [precOf, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, map_one, map_one]

end QObj

end Masullo.ADII.Scholze
