module

public import Masullo.PartII.Chapter3.PrimewiseComparison.RootBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Algebra.CharP.Lemmas

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Construct the detecting frame for a system of functions with dual
derivations on a smooth chart. Correct their values modulo successive
squares of a nilpotent ideal, using only formal smoothness. This allows
the polynomial presentation to have additional, dependent generators. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open MvPolynomial

universe u

section Correction

variable {k R A W : Type u} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Fintype W] [DecidableEq W]
    (v : W → R) (D : W → Derivation k R R) (x : W → A)

private def adjust (f : R →ₐ[k] A) (a : R) : A :=
  ∑ i, (x i - f (v i)) * f (D i a)

private theorem adjust_mem (f : R →ₐ[k] A) (I : Ideal A) (h : ∀ i, x i - f (v i) ∈ I) (a : R) :
    adjust v D x f a ∈ I :=
  I.sum_mem fun i _ => I.mul_mem_right _ (h i)

private theorem adjust_leibniz (f : R →ₐ[k] A) (a b : R) :
    adjust v D x f (a*b) = f a * adjust v D x f b + f b * adjust v D x f a := by
  simp only [adjust, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def corrected (f : R →ₐ[k] A) (I : Ideal A) (h : ∀ i, x i - f (v i) ∈ I) :
    R →ₐ[k] A ⧸ (I^2 : Ideal A) where
  toFun a := Ideal.Quotient.mk _ (f a + adjust v D x f a)
  map_zero' := by simp only [adjust, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  map_one' := by
    simp only [adjust, map_one, Derivation.map_one_eq_zero, map_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
  map_add' a b := by
    simp only [adjust, map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_mul' a b := by
    rw [← map_mul, Ideal.Quotient.eq, map_mul, adjust_leibniz]
    have e : f a * f b + (f a * adjust v D x f b + f b * adjust v D x f a) -
        (f a + adjust v D x f a) * (f b + adjust v D x f b) =
        -(adjust v D x f a * adjust v D x f b) := by ring
    rw [e, sq]
    exact Submodule.neg_mem _ (Ideal.mul_mem_mul (adjust_mem v D x f I h a)
      (adjust_mem v D x f I h b))
  commutes' a := by
    simp only [adjust, Derivation.map_algebraMap, map_zero, mul_zero, Finset.sum_const_zero,
      add_zero, AlgHom.commutes]
    rfl

variable [Algebra.FormallySmooth k R]

private theorem improve (hD : ∀ i j, D i (v j) = if j = i then 1 else 0)
    (f : R →ₐ[k] A) (I : Ideal A) (hn : IsNilpotent I) (h : ∀ i, x i - f (v i) ∈ I) :
    ∃ g : R →ₐ[k] A, (∀ i, x i - g (v i) ∈ I^2) ∧ ∀ a, g a - f a ∈ I := by
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_lift (I^2) (hn.pow_of_pos (by decide : 2 ≠ 0))
    (corrected v D x f I h)
  have he (a) : g a - (f a + adjust v D x f a) ∈ I^2 :=
    Ideal.Quotient.eq.mp (DFunLike.congr_fun hg a)
  refine ⟨g,fun i => ?_,fun a => ?_⟩
  · have ha : adjust v D x f (v i) = x i - f (v i) := by
      simp only [adjust, hD, apply_ite f, map_one, map_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hi := he (v i)
    rw [ha, add_sub_cancel] at hi
    rw [← neg_sub]
    exact Submodule.neg_mem _ hi
  have ha : g a - (f a + adjust v D x f a) ∈ I :=
    Ideal.pow_le_self (by decide : 2 ≠ 0) (he a)
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using I.add_mem ha (adjust_mem v D x f I h a)

private theorem prescribe (hD : ∀ i j, D i (v j) = if j = i then 1 else 0)
    (f : R →ₐ[k] A) (I : Ideal A) (hn : IsNilpotent I) (h : ∀ i, x i - f (v i) ∈ I) :
    ∃ g : R →ₐ[k] A, (∀ i, g (v i) = x i) ∧ ∀ a, g a - f a ∈ I := by
  obtain ⟨n,hn⟩ := hn
  have hnil : I^(n+1) = 0 := pow_eq_zero_of_le (Nat.le_succ _) hn
  clear hn
  induction n generalizing f I with
  | zero =>
    rw [pow_one] at hnil
    refine ⟨f,fun i => ?_,fun a => by rw [sub_self]; exact I.zero_mem⟩
    exact (sub_eq_zero.mp (show x i - f (v i) = 0 by
      simpa only [hnil, Ideal.zero_eq_bot, Ideal.mem_bot] using h i)).symm
  | succ n ih =>
    obtain ⟨g,hg,cg⟩ := improve v D x hD f I ⟨_,hnil⟩ h
    have hn : (I^2)^(n+1) = 0 := by
      rw [← pow_mul]
      exact pow_eq_zero_of_le (by omega) hnil
    obtain ⟨t,ht,ct⟩ := ih g (I^2) hg hn
    refine ⟨t,ht,fun a => ?_⟩
    rw [← sub_add_sub_cancel (t a) (g a) (f a)]
    exact I.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) (ct a)) (cg a)

end Correction

section Motion

variable {k R T W : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R]
    [Algebra.FormallySmooth k R] [Fintype W] [DecidableEq W]
    (p : ℕ) [hp : Fact p.Prime] (y : W → T)

local notation "U" => MvPolynomial W T ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "b" => algebraMap T U

private theorem errors (ht : (p : T) = 0) (a : W → T) (ha : ∀ i, y i = a i ^ p) :
    ∃ I : Ideal U, IsNilpotent I ∧ (∀ i, x i - b (a i) ∈ I) ∧
      ∀ r s : U, r - s ∈ I → r^p = s^p := by
  have hu : (p : U) = 0 := (map_natCast (b) p).symm.trans (by rw [ht, map_zero])
  let F : U →+* U :=
    { toFun := (· ^ p)
      map_one' := one_pow p
      map_zero' := zero_pow hp.out.ne_zero
      map_add' := fun r s => by
        obtain ⟨z,hz⟩ := exists_add_pow_prime_eq hp.out r s
        rwa [hu, zero_mul, zero_mul, zero_mul, add_zero] at hz
      map_mul' := fun r s => mul_pow r s p }
  let e (i : W) := x i - b (a i)
  let I := Ideal.span (Set.range e)
  have hi : I ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    unfold e
    rw [map_sub, sub_eq_zero]
    change (x i)^p = b (a i)^p
    rw [← map_pow, rootBasis_mk_X_pow, ha, map_pow]
  refine ⟨I,?_,fun i => Ideal.subset_span ⟨i,rfl⟩,fun r s h => ?_⟩
  · have fg : I.FG := Submodule.fg_span (Set.finite_range _)
    apply fg.isNilpotent_iff_le_nilradical.mpr
    intro w hw
    exact ⟨p, RingHom.mem_ker.mp (hi hw)⟩
  · have he := RingHom.mem_ker.mp (hi h)
    rw [map_sub, sub_eq_zero] at he
    exact he

/-- For independent coordinates on a smooth chart, the residue algebra
maps to the root algebra with the selected values exactly equal to the
roots. Every p-th power lands in the coefficient copy of the residue
algebra. The dual derivations need not commute. -/
theorem rootMotion (r : R →+* T) (hr : Function.Surjective r)
    (hk : RingHom.ker r = Ideal.span {(p : R)}) (ht : (p : T) = 0)
    (v : W → R) (hy : ∀ i, y i = r (v i)^p) (D : W → Derivation k R R)
    (hD : ∀ i j, D i (v j) = if j = i then 1 else 0) :
    ∃ l : T →+* U, (∀ i, l (r (v i)) = x i) ∧
      (∀ z, l (r (algebraMap k R z)) = b (r (algebraMap k R z))) ∧
      ∀ a, l a ^ p = b (a ^ p) := by
  obtain ⟨I,hn,hi,he⟩ := errors p y ht (r ∘ v) hy
  let m := (b).comp r
  let := (m.comp (algebraMap k R)).toAlgebra
  let f : R →ₐ[k] U := { m with commutes' := fun _ => rfl }
  obtain ⟨g,hg,hf⟩ := prescribe v D (fun i => x i) hD f I hn hi
  have hu : (p : U) = 0 := (map_natCast (b) p).symm.trans (by rw [ht, map_zero])
  have h : RingHom.ker r ≤ RingHom.ker g.toRingHom := by
    rw [hk, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hu]
  let l := RingHom.liftOfSurjective r hr ⟨g.toRingHom,h⟩
  have hl (a) : l (r a) = g a := RingHom.liftOfSurjective_comp_apply r hr ⟨_,h⟩ a
  refine ⟨l,fun i => (hl _).trans (hg i), fun z => (hl _).trans (g.commutes z),fun a => ?_⟩
  obtain ⟨a,rfl⟩ := hr a
  rw [hl, map_pow]
  exact he _ _ (hf a)

end Motion

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
