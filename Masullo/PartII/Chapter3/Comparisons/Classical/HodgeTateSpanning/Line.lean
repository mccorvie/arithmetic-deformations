module

public import Masullo.GeneralBases.PDPoly
public import Mathlib.Algebra.DualNumber
public import StacksFrontier.AlgebraicGeometry.Crystalline.ModuleDifferentials.FirstOrderExtension
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Integration along a divided power line
and the universal divided difference of p-th powers. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open Crystalline TrivSqZeroExt

universe u v

section Polynomial

variable (R : Type u) [CommRing R] (d : ℕ)

/-- The divided power polynomial with its augmentation ideal. -/
@[expose] def disc : DividedPowerRing :=
  .of (PDPoly R d) (PDPoly.augIdeal R d) (PDPoly.gamma R d)

/-- Evaluation in any PD ring, also when the coefficient map carries
some elements into the distinguished ideal. -/
theorem disc_eval (M : DividedPowerRing.{v}) (b : R →+* M)
    (x : Fin d → M) (hx : ∀ i, x i ∈ M.ideal) :
    ∃ f : PDPoly R d →+* M, (PDPoly.gamma R d).IsDPMorphism M.dividedPowers f ∧
      (∀ r, f (algebraMap R (PDPoly R d) r) = b r) ∧
      ∀ i, f (PDPoly.X R d i) = x i := by
  let := b.toAlgebra
  let v := Finsupp.linearCombination R x
  have hv (a : Fin d →₀ R) : v a ∈ M.ideal := by
    rw [show v a = a.sum (fun i r => r • x i) from Finsupp.linearCombination_apply _ a]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (hx i)
  let f := DividedPowerAlgebra.lift M.dividedPowers v hv
  let g : PDPoly R d →+* M := f.toRingHom
  have hf (n : ℕ) (i) :
      g ((PDPoly.gamma R d).dpow n (PDPoly.X R d i)) = M.dividedPowers.dpow n (x i) := by
    change f _ = _
    rw [PDPoly.dpow_X, DividedPowerAlgebra.lift_apply_dp _ hv,
      show v (Finsupp.single i 1) = (1 : R) • x i from Finsupp.linearCombination_single _ _ _,
      one_smul]
  refine ⟨g, ?_, f.commutes, fun i => ?_⟩
  · apply DividedPowers.IsDPMorphism.on_span _ _ (PDPoly.augIdeal_eq_span R d)
    · rintro _ ⟨i,n,hn,rfl⟩
      exact (hf n i).symm ▸ M.dividedPowers.dpow_mem hn.ne' (hx i)
    · rintro m _ ⟨i,n,hn,rfl⟩
      rw [(PDPoly.gamma R d).dpow_comp hn.ne' (PDPoly.X_mem_augIdeal R d i)]
      simp only [map_mul, map_natCast, hf,
        M.dividedPowers.dpow_comp hn.ne' (hx i)]
  · simpa only [(PDPoly.gamma R d).dpow_one (PDPoly.X_mem_augIdeal R d i),
      M.dividedPowers.dpow_one (hx i)] using hf 1 i

end Polynomial

/-- The infinitesimal thickening with divided powers extending those of M. -/
@[expose] def infinitesimal (M : DividedPowerRing.{u}) : DividedPowerRing :=
  .of (DualNumber M) _ (firstOrderExtension_dividedPowers M M).choose

/-- The coefficient inclusion respects the extended divided powers. -/
theorem infinitesimal_inl (M : DividedPowerRing.{u}) :
    M.dividedPowers.IsDPMorphism (infinitesimal M).dividedPowers (inlHom M M) :=
  (firstOrderExtension_dividedPowers M M).choose_spec.2

/-- A function on the divided power line is determined by its constant
and the change under translation by a square-zero parameter. -/
theorem disc_constant {R : Type u} [CommRing R]
    (f : PDPoly R 1 →+* DualNumber (PDPoly R 1))
    (hf : (PDPoly.gamma R 1).IsDPMorphism (infinitesimal (disc R 1)).dividedPowers f)
    (hb : ∀ r, f (algebraMap R (PDPoly R 1) r) = inl (algebraMap R (PDPoly R 1) r))
    (hx : f (PDPoly.X R 1 0) = ⟨PDPoly.X R 1 0,1⟩)
    (w : PDPoly R 1) (hw : (f w).snd = 0) : ∃ r, w = algebraMap R (PDPoly R 1) r := by
  let e := PDPoly.lineBasis R
  have h0 : (f (e 0)).snd = 0 := by rw [show e 0 = 1 from PDPoly.lineBasis_zero _, map_one]; rfl
  have h1 (n : ℕ) : (f (e (n+1))).snd = e n := by
    dsimp only [e]
    erw [PDPoly.lineBasis_apply, hf.map_dpow (PDPoly.X_mem_augIdeal R 1 0),
      hx, PDPoly.lineBasis_apply]
    cases n with
    | zero =>
      erw [(infinitesimal (disc R 1)).dividedPowers.dpow_one
        (show (⟨PDPoly.X R 1 0,1⟩ : DualNumber (PDPoly R 1)) ∈
          (infinitesimal (disc R 1)).ideal from PDPoly.X_mem_augIdeal R 1 0),
        (PDPoly.gamma R 1).dpow_zero (PDPoly.X_mem_augIdeal R 1 0)]
      rfl
    | succ n =>
      exact ((firstOrderExtension_dividedPowers (disc R 1) (disc R 1)).choose_spec.1 (n+2)
        ⟨PDPoly.X R 1 0,1⟩ (by omega) (PDPoly.X_mem_augIdeal R 1 0)).2.trans (mul_one _)
  have step (a : PDPoly R 1) (n : ℕ) : e.repr (f a).snd n = e.repr a (n+1) := by
    obtain ⟨z,rfl⟩ := e.repr.symm.surjective a
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, snd_add, Finsupp.add_apply, ha, hb]
    | single i b =>
      rw [Module.Basis.repr_symm_single, Algebra.smul_def, map_mul, hb, DualNumber.snd_mul,
        snd_inl, fst_inl, zero_mul, add_zero, ← Algebra.smul_def, ← Algebra.smul_def,
        map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self]
      cases i with
      | zero => rw [h0, map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne (Nat.succ_ne_zero _)]
      | succ i => simp only [h1, Module.Basis.repr_self, Finsupp.single_apply, Nat.succ.injEq]
  refine ⟨e.repr w 0, e.ext_elem fun n => ?_⟩
  rw [← mul_one (algebraMap _ _ _), ← Algebra.smul_def,
    ← show e 0 = 1 from PDPoly.lineBasis_zero _, map_smul, Module.Basis.repr_self]
  cases n with
  | zero => rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  | succ i => rw [← step, hw, map_zero, Finsupp.zero_apply, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (Nat.succ_ne_zero _), smul_zero]

section Increment
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- The integral polynomial for the difference of p-th powers divided by p.
The last term uses the divided power, so this also works in characteristic p. -/
def increment (M : DividedPowerRing.{u}) (x y : M) : M :=
  (∑ i ∈ Finset.range p, (y-x)^i * x^(p-i) * ((p.choose i / p : ℕ) : M)) +
  ((p-1).factorial : M) * M.dividedPowers.dpow p (y-x)

/-- Evaluation commutes with the divided difference on nearby pairs. -/
theorem increment_natural {M : DividedPowerRing.{u}} {N : DividedPowerRing.{v}}
    (f : M →+* N) (hf : M.dividedPowers.IsDPMorphism N.dividedPowers f)
    {x y : M} (h : y-x ∈ M.ideal) :
    f (increment p M x y) = increment p N (f x) (f y) := by
  simp only [increment, map_add, map_mul, map_natCast, map_sum, map_pow, hf.map_dpow h, map_sub]

/-- Multiplication by p recovers the ordinary difference, also before reduction. -/
theorem increment_mul (M : DividedPowerRing.{u}) {x y : M} (h : y-x ∈ M.ideal) :
    y^p - x^p = p * increment p M x y := by
  have he : p.factorial = p * (p-1).factorial := by
    have e := Nat.factorial_succ (p-1)
    rwa [Nat.sub_add_cancel hp.out.pos] at e
  have eq := add_pow (y-x) x p
  rw [sub_add_cancel, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, mul_one, ← M.dividedPowers.factorial_mul_dpow_eq_pow h,
    he, Nat.cast_mul, mul_assoc] at eq
  rw [increment, eq, add_sub_right_comm, mul_add, Finset.mul_sum]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.out.pos),
    ← Finset.add_sum_erase (Finset.range p) (fun i =>
      (p : M) * ((y-x)^i * x^(p-i) * ((p.choose i / p : ℕ) : M))) (Finset.mem_range.mpr hp.out.pos)]
  rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.div_eq_of_lt hp.out.one_lt, Nat.cast_zero, mul_zero, mul_zero, zero_add,
    add_sub_cancel_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := hp.out.dvd_choose_self (Finset.mem_erase.mp hi).1
    (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
  rw [mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hd]

private theorem poly_regular (d : ℕ) : IsLeftRegular (p : PDPoly ℤ[X] d) := by
  let e := PDPoly.basis ℤ[X] d
  intro a b h
  apply e.ext_elem
  intro n
  change (p : PDPoly ℤ[X] d) * a = _ * b at h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul] at h
  have hh := congrArg (fun w => e.repr w n) h
  simp only [map_nsmul, Finsupp.smul_apply] at hh
  exact smul_right_injective _ hp.out.ne_zero hh

/-- The divided difference is additive on triples. Prove the identity over
the free two-variable PD algebra before evaluating in a possibly torsion ring. -/
theorem increment_add (M : DividedPowerRing.{u}) {x y z : M}
    (h : y-x ∈ M.ideal) (k : z-y ∈ M.ideal) :
    increment p M x y + increment p M y z = increment p M x z := by
  let D := disc ℤ[X] 2
  let a : PDPoly ℤ[X] 2 := algebraMap ℤ[X] (PDPoly ℤ[X] 2) X
  let b := a + PDPoly.X ℤ[X] 2 0
  let c := b + PDPoly.X ℤ[X] 2 1
  have hb : b-a ∈ D.ideal := by
    unfold b
    rw [add_sub_cancel_left]
    exact PDPoly.X_mem_augIdeal ..
  have hc : c-b ∈ D.ideal := by
    unfold c
    rw [add_sub_cancel_left]
    exact PDPoly.X_mem_augIdeal ..
  have hd : c-a ∈ D.ideal := sub_add_sub_cancel c b a ▸ D.ideal.add_mem hc hb
  have ht : increment p D a b + increment p D b c = increment p D a c := by
    apply poly_regular p 2
    change (p : D) * _ = (p : D) * _
    rw [mul_add, ← increment_mul p _ hb, ← increment_mul p _ hc, ← increment_mul p _ hd]
    abel
  obtain ⟨f,hf,fb,fx⟩ := disc_eval ℤ[X] 2 M (eval₂RingHom (Int.castRingHom M) x)
    ![y-x,z-y] (by intro i; fin_cases i; exact h; exact k)
  have fa : f a = x := (fb X).trans (eval₂_X _ _)
  have fb' : f b = y := by unfold b; rw [map_add, fa, fx]; exact add_sub_cancel _ _
  have fc : f c = z := by unfold c; rw [map_add, fb', fx]; exact add_sub_cancel _ _
  have he := congrArg f ht
  erw [map_add, increment_natural p f hf hb, increment_natural p f hf hc,
    increment_natural p f hf hd, fa, fb', fc] at he
  exact he


/-- The infinitesimal value is the inverse Cartier expression. -/
theorem increment_snd {R : Type u} [CommRing R] {I : Ideal (DualNumber R)}
    (γ : DividedPowers I) (x y : DualNumber R) (hy : y.fst = x.fst)
    (hd : γ.dpow p (y-x) = 0) :
    (increment p (.of (DualNumber R) I γ) x y).snd = x.fst ^ (p-1) * (y.snd - x.snd) := by
  have ht : (y-x)^2 = 0 := by
    rw [sq]
    apply TrivSqZeroExt.ext <;> simp [hy]
  change ((∑ i ∈ Finset.range p, (y-x)^i * x^(p-i) * ((p.choose i / p : ℕ) : DualNumber R)) +
    ((p-1).factorial : DualNumber R) * γ.dpow p (y-x)).snd = _
  rw [hd, mul_zero, add_zero, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hp.out.one_lt)]
  · rw [pow_one, Nat.choose_one_right, Nat.div_self hp.out.pos, Nat.cast_one, mul_one,
      DualNumber.snd_mul, fst_sub, hy, sub_self, zero_mul, zero_add, snd_sub, fst_pow, mul_comm]
  intro i _ hi
  rcases eq_or_ne i 0 with rfl | hi'
  · rw [Nat.choose_zero_right, Nat.div_eq_of_lt hp.out.one_lt, Nat.cast_zero, mul_zero]
  rw [pow_eq_zero_of_le (show 2 ≤ i by omega) ht, zero_mul, zero_mul]

end Increment

end Masullo.ADIV.PrimeComparison.HodgeTateForms
