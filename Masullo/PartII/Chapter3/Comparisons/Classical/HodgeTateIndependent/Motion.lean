module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Exterior
public import Mathlib.RingTheory.Smooth.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateIndependent.Cartier
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Realize a finite family of tangent vectors simultaneously over a truncated
polynomial algebra. The correction modulo a square from
`Sec5b_HodgeTateEvaluation_Smooth` is applied once, to prescribe just
the constant and linear coefficients. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateEvaluation

open MvPolynomial HodgeTateCartier

universe u

section Linear

variable {k R U W : Type u} [CommRing k] [CommRing R] [CommRing U] [Fintype W]
    [Algebra k R] [Algebra k U] (f : R →ₐ[k] U) (δ : W → Derivation k R R) (v : W → U)

private def tangent (a : R) : U := ∑ i, v i * f (δ i a)

private theorem tangent_mem (a : R) :
    tangent f δ v a ∈ Ideal.span (Set.range v) :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)

private theorem tangent_mul (a c : R) :
    tangent f δ v (a*c) = f a * tangent f δ v c + f c * tangent f δ v a := by
  simp only [tangent, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def firstOrder :
    R →ₐ[k] U ⧸ (Ideal.span (Set.range v) ^ 2 : Ideal U) where
  toFun a := Ideal.Quotient.mk _ (f a + tangent f δ v a)
  map_zero' := by simp only [tangent, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  map_one' := by
    simp only [tangent, map_one, Derivation.map_one_eq_zero, map_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
  map_add' a c := by
    simp only [tangent, map_add, mul_add, Finset.sum_add_distrib]
    abel
  map_mul' a c := by
    rw [← map_mul, Ideal.Quotient.eq, map_mul, tangent_mul]
    have e : f a * f c + (f a * tangent f δ v c + f c * tangent f δ v a) -
        (f a + tangent f δ v a) * (f c + tangent f δ v c) =
        -(tangent f δ v a * tangent f δ v c) := by ring
    rw [e, sq]
    exact Submodule.neg_mem _ (Ideal.mul_mem_mul (tangent_mem f δ v a) (tangent_mem f δ v c))
  commutes' a := by
    simp only [tangent, Derivation.map_algebraMap, map_zero, mul_zero, Finset.sum_const_zero,
      add_zero, AlgHom.commutes]
    rfl

variable {T : Type u} [CommRing T] [Algebra T U]

private theorem linear_part (aug : U →+* T) (hx : ∀ i, aug (v i) = 0)
    (D : Derivation T U U) {z : U} (hz : z ∈ Ideal.span (Set.range v) ^ 2) :
    aug (D z) = 0 := by
  have h : Ideal.span (Set.range v) ≤ RingHom.ker aug := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RingHom.mem_ker.mpr (hx i)
  rw [sq] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha c hc
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingHom.mem_ker.mp (h ha), RingHom.mem_ker.mp (h hc), zero_mul, zero_mul, add_zero]
  · intro a c ha hc
    rw [map_add, map_add, ha, hc, add_zero]

private theorem read_linear [DecidableEq W] (aug : U →+* T)
    (D : W → Derivation T U U) (hv : ∀ i j, D i (v j) = if j = i then 1 else 0)
    (hc : ∀ i a, D i (f a) = 0) (i : W) (a : R) :
    aug (D i (f a + tangent f δ v a)) = aug (f (δ i a)) := by
  simp only [tangent, map_add, hc, zero_add, map_sum, Derivation.leibniz, hv,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem realize [DecidableEq W] [Algebra.FormallySmooth k R]
    (hn : IsNilpotent (Ideal.span (Set.range v) : Ideal U))
    (aug : U →+* T) (hx : ∀ i, aug (v i) = 0)
    (D : W → Derivation T U U) (hv : ∀ i j, D i (v j) = if j = i then 1 else 0)
    (hc : ∀ i a, D i (f a) = 0) :
    ∃ g : R →ₐ[k] U, (∀ a, aug (g a) = aug (f a)) ∧
      ∀ i a, aug (D i (g a)) = aug (f (δ i a)) := by
  let I : Ideal U := Ideal.span (Set.range v)
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_lift (I^2) (hn.pow_of_pos (by decide : 2 ≠ 0))
    (firstOrder f δ v)
  have he (a : R) : g a - (f a + tangent f δ v a) ∈ I^2 :=
    Ideal.Quotient.eq.mp (DFunLike.congr_fun hg a)
  refine ⟨g,fun a => ?_,fun i a => ?_⟩
  · have h : I ≤ RingHom.ker aug := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact RingHom.mem_ker.mpr (hx i)
    have e := RingHom.mem_ker.mp (h (Ideal.pow_le_self (by decide : 2 ≠ 0) (he a)))
    rwa [map_sub, map_add, RingHom.mem_ker.mp (h (tangent_mem f δ v a)), add_zero,
      sub_eq_zero] at e
  · have e := linear_part v aug hx (D i) (he a)
    rwa [map_sub, map_sub, sub_eq_zero, read_linear f δ v aug D hv hc] at e

end Linear

section Motion

variable {k R T W : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra k R]
    [Algebra.FormallySmooth k R] [Fintype W] [LinearOrder W]
    (p : ℕ) [hp : Fact p.Prime]

local notation "y" => (0 : W → T)
local notation "U" => MvPolynomial W T ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "b" => algebraMap T U

/-- Lift the residue point together with any finite family of relative
derivations to the zero-root algebra. The lift fixes the base, sends
p-th powers to constants and has the specified derivatives at zero. -/
theorem tangentMotion (r : R →+* T) (hr : Function.Surjective r)
    (hk : RingHom.ker r = Ideal.span {(p : R)}) (ht : (p : T) = 0)
    (aug : U →+* T) (hb : ∀ a : T, aug (b a) = a) (hx : ∀ i : W, aug (x i) = 0)
    (δ : W → Derivation k R R) :
    ∃ l : T →+* U, (∀ z, l (r (algebraMap k R z)) = b (r (algebraMap k R z))) ∧
      (∀ a, l a ^ p = b (a ^ p)) ∧
      ∀ i a, aug (partials p y ht i (l (r a))) = r (δ i a) := by
  let v (i : W) := x i
  have hn : IsNilpotent (Ideal.span (Set.range v) : Ideal U) := by
    have fg : (Ideal.span (Set.range v) : Ideal U).FG := Submodule.fg_span (Set.finite_range _)
    apply fg.isNilpotent_iff_le_nilradical.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨p, ?_⟩
    rw [truncated_pow p ht aug hb hx, show aug (v i) = 0 from hx i,
      zero_pow hp.out.ne_zero, map_zero]
    exact Submodule.zero_mem _
  let m := (b).comp r
  let := (m.comp (algebraMap k R)).toAlgebra
  let f : R →ₐ[k] U := { m with commutes' := fun _ => rfl }
  obtain ⟨g,hg,hd⟩ := realize f δ v hn aug hx (partials p y ht) (partials_apply p y ht)
    (fun i a => (partials p y ht i).map_algebraMap (r a))
  have hu : (p : U) = 0 := (map_natCast (b) _).symm.trans (by rw [ht, map_zero])
  have h : RingHom.ker r ≤ RingHom.ker g.toRingHom := by
    rw [hk, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hu]
  let l := RingHom.liftOfSurjective r hr ⟨g.toRingHom,h⟩
  have hl (a) : l (r a) = g a := RingHom.liftOfSurjective_comp_apply r hr ⟨_,h⟩ a
  refine ⟨l,fun z => (hl _).trans (g.commutes z),fun a => ?_,fun i a => ?_⟩
  · obtain ⟨a,rfl⟩ := hr a
    rw [hl, truncated_pow p ht aug hb hx, hg, show aug (f a) = r a from hb _]
  · rw [hl, hd]
    exact hb _

end Motion

end Masullo.ADIV.PrimeComparison.HodgeTateEvaluation
