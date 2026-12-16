module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Contract
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Iterate
import Mathlib.RingTheory.Polynomial.Quotient

/-! Complete I.3.5.7, p. 112. Regular scalar elements stay regular
on completion by lifting compatible representatives coefficientwise. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial AdicCompletion
variable {B ι : Type} [CommRing B] (I : Ideal B)
local notation "P" => MvPolynomial ι B
local notation "j(" K ")" => Ideal.map (C (R := B) (σ := ι)) K

private theorem cancel_sequence [IsAdicComplete I B] (b : B) (hb : IsRegular b)
    (x : ℕ → B) (hx : ∀ m n, m ≤ n → x m - x n ∈ I ^ m)
    (hk : ∀ n, b * x n ∈ I ^ n) (n : ℕ) : x n ∈ I ^ n := by
  obtain ⟨z,hz⟩ := (isPrecomplete_iff (I := I) (M := B)).mp inferInstance x (by
    intro m n hm
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hx m n hm)
  have he (n) : x n - z ∈ I ^ n := by
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hz n
  have h : b * z = 0 := by
    apply IsHausdorff.haus' (I := I)
    intro m
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, sub_zero]
    have hu := (I ^ m).mul_mem_left b (he m)
    rw [mul_sub] at hu
    simpa only [sub_sub_cancel] using (I ^ m).sub_mem (hk m) hu
  have hz' : z = 0 := hb.left (h.trans (mul_zero _).symm)
  simpa only [hz',sub_zero] using he n

private theorem cancel_polynomial [IsAdicComplete I B] (b : B) (hb : IsRegular b)
    (x : ℕ → P) (hx : ∀ m n, m ≤ n → x m - x n ∈ j(I ^ m))
    (hk : ∀ n, C b * x n ∈ j(I ^ n)) (n : ℕ) : x n ∈ j(I ^ n) := by
  apply mem_map_C_iff.mpr
  intro i
  apply cancel_sequence I b hb (fun n => (x n).coeff i) _ _ n
  · intro m n h
    simpa only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] using mem_map_C_iff.mp (hx m n h) i
  · intro m
    rw [← coeff_C_mul]
    exact mem_map_C_iff.mp (hk m) _

variable (L : Ideal (MvPolynomial ι B))

private theorem quotient_pow (m : ℕ) (x : P) :
    Ideal.Quotient.mk L x ∈ (Ideal.map (Ideal.Quotient.mk L) (j(I))) ^ m ↔ x ∈ j(I ^ m) ⊔ L := by
  rw [← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  exact iff_of_eq (congrArg (fun K => x ∈ j(I ^ m) ⊔ K) (Ideal.mk_ker (I := L)))

private theorem compatible_lift (y : AdicCauchySequence (Ideal.map (Ideal.Quotient.mk L) (j(I))) (P ⧸ L))
    (x : ℕ → P) (hx : ∀ n, Ideal.Quotient.mk L (x n) = y.val n) (m n : ℕ) (hm : m ≤ n) :
    x m - x n ∈ j(I ^ m) ⊔ L := by
  rw [← quotient_pow, map_sub, hx, hx]
  simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using y.property hm

theorem regular_of_contract [IsAdicComplete I B] (u : P →ₗ[B] P)
    (hs : ∀ x, u x - x ∈ L) (hc : ∀ x ∈ L, u x ∈ j(I) * L)
    (b : B) (hb : IsRegular b) :
    IsRegular (AdicCompletion.of (Ideal.map (Ideal.Quotient.mk L) (j(I))) (P ⧸ L) (Ideal.Quotient.mk L (C b))) := by
  suffices ∀ z : AdicCompletion (Ideal.map (Ideal.Quotient.mk L) (j(I))) (P ⧸ L),
      AdicCompletion.of (Ideal.map (Ideal.Quotient.mk L) (j(I))) _ (Ideal.Quotient.mk L (C b)) * z = 0 → z = 0 by
    apply isLeftRegular_iff_isRegular.mp
    intro x y h
    exact sub_eq_zero.mp (this (x-y) (by rw [mul_sub, sub_eq_zero]; exact h))
  intro z hz
  obtain ⟨y,rfl⟩ := AdicCompletion.mk_surjective (Ideal.map (Ideal.Quotient.mk L) (j(I))) _ z
  choose x hx using fun n => Ideal.Quotient.mk_surjective (y.val n)
  have hk (n) : C b * x n ∈ j(I ^ n) ⊔ L := by
    rw [← quotient_pow, map_mul, hx, ← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg (evalₐ (Ideal.map (Ideal.Quotient.mk L) (j(I))) n) hz
    rw [map_mul, evalₐ_of, evalₐ_mk, _root_.map_zero, ← map_mul] at h
    exact h
  have hu (n) : (u ^ n) (x n) ∈ j(I ^ n) := by
    refine cancel_polynomial I b hb (fun n => (u ^ n) (x n))
      (fun m n hm => iterate_compatible I L u hs hc hm _ _
        (compatible_lift I L y x hx m n hm)) ?_ n
    intro m
    have h := iterate_reduce I L u hc m _ (hk m)
    rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, Algebra.smul_def,
      MvPolynomial.algebraMap_eq] at h
    exact h
  apply ext_evalₐ
  intro n
  rw [evalₐ_mk, _root_.map_zero, ← hx, Ideal.Quotient.eq_zero_iff_mem, quotient_pow]
  have h := Ideal.sub_mem (j(I ^ n) ⊔ L) (Ideal.mem_sup_left (hu n))
    (Ideal.mem_sup_right (iterate_sub L u hs n (x n)))
  simpa only [sub_sub_cancel] using h

end Masullo.ADII.Scholze.TaylorCrystal.Relative
