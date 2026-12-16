module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Iterate
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Jacobson.Ideal

/-! Complete I.3.5.7, p. 112. Lift a linear functional through the
relative equations by applying the contracting operator at each order. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "P" => MvPolynomial ι A
local notation "j(" K ")" => Ideal.map (C (R := A) (σ := ι)) K

theorem scalar_linear (I : Ideal A) (l : P →ₗ[A] A)
    (x : P) (hx : x ∈ j(I)) : l x ∈ I := by
  change x ∈ (Ideal.map (algebraMap A P) I).restrictScalars A at hx
  rw [← Ideal.smul_top_eq_map] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b _
    rw [map_smul,smul_eq_mul]
    exact I.mul_mem_right _ ha
  · intro a b ha hb
    rw [map_add]
    exact I.add_mem ha hb

variable (I : Ideal A) (J : Ideal B) (π : MvPolynomial ι A →+* B)
  (F : ℕ → MvPolynomial ι A →ₗ[A] A)

private theorem approximate [IsAdicComplete I A]
    (hd : ∀ n : ℕ, ∀ z : B, ∃ x : P, z - π x ∈ J ^ n)
    (hc : ∀ m n : ℕ, m ≤ n → ∀ x y : P, π x - π y ∈ J ^ m → F m x - F n y ∈ I ^ m)
    (z : B) : ∃ a : A, ∀ (n : ℕ) (x : P), z - π x ∈ J ^ n → a - F n x ∈ I ^ n := by
  choose x hx using fun n => hd n z
  obtain ⟨a,ha⟩ := (isPrecomplete_iff (I := I) (M := A)).mp inferInstance
    (fun n => F n (x n)) (by
      intro m n h
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      apply hc m n h
      rw [← sub_sub_sub_cancel_left _ _ z]
      exact Ideal.sub_mem _ (Ideal.pow_le_pow_right h (hx n)) (hx m))
  refine ⟨a,fun n y hy => ?_⟩
  have h := ha n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at h
  rw [← sub_sub_sub_cancel_right _ _ (F n (x n)), ← neg_sub _ a]
  apply Ideal.sub_mem _ (neg_mem h)
  apply hc n n le_rfl
  rw [← sub_sub_sub_cancel_left _ _ z]
  exact Ideal.sub_mem _ (hx n) hy

theorem lift_approximation [IsAdicComplete I A]
    (hπ : ∀ a, π (C a) = algebraMap A B a)
    (hd : ∀ n : ℕ, ∀ z : B, ∃ x : P, z - π x ∈ J ^ n)
    (hc : ∀ m n : ℕ, m ≤ n → ∀ x y : P, π x - π y ∈ J ^ m → F m x - F n y ∈ I ^ m)
    : ∃ r : B →ₗ[A] A, ∀ z (n : ℕ) (x : P), z - π x ∈ J ^ n → r z - F n x ∈ I ^ n := by
  choose f hf using approximate I J π F hd hc
  let r : B →ₗ[A] A := {
    toFun := f
    map_add' := fun x y => by
      apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
      intro n
      obtain ⟨a,ha⟩ := hd n x
      obtain ⟨b,hb⟩ := hd n y
      have h := hf (x+y) n (a+b) (by
        rw [map_add,add_sub_add_comm]
        exact Ideal.add_mem _ ha hb)
      rw [map_add] at h
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top,
        ← sub_sub_sub_cancel_right _ _ (F n a + F n b)]
      apply Ideal.sub_mem _ h
      rw [add_sub_add_comm]
      exact Ideal.add_mem _ (hf _ _ _ ha) (hf _ _ _ hb)
    map_smul' := fun a x => by
      apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
      intro n
      obtain ⟨b,hb⟩ := hd n x
      have h := hf (a • x) n (a • b) (by
        rw [Algebra.smul_def,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,hπ,← mul_sub]
        exact Ideal.mul_mem_left _ _ hb)
      rw [map_smul,smul_eq_mul] at h
      rw [RingHom.id_apply,SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,smul_eq_mul,
        ← sub_sub_sub_cancel_right _ _ (a * F n b), ← mul_sub]
      exact Ideal.sub_mem _ h (Ideal.mul_mem_left _ _ (hf x n b hb)) }
  exact ⟨r,hf⟩

theorem average [IsAdicComplete I A]
    (hπ : ∀ a, π (C a) = algebraMap A B a)
    (hd : ∀ n : ℕ, ∀ z : B, ∃ x : P, z - π x ∈ J ^ n)
    (hc : ∀ m n : ℕ, m ≤ n → ∀ x y : P, π x - π y ∈ J ^ m → F m x - F n y ∈ I ^ m)
    (h1 : F 1 1 = 1) : ∃ r : B →ₗ[A] A, r 1 = 1 := by
  obtain ⟨r,hf⟩ := lift_approximation I J π F hπ hd hc
  have hr : IsUnit (r 1) := by
    have h := hf 1 1 1 (by rw [map_one,sub_self]; exact Ideal.zero_mem _)
    rw [pow_one,h1] at h
    exact Ideal.isUnit_of_sub_one_mem_jacobson _ (IsAdicComplete.le_jacobson I h)
  obtain ⟨u,hu⟩ := hr
  exact ⟨(↑(u⁻¹) : A) • r, by rw [LinearMap.smul_apply,smul_eq_mul,← hu,Units.inv_mul]⟩

theorem scalar_retraction [IsAdicComplete I A]
    (hπ : ∀ a, π (C a) = algebraMap A B a)
    (hd : ∀ n : ℕ, ∀ z : B, ∃ x : P, z - π x ∈ J ^ n)
    (L : Ideal P) (hk : ∀ n : ℕ, ∀ x, π x ∈ J ^ n → x ∈ j(I ^ n) ⊔ L)
    (u : P →ₗ[A] P) (hs : ∀ x, u x - x ∈ L) (hc : ∀ x ∈ L, u x ∈ j(I) * L)
    (l : P →ₗ[A] A) (hl : l (u 1) = 1) :
    ∃ r : B →ₗ[A] A, r 1 = 1 := by
  refine average I J π (fun n => l.comp (u ^ n)) hπ hd ?_ ?_
  · intro m n hm x y h
    rw [LinearMap.comp_apply,LinearMap.comp_apply, ← map_sub]
    exact scalar_linear _ _ _ (iterate_compatible I L u hs hc hm x y
      (hk _ _ (by rw [map_sub]; exact h)))
  · rw [LinearMap.comp_apply, pow_one, hl]

end Masullo.ADII.Scholze.TaylorCrystal.Relative
