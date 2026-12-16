module

public import Masullo.AppendixA.Relative.Construction.IntegralReduction
public import Masullo.AppendixA.Relative.Construction.IntegralSurjective
public import Masullo.AppendixA.Relative.Construction.IntegralFirst

/-! Complete A.7.3.6, p. 578. Lift primitives in the kernel along
the finite h-filtration with fixed denominator bound N!. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory RelativeTotal RelativeTotal.Precision
open scoped TensorProduct
local notation "S" => Polynomial ℤ
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "hA" => algebraMap S (A) h
local notation "Am[" n "]" => (A) ⧸ (Ideal.span {hA} ^ n)
local notation "B[" n "," N "]" => Localization.Away ((Nat.factorial N : ℕ) : Am[n])
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (relativeComplex F) E
local notation "W" => Functor.obj (relDeRham R) E
local notation "cmp(" h ")" => NatTrans.app (integralComparison F (lattice F h)) E

private theorem zero_exact {N : ℕ} (h : 0 ≤ N) : KernelExact (cmp(h)) := by
  have he : (1 : B[0,N]) = 0 := by
    simpa only [pow_zero] using coefficient_nil R 0 N
  intro i x _ _
  have hx : x = 0 := (one_smul (B[0,N]) x).symm.trans
    ((congrArg (· • x) he).trans (zero_smul _ _))
  exact ⟨0, map_zero _, (map_zero _).trans hx.symm⟩

private theorem step_exact {m N : ℕ} (h : m+1 ≤ N) (hm : m ≤ N)
    (h₁ : 1 ≤ N) (ih : KernelExact (cmp(hm))) : KernelExact (cmp(h)) := by
  obtain ⟨u, hu⟩ := coefficient_lift R (Nat.le_succ m) (le_refl N)
  obtain ⟨v, hv⟩ := coefficient_lift R (Nat.succ_pos m) (le_refl N)
  have first : KernelExact (cmp(h₁)) :=
    (quasi_iff_kernel _ (integral_surjective F (lattice F h₁) E)).mp (integral_first F E h₁)
  have ann (i : ℕ) := FiniteLayer.annihilators hA N.factorial (constIncl R)
    (fun k => coefficient R k N) rfl m v hv ((K).X i) ((W).X i)
    (parameter_regular R) (relativeComplex_regular F E i) (forms_flat E i)
  intro i
  exact kernel_step_at (integral_surjective F (lattice F h) E)
    (reduction F E h hm (Nat.le_succ m) u hu)
    (reduction F E h h₁ (Nat.succ_pos m) v hv)
    (fun n => (ann n).1) (fun n => (ann n).2) i (ih i) (first i)

/-- Exactness of the integral kernel at every order up to the bound. -/
theorem integral_kernel {m N : ℕ} (h : m ≤ N) : KernelExact (cmp(h)) := by
  induction m with
  | zero => exact zero_exact F E h
  | succ m ih =>
    have hm := (Nat.le_succ m).trans h
    exact step_exact F E h hm (le_trans (Nat.succ_pos m) h) (ih hm)

/-- Paper: Complete Theorem A.7.3.6, p. 578. Modulo hᵐ after inverting
N! for N ≥ m, the comparison of the actual normalized complex to
relative forms is a quasi-isomorphism. In particular one may take N=m. -/
theorem integral_quasi {m N : ℕ} (h : m ≤ N) : QuasiIso (cmp(h)) :=
  (quasi_iff_kernel _ (integral_surjective F (lattice F h) E)).mpr (integral_kernel F E h)

end Masullo.ADI.Scholze.Construction.IntegralOrbit
