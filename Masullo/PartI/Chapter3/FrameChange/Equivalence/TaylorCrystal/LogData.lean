module

public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm
public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm.Connection
public import Masullo.PartI.Chapter3.CompletedCrystals.FiniteLogarithm.Inverse
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Complete I.3.5.7. Divided logarithms over a coefficient ring with
nilpotent h and denominators through (m+1)!. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

structure LogData (m : ℕ) (B : Type) [CommRing B] where
  h : B
  inv : ℕ → B
  u : B
  w : B
  nil : h^m = 0
  cancel : ∀ k : ℕ, 0 < k → k ∣ (m + 1).factorial → (k : B) * inv k = 1
  series : u = ∑ j ∈ Finset.range m, (-1 : B)^j * h^j * inv (j+1)
  unit : u*w = 1

namespace LogData
variable {m : ℕ} {B C : Type} [CommRing B] [CommRing C]
  {M : Type} [AddCommGroup M] [Module B M]
  (P : LogData m B)

@[expose] def map (f : B →+* C) : LogData m C where
  h := f P.h
  inv n := f (P.inv n)
  u := f P.u
  w := f P.w
  nil := by rw [← map_pow,P.nil,map_zero]
  cancel k hk hd := by rw [← map_natCast f,← map_mul,P.cancel k hk hd,map_one]
  series := by rw [P.series]; simp only [map_sum,map_mul,map_pow,map_neg,map_one]
  unit := by rw [← map_mul,P.unit,map_one]

@[expose] def step (x : B) (D : M →+ M) (n : ℕ) : M →+ M where
  toFun v := D ((fun y => x • D y)^[n] v)
  map_zero' := by rw [congrArg (D : M → M)
    (Function.iterate_fixed (f := fun y => x • D y) (by rw [map_zero,smul_zero]) n),map_zero]
  map_add' v w := by
    let T : M →+ M := x • D
    exact (congrArg D (iterate_map_add T n v w)).trans (map_add D _ _)

def log (x : B) (D : M →+ M) : M →+ M :=
  P.w • ∑ j ∈ Finset.range m, ((-1 : B)^j * P.h^j * P.inv (j+1)) • step x D j

def exp (x : B) (D : M →+ M) : M →+ M :=
  P.u • ∑ j ∈ Finset.range m, ((P.h * P.u)^j * P.inv (j+1).factorial) • step x D j

theorem log_apply (x : B) (D : M →+ M) (v : M) :
    P.log x D v = P.w • ∑ j ∈ Finset.range m, ((-1 : B)^j * P.h^j * P.inv (j+1)) •
      D ((fun y => x • D y)^[j] v) := by
  simp only [log,AddMonoidHom.smul_apply,AddMonoidHom.finsetSum_apply]
  rfl

theorem exp_apply (x : B) (D : M →+ M) (v : M) :
    P.exp x D v = P.u • ∑ j ∈ Finset.range m, ((P.h * P.u)^j * P.inv (j+1).factorial) •
      D ((fun y => x • D y)^[j] v) := by
  simp only [exp,AddMonoidHom.smul_apply,AddMonoidHom.finsetSum_apply]
  rfl

theorem exp_log (x : B) (D : M →+ M) (hD : ∀ v, D (P.h • v) = P.h • D v) :
    P.exp x (P.log x D) = D :=
  (divided_log_exp_inverse m P.inv P.cancel P.h x P.u P.w P.nil P.series P.unit
    (P.log x) (P.exp x) (P.log_apply x) (P.exp_apply x) D hD).1

theorem log_h (x : B) (D : M →+ M) (hD : ∀ v, D (P.h • v) = P.h • D v) (v : M) :
    P.log x D (P.h • v) = P.h • P.log x D v := by
  have he (j : ℕ) : (fun y => x • D y)^[j] (P.h • v) =
      P.h • (fun y => x • D y)^[j] v := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ _ v,ih,hD,smul_comm x]
  rw [log_apply,log_apply,smul_comm P.h P.w]
  apply congrArg (P.w • ·)
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [he,hD,smul_comm P.h]

theorem log_rule (x : B) (D : B →+ B) (T : M →+ M)
    (hd : ∀ a, D (P.h • a) = P.h • D a) (ht : ∀ v, T (P.h • v) = P.h • T v)
    (hl : ∀ a v, T (a • v) = D a • v + a • T v + (P.h * x) • (D a • T v)) :
    ∀ a v, P.log x T (a • v) = P.log x D a • v + a • P.log x T v := by
  have hc (n : ℕ) (hn : n ≤ m+1) := P.cancel n.factorial (Nat.factorial_pos _)
    (Nat.factorial_dvd_factorial hn)
  have hu : IsUnit P.u := ⟨⟨P.u,P.w,P.unit,(mul_comm _ _).trans P.unit⟩,rfl⟩
  have h := divided_exp_leibniz_iff m P.inv hc P.h P.u x P.nil hu (LinearMap.lsmul B M)
    (P.log x D) _ (P.log x T) _ (P.log x T) _ (P.log_h x T ht)
    (P.exp_apply x _) (P.exp_apply x _) (P.exp_apply x _)
  rw [P.exp_log x D hd,P.exp_log x T ht] at h
  exact h.mp hl

end LogData
end Masullo.ADII.Scholze.TaylorCrystal
