module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Ordinary completion of a flat module

On a Noetherian base there is a uniform bound on the power torsion of
the completing element on a flat module. We use this to lift torsion
from the completion. The generator may be a zero divisor, in particular
on the Cartier fibre of a normalized base.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open scoped TensorProduct
open AdicCompletion hiding map_zero

universe u
variable {R : Type u} [CommRing R] (r : R) (M : Type u) [AddCommGroup M] [Module R M]

private theorem stabilized [IsNoetherianRing R] [Module.Flat R M] :
    ∃ k : ℕ, ∀ x : M, r • (r ^ k • x) = 0 → r ^ k • x = 0 := by
  let f (n : ℕ) := LinearMap.mulLeft R (r ^ n)
  let K : ℕ →o Submodule R R :=
    { toFun := fun n => LinearMap.ker (f n)
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        change r ^ n * x = 0 at hx
        change r ^ (n+1) * x = 0
        rw [pow_succ', mul_assoc, hx, mul_zero] }
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) K
  let F (n : ℕ) := TensorProduct.AlgebraTensorModule.lTensor R M (f n)
  have he : LinearMap.ker (F k) = LinearMap.ker (F (k+1)) := by
    let range (S : Submodule R R) :=
      LinearMap.range (TensorProduct.AlgebraTensorModule.lTensor R M S.subtype)
    dsimp only [F]
    rw [Module.Flat.ker_lTensor_eq, Module.Flat.ker_lTensor_eq]
    exact congrArg range (hk (k+1) (Nat.le_succ _))
  have hm (n : ℕ) (x : M) : x ⊗ₜ[R] (1 : R) ∈ (F n).ker ↔ r ^ n • x = 0 := by
    rw [LinearMap.mem_ker, ← (TensorProduct.rid R M).injective.eq_iff]
    change (TensorProduct.rid R M) (x ⊗ₜ[R] (r ^ n * 1)) = _ ↔ _
    rw [mul_one, TensorProduct.rid_tmul, map_zero]
  refine ⟨k, fun x hx => (hm k x).mp ?_⟩
  rw [he, hm, pow_succ', mul_smul]
  exact hx

local notation "P" => Ideal.span (singleton r : Set R)
local notation "i" => AdicCompletion.of P M
local notation "C" => AdicCompletion P M

private theorem of_zero_iff (x : M) :
    x ∈ LinearMap.ker i ↔ ∀ n : ℕ, ∃ y : M, r ^ n • y = x := by
  rw [ker_of_span_singleton, Submodule.mem_iInf]
  exact forall_congr' fun _ => by
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]

private theorem torsion_lift (x : C) (h : r • x = 0) (n : ℕ) :
    ∃ a : M, r • a = 0 ∧ (i a).val n = x.val n := by
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val (n+1))
  have hb' : (i b).val (n+1) = x.val (n+1) := hb
  have hv : r • b ∈ P ^ (n+1) • (⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change eval P M (n+1) (i (r • b)) = 0
    rw [map_smul, map_smul, eval_apply, hb']
    exact (congrArg (eval P M (n+1)) h).trans (map_zero _)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hv
  obtain ⟨z, -, hz⟩ := hv
  change r ^ (n+1) • z = r • b at hz
  refine ⟨b - r ^ n • z, ?_, ?_⟩
  · rw [smul_sub, ← mul_smul, ← pow_succ', hz, sub_self]
  · have eq := congrArg (transitionMap P M (Nat.le_succ n)) hb'
    rw [transitionMap_comp_eval_apply, transitionMap_comp_eval_apply] at eq
    change eval P M n (i (b - r ^ n • z)) = _
    rw [map_sub, map_sub, eval_apply, eq, eval_of, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero _ |>.mpr (by
        rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
        exact ⟨z, Submodule.mem_top, rfl⟩), sub_zero]

private theorem torsion_range {k : ℕ} (h : ∀ x : M, r • (r ^ k • x) = 0 → r ^ k • x = 0)
    (x : C) (hx : r • x = 0) : x ∈ LinearMap.range i := by
  obtain ⟨a, ha, he⟩ := torsion_lift r M x hx k
  refine ⟨a, AdicCompletion.ext fun n => ?_⟩
  obtain ⟨b, hb, hb'⟩ := torsion_lift r M x hx (max k n)
  have eq (m : ℕ) (hm : m ≤ max k n) : (i b).val m = x.val m := by
    rw [← transitionMap_comp_eval_apply P M hm (i b), hb', transitionMap_comp_eval_apply]
  have hk : a - b ∈ P ^ k • (⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change eval P M k (i (a-b)) = 0
    rw [map_sub, map_sub, eval_apply, eval_apply, he, eq k (le_max_left _ _), sub_self]
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hk
  obtain ⟨y, -, hy⟩ := hk
  change r ^ k • y = a - b at hy
  have hab : a = b := sub_eq_zero.mp (hy.symm.trans (h y (by rw [hy, smul_sub, ha, hb, sub_self])))
  rw [hab, eq n (le_max_right _ _)]

private theorem kernel_bijective {k : ℕ} (h : ∀ x : M, r • (r ^ k • x) = 0 → r ^ k • x = 0) :
    Function.Bijective (fun z : (i).ker => r • z) := by
  have cancel (a b : M) (he : r • (r ^ k • a) = r • (r ^ k • b)) :
      r ^ k • a = r ^ k • b := by
    apply sub_eq_zero.mp
    rw [← smul_sub]
    exact h _ (by rw [smul_sub, smul_sub, he, sub_self])
  constructor
  · intro x y he
    obtain ⟨a, ha⟩ := (of_zero_iff r M _).mp x.property k
    obtain ⟨b, hb⟩ := (of_zero_iff r M _).mp y.property k
    apply Subtype.ext
    rw [← ha, ← hb]
    apply cancel
    rw [ha, hb]
    exact congrArg Subtype.val he
  · intro x
    have lift (n : ℕ) : ∃ a : M, r • (r ^ k • (r ^ n • a)) = x.val := by
      obtain ⟨a, ha⟩ := (of_zero_iff r M _).mp x.property (k + n + 1)
      exact ⟨a, by rw [pow_succ', pow_add, mul_smul, mul_smul] at ha; exact ha⟩
    obtain ⟨a, ha⟩ := lift 0
    refine ⟨⟨_, (of_zero_iff r M _).mpr ?_⟩, Subtype.ext ha⟩
    intro n
    obtain ⟨b, hb⟩ := lift n
    exact ⟨r ^ k • b, (smul_comm _ _ _).trans (cancel _ _ (hb.trans ha.symm))⟩

private theorem cokernel_bijective {k : ℕ} (h : ∀ x : M, r • (r ^ k • x) = 0 → r ^ k • x = 0) :
    Function.Bijective (fun z : C ⧸ (i).range => r • z) := by
  have fg : (P).FG := Submodule.fg_span_singleton r
  constructor
  · apply (injective_iff_map_eq_zero (DistribSMul.toLinearMap R (C ⧸ (i).range) r)).mpr
    intro z hz
    obtain ⟨x, rfl⟩ := (i).range.mkQ_surjective z
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (show Submodule.Quotient.mk (r • x) = (0 : C ⧸ (i).range) from hz)
    have ha' : a ∈ P • (⊤ : Submodule R M) :=
      comap_of_smul_top_le fg M (show i a ∈ P • (⊤ : Submodule R C) from
        ha ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) Submodule.mem_top)
    rw [Submodule.ideal_span_singleton_smul] at ha'
    obtain ⟨b, -, hb⟩ := ha'
    change r • b = a at hb
    have hx := torsion_range r M h (x - i b) (by rw [smul_sub, ← map_smul, hb, ha, sub_self])
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (by simpa only [sub_add_cancel] using (i).range.add_mem hx (LinearMap.mem_range_self (i) b))
  · intro z
    obtain ⟨x, rfl⟩ := (i).range.mkQ_surjective z
    have hx : x ∈ (i).range ⊔ P • (⊤ : Submodule R C) := by
      rw [range_of_sup_smul_top_eq_top fg M]
      exact Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.ideal_span_singleton_smul] at hy
    obtain ⟨b, -, hb⟩ := hy
    change r • b = y at hb
    have ha : (i).range.mkQ (i a) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    exact ⟨(i).range.mkQ b, by rw [map_add, ha, zero_add, ← hb, map_smul]⟩

/-- For a flat module over a Noetherian ring, the principal completion
map has uniquely divisible kernel and cokernel for that generator.
No regularity of the generator on the base is required. -/
public theorem adic_kernel_cokernel [IsNoetherianRing R] [Module.Flat R M] :
    Function.Bijective (fun z : (i).ker => r • z) ∧
    Function.Bijective (fun z : C ⧸ (i).range => r • z) := by
  obtain ⟨k, h⟩ := stabilized r M
  exact ⟨kernel_bijective r M h, cokernel_bijective r M h⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
