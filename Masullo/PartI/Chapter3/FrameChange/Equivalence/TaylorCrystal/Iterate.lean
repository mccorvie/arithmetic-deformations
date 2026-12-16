module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Module.LinearMap.End

/-! Complete I.3.5.7, p. 112. Iterated correction of representatives. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
variable {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
local notation "j(" I ")" => Ideal.map (algebraMap B S) I

private theorem image_mul (v : S →ₗ[B] S) (I : Ideal B) (L K : Ideal S)
    (h : ∀ x ∈ L, v x ∈ K) (x : S) (hx : x ∈ j(I) * L) : v x ∈ j(I) * K := by
  change x ∈ (j(I) • L).restrictScalars B at hx
  change v x ∈ (j(I) • K).restrictScalars B
  rw [Ideal.smul_restrictScalars] at hx ⊢
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [map_smul]
    exact Submodule.smul_mem_smul ha (h b hb)
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

private theorem image_scalar (v : S →ₗ[B] S) (I : Ideal B)
    (x : S) (hx : x ∈ j(I)) : v x ∈ j(I) := by
  have he : j(I) * ⊤ = j(I) := Ideal.mul_top _
  rw [← he] at hx ⊢
  exact image_mul v I ⊤ ⊤ (fun _ _ => Submodule.mem_top) x hx

variable (I : Ideal B) (L : Ideal S) (u : S →ₗ[B] S)

theorem iterate_sub (hs : ∀ x, u x - x ∈ L) (n : ℕ) (x : S) :
    (u ^ n) x - x ∈ L := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self, sub_self]; exact Ideal.zero_mem _
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ← sub_add_sub_cancel _ ((u ^ n) x) x]
    exact L.add_mem (hs _) ih

private theorem iterate_contract (hc : ∀ x ∈ L, u x ∈ j(I) * L)
    (m : ℕ) (x : S) (hx : x ∈ L) : (u ^ m) x ∈ j(I ^ m) * L := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, one_apply_eq_self, Ideal.one_eq_top, Ideal.map_top, Ideal.top_mul]
    exact hx
  | succ m ih =>
    rw [pow_succ' u, mul_apply_eq_comp, pow_succ, Ideal.map_mul, mul_assoc]
    exact image_mul u _ _ _ hc _ ih

theorem iterate_reduce (hc : ∀ x ∈ L, u x ∈ j(I) * L) (m : ℕ) (x : S)
    (hx : x ∈ j(I ^ m) ⊔ L) : (u ^ m) x ∈ j(I ^ m) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Ideal.add_mem _ (image_scalar _ _ _ ha)
    (Ideal.mul_le_left (iterate_contract I L u hc m b hb))

theorem iterate_compatible (hs : ∀ x, u x - x ∈ L)
    (hc : ∀ x ∈ L, u x ∈ j(I) * L)
    {m n : ℕ} (hm : m ≤ n) (x y : S) (hxy : x - y ∈ j(I ^ m) ⊔ L) :
    (u ^ m) x - (u ^ n) y ∈ j(I ^ m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, mul_apply_eq_comp, ← map_sub]
  apply iterate_reduce I L u hc
  rw [← sub_sub_sub_cancel_right x _ y]
  exact Ideal.sub_mem _ hxy (Ideal.mem_sup_right (iterate_sub L u hs _ _))

end Masullo.ADII.Scholze.TaylorCrystal.Relative
