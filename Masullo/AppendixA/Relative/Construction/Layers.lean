module

public import Masullo.AppendixA.Relative.ProjectivityCore
import Mathlib.RingTheory.Flat.TorsionFree

/-! Complete A.7.3.7, p. 579. The algebra of the layers of a principal
quotient and flatness of the coefficient rings over the integers. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory
variable {A : Type} [CommRing A] (t : A)

private theorem divisible {B : Type} [CommRing B] [Module.Flat ℤ B] (π : A →+* B)
    (hk : RingHom.ker π = Ideal.span {t}) (ht : IsRegular t) (z : ℤ) (hz : z ≠ 0)
    (n : ℕ) (x : A) (hx : t ^ n ∣ z • x) : t ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have h : π (z • x) = 0 := by
      apply RingHom.mem_ker.mp
      rw [hk, Ideal.mem_span_singleton]
      exact dvd_trans (dvd_pow_self t (Nat.succ_ne_zero n)) hx
    rw [map_zsmul] at h
    have hx' : π x = 0 := by
      apply Module.Flat.isSMulRegular_of_isRegular (M := B) (isRegular_iff_ne_zero.mpr hz)
      exact h.trans (smul_zero z).symm
    have hdiv : t ∣ x := by
      rw [← Ideal.mem_span_singleton, ← hk]
      exact RingHom.mem_ker.mpr hx'
    obtain ⟨y, rfl⟩ := hdiv
    rw [pow_succ', ← mul_smul_comm] at hx
    rw [pow_succ']
    obtain ⟨c, hc⟩ := hx
    rw [mul_assoc] at hc
    exact mul_dvd_mul_left _ (ih y ⟨c, ht.left hc⟩)

theorem quotient_flat {B : Type} [CommRing B] [Module.Flat ℤ B] (π : A →+* B)
    (hk : RingHom.ker π = Ideal.span {t}) (ht : IsRegular t) (n : ℕ) :
    Module.Flat ℤ (A ⧸ (Ideal.span {t}) ^ n) := by
  have : Module.IsTorsionFree ℤ (A ⧸ (Ideal.span {t}) ^ n) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro z x hx
    by_cases hz : z = 0
    · exact Or.inl hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    right
    rw [← map_zsmul, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact divisible t π hk ht z hz n x hx
  infer_instance

section Sequence

variable {M P Q N : ModuleCat.{0} A}

private theorem descend (q : M ⟶ P) (v : M ⟶ Q) (hs : Function.Surjective q)
    (hk : ∀ x, q x = 0 → v x = 0) :
    ∃ g : P ⟶ Q, ∀ x, g (q x) = v x := by
  have h : LinearMap.ker q.hom ≤ LinearMap.ker v.hom := fun x hx => hk x hx
  exact ⟨ModuleCat.ofHom (q.hom.liftOfSurjective hs ⟨v.hom, h⟩),
    fun _ => LinearMap.equivOfSurjective_apply hs h⟩

/-- The layer, transition and reduction maps are induced by multiplication
and the identity respectively on the same unreduced module. -/
theorem layers (hr : IsSMulRegular M t) (n : ℕ)
    (p : M ⟶ P) (q : M ⟶ Q) (r : M ⟶ N)
    (sp : Function.Surjective p) (sq : Function.Surjective q) (sr : Function.Surjective r)
    (kp : ∀ x, p x = 0 ↔ ∃ y : M, t • y = x)
    (kq : ∀ x, q x = 0 ↔ ∃ y : M, t ^ (n+1) • y = x)
    (kr : ∀ x, r x = 0 ↔ ∃ y : M, t ^ n • y = x) :
    ∃ (a : P ⟶ Q) (b : Q ⟶ N) (c : Q ⟶ P),
      LayerExact a.hom.toAddMonoidHom b.hom.toAddMonoidHom c.hom.toAddMonoidHom
        (DistribSMul.toAddMonoidHom Q (t ^ n)) := by
  obtain ⟨a, ha⟩ := descend p (t ^ n • q) sp (by
    intro x hx
    obtain ⟨y, rfl⟩ := (kp x).mp hx
    change t ^ n • q.hom (t • y) = 0
    rw [← map_smul, ← mul_smul, ← pow_succ]
    exact (kq _).mpr ⟨y,rfl⟩)
  obtain ⟨b, hb⟩ := descend q r sq (by
    intro x hx
    obtain ⟨y, rfl⟩ := (kq x).mp hx
    exact (kr _).mpr ⟨t • y, by rw [pow_succ, mul_smul]⟩)
  obtain ⟨c, hc⟩ := descend q p sq (by
    intro x hx
    obtain ⟨y, rfl⟩ := (kq x).mp hx
    exact (kp _).mpr ⟨t ^ n • y, by rw [pow_succ', mul_smul]⟩)
  have h (x : M) : a (p x) = q (t ^ n • x) := (ha x).trans (q.hom.map_smul _ _).symm
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · change Function.Injective a
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := sp x
    rw [h, kq] at hx
    obtain ⟨z, hz⟩ := hx
    rw [pow_succ, mul_smul] at hz
    exact (kp y).mpr ⟨z, hr.pow n hz⟩
  · intro x
    obtain ⟨y, rfl⟩ := sr x
    exact ⟨q y, hb y⟩
  · ext x
    change (∃ y, a y = x) ↔ b x = 0
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := sp y
      rw [h, hb, kr]
      exact ⟨z, rfl⟩
    · obtain ⟨y, rfl⟩ := sq x
      rw [hb, kr]
      rintro ⟨z,rfl⟩
      exact ⟨p z, h z⟩
  · intro x
    obtain ⟨y,rfl⟩ := sq x
    change a (c (q y)) = t ^ n • q y
    rw [hc, ha]
    rfl

end Sequence
end Masullo.ADI.Scholze.Construction
