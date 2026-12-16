module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Ring.Int.Field

/-! Complete I.3.5.7. The family of completions at rational primes detects elements of finite type rings over the integers. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

variable {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro I hI
  by_cases hi : I = ⊥
  · subst I
    apply eq_bot_iff.mpr
    intro x hx
    rw [Ideal.jacobson_bot] at hx
    have h := Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 3)
    change x = 0
    omega
  · have := IsPrime.to_maximal_ideal hi
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem residue_prime (I : Ideal A) [I.IsMaximal] :
    ∃ p : ℕ, p.Prime ∧ (p : A) ∈ I := by
  let _ := Ideal.Quotient.field I
  let p := ringChar (A ⧸ I)
  have hp : Nat.Prime p := by
    apply (CharP.char_is_prime_or_zero (A ⧸ I) p).resolve_right
    intro he
    have : CharZero (A ⧸ I) := (CharP.ringChar_zero_iff_CharZero (A ⧸ I)).mp he
    have := int_jacobson
    have := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ I)
    exact Int.not_isField (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective ℤ (A ⧸ I)) (Field.toIsField _))
  refine ⟨p,hp,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_natCast,ringChar.spec]

theorem all_prime_powers (x : A)
    (h : ∀ p : ℕ, p.Prime → ∀ n : ℕ, x ∈ (Ideal.span {(p : A)}) ^ n) : x = 0 := by
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  by_contra hx
  let J : Ideal A := LinearMap.ker (LinearMap.mul A A x)
  have ht : J ≠ ⊤ := by
    intro e
    have h1 : (1 : A) ∈ J := by rw [e]; trivial
    change x * 1 = 0 at h1
    exact hx ((mul_one x).symm.trans h1)
  obtain ⟨I,hi,hJ⟩ := Ideal.exists_le_maximal J ht
  obtain ⟨p,hp,hpI⟩ := residue_prime I
  have hz : x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A A) := by
    apply (Submodule.mem_iInf _).mpr
    intro n
    rw [Ideal.smul_eq_mul,Ideal.mul_top]
    exact (pow_le_pow_left' ((Ideal.span_singleton_le_iff_mem I).mpr hpI) n) (h p hp n)
  obtain ⟨y,hy⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp hz
  have je : 1 - (y : A) ∈ J := by
    change x * (1 - (y : A)) = 0
    rw [mul_sub,mul_one,mul_comm x]
    exact sub_eq_zero.mpr hy.symm
  exact hi.ne_top ((Ideal.eq_top_iff_one I).mpr
    (by simpa using Ideal.add_mem I (hJ je) y.property))

end Masullo.ADII.Scholze.TaylorCrystal
