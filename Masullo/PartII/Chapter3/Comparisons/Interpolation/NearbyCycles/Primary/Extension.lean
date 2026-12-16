module

public import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD

/-! Complete II.3.8.4.1. A p-primary p-divisible group is injective.
Extension from its p-torsion requires no choice of decomposition into
Prüfer groups. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary
open CategoryTheory
universe v

variable {X Y V : Type v} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V] {p : ℕ}

private theorem prime_surj (hp : p.Prime) (hY : ∀ y : Y, ∃ n : ℕ, p^n • y = 0)
    (dY : Function.Surjective (fun y : Y => p • y)) {q : ℕ} (hq : q.Prime) (y : Y) :
    ∃ x : Y, q • x = y := by
  by_cases he : q = p
  · subst q
    exact dY y
  obtain ⟨n,hn⟩ := hY y
  have hc := ((Nat.coprime_primes hq hp).mpr he).pow_right n
  have h := Nat.gcd_eq_gcd_ab q (p^n)
  rw [hc.gcd_eq_one, Nat.cast_one] at h
  refine ⟨Nat.gcdA q (p^n) • y, ?_⟩
  have hy := congrArg (fun a : ℤ => a • y) h
  rw [one_smul, add_smul, mul_smul, mul_comm (↑(p^n) : ℤ), mul_smul,
    natCast_zsmul, natCast_zsmul, hn, smul_zero, add_zero] at hy
  exact hy.symm

private theorem nat_surj (hp : p.Prime) (hY : ∀ y : Y, ∃ n : ℕ, p^n • y = 0)
    (dY : Function.Surjective (fun y : Y => p • y)) (m : ℕ) :
    m ≠ 0 → Function.Surjective (fun y : Y => m • y) := by
  induction m using Nat.recOnMul with
  | zero => exact fun h => (h rfl).elim
  | one => exact fun _ y => ⟨y, one_smul ℕ y⟩
  | prime q hq => exact fun _ => prime_surj hp hY dY hq
  | mul a b ha hb =>
    intro h y
    obtain ⟨u,hu⟩ := ha (left_ne_zero_of_mul h) y
    obtain ⟨z,hz⟩ := hb (right_ne_zero_of_mul h) u
    change a • u = y at hu
    change b • z = u at hz
    exact ⟨z, by change (a*b) • z = y; rw [mul_smul, hz, hu]⟩

private theorem int_surj (hp : p.Prime) (hY : ∀ y : Y, ∃ n : ℕ, p^n • y = 0)
    (dY : Function.Surjective (fun y : Y => p • y)) {m : ℤ} (hm : m ≠ 0) :
    Function.Surjective (fun y : Y => m • y) := by
  intro y
  obtain ⟨z,hz⟩ := nat_surj hp hY dY m.natAbs (Int.natAbs_ne_zero.mpr hm) y
  change m.natAbs • z = y at hz
  rw [← natCast_zsmul z, Int.natCast_natAbs] at hz
  rcases le_total 0 m with h | h
  · exact ⟨z, by rw [abs_of_nonneg h] at hz; exact hz⟩
  · exact ⟨-z, by rw [abs_of_nonpos h, neg_smul] at hz; exact (smul_neg _ _).trans hz⟩

/-- Morphisms into a p-primary p-divisible group extend over inclusions. -/
public theorem extend (hp : p.Prime) (hY : ∀ y : Y, ∃ n : ℕ, p^n • y = 0)
    (dY : Function.Surjective (fun y : Y => p • y))
    (i : V →+ X) (j : V →+ Y) (hi : Function.Injective i) :
    ∃ f : X →+ Y, ∀ v, f (i v) = j v := by
  let : DivisibleBy Y ℤ := divisibleByOfSMulRightSurj Y ℤ (int_surj hp hY dY)
  let a := AddCommGrpCat.ofHom i
  let b := AddCommGrpCat.ofHom j
  have : Mono a := (AddCommGrpCat.mono_iff_injective _).mpr hi
  exact ⟨(Injective.factorThru b a).hom,
    fun v => ConcreteCategory.congr_hom (Injective.comp_factorThru b a) v⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
