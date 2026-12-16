module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Span

/-! Complete I.3.5.7, p. 112. Linear reduction by a single monic
relation in one variable, retaining all other variables as coefficients. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {ι A : Type} [CommRing A]
local notation "P" => MvPolynomial ι A

/-- Regard the i-th variable as a univariate indeterminate. -/
def probe (B : Type) [CommRing B] (i : ι) : MvPolynomial ι B →+* Polynomial (MvPolynomial ι B) := by
  classical
  exact eval₂Hom (Polynomial.C.comp C)
    fun j => if j = i then Polynomial.X else Polynomial.C (X j)

@[simp] theorem probe_C (i : ι) (a : A) : probe A i (C a) = Polynomial.C (C a) := by
  rw [probe, eval₂Hom_C]
  rfl

@[simp] theorem probe_self (i : ι) : probe A i (X i) = Polynomial.X := by
  rw [probe, eval₂Hom_X', ite_eq_left rfl]

theorem probe_other (i j : ι) (h : j ≠ i) :
    probe A i (X j) = Polynomial.C (X j) := by
  rw [probe, eval₂Hom_X', ite_eq_right h]

theorem eval_probe (i : ι) (x : P) : Polynomial.eval (X i) (probe A i x) = x := by
  have he : (Polynomial.evalRingHom (X i : P)).comp (probe A i) = RingHom.id P := by
    apply ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, probe_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        RingHom.id_apply]
    · intro j
      by_cases h : j = i
      · subst j
        rw [RingHom.comp_apply, probe_self, Polynomial.coe_evalRingHom, Polynomial.eval_X]
        rfl
      · rw [RingHom.comp_apply, probe_other _ _ h, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        rfl
  exact RingHom.congr_fun he x

open Polynomial in
private theorem mul_constant (d : P) (x f : Polynomial P) :
    (Polynomial.C d * x) %ₘ f = Polynomial.C d * (x %ₘ f) := by
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic]

open Polynomial in
/-- Remainder operator for the i-th variable. -/
def remainder (i : ι) (f : Polynomial P) : P →ₗ[A] P where
  toFun y := Polynomial.eval (MvPolynomial.X i) (probe A i y %ₘ f)
  map_add' x y := by rw [map_add, add_modByMonic, Polynomial.eval_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, probe_C,
      mul_constant, Polynomial.eval_mul, Polynomial.eval_C]

theorem remainder_mul (i : ι) (f : Polynomial P) (x y : P)
    (hx : probe A i x = Polynomial.C x) :
    remainder i f (x * y) = x * remainder i f y := by
  simp only [remainder, LinearMap.coe_mk, AddHom.coe_mk, map_mul, hx, mul_constant,
    Polynomial.eval_mul, Polynomial.eval_C]

open Polynomial in
theorem remainder_id (i : ι) (f : Polynomial P) (hf : f.Monic) (hd : 0 < f.degree)
    (x : P) (hx : probe A i x = Polynomial.C x) :
    remainder i f x = x := by
  nontriviality P
  change Polynomial.eval _ (probe A i x %ₘ f) = x
  rw [hx, (modByMonic_eq_self_iff hf).mpr (degree_C_le.trans_lt hd), Polynomial.eval_C]

open Polynomial in
theorem remainder_zero (i : ι) (f : Polynomial P) (hf : f.Monic)
    (r : P) (h : f ∣ probe A i r) (y : P) : remainder i f (r * y) = 0 := by
  change Polynomial.eval _ (probe A i (r * y) %ₘ f) = 0
  rw [map_mul, (modByMonic_eq_zero_iff_dvd hf).mpr (dvd_mul_of_dvd_left h _), Polynomial.eval_zero]

open Polynomial in
theorem remainder_sub (i : ι) (f : Polynomial P) (r : P) (h : probe A i r ∣ f)
    (x : P) : r ∣ remainder i f x - x := by
  have he := h.trans (dvd_modByMonic_sub (probe A i x) f)
  have hm := map_dvd (evalRingHom (MvPolynomial.X i)) he
  rw [map_sub, coe_evalRingHom, eval_probe, eval_probe] at hm
  exact hm

end Masullo.ADII.Scholze.TaylorCrystal.Relative
