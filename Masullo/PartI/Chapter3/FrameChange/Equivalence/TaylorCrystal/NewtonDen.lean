module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonForm

/-! Complete I.3.5.7. Clear denominators of a single polynomial
in divided coordinates and its iterated delta images. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.NewtonData
open TauCeti DeltaRing
variable {p : ℕ} [Fact p.Prime] {P T : PDTest p} (N : NewtonData P T)
local notation "φ" => DeltaRing.frobenius p P.B
local notation "ψ" => DeltaRing.frobenius p T.B

@[expose] def Den (a : P.B) : Prop :=
  N.Constant a ∧ ∀ n : ℕ, IsRegular (ψ^[n] (N.f a))

theorem den_one : N.Den 1 := by
  refine ⟨⟨map_one _,(map_one _).trans (map_one _).symm⟩,fun n => ?_⟩
  rw [map_one,iterate_map_one]
  exact isRegular_one

theorem den_prime : N.Den (p : P.B) := by
  refine ⟨N.fixed_p,fun n => ?_⟩
  rw [map_natCast]
  induction n with
  | zero => exact T.preg
  | succ n ih =>
    rw [Function.iterate_succ_apply,map_natCast]
    exact ih

theorem den_qInteger : N.Den (QCrys.qInteger P.q p) := by
  refine ⟨⟨?_,?_⟩,fun n => ?_⟩
  · rw [QCrys.map_qInteger,N.sq]
  · rw [QCrys.map_qInteger,QCrys.map_qInteger,N.fq,N.gq]
  · rw [QCrys.map_qInteger,N.fq]
    exact N.translates n

theorem den_mul {a b} (ha : N.Den a) (hb : N.Den b) : N.Den (a*b) := by
  refine ⟨N.fixed_mul ha.1 hb.1,fun n => ?_⟩
  rw [map_mul,iterate_map_mul]
  exact (ha.2 n).mul (hb.2 n)

theorem den_pow {a} (ha : N.Den a) (n : ℕ) : N.Den (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact N.den_one
  | succ n ih => rw [pow_succ]; exact N.den_mul ih ha

theorem den_frob {a} (ha : N.Den a) : N.Den (φ a) := by
  refine ⟨N.fixed_frob ha.1,fun n => ?_⟩
  rw [N.fd.map_frobenius,← Function.iterate_succ_apply]
  exact ha.2 _

@[expose] def Cleared (x : P.B) := ∃ a, N.Den a ∧ N.Form (a*x)

theorem cleared_form {x} (h : N.Form x) : N.Cleared x :=
  ⟨1,N.den_one,by rw [one_mul]; exact h⟩

theorem cleared_add {x y} (h : N.Cleared x) (k : N.Cleared y) : N.Cleared (x+y) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := k
  refine ⟨a*b,N.den_mul ha hb,?_⟩
  rw [mul_add,mul_comm a b,mul_assoc,mul_comm b a,mul_assoc]
  exact .add (N.form_scale hb.1 hx) (N.form_scale ha.1 hy)

theorem cleared_mul {x y} (h : N.Cleared x) (k : N.Cleared y) : N.Cleared (x*y) := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨b,hb,hy⟩ := k
  refine ⟨a*b,N.den_mul ha hb,?_⟩
  rw [mul_mul_mul_comm]
  exact N.form_mul hx hy

theorem cleared_delta {x} (h : N.Cleared x) : N.Cleared (delta p x) := by
  obtain ⟨a,ha,hx⟩ := h
  refine ⟨a^p * φ a * p,N.den_mul (N.den_mul (N.den_pow ha _) (N.den_frob ha)) N.den_prime,?_⟩
  have e : a^p * φ a * p * delta p x = a^p * φ (a*x) - φ a * (a*x)^p := by
    rw [map_mul,mul_pow,DeltaRing.frobenius_apply (p := p) x]
    ring
  rw [e]
  exact N.form_sub (N.form_scale (N.den_pow ha p).1 (N.form_frob hx))
    (N.form_scale (N.den_frob ha).1 (N.form_pow hx p))

end Masullo.ADII.Scholze.TaylorCrystal.NewtonData
