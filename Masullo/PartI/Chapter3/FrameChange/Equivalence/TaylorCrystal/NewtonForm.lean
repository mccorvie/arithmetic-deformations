module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairDerivative

/-! Complete I.3.5.7, pp. 112–115. Polynomial forms in one moving
coordinate on a pair of toric specializations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing Relative
variable {p : ℕ} [Fact p.Prime] {P T : PDTest p}
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- The translates to be cancelled in each individual polynomial.
No common denominator for a convergent family is assumed. -/
@[expose] def RegularTranslates (T : PDTest p) : Prop :=
  ∀ n : ℕ, IsRegular ((DeltaRing.frobenius p T.B)^[n] (QCrys.qInteger T.q p))

/-- Two evaluations of a single moving coordinate and its q-dilation. -/
structure NewtonData (P T : PDTest p) where
  t : P.B
  toric : delta p t = 0
  σ : P.B →+* P.B
  sd : IsDeltaMap p σ
  sq : σ P.q = P.q
  st : σ t = P.q * t
  regular : IsRegular ((P.q-1) * t)
  bound : DivisionBound (I(P)) ((P.q-1) * t)
  f : P.B →+* T.B
  g : P.B →+* T.B
  fd : IsDeltaMap p f
  gd : IsDeltaMap p g
  fq : f P.q = T.q
  gq : g P.q = T.q
  near : g t - f t ∈ T.J
  translates : RegularTranslates T

namespace NewtonData
variable (N : NewtonData P T)
local notation "φ" => DeltaRing.frobenius p P.B

@[expose] def Constant (x : P.B) := N.σ x = x ∧ N.f x = N.g x

theorem fixed_q : N.Constant P.q := ⟨N.sq,N.fq.trans N.gq.symm⟩

theorem fixed_p : N.Constant (p : P.B) :=
  ⟨map_natCast _ _,(map_natCast _ _).trans (map_natCast _ _).symm⟩

theorem fixed_frob {x : P.B} (h : N.Constant x) : N.Constant (φ x) := by
  constructor
  · rw [N.sd.map_frobenius,h.1]
  · rw [N.fd.map_frobenius,N.gd.map_frobenius,h.2]

theorem fixed_mul {x y : P.B} (h : N.Constant x) (k : N.Constant y) : N.Constant (x*y) := by
  constructor
  · rw [map_mul,h.1,k.1]
  · rw [map_mul,map_mul,h.2,k.2]

/-- Horner expressions in the moving coordinate. -/
inductive Form : P.B → Prop where
  | const {x} : N.Constant x → Form x
  | add {x y} : Form x → Form y → Form (x + y)
  | step {x} : Form x → Form (N.t * x)

theorem form_one : N.Form 1 :=
  .const ⟨map_one _,(map_one _).trans (map_one _).symm⟩

theorem form_coord : N.Form N.t := (mul_one N.t) ▸ (N.form_one.step : N.Form (N.t * 1))

theorem form_scale {x y : P.B} (hx : N.Constant x) (hy : N.Form y) : N.Form (x*y) := by
  induction hy with
  | const h => exact .const (N.fixed_mul hx h)
  | add _ _ ih jh => rw [mul_add]; exact .add ih jh
  | step _ ih => rw [mul_left_comm]; exact .step ih

theorem form_mul {x y : P.B} (hx : N.Form x) (hy : N.Form y) : N.Form (x*y) := by
  induction hx with
  | const h => exact N.form_scale h hy
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | step _ ih => rw [mul_assoc]; exact .step ih

theorem form_pow {x : P.B} (hx : N.Form x) (n : ℕ) : N.Form (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact N.form_one
  | succ n ih => rw [pow_succ]; exact N.form_mul ih hx

theorem form_sub {x y : P.B} (hx : N.Form x) (hy : N.Form y) : N.Form (x-y) := by
  have hm : N.Constant (-1) := by
    constructor
    · rw [map_neg,map_one]
    · rw [map_neg,map_neg,map_one,map_one]
  rw [sub_eq_add_neg,← neg_one_mul]
  exact .add hx (N.form_scale hm hy)

theorem form_frob {x : P.B} (hx : N.Form x) : N.Form (φ x) := by
  induction hx with
  | const h => exact .const (N.fixed_frob h)
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | step _ ih =>
    rw [map_mul,DeltaRing.frobenius_apply_of_delta_eq_zero N.toric]
    exact N.form_mul (N.form_pow N.form_coord _) ih

end NewtonData
end Masullo.ADII.Scholze.TaylorCrystal
