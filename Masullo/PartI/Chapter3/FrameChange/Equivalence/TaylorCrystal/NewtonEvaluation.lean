module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonFixed

/-! Complete I.3.5.7. Interpolation for a toric relative presentation
with only one varying coordinate. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.NewtonData
open TauCeti DeltaRing Relative MvPolynomial
variable {p : ℕ} [Fact p.Prime] {P T U : PDTest p} (N : NewtonData P T)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem dense_of_evaluation {ι : Type} (b : U.B →+* P.B) (c : ι → U.B) (t : ι → P.B)
    (hb : IsDeltaMap p b) (hq : b U.q = P.q)
    (ht : ∀ i, delta p (t i) = 0) (hc : ∀ i, t i - b (c i) ∈ P.J)
    (hk : ∀ a, N.Constant (b a)) (hs : ∀ i, N.Constant (t i) ∨ t i = N.t)
    (hd : ∀ n : ℕ, ∀ z : P.B, ∃ x, z - evaluate b c t x ∈ I(P)^n) :
    N.Dense := by
  let := structureMap ι U.preg
  have he := evaluate_delta b c t hb ht
  have hvar (j : ι) (n : ℕ) : N.Good (evaluate b c t (X (j,n))) := by
    cases n with
    | zero =>
      rw [evaluate_zero]
      rcases hs j with h|h
      · exact N.good_const h
      · rw [h]; exact N.good_t
    | succ n =>
      induction n with
      | zero =>
        have h := evaluate_relation b c t hb hq ht hc j 0
        rw [relation,Function.iterate_zero_apply,map_sub,map_mul,QCrys.map_qInteger,
          evaluate_coeff,hq,he.map_frobenius,map_sub,evaluate_zero,evaluate_coeff] at h
        exact N.good_first (hs j) (hk _) (sub_eq_zero.mp h)
      | succ n ih =>
        have h := N.good_delta ih
        rw [← he.map_delta,variable_delta _ U.preg,Relative.next,ite_eq_right (Nat.succ_ne_zero n)] at h
        exact h
  intro n z
  obtain ⟨x,hx⟩ := hd n z
  refine ⟨_,?_,hx⟩
  clear hx
  induction x using MvPolynomial.induction_on with
  | C a => rw [evaluate_coeff]; exact N.good_const (hk _)
  | add x y hx hy => rw [map_add]; exact N.good_add hx hy
  | mul_X x j hx => rw [map_mul]; exact N.good_mul hx (hvar j.1 j.2)

end Masullo.ADII.Scholze.TaylorCrystal.NewtonData
