module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairDilation

/-! Complete I.3.5.6.1. Density of polynomials in divided coordinates on the mixed test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative CategoryTheory
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

theorem divided_density (i : Fin e) (P : A.test.B → Prop)
    (ha : ∀ x y, P x → P y → P (x + y)) (hm : ∀ x y, P x → P y → P (x * y))
    (hf : ∀ x, sigma A i x = x → P x)
    (ht : P (A.right (G.lift.t i)))
    (hy : ∀ y, sigma A i y - y = (A.test.q - 1) * A.right (G.lift.t i) ^ p → P y)
    (hd : ∀ x, P x → P (delta p x)) (n : ℕ) (z : A.test.B) :
    ∃ y, P y ∧ z - y ∈ I(A.test) ^ n := by
  obtain ⟨C⟩ := chart_exists (p := p) F
  obtain ⟨f,hδ,hfa⟩ := C.exists_map A.left A.endpoints.first A.endpoints.x
  have hfq : f C.T.q = A.test.q := C.right_q (reversePair A) hfa
  have hs : (sigma A i).comp f = f := by
    apply C.ext (U := A.test)
    · rw [RingHom.comp_apply,hfq,sigma_q]
    · rw [RingHom.comp_assoc,hfa,sigma_left]
  let c := fun j => C.a (G.lift.t j)
  let t := fun j => A.right (G.lift.t j)
  let ev := evaluate f c t
  obtain ⟨x,hx⟩ := C.dense (reversePair A) f hδ hfa n z
  refine ⟨ev x,?_,hx⟩
  clear hx
  have hvar (j : Fin e) (k : ℕ) : P (ev (MvPolynomial.X (j,k))) := by
    cases k with
    | zero =>
      rw [show ev (MvPolynomial.X (j,0)) = A.right (G.lift.t j) from evaluate_zero _ _ _ _]
      by_cases hj : j = i
      · exact hj.symm ▸ ht
      · exact hf _ (by rw [sigma_coord,ite_eq_right hj])
    | succ k =>
      let := structureMap (Fin e) C.T.preg
      have hd' : IsDeltaMap p ev := evaluate_delta f c t hδ A.endpoints.y
      induction k with
      | zero =>
        have hc (j) : t j - f (c j) ∈ A.test.J := by
          rw [show f (c j) = A.left (G.lift.t j) from RingHom.congr_fun hfa _,← neg_sub]
          exact neg_mem (A.endpoints.agree _)
        have he := evaluate_relation f c t hδ hfq A.endpoints.y hc j 0
        rw [relation,Function.iterate_zero_apply,map_sub,map_mul,QCrys.map_qInteger,
          evaluate_coeff,hfq,hd'.map_frobenius,map_sub,evaluate_zero,evaluate_coeff,
          show f (c j) = A.left (G.lift.t j) from RingHom.congr_fun hfa _] at he
        have h := sigma_divided A i j (ev (MvPolynomial.X (j,1))) (sub_eq_zero.mp he)
        split at h
        · subst j
          exact hy _ h
        · exact hf _ (sub_eq_zero.mp h)
      | succ k ih =>
        have h := hd _ ih
        rw [← hd'.map_delta,variable_delta _ C.T.preg,Relative.next,ite_eq_right (Nat.succ_ne_zero k)] at h
        exact h
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [show ev (MvPolynomial.C a) = f a from evaluate_coeff _ _ _ _]
    exact hf _ (RingHom.congr_fun hs a)
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | mul_X x j hx => rw [map_mul]; exact hm _ _ hx (hvar j.1 j.2)

end Masullo.ADII.Scholze.TaylorCrystal
