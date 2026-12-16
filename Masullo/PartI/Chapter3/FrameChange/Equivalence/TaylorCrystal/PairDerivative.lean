module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DividedDensity

/-! Complete I.3.5.6.1. Integral right Jackson operator on the mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative CategoryTheory
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "u(" i ")" => (A.test.q - 1) * A.right (G.lift.t i)

private theorem stable (i : Fin e) :
    ∀ z ∈ Ideal.span {u(i)}, delta p z ∈ Ideal.span {u(i)} := by
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨⟩
  have hd : delta p (A.test.q - 1) ∈ Ideal.span {A.test.q - 1} := by
    have h := delta_add (p := p) (A.test.q - 1) 1
    rw [sub_add_cancel,A.test.toric,delta_one,add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self _))
  rw [delta_mul,A.endpoints.y,mul_zero,mul_zero,zero_add,add_zero,Ideal.mem_span_singleton,
    mul_comm (_ ^ p)]
  exact mul_dvd_mul (Ideal.mem_span_singleton.mp hd) (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)

theorem sigma_dvd (i : Fin e) (x : A.test.B) : u(i) ∣ sigma A i x - x := by
  let K := Ideal.span {u(i)}
  have hδ (z) (hz : sigma A i z - z ∈ K) : sigma A i (delta p z) - delta p z ∈ K := by
    rw [(sigma_delta A i).map_delta]
    exact delta_sub_delta_mem (stable A i) hz
  have ha (y z) (hy : sigma A i y - y ∈ K) (hz : sigma A i z - z ∈ K) :
      sigma A i (y+z) - (y+z) ∈ K := by
    rw [map_add,add_sub_add_comm]
    exact K.add_mem hy hz
  have hm (y z) (hy : sigma A i y - y ∈ K) (hz : sigma A i z - z ∈ K) :
      sigma A i (y*z) - (y*z) ∈ K := by
    rw [map_mul,← sub_add_sub_cancel _ (y * sigma A i z),← sub_mul,← mul_sub]
    exact K.add_mem (K.mul_mem_right _ hy) (K.mul_mem_left _ hz)
  let := A.test.complete
  apply Ideal.mem_span_singleton.mp
  rw [← closed_of_divisionBound _ _ (right_coordinate A i).2]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨y,hy,hn⟩ := divided_density A i (fun y => sigma A i y - y ∈ K) ha hm
    (fun z hz => by rw [hz,sub_self]; exact K.zero_mem)
    (by rw [sigma_coord,ite_eq_left rfl,← sub_one_mul]; exact Ideal.mem_span_singleton_self _)
    (fun z hz => by
      rw [hz]
      exact Ideal.mem_span_singleton.mpr
        (mul_dvd_mul_left _ (dvd_pow_self _ (Fact.out : p.Prime).ne_zero))) hδ n x
  have hσ := Ideal.mem_map_of_mem (sigma A i) hn
  rw [Ideal.map_pow,test_ideal_map (sigma A i) (sigma_q A i),map_sub] at hσ
  rw [← sub_add_cancel (sigma A i x - x) (sigma A i y - y),sub_sub_sub_comm]
  exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.sub_mem _ hσ hn)) (Ideal.mem_sup_left hy)

/-- The quotient is taken inside the integral pair. -/
def pairD (i : Fin e) : A.test.B →+ A.test.B where
  toFun x := (sigma_dvd A i x).choose
  map_zero' := by
    apply (right_coordinate A i).1.left
    exact (sigma_dvd A i 0).choose_spec.symm.trans (by dsimp only; rw [map_zero,sub_self,mul_zero])
  map_add' x y := by
    apply (right_coordinate A i).1.left
    dsimp only
    rw [mul_add,← (sigma_dvd A i x).choose_spec,← (sigma_dvd A i y).choose_spec,
      ← (sigma_dvd A i (x+y)).choose_spec,map_add,add_sub_add_comm]

theorem pairD_spec (i : Fin e) (x : A.test.B) :
    u(i) * pairD A i x = sigma A i x - x := (sigma_dvd A i x).choose_spec.symm

end Masullo.ADII.Scholze.TaylorCrystal
