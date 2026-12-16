module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NewtonDen

/-! Complete I.3.5.7. Dense elements admitting both an integral
Jackson quotient and a polynomial presentation after clearing. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.NewtonData
open TauCeti DeltaRing Relative
variable {p : ℕ} [Fact p.Prime] {P T : PDTest p} (N : NewtonData P T)
local notation "φ" => DeltaRing.frobenius p P.B
local notation "u" => (P.q - 1) * N.t
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

@[expose] def Good (x : P.B) := N.Cleared x ∧ u ∣ N.σ x - x

theorem good_const {x} (hx : N.Constant x) : N.Good x :=
  ⟨N.cleared_form (.const hx),by rw [hx.1,sub_self]; exact dvd_zero _⟩

theorem good_t : N.Good N.t :=
  ⟨N.cleared_form N.form_coord,by rw [N.st,← sub_one_mul]⟩

theorem good_add {x y} (hx : N.Good x) (hy : N.Good y) : N.Good (x+y) := by
  refine ⟨N.cleared_add hx.1 hy.1,?_⟩
  rw [map_add,add_sub_add_comm]
  exact dvd_add hx.2 hy.2

theorem good_mul {x y} (hx : N.Good x) (hy : N.Good y) : N.Good (x*y) := by
  refine ⟨N.cleared_mul hx.1 hy.1,?_⟩
  rw [map_mul,← sub_add_sub_cancel (N.σ x * N.σ y) (x * N.σ y),← sub_mul,← mul_sub]
  exact dvd_add (dvd_mul_of_dvd_left hx.2 _) (dvd_mul_of_dvd_right hy.2 _)

private theorem stable : ∀ z ∈ Ideal.span {u}, delta p z ∈ Ideal.span {u} := by
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨⟩
  have hd : delta p (P.q - 1) ∈ Ideal.span {P.q - 1} := by
    have h := delta_add (p := p) (P.q - 1) 1
    rw [sub_add_cancel,P.toric,delta_one,add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact neg_mem (addCorrection_mem_of_mem_left 1 (Ideal.mem_span_singleton_self _))
  rw [delta_mul,N.toric,mul_zero,mul_zero,zero_add,add_zero,Ideal.mem_span_singleton,
    mul_comm (_ ^ p)]
  exact mul_dvd_mul (Ideal.mem_span_singleton.mp hd) (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)

theorem good_delta {x} (hx : N.Good x) : N.Good (delta p x) := by
  refine ⟨N.cleared_delta hx.1,?_⟩
  rw [N.sd.map_delta]
  exact Ideal.mem_span_singleton.mp
    (delta_sub_delta_mem N.stable (Ideal.mem_span_singleton.mpr hx.2))

theorem good_first {x c y} (hx : N.Constant x ∨ x = N.t) (hc : N.Constant c)
    (hy : QCrys.qInteger P.q p * y = φ (x - c)) : N.Good y := by
  have h : N.Form x ∧ N.Good x := by
    rcases hx with h|rfl
    · exact ⟨.const h,N.good_const h⟩
    · exact ⟨N.form_coord,N.good_t⟩
  refine ⟨⟨_,N.den_qInteger,by rw [hy]; exact N.form_frob (N.form_sub h.1 (.const hc))⟩,?_⟩
  obtain ⟨w,hw⟩ := h.2.2
  refine ⟨N.t ^ (p-1) * φ w,P.regular.left ?_⟩
  dsimp only
  rw [mul_sub,show QCrys.qInteger P.q p * N.σ y = N.σ (QCrys.qInteger P.q p * y)
    by rw [map_mul,QCrys.map_qInteger,N.sq],hy,N.sd.map_frobenius,map_sub,hc.1,
    ← map_sub,sub_sub_sub_cancel_right,hw,map_mul,map_mul,
    QCrys.frobenius_sub_one_of_delta_eq_zero P.toric,
    DeltaRing.frobenius_apply_of_delta_eq_zero N.toric,
    ← mul_pow_sub_one (Fact.out : p.Prime).ne_zero N.t]
  ac_rfl

@[expose] def Dense : Prop :=
  ∀ (n : ℕ) (x : P.B), ∃ y, N.Good y ∧ x - y ∈ I(P) ^ n

theorem divides (hd : N.Dense) (x : P.B) : u ∣ N.σ x - x := by
  let := P.complete
  apply Ideal.mem_span_singleton.mp
  rw [← closed_of_divisionBound _ _ N.bound]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨y,hy,hn⟩ := hd n x
  have hs := Ideal.mem_map_of_mem N.σ hn
  rw [Ideal.map_pow,test_ideal_map N.σ N.sq,map_sub] at hs
  rw [← sub_add_cancel (N.σ x - x) (N.σ y - y),sub_sub_sub_comm]
  exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.sub_mem _ hs hn))
    (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr hy.2))

end Masullo.ADII.Scholze.TaylorCrystal.NewtonData
