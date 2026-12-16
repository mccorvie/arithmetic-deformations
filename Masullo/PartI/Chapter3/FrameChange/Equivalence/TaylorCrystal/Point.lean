module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Restriction
import Masullo.PartI.Chapter3.FrameChange.Equivalence.OpenComparison
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import TauCeti.RingTheory.DeltaRing.PadicInt

/-! Complete I.3.5.7, pp. 112–113. A test of the translated frame
need not admit a toric lift of the original coordinates without
passing to a cover. This only excludes that direct lift strategy. -/

noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "A" => MvPolynomial (Fin 1) ℤ

private def pointTest (p : ℕ) [Fact p.Prime] : PDTest p := by
  have hp : IsRegular ((p : ℕ) : ℤ_[p]) := PadicInt.isRegular_natCast_p
  have hq : IsRegular (QCrys.qInteger (1 : ℤ_[p]) p) := by
    rw [QCrys.qInteger_one_left]
    exact hp
  have hI : Ideal.span {((p : ℕ) : ℤ_[p]), (1 : ℤ_[p]) - 1} = IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [sub_self, PadicInt.maximalIdeal_eq_span_p, Set.pair_comm, Ideal.span_insert_zero]
  refine { B := ℤ_[p], q := 1, J := ⊥, toric := DeltaRing.delta_one, base := ?_, complete := ?_,
            closed := ?_, preg := hp, regular := hq, pre := bot_le, gamma := ?_ }
  · rw [sub_self]; exact Ideal.zero_mem _
  · rw [hI]; infer_instance
  · rw [hI]
    simp only [bot_sup_eq]
    exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  · intro z hz
    rw [Ideal.mem_bot] at hz ⊢
    rw [hz]
    exact QCrys.gamma_zero hq

private def value : Ah(A) →+* ℤ_[2] :=
  (MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 => (-1 : ℤ_[2]))).toRingHom.comp
    (PowerSeries.constantCoeff.comp (constLiftEquiv A).toRingHom)

private theorem value_q : value (algebraMap S Ah(A) Polynomial.X) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one value, ← map_one (algebraMap S Ah(A)), ← map_sub, ← map_sub]
  have hh := (constLiftEquiv_spec A).1
  change constLiftEquiv A (algebraMap S Ah(A) (Polynomial.X - 1)) = PowerSeries.X at hh
  let f := MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 => (-1 : ℤ_[2]))
  exact (congrArg (fun a => f (PowerSeries.constantCoeff a)) hh).trans
    ((congrArg f PowerSeries.constantCoeff_X).trans (map_zero f))

private theorem value_x : value ((ZFrame.polynomial 1).lift.t 0) = -1 := by
  have ht : (ZFrame.polynomial 1).lift.t 0 = constIncl A (MvPolynomial.X 0) :=
    congrArg (algebraMap (S ⊗[ℤ] A) Ah(A)) ((ZFrame.polynomial 1).lift_g_X 0)
  rw [ht]
  let f := MvPolynomial.aeval (R := ℤ) (fun _ : Fin 1 => (-1 : ℤ_[2]))
  exact (congrArg (fun a => f (PowerSeries.constantCoeff a))
    ((constLiftEquiv_spec A).2 (MvPolynomial.X 0))).trans
      ((congrArg f (PowerSeries.constantCoeff_C _)).trans (MvPolynomial.aeval_X _ _))

private theorem value_not_toric : DeltaRing.delta 2 (value ((ZFrame.polynomial 1).lift.t 0)) ≠ 0 := by
  rw [value_x]
  intro hx
  have he := DeltaRing.frobenius_apply_of_delta_eq_zero hx
  rw [frobenius_padicInt, RingHom.id_apply] at he
  norm_num at he

/-- At q = 1 over ℤ₂ the point x = −1 is toric for y = x+1.
No point agreeing modulo the test ideal is toric for x. -/
public theorem direct_lift_obstruction :
    ∃ (G : ZFrame 1 A) (X : PDChart A 2),
      G.x (MvPolynomial.X 0) = MvPolynomial.X 0 + 1 ∧ framed G 2 X ∧
      ¬ ∃ b, Endpoints X.test (ZFrame.polynomial 1) G b X.lift := by
  obtain ⟨G, hg, _⟩ := open_translation_witness
  refine ⟨G, ⟨pointTest 2, value, value_q⟩, hg, ?_, ?_⟩
  · intro i
    have ht : G.lift.t 0 = (ZFrame.polynomial 1).lift.t 0 + 1 := by
      rw [EtaleFrame.t, EtaleFrame.t, ZFrame.lift_g_X, ZFrame.lift_g_X, hg,
        TensorProduct.tmul_add, Algebra.TensorProduct.one_def.symm, map_add, map_one]
      rfl
    change DeltaRing.delta 2 (value (G.lift.t i)) = 0
    have h1 : value (G.lift.t 0) = 0 :=
      (congrArg value ht).trans ((map_add value _ 1).trans
        ((congrArg₂ (· + ·) value_x (map_one value)).trans (neg_add_cancel _)))
    exact (congrArg (DeltaRing.delta 2)
      ((congrArg (fun j => value (G.lift.t j)) (Subsingleton.elim i 0)).trans h1)).trans
      DeltaRing.delta_zero
  · rintro ⟨b, h⟩
    have hb : (b : Ah(A) →+* ℤ_[2]) = value :=
      RingHom.ext fun x => sub_eq_zero.mp (Ideal.mem_bot.mp (h.agree x))
    have hx : DeltaRing.delta 2 (b ((ZFrame.polynomial 1).lift.t 0) : ℤ_[2]) = 0 := h.x 0
    exact value_not_toric ((congrArg (DeltaRing.delta 2)
      (RingHom.congr_fun hb.symm ((ZFrame.polynomial 1).lift.t 0))).trans hx)

end Masullo.ADII.Scholze.TaylorCrystal
