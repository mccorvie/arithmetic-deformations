module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairCoordinate
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Cover
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Comparison

/-! Complete I.3.5.6.1. Right dilation on a mixed test and its action
on a dense family of divided coordinates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative CategoryTheory
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

@[expose] def rightShift (i : Fin e) : pair A ⟶ pair A := by
  let h := shift_right A.endpoints i
  obtain ⟨hd,hi,hl,_⟩ := A.toTest_spec h
  refine ⟨A.toTest h,hd,hi,?_,?_⟩
  · exact (congrArg (A.toTest h) A.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans A.endpoints.first)
  · intro x
    change A.toTest h (A.left x) - A.left x ∈ A.test.J
    rw [← RingHom.comp_apply,hl,sub_self]
    exact Ideal.zero_mem _

@[expose] def sigma (i : Fin e) : A.test.B →+* A.test.B := (rightShift A i).map

theorem sigma_q (i : Fin e) : sigma A i A.test.q = A.test.q := (rightShift A i).toric

theorem sigma_delta (i : Fin e) : IsDeltaMap p (sigma A i) := (rightShift A i).delta

theorem sigma_left (i : Fin e) : (sigma A i).comp A.left = A.left :=
  (A.toTest_spec (shift_right A.endpoints i)).2.2.1

theorem sigma_right (i : Fin e) :
    (sigma A i).comp A.right = A.right.comp (G.lift.shift i).toRingHom :=
  (A.toTest_spec (shift_right A.endpoints i)).2.2.2

theorem sigma_coord (i j : Fin e) :
    sigma A i (A.right (G.lift.t j)) =
      if j = i then A.test.q * A.right (G.lift.t j) else A.right (G.lift.t j) := by
  rw [← RingHom.comp_apply,sigma_right,RingHom.comp_apply,AlgHom.toRingHom_eq_coe]
  change A.right (G.lift.shift i (G.lift.t j)) = _
  rw [G.lift.shift_t]
  split
  · rw [map_mul,A.endpoints.second]
  · rfl

theorem sigma_divided (i j : Fin e) (y : A.test.B)
    (hy : QCrys.qInteger A.test.q p * y =
      DeltaRing.frobenius p _ (A.right (G.lift.t j) - A.left (G.lift.t j))) :
    sigma A i y - y =
      if j = i then (A.test.q - 1) * A.right (G.lift.t j) ^ p else 0 := by
  apply A.test.regular.left
  dsimp only
  rw [mul_sub,show QCrys.qInteger A.test.q p * sigma A i y =
    sigma A i (QCrys.qInteger A.test.q p * y) by rw [map_mul,QCrys.map_qInteger,sigma_q],
    hy,(sigma_delta A i).map_frobenius,map_sub,sigma_coord,← RingHom.comp_apply,
    sigma_left,← map_sub,sub_sub_sub_cancel_right]
  split
  · rw [← sub_one_mul,map_mul,QCrys.frobenius_sub_one_of_delta_eq_zero A.test.toric,
      DeltaRing.frobenius_apply_of_delta_eq_zero (A.endpoints.y j),mul_assoc]
  · rw [sub_self,map_zero,mul_zero]

end Masullo.ADII.Scholze.TaylorCrystal
