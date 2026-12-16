module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairDerivative

/-! Complete I.3.5.6.1. Leibniz and Frobenius rules on the mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing MixedTest Relative CategoryTheory
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "u(" i ")" => (A.test.q - 1) * A.right (G.lift.t i)
variable (i : Fin e)

theorem pairD_mul (x y : A.test.B) :
    pairD A i (x*y) = pairD A i x * y + sigma A i x * pairD A i y := by
  apply (right_coordinate A i).1.left
  dsimp only
  rw [mul_add,← mul_assoc,mul_left_comm _ (sigma A i x),pairD_spec,pairD_spec,pairD_spec,
    map_mul,sub_mul,mul_sub,add_comm,sub_add_sub_cancel]

theorem pairD_fixed (x : A.test.B) (hx : sigma A i x = x) :
    pairD A i x = 0 := by
  apply (right_coordinate A i).1.left
  dsimp only
  rw [pairD_spec,hx,sub_self,mul_zero]

theorem pairD_scalar (x : A.test.B) (hx : sigma A i x = x) (y : A.test.B) :
    pairD A i (x*y) = x * pairD A i y := by
  rw [pairD_mul,pairD_fixed A i x hx,hx,zero_mul,zero_add]

theorem pairD_sigma (x : A.test.B) :
    pairD A i (sigma A i x) = A.test.q * sigma A i (pairD A i x) := by
  have h := congrArg (sigma A i) (pairD_spec A i x)
  rw [map_mul,map_mul,map_sub,map_one,sigma_q,sigma_coord,ite_eq_left rfl,map_sub] at h
  apply (right_coordinate A i).1.left
  dsimp only
  rw [pairD_spec,← h]
  ac_rfl

theorem pairD_frobenius (x : A.test.B) :
    pairD A i (DeltaRing.frobenius p _ x) =
      (QCrys.qInteger A.test.q p * A.right (G.lift.t i) ^ (p-1)) *
        DeltaRing.frobenius p _ (pairD A i x) := by
  have h := congrArg (DeltaRing.frobenius p _) (pairD_spec A i x)
  rw [map_mul,map_mul,QCrys.frobenius_sub_one_of_delta_eq_zero A.test.toric,
    DeltaRing.frobenius_apply_of_delta_eq_zero (A.endpoints.y i),map_sub,
    ← (sigma_delta A i).map_frobenius] at h
  apply (right_coordinate A i).1.left
  dsimp only
  rw [pairD_spec,← h,← pow_sub_one_mul (Fact.out : p.Prime).ne_zero (A.right _)]
  ac_rfl

end Masullo.ADII.Scholze.TaylorCrystal
