module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FibreDerivative

/-! Complete I.3.5.6.1. Commutation of Jackson operators
on the self-pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (S : System F p) (A : MixedTest G G p)
  (E : MixedTriple F G G p)

local notation "M" => S.fibre A E
local notation "u(" i ")" => (A.test.q - 1) * A.right (G.lift.t i)
local notation "L" => S.act A E (collapseLeft A)
local notation "T(" i ")" => S.act A E (rightShift A i)

theorem shift_fixed (i j : Fin e) (h : i ≠ j) :
    sigma A i (u(j)) = u(j) := by
  rw [map_mul,map_sub,map_one,sigma_q,sigma_coord,ite_eq_right h.symm]

theorem shift_scaled (i j : Fin e) (h : i ≠ j) (x : M) :
    T(i) (u(j) • x) = u(j) • T(i) x :=
  (S.act_smul A E (rightShift A i) _ _).trans
    (congrArg (fun a : A.test.B => a • T(i) x) (shift_fixed A i j h))

theorem fibreD_shift (i j : Fin e) (h : i ≠ j) (x : M) :
    S.fibreD A E i (T(j) x) = T(j) (S.fibreD A E i x) := by
  apply S.fibre_regular A E i
  dsimp only
  rw [fibreD_spec,← shift_scaled _ _ _ j i h.symm,fibreD_spec,map_sub,
    ← act_comp,← act_comp,rightShift_comm]

theorem fibreD_comm (i j : Fin e) (x : M) :
    S.fibreD A E i (S.fibreD A E j x) = S.fibreD A E j (S.fibreD A E i x) := by
  by_cases hij : i = j
  · rw [hij]
  have hu (x : M) : S.fibreD A E j (u(i) • x) = u(i) • S.fibreD A E j x := by
    rw [fibreD_smul,pairD_fixed A j _ (shift_fixed A j i (Ne.symm hij)),
      shift_fixed A j i (Ne.symm hij),zero_smul,zero_add]
  apply S.fibre_regular A E i
  dsimp only
  rw [fibreD_spec,← hu,fibreD_spec,map_sub,fibreD_shift _ _ _ _ _ (Ne.symm hij)]

end Masullo.ADII.Scholze.TaylorCrystal.System
