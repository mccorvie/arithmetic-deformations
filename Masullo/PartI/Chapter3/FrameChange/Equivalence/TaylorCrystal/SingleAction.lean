module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleSection

/-! Complete I.3.5.6.1. Action of each dilation on the completed chart
via the right generator map. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (S : System F p) (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
  (B : MixedTest H G p) (D : MixedTriple F H G p)

local notation "M" => S.fibre A E
local notation "V" => S.single C A E
local notation "L" => S.place C A E A E
local notation "P" => S.reduce C A E
local notation "T(" i ")" => S.act A E (rightShift A i)

@[expose] def shiftSingle (i : Fin e) : V →+ V := (P).comp ((T(i)).comp L)

theorem place_shift (i : Fin e) (x : V) :
    S.place C A E B D (S.shiftSingle C A E i x) =
      (show S.pairObj B D from S.restrict B D B D (rightShift B i) (S.place C A E B D x)) := by
  obtain ⟨x,rfl⟩ := S.reduce_surjective C A E x
  change S.place C A E B D (P (T(i) (L (P x)))) = _
  rw [place_self_reduce,← act_comp,place_reduce,place_reduce]
  exact (S.restrict_comp A E A E B D (collapseRight A ≫ rightShift A i)
    (toRight C A B) x).symm.trans ((congrArg
      (fun a => (show S.pairObj B D from S.restrict A E B D a x)) (toRight_shift C A B i)).trans
        (S.restrict_comp A E B D B D (toRight C A B) (rightShift B i) x))

theorem place_fixed (x : V) :
    S.act A E (collapseRight A) (L x) = L x := by
  exact (S.place_self_reduce C A E (L x)).symm.trans (congrArg L (S.reduce_place C A E x))

theorem fibreD_fixed (i : Fin e) (x : V) :
    S.act A E (collapseRight A) (S.fibreD A E i (L x)) = S.fibreD A E i (L x) := by
  have h : T(i) (L x) = L (S.shiftSingle C A E i x) := (S.place_shift C A E A E i x).symm
  let r : A.test.B →+* A.test.B := (collapseRight A).map
  have hq : r ((A.test.q - 1) * A.right (G.lift.t i)) =
      (A.test.q - 1) * A.right (G.lift.t i) := by
    have hr : r A.test.q = A.test.q := (collapseRight A).toric
    have hr' : r.comp A.right = A.right := (collapse_right A).2
    rw [map_mul,map_sub,map_one,hr,← RingHom.comp_apply,hr']
  apply S.fibre_regular A E i
  dsimp only
  exact (congrArg (fun a : A.test.B => a • S.act A E (collapseRight A)
    (S.fibreD A E i (L x))) hq.symm).trans (by
      erw [← act_smul,fibreD_spec,h,map_sub,place_fixed,place_fixed])

/-- The right Jackson derivative, restricted to the single evaluation. -/
@[expose] def singleD (i : Fin e) : V →+ V := (P).comp ((S.fibreD A E i).comp L)

theorem place_singleD (i : Fin e) (x : V) :
    L (S.singleD C A E i x) = S.fibreD A E i (L x) :=
  (S.place_self_reduce C A E _).trans (S.fibreD_fixed C A E i x)

end Masullo.ADII.Scholze.TaylorCrystal.System
