module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.SingleAction

/-! Complete I.3.5.6.1. Quasi-nilpotent connection on the single chart
and its dilation on the mixed pairs. -/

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
local notation "Z" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap Z (Z ⊗[ℤ] R) h}) (Z ⊗[ℤ] R)

theorem singleD_comm (i j : Fin e) (x : V) :
    S.singleD C A E i (S.singleD C A E j x) = S.singleD C A E j (S.singleD C A E i x) := by
  apply S.place_injective C A E
  erw [place_singleD,place_singleD,place_singleD,place_singleD,fibreD_comm]

theorem place_scalar (f : Ah) (x : V) : L (C.a f • x) = A.right f • L x := by
  rw [place_smul,← RingHom.comp_apply,(C.right_spec A).2]

theorem singleD_leibniz (i : Fin e) (f : Ah) (x : V) :
    S.singleD C A E i (C.a f • x) =
      C.a (G.lift.partialOp i f) • x + C.a (G.lift.shift i f) • S.singleD C A E i x := by
  apply S.place_injective C A E
  erw [place_singleD,place_scalar,fibreD_leibniz,map_add,place_scalar,place_scalar,place_singleD]
  rfl

/-- The integral connection on the finite projective module on the second lift. -/
@[expose] def singleConnection :
    letI : Module Ah V := Module.compHom V C.a
    QConnection G V :=
  letI : Module Ah V := Module.compHom V C.a
  { D := S.singleD C A E
    comm := S.singleD_comm C A E
    leibniz := S.singleD_leibniz C A E }

theorem singleD_iterate (i : Fin e) (n : ℕ) (x : V) :
    L ((S.singleD C A E i)^[n] x) = (S.fibreD A E i)^[n] (L x) := by
  induction n with
  | zero => rfl
  | succ n ih => erw [Function.iterate_succ_apply',place_singleD,ih,Function.iterate_succ_apply']

theorem singleConnection_qn :
    letI : Module Ah V := Module.compHom V C.a
    (S.singleConnection C A E).QuasiNilpotent := by
  let : Module Ah V := Module.compHom V C.a
  let : Module Ah M := Module.compHom M A.right
  intro x i n hn
  obtain ⟨m,hm⟩ := S.fibreConnection_qn A E (L x) i n hn
  let I := Ideal.span {(n.factorial : Ah),algebraMap Z Ah h}
  have hs (y : M) (hy : y ∈ I • (⊤ : Submodule Ah M)) :
      P y ∈ I • (⊤ : Submodule Ah V) := by
    refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun a b ha hb => ?_)
    · change P (A.right a • z) ∈ _
      rw [reduce_smul,← RingHom.comp_apply,C.project_right]
      exact (show a • P z ∈ I • (⊤ : Submodule Ah V) from Submodule.smul_mem_smul ha Submodule.mem_top)
    · rw [map_add]
      exact add_mem ha hb
  refine ⟨m,fun k hk => ?_⟩
  have h := hs _ (hm k hk)
  change P ((S.fibreD A E i)^[k] (L x)) ∈ _ at h
  erw [← singleD_iterate,reduce_place] at h
  exact h

theorem shiftSingle_eq (i : Fin e) (x : V) :
    S.shiftSingle C A E i x =
      x + C.a (algebraMap Z Ah h * G.lift.t i) • S.singleD C A E i x := by
  have h := S.fibreD_spec A E i (L x)
  rw [← right_h A,← map_mul,← place_singleD] at h
  apply S.place_injective C A E
  rw [map_add,place_scalar]
  exact (S.place_shift C A E A E i x).trans (eq_add_of_sub_eq' h.symm)

theorem single_dilation (i : Fin e) (x : V) :
    letI : Module Ah V := Module.compHom V C.a
    S.place C A E B D ((S.singleConnection C A E).dilation i x) =
      (show S.pairObj B D from S.restrict B D B D (rightShift B i) (S.place C A E B D x)) := by
  have h := S.place_shift C A E B D i x
  rw [shiftSingle_eq] at h
  exact h

end Masullo.ADII.Scholze.TaylorCrystal.System
