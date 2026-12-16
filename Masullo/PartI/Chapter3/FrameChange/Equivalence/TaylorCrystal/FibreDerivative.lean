module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Fibre
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairConvergence

/-! Complete I.3.5.6.1. Right derivatives on the descended module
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
variable (i : Fin e)

theorem shift_generator (a : A.test.B) (x : M) :
    T(i) (a • L x) - a • L x = u(i) • (pairD A i a • L x) := by
  rw [act_smul,← act_comp,collapse_shift,← mul_smul,pairD_spec,sub_smul]
  rfl

theorem shift_difference (x : M) : ∃ y : M, T(i) x - x = u(i) • y := by
  refine S.fibre_induct A E (collapseLeft A) (fun x => ∃ y : M, T(i) x - x = u(i) • y)
    ?_ (fun a m => ⟨_,S.shift_generator A E i a m⟩) x
  rintro x y ⟨a,ha⟩ ⟨b,hb⟩
  exact ⟨a+b,by rw [map_add,add_sub_add_comm,ha,hb,smul_add]⟩

/-- The Jackson quotient of the restriction along the right dilation. -/
def fibreD : M →+ M where
  toFun x := (S.shift_difference A E i x).choose
  map_zero' := by
    apply S.fibre_regular A E i
    exact (S.shift_difference A E i 0).choose_spec.symm.trans (by
      dsimp only
      rw [map_zero,sub_self,smul_zero])
  map_add' x y := by
    apply S.fibre_regular A E i
    dsimp only
    rw [smul_add,← (S.shift_difference A E i x).choose_spec,
      ← (S.shift_difference A E i y).choose_spec,← (S.shift_difference A E i (x+y)).choose_spec,
      map_add,add_sub_add_comm]

theorem fibreD_spec (x : M) :
    u(i) • S.fibreD A E i x = T(i) x - x :=
  (S.shift_difference A E i x).choose_spec.symm

theorem fibreD_generator (a : A.test.B) (x : M) :
    S.fibreD A E i (a • L x) = pairD A i a • L x :=
  S.fibre_regular A E i ((S.fibreD_spec A E i _).trans (S.shift_generator A E i a x))

theorem fibreD_smul (a : A.test.B) (x : M) :
    S.fibreD A E i (a • x) =
      pairD A i a • x + sigma A i a • S.fibreD A E i x := by
  refine S.fibre_induct A E (collapseLeft A) (fun x => S.fibreD A E i (a • x) =
    pairD A i a • x + sigma A i a • S.fibreD A E i x) ?_ ?_ x
  · intro x y hx hy
    rw [smul_add,map_add,hx,hy,map_add,smul_add,smul_add,add_add_add_comm]
  · intro b m
    rw [← mul_smul,fibreD_generator,pairD_mul,add_smul,mul_smul,mul_smul,fibreD_generator]

theorem fibreD_iterate (a : A.test.B) (x : M) (n : ℕ) :
    (S.fibreD A E i)^[n] (a • L x) = (pairD A i)^[n] a • L x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fibreD_generator,Function.iterate_succ_apply']

theorem fibreD_eventually (n : ℕ) (x : M) :
    ∃ m : ℕ, ∀ k ≥ m, (S.fibreD A E i)^[k] x ∈
      Ideal.span {(p : A.test.B), A.test.q - 1} ^ n • (⊤ : Submodule A.test.B M) := by
  let P := Ideal.span {(p : A.test.B), A.test.q - 1} ^ n • (⊤ : Submodule A.test.B M)
  refine S.fibre_induct A E (collapseLeft A) (fun x =>
    ∃ m : ℕ, ∀ k ≥ m, (S.fibreD A E i)^[k] x ∈ P) ?_ ?_ x
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,fun k hk => ?_⟩
    rw [iterate_map_add]
    exact P.add_mem (ha k (le_of_max_le_left hk)) (hb k (le_of_max_le_right hk))
  · intro a x
    obtain ⟨m,hm⟩ := pairD_eventually A i n a
    refine ⟨m,fun k hk => ?_⟩
    rw [fibreD_iterate]
    exact Submodule.smul_mem_smul (hm k hk) Submodule.mem_top

end Masullo.ADII.Scholze.TaylorCrystal.System
