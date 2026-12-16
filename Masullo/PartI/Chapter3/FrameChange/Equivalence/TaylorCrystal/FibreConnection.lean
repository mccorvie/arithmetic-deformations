module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FibreCommutation
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Factorial

/-! Complete I.3.5.6.1. Quasi-nilpotent Jackson connection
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
open scoped TensorProduct
local notation "P" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap P (P ⊗[ℤ] R) h}) (P ⊗[ℤ] R)

theorem right_h :
    A.right (algebraMap P Ah h) = A.test.q - 1 := by
  change A.right (algebraMap P Ah (Polynomial.X - 1)) = _
  rw [map_sub,map_one,map_sub,map_one,A.endpoints.second]

theorem pairD_right (i : Fin e) (f : Ah) :
    pairD A i (A.right f) = A.right (G.lift.partialOp i f) := by
  apply (right_coordinate A i).1.left
  dsimp only
  rw [pairD_spec,← RingHom.comp_apply,sigma_right,RingHom.comp_apply,← right_h,
    ← map_mul,← map_mul,G.lift.partial_difference,map_sub]
  rfl

theorem fibreD_leibniz (i : Fin e) (f : Ah) (x : M) :
    S.fibreD A E i (A.right f • x) =
      A.right (G.lift.partialOp i f) • x + A.right (G.lift.shift i f) • S.fibreD A E i x := by
  rw [fibreD_smul,pairD_right,← RingHom.comp_apply,sigma_right]
  rfl

/-- Restriction of scalars along the second toric lift. -/
@[expose] def fibreConnection :
    letI : Module Ah M := Module.compHom M A.right
    QConnection G M :=
  letI : Module Ah M := Module.compHom M A.right
  { D := S.fibreD A E
    comm := S.fibreD_comm A E
    leibniz := S.fibreD_leibniz A E }

theorem fibreConnection_qn :
    letI : Module Ah M := Module.compHom M A.right
    (S.fibreConnection A E).QuasiNilpotent := by
  let : Module Ah M := Module.compHom M A.right
  intro x i n _
  obtain ⟨j,hj⟩ := factorial_span A.test n
  obtain ⟨m,hm⟩ := S.fibreD_eventually A E i j x
  refine ⟨m,fun k hk => ?_⟩
  apply factorial_special A.test A.right (fun _ _ => rfl) _ (right_h A) n
  exact Submodule.smul_mono_left hj (hm k hk)

end Masullo.ADII.Scholze.TaylorCrystal.System
