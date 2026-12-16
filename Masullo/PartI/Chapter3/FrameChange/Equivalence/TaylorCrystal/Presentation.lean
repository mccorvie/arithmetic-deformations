module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Completion
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RelativeMap
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Complete I.3.5.7, p. 112. The completed relative presentation
has both regularity properties required of a q-PD test. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open TauCeti MvPolynomial
variable {d p : ℕ} [Fact p.Prime] (T : PDTest p) (c : Fin d → T.B)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "Q(" T "," c ")" => P(T) ⧸ L(T,c)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}

/-- The adic ideal on the uncompleted relative algebra. -/
@[expose] def joint : Ideal (Q(T,c)) :=
  Ideal.map (Ideal.Quotient.mk (L(T,c))) (Ideal.map C (I(T)))

local notation "D(" T "," c ")" => AdicCompletion (joint T c) (Q(T,c))

/-- Polynomial evaluation in the completed presentation. -/
@[expose] def poly : P(T) →+* D(T,c) :=
  (algebraMap (Q(T,c)) (D(T,c))).comp (Ideal.Quotient.mk (L(T,c)))

/-- The coefficient map of the completed presentation. -/
@[expose] def base : T.B →+* D(T,c) := (poly T c).comp C

theorem regular_base (b : T.B) (hb : IsRegular b) : IsRegular (base T c b) := by
  let := T.complete
  obtain ⟨u,hs,hc⟩ := contract T.preg T.q T.toric c
  exact regular_of_contract (I(T)) (L(T,c)) u hs hc b hb

theorem regular_natCast : IsRegular (p : D(T,c)) := by
  rw [← map_natCast (base T c)]
  exact regular_base T c _ T.preg

theorem regular_qInteger : IsRegular (QCrys.qInteger (base T c T.q) p) := by
  rw [← QCrys.map_qInteger]
  exact regular_base T c _ T.regular

theorem joint_fg : (joint T c).FG :=
  Ideal.FG.map (Ideal.FG.map (Submodule.fg_span ((Set.finite_singleton _).insert _)) _) _

theorem map_joint :
    (joint T c).map (algebraMap _ (D(T,c))) = Ideal.span {(p : D(T,c)), base T c T.q - 1} := by
  change Ideal.map (algebraMap (Q(T,c)) (D(T,c)))
    (Ideal.map (Ideal.Quotient.mk (L(T,c))) (Ideal.map C (I(T)))) = _
  rw [Ideal.map_map, Ideal.map_map, Ideal.map_span, Set.image_pair, map_natCast, map_sub,
    map_one]
  rfl

theorem complete :
    IsAdicComplete (Ideal.span {(p : D(T,c)), base T c T.q - 1}) (D(T,c)) := by
  rw [← map_joint, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (joint_fg T c)

end Masullo.ADII.Scholze.TaylorCrystal.Relative
