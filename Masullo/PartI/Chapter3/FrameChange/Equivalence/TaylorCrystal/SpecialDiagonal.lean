module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Chart
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Lifts
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7. The ordinary special diagonal of a mixed pair
takes values in the special fibre of a specified complete chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Chart

open TauCeti MixedTest
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Q(" R ")" => algebraMap S Ah(R) Polynomial.X
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}

variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {F : ZFrame d R} {G : ZFrame e R} (C : Chart G p)

theorem ideal_jacobson : C.T.J ≤ Ring.jacobson C.T.B := by
  have := C.T.complete
  rw [C.base]
  exact le_trans (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _
    (Set.mem_singleton _)))) (IsAdicComplete.le_jacobson (Ideal.span {↑p,C.T.q - 1}))

private theorem at_one :
    Ideal.Quotient.mk C.T.J (C.a Q(R)) = 1 := by
  rw [C.point.first,← sub_eq_zero,← map_one (Ideal.Quotient.mk C.T.J),
    ← map_sub,Ideal.Quotient.eq_zero_iff_mem,C.base]
  exact Ideal.mem_span_singleton_self _

/-- Both endpoints specialize to the given lift modulo the chart ideal. -/
theorem special_diagonal (B : MixedTest F G p) :
    ∃ t : B.test.B →+* C.T.B ⧸ C.T.J,
      t.comp B.left = (Ideal.Quotient.mk C.T.J).comp C.a ∧
      t.comp B.right = (Ideal.Quotient.mk C.T.J).comp C.a := by
  have := test_complete_p C.T
  let b := C.a.comp (constIncl R)
  have hb : (pI(p,R)).map b ≤ pI(p,C.T.B) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  let a := AdicCompletion.liftOfComplete b hb
  obtain ⟨g,hq,hl,hr⟩ := Masullo.ADII.Scholze.MixedTest.augmentation B
  let t := (Ideal.Quotient.mk C.T.J).comp (a.comp g)
  have eq (u : Ah(R) →+* B.test.B) (hu : u Q(R) = B.test.q)
      (hv : ∀ x, g (u (constIncl R x)) = algebraMap R (AdicCompletion (pI(p,R)) R) x) :
      t.comp u = (Ideal.Quotient.mk C.T.J).comp C.a := by
    have h1 : (t.comp u) Q(R) = 1 := by
      simp only [t,RingHom.comp_apply,hu,hq,map_one]
    refine MixedTest.lift_ext ⊥ (by rw [h1,sub_self]; exact Ideal.zero_mem _) (h1.trans C.at_one.symm) ?_
    intro x
    change Ideal.Quotient.mk C.T.J (a (g (u (constIncl R x)))) = _
    rw [hv]
    exact congrArg (Ideal.Quotient.mk C.T.J)
      (AdicCompletion.liftOfComplete_algebraMap b hb x)
  exact ⟨t,eq B.left B.endpoints.first hl,eq B.right B.endpoints.second hr⟩

end Masullo.ADII.Scholze.TaylorCrystal.Chart
