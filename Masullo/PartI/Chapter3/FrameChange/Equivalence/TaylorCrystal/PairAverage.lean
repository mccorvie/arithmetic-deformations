module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TripleIso
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Unimodular
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Average
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FinitePresentation
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.7, p. 112. A linear retraction of the actual mixed
cover, used to average sections with descent data. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)

theorem triple_dense (n : ℕ) (z : E.test.B) :
    ∃ x, z - tripleEval A E x ∈ I(E.test) ^ n := by
  let c := fun i => A.left (F.lift.t i)
  let J := Ideal.span {(↑p), base A.test c A.test.q - 1}
  obtain ⟨e,he⟩ := triple_iso A E
  have hp (z) : e (poly A.test c z) = tripleEval A E z := RingHom.congr_fun he z
  have hq : e (base A.test c A.test.q) = E.test.q :=
    (hp (C A.test.q)).trans ((evaluate_coeff _ _ _ _).trans (includePair A E).toric)
  have hj : (J ^ n).map e = I(E.test) ^ n := by
    rw [Ideal.map_pow,show J = _ from rfl,Ideal.map_span,Set.image_pair,map_natCast,map_sub,
      map_one,hq]
  obtain ⟨y,rfl⟩ := e.surjective z
  obtain ⟨w,hw⟩ := dense_poly A.test c n y
  refine ⟨w,?_⟩
  rw [← hp,← map_sub,← hj,Ideal.apply_mem_of_equiv_iff]
  exact hw

theorem triple_mem (n : ℕ) (z : P(A.test)) (hz : tripleEval A E z ∈ I(E.test) ^ n) :
    z ∈ (I(A.test) ^ n).map C ⊔
      integral A.test.preg A.test.q (fun i => A.left (F.lift.t i)) := by
  let c := fun i => A.left (F.lift.t i)
  let J := Ideal.span {(↑p), base A.test c A.test.q - 1}
  obtain ⟨e,he⟩ := triple_iso A E
  have hp (z) : e (poly A.test c z) = tripleEval A E z := RingHom.congr_fun he z
  have hq : e (base A.test c A.test.q) = E.test.q :=
    (hp (C A.test.q)).trans ((evaluate_coeff _ _ _ _).trans (includePair A E).toric)
  have hj : (J ^ n).map e = I(E.test) ^ n := by
    rw [Ideal.map_pow,show J = _ from rfl,Ideal.map_span,Set.image_pair,map_natCast,map_sub,
      map_one,hq]
  rw [← hp,← hj, Ideal.apply_mem_of_equiv_iff] at hz
  change poly A.test c z ∈ Ideal.span {↑p,base A.test c A.test.q - 1} ^ n at hz
  rw [← map_joint,← Ideal.map_pow,poly,RingHom.comp_apply,
    AdicCompletion.algebraMap_mem_map_pow_iff,joint,← Ideal.map_pow,← Ideal.map_pow,
    ← Ideal.mem_comap,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hz
  let L := integral A.test.preg A.test.q c
  rw [show Ideal.comap (Ideal.Quotient.mk L) ⊥ = L from Ideal.mk_ker] at hz
  exact hz

include E in
private theorem triple_unimodular (u : P(A.test) →ₗ[A.test.B] P(A.test))
    (hs : ∀ x, u x - x ∈ integral A.test.preg A.test.q (fun i => A.left (F.lift.t i))) :
    ∃ l : P(A.test) →ₗ[A.test.B] A.test.B, l (u 1) = 1 := by
  let := A.test.complete
  refine unimodular (I(A.test) ^ 1) (I(E.test) ^ 1) (by rw [pow_one]; exact IsAdicComplete.le_jacobson _)
    (A.toTest E.bc) (reduction A E 1) (fun _ => rfl) (reduction_surjective A E 1)
    (tripleEval A E) (evaluate_coeff _ _ _) (u 1) ?_
  obtain ⟨e,he⟩ := triple_iso A E
  rw [← RingHom.congr_fun he, RingHom.comp_apply]
  have h := Ideal.Quotient.eq.mpr (hs 1)
  rw [poly,RingHom.comp_apply,h,map_one,map_one,map_one]

/-- The mixed cover has a continuous linear retraction, even when no
section by a morphism of q-PD tests is available. -/
theorem linear_retraction :
    letI := (A.toTest E.bc).toAlgebra
    ∃ r : E.test.B →ₗ[A.test.B] A.test.B, r 1 = 1 := by
  let := (A.toTest E.bc).toAlgebra
  let := A.test.complete
  obtain ⟨u,hs,hc⟩ := contract A.test.preg A.test.q A.test.toric (fun i => A.left (F.lift.t i))
  obtain ⟨l,hl⟩ := triple_unimodular A E u hs
  exact scalar_retraction (I(A.test)) (I(E.test)) (tripleEval A E)
    (evaluate_coeff _ _ _) (triple_dense A E) _ (triple_mem A E) u hs hc l hl

end Masullo.ADII.Scholze.TaylorCrystal.Relative
