module

public import Masullo.AppendixA.Relative.Construction.IntegralEnvelope
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Evaluation

/-! Complete A.7.3.6. Passing to the factorial completion, the filtered
colimit of presentations and the Taylor expansion. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII Masullo.ADII.Scholze CategoryTheory Hab RelativeNerve
open RelativeTotal RelativeTotal.Precision MvPolynomial
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {B D : Type} [CommRing B] [CommRing D] [Algebra ℚ D] {m : ℕ}

section
variable {e : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation e T)
local notation "ι" => algebraMap P[e] (U.toAmbient.Bf U.J)

/-- A bounded evaluation of a completed stage has the value of an
actual element of the tensor envelope at every argument. -/
theorem stage (f : U.habiroEnvelope →+* D) (g : B →+* D) (k : P[e] →+* B)
    (hb : StageBound U f) (he : ∀ z, f (U.toHabiroEnvelope (ι z)) = g (k z))
    (hs : IsUnit (m.factorial : B)) (hm : k (algebraMap S P[e] h) ^ m = 0)
    (hj : ∀ x ∈ U.J, k x ∈ increments B) (x : U.habiroEnvelope) : f x ∈ g.range := by
  obtain ⟨n,hn⟩ := hb
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective ((show U.fractional.HSystem.limit from x).val n)
  rw [hn x (U.toHabiroEnvelope z) hz.symm]
  exact envelope U.toAmbient U.J (f.comp U.toHabiroEnvelope) g k he hs hm hj z

end

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E : (smoothAlgebras R).FullSubcategory} {a : SimplexCategory}

private theorem joint (w : Points E a B) (hw : ∀ i z, (w.v i z - w.v 0 z)^2 = 0)
    (V : generators F E) : ∀ x ∈ (toric F V a).J, poly F w V x ∈ increments B := by
  let I := increments B
  let q := Ideal.Quotient.mk I
  let b := (Algebra.TensorProduct.lift w.s.toIntAlgHom (w.v 0).toIntAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
  have he : q.comp (poly F w V) = (q.comp b).comp (evaluation F V a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : evaluation F V a (C c) = c ⊗ₜ[ℤ] (1 : E.obj) :=
        (aeval_C _ _).trans (Algebra.TensorProduct.algebraMap_apply _)
      simp only [RingHom.comp_apply, poly, eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hc, b, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    · intro k
      obtain ⟨i, rfl⟩ := (indices F V a).surjective k
      simp only [RingHom.comp_apply, poly, eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RelativeNerve.evaluation, aeval_X, Equiv.symm_apply_apply, b, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul]
      rcases i with i | ⟨j,x⟩
      · rfl
      · exact Ideal.Quotient.eq.mpr (Ideal.subset_span (hw j x.val))
  rw [toric_J]
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q.comp (poly F w V) x = 0
  rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

/-- The rational evaluation of the expanded nerve, tested on an
ordinary jet with square-zero increments, takes values in the image
of that jet before rationalization, after inverting m!. -/
theorem nerve (w : Points E a B) (hw : ∀ i z, (w.v i z - w.v 0 z)^2 = 0)
    (hs : IsUnit (m.factorial : B)) (hm : w.s h ^ m = 0)
    (f : ((expandedNerve F).obj E).obj a →+* D) (g : B →+* D)
    (hb : Bounded F E a f)
    (he : ∀ (V : generators F E) x,
      f (insertStage F V a (coefficient F V a x)) = g (poly F w V x))
    (x : ((expandedNerve F).obj E).obj a) : f x ∈ g.range := by
  let π := QuotientAddGroup.mk' g.range.toAddSubgroup
  have hπ : ∀ z, π z = 0 ↔ z ∈ g.range := fun z => QuotientAddGroup.eq_zero_iff z
  apply (hπ _).mp
  refine taylor_ext _ (π.comp f.toAddMonoidHom) 0 (bounded_comp F hb π).1
    ⟨0, fun _ => rfl⟩ ?_ x
  intro y
  obtain ⟨V,z,rfl⟩ := exists_representative F a y
  apply (hπ _).mpr
  have hv : poly F w V (algebraMap S _ h) = w.s h := eval₂Hom_C _ _ _
  exact stage (toric F V a) (f.comp (insertStage F V a)) g (poly F w V)
    (hb.2 V) (he V) hs (by rw [hv, hm]) (joint F w hw V) z

end Masullo.ADI.Scholze.Construction.IntegralOrbit
