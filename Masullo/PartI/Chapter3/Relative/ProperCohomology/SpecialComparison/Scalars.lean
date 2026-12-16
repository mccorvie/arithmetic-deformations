module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Evaluation
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete I.3.5.5.1, pp. 107–108. The scalar action transported by
evaluation agrees with *each* copy of R inside the completed diagonal.
It suffices to compute the section at the base in degree zero. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," a "]" =>
  MvPolynomial (Fin (SimplexCategory.len a + 1) × {v // v ∈ Subtype.val V}) A₀

open Limits
local notation "X(" E "," a ")" => (Functor.obj (Functor.obj (specialNerve F) E) a : CommAlgCat R)
local notation "Y(" E "," a ")" => (Functor.obj (Functor.obj (diagonals F) E) a : CommAlgCat A₀)
local notation "O(" V "," a ")" => DividedPowerEnvelope.object (ordinary F V a)
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open scoped TensorProduct
open Hab ToricPresentation
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section

variable {e k : ℕ} {B L : Type} [CommRing B] [Algebra S B] [CommRing L]
    (G : FramedPresentation e k B)
local notation "U" => G.presentation
local notation "T" => AdicCompletion
  (Ideal.span {algebraMap Habiro (habiroEnvelope U) (algebraMap S Habiro h)}) (habiroEnvelope U)

private theorem section_eval (f : T →+* L) (v : B →+* L)
    (hv : v (algebraMap S B h) = 0)
    (hp : ∀ p : P[e+k], f (expand.app (U).habiroEnvelope
      ((U).toHabiroEnvelope (algebraMap _ _ p))) = v ((U).ε p)) (z : B) :
    f (stageLift G (algebraMap B (AdicCompletion (Ideal.span {algebraMap S B h}) B) z)) =
      v z := by
  let W := G.presentation
  let A := AdicCompletion W.a P[e+k]
  let g := f.comp (ordinaryLift G)
  have he : g.comp (algebraMap P[e+k] A) = v.comp W.ε.toRingHom := by
    apply RingHom.ext
    intro p
    exact (congrArg f (ordinaryLift_of G p)).trans (hp p)
  have hl : W.a.map (algebraMap P[e+k] A) ≤ RingHom.ker g := by
    rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, he]
    apply sup_le
    · intro p h
      exact RingHom.mem_ker.mpr ((congrArg v (RingHom.mem_ker.mp h)).trans (map_zero v))
    · rw [Ideal.span_singleton_le_iff_mem]
      exact RingHom.mem_ker.mpr ((congrArg v (W.ε.commutes h)).trans hv)
  obtain ⟨p,rfl⟩ := W.onto z
  have hx : G.sectionMap (W.ε p) - algebraMap P[e+k] A p ∈
      RingHom.ker (AdicCompletion.evalOneₐ W.a).toRingHom := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr ((G.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map W.a W.a.fg_of_isNoetherianRing] at hx
  have h' := RingHom.mem_ker.mp (hl hx)
  rw [map_sub, sub_eq_zero] at h'
  exact (congrArg f (stageLift_of G _)).trans (h'.trans (RingHom.congr_fun he p))

end

/-- Vertex values in the completed diagonal, with the original R-action. -/
@[expose] def vertex (E : Sm) (a : SimplexCategory) (j : Fin (a.len+1)) :
    E.obj →+* Z(E,a) :=
  (pdSystem D(E,a.len).dividedPowers).of.comp ((identity F E).vertex j)

private theorem complete_of {D D' : DividedPowerRing.{0}} (f : D ⟶ D') (x : D) :
    completeMap f ((pdSystem D.dividedPowers).of x) = (pdSystem D'.dividedPowers).of (f x) := by
  apply Subtype.ext
  funext n
  exact completeMap_val f _ n x rfl

theorem vertex_simplex {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin (a.len+1)) (x : E.obj) :
    ((diagonalAlgebras F).obj E).map θ (vertex F E a j x) =
      vertex F E b (θ.toOrderHom j) x :=
  (complete_of (Presentation.substitution (identity F E).refl θ.toOrderHom)
    ((identity F E).vertex j x)).trans
      (congrArg (pdSystem D(E,b.len).dividedPowers).of (Presentation.substitution_vertex (identity F E).refl θ.toOrderHom j x))

theorem vertex_map (f : E ⟶ E') (a : SimplexCategory) (j : Fin (a.len+1)) (x : E.obj) :
    ((diagonalAlgebras F).map f).app a (vertex F E a j x) =
      vertex F E' a j (f.hom.hom x) :=
  (complete_of (Presentation.substitution (change F f) (id : Fin (a.len+1) → _))
    ((identity F E).vertex j x)).trans (congrArg (pdSystem D(E',a.len).dividedPowers).of
      (Presentation.substitution_vertex (change F f) id j x))

section Base

local notation "B" => baseObject R
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Y₀" => Y(B,⦋0⦌)
local notation "v₀" => vertex F B ⦋0⦌ 0

variable (V : generators F (baseObject R))

private theorem evaluation_zero (p : B[V,⦋0⦌]) :
    evaluate F V ⦋0⦌ (pdCoefficient F V ⦋0⦌ p) = v₀ (evaluation₀ F V ⦋0⦌ p) := by
  have he : (evaluatePD F V ⦋0⦌).toRingHom.comp (ordinary F V ⦋0⦌).algebraMap.toRingHom =
      ((identity F B).vertex (0 : Fin 1)).comp (evaluation₀ F V ⦋0⦌) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change evaluatePD F V ⦋0⦌ ((ordinary F V ⦋0⦌).algebraMap.toRingHom (MvPolynomial.C t)) =
        (identity F B).vertex (0 : Fin 1) (evaluation₀ F V ⦋0⦌ (MvPolynomial.C t))
      refine (evaluatePD_C F V _ t).trans (congrArg _ ?_)
      exact (MvPolynomial.eval₂Hom_C _ _ t).symm
    · rintro ⟨j,w⟩
      obtain rfl := Subsingleton.elim (0 : Fin 1) j
      change evaluatePD F V ⦋0⦌ ((ordinary F V ⦋0⦌).algebraMap.toRingHom (MvPolynomial.X (0,w))) =
        (identity F B).vertex (0 : Fin 1) (evaluation₀ F V ⦋0⦌ (MvPolynomial.X (0,w)))
      refine (evaluatePD_X F V _ 0 w).trans (congrArg _ ?_)
      change w.val = evaluation₀ F V ⦋0⦌ (MvPolynomial.X (0,w))
      rw [evaluation₀, MvPolynomial.eval₂Hom_X']
  exact (evaluate_coefficient F V ⦋0⦌ p).trans
    (congrArg (pdSystem D(B,0).dividedPowers).of (RingHom.congr_fun he p))

variable (R) in
private def atOne : RQ →+* R :=
  (constAug R).comp (algebraMap (RQ) (A))

variable (R) in
private theorem atOne_h : atOne R (algebraMap S (RQ) h) = 0 := by
  change constAug R (algebraMap (RQ) (A) (algebraMap S (RQ) h)) = 0
  rw [← IsScalarTower.algebraMap_apply, ← RingHom.mem_ker, ker_constAug]
  exact Ideal.mem_span_singleton_self _

private theorem atOne_const (r : R) : atOne R ((1 : S) ⊗ₜ[ℤ] r) = r := constAug_constIncl r

private theorem atOne_evaluation :
    (evaluation₀ F V ⦋0⦌).comp (reducePolynomial F V ⦋0⦌) =
      (atOne R).comp (evaluation F V ⦋0⦌).toRingHom := by
  apply MvPolynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · have hh := atOne_h R
      rw [h, map_sub, map_one, map_sub, map_one, sub_eq_zero] at hh
      change evaluation₀ F V ⦋0⦌ (reducePolynomial F V ⦋0⦌ (MvPolynomial.C Polynomial.X)) =
        atOne R (evaluation F V ⦋0⦌ (MvPolynomial.C Polynomial.X))
      erw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hh]
      simp only [reducePolynomial, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,
        RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
      rfl
  · intro i
    change evaluation₀ F V ⦋0⦌ (reducePolynomial F V ⦋0⦌ (MvPolynomial.X i)) =
      atOne R (evaluation F V ⦋0⦌ (MvPolynomial.X i))
    obtain ⟨j | ⟨j,w⟩,rfl⟩ := (indices F V ⦋0⦌).surjective i
    · have h := evaluation_base F V ⦋0⦌ j
      rw [basePolynomial, MvPolynomial.rename_X] at h
      rw [reducePolynomial_base,
        evaluation₀, MvPolynomial.eval₂Hom_C, h]
      exact (atOne_const (R := R) (baseValue F B j)).symm
    · change evaluation₀ F V ⦋0⦌ (reducePolynomial F V ⦋0⦌ (RelativeNerve.Y F V ⦋0⦌ j w)) =
        atOne R (evaluation F V ⦋0⦌ (RelativeNerve.Y F V ⦋0⦌ j w))
      rw [reducePolynomial_Y, evaluation_Y, evaluation₀, MvPolynomial.eval₂Hom_X']
      exact (atOne_const (R := R) w.val).symm


local notation "U₀" => toric F V ⦋0⦌
local notation "H₀" => habiroEnvelope U₀
local notation "D₀" => Functor.obj (nerve F B) ⦋0⦌

private def baseEval : (completeAlgebra.obj H₀ : CommAlgCat Habiro) →+* Y₀ :=
  (fibreEvaluation F B ⦋0⦌).comp ((residue.app D₀).hom.toRingHom.comp
    (completeAlgebra.map ((RelativeNerve.inclusion F V).app ⦋0⦌)).hom.toRingHom)

private theorem baseEval_expand (x : H₀) :
    baseEval F V (expand.app H₀ x) = evaluate F V ⦋0⦌ (stageSpecialize F V ⦋0⦌ x) := by
  let i := (RelativeNerve.inclusion F V).app ⦋0⦌
  have hi := ConcreteCategory.congr_hom (expand.naturality i) x
  change fibreEvaluation F B ⦋0⦌ (residue.app D₀ (completeAlgebra.map i (expand.app H₀ x))) = _
  erw [← hi, residue_expand, ← stageι_specialize, fibreEvaluation_stage]

private theorem baseEval_polynomial (p : P[d+(⦋0⦌.len+1)*V.val.card]) :
    baseEval F V (expand.app H₀ (coefficient F V ⦋0⦌ p)) = v₀ (atOne R ((U₀).ε p)) := by
  rw [baseEval_expand, stageSpecialize_polynomial, evaluation_zero, toric_eval]
  exact congrArg v₀ (RingHom.congr_fun (atOne_evaluation F V) p)

private theorem baseEval_const (r : R) :
    baseEval F V (stageLift (framed F V ⦋0⦌) (constIncl R r)) = v₀ r := by
  refine (section_eval (framed F V ⦋0⦌) (baseEval F V) ((v₀).comp (atOne R))
    ?_ (baseEval_polynomial F V) ((1 : S) ⊗ₜ[ℤ] r)).trans (congrArg v₀ (atOne_const r))
  exact (congrArg v₀ (atOne_h R)).trans (map_zero _)

private theorem base_scalar (r : R) : v₀ r = algebraMap R Z(B,⦋0⦌) r := by
  let := generators_filtered F B
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F B)
  have hi : (baseAction F).app B = 𝟙 (nerve F B) := nerveMap_id F B
  change v₀ r = fibreEvaluation F B ⦋0⦌ (residue.app D₀ (scalars F B ⦋0⦌ (constIncl R r)))
  erw [scalars_apply F B ⦋0⦌ V, hi, NatTrans.id_app, completeAlgebra.map_id, ConcreteCategory.id_apply]
  exact (baseEval_const F V r).symm

end Base

/-- The R-action coming from the Taylor lift agrees with every vertex. -/
theorem vertex_scalar (E : Sm) (a : SimplexCategory) (j : Fin (a.len+1)) (r : R) :
    vertex F E a j (algebraMap R E.obj r) = algebraMap R Z(E,a) r := by
  let θ := SimplexCategory.const ⦋0⦌ a j
  have h := vertex_simplex F (E := baseObject R) θ 0 r
  rw [base_scalar] at h
  have h' := vertex_map F (fromBase E) a j r
  exact h'.symm.trans ((congrArg (((diagonalAlgebras F).map (fromBase E)).app a)
    (h.symm.trans ((((diagonalAlgebras F).obj _).map θ).hom.commutes r))).trans
      ((((diagonalAlgebras F).map (fromBase E)).app a).hom.commutes r))

end Masullo.ADII.Scholze.SpecialComparison
