module

public import Masullo.ArithmeticDeformations.II.Sec7f_StageHomotopy_Stage
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.QuasiIso
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial

/-!
# The section and homotopy for classical stage evaluation

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, lines 887–896).
The section uses the tensor inclusion formula `VertexPresentation` and
smooth lifting at one vertex. On the stage the homotopy
independently chooses a lift or the original variable at each vertex.
On the nerve the section is a strict right inverse to evaluation.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Crystalline DividedPowers AlgebraicTopology
open scoped TensorProduct PiTensorProduct Simplicial
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable (A : SmoothZ) (V : generatingSets A.obj)
local notation "d" => V.val.card
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat ℤ)

section Substitution

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- Substituting lifts of the same residue classes respects the joint kernel.
First descend through the relation q = 1, then use the ordinary PD envelope. -/
private theorem substitute_variables {T : DividedPowerRing.{0}} (g : U.specialEnvelope.object ⟶ T)
    (x : Fin e → T)
    (hx : ∀ i, x i - g (algebraMap P[e] U.C (MvPolynomial.X i)) ∈ T.ideal) :
    ∃ f : U.specialEnvelope.object ⟶ T,
      ∀ i, f (algebraMap P[e] U.C (MvPolynomial.X i)) = x i := by
  let Q := trunc (CommAlgCat.of P[e] P[e]) 1
  let a := g.toRingHom.comp (algebraMap P[e] U.C)
  let p := MvPolynomial.eval₂Hom (a.comp MvPolynomial.C) x
  let q := Ideal.Quotient.mk T.ideal
  have he : q.comp p = q.comp a := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext fun r => congrArg q (MvPolynomial.eval₂Hom_C _ _ r)
    · intro i
      exact (congrArg q (MvPolynomial.eval₂Hom_X' _ _ i)).trans
        (Ideal.Quotient.eq.mpr (hx i))
  have hk : level (parameter (CommAlgCat.of P[e] P[e])) 1 ≤ RingHom.ker p := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change p (MvPolynomial.C h) = 0
    rw [MvPolynomial.eval₂Hom_C]
    have hh : algebraMap P[e] Q (MvPolynomial.C h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
    exact (congrArg (g.toRingHom.comp U.specialEnvelope.algebraMap.toRingHom) hh).trans (map_zero _)
  let b : Q →+* T := Ideal.Quotient.lift _ p hk
  have hb : b.comp (algebraMap P[e] Q) = p := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap P[e] Q)).map b ≤ T.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    intro y hy
    change p y ∈ T.ideal
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    refine (RingHom.congr_fun he y).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
    exact g.ideal_comp (Ideal.mem_map_of_mem _
      (U.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hy))))
  obtain ⟨f, hf⟩ := exists_lift U.specialEnvelope T b hc
  refine ⟨f, fun i => (RingHom.congr_fun hf (algebraMap P[e] Q (MvPolynomial.X i))).trans ?_⟩
  exact (RingHom.congr_fun hb _).trans (MvPolynomial.eval₂Hom_X' _ _ i)

end Substitution

section Interpolation

variable {n m : ℕ}

private def mixedVariable (c : Fin (n+1) → Fin 2) (j : Fin (n+1)) (i : Fin d) :
    pdCompletion (stageRing A V n) :=
  if c j = 0 then stageLift A V j (V.val.equivFin.symm i).val
  else toPDCompletion (stageRing A V n) (stageVariable A V j i)

private theorem exists_stageMix (c : Fin (n+1) → Fin 2) :
    ∃ f : stageRing A V n ⟶ pdCompletion (stageRing A V n),
      ∀ j i, f (stageVariable A V j i) = mixedVariable A V c j i := by
  let x (k : Fin ((n+1)*d)) := mixedVariable A V c (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2
  have hx (k : Fin ((n+1)*d)) : x k - toPDCompletion (stageRing A V n)
      (algebraMap P[(n+1)*d] ((stage A V).blocks n).C (MvPolynomial.X k)) ∈
        (pdCompletion (stageRing A V n)).ideal := by
    obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [x, Equiv.symm_apply_apply, mixedVariable]
    split
    · exact stageLift_variable A V j i
    · rw [stageVariable, sub_self]
      exact Ideal.zero_mem _
  obtain ⟨f, hf⟩ := substitute_variables ((stage A V).blocks n)
    (toPDCompletion (stageRing A V n)) x hx
  refine ⟨f, fun j i => (hf (finProdFinEquiv (j,i))).trans ?_⟩
  simp only [x, Equiv.symm_apply_apply]

private def stageMix (c : Fin (n+1) → Fin 2) : stageRing A V n ⟶ pdCompletion (stageRing A V n) :=
  (exists_stageMix A V c).choose

private theorem stageMix_variable (c : Fin (n+1) → Fin 2) (j) (i) :
    stageMix A V c (stageVariable A V j i) = mixedVariable A V c j i :=
  (exists_stageMix A V c).choose_spec j i

private theorem stageMix_natural (u : Fin (n+1) → Fin (m+1)) (c : Fin (m+1) → Fin 2) :
    pdCompletionFunctor.map (stageReindex A V u) ≫ liftPD (stageMix A V c) =
      liftPD (stageMix A V (c ∘ u)) ≫ pdCompletionFunctor.map (stageReindex A V u) := by
  symm
  apply liftPD_naturality
  apply stageRing_ext
  intro j i
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    stageMix_variable, stageReindex_variable, stageMix_variable]
  simp only [mixedVariable, Function.comp_apply]
  split
  · exact stageLift_natural A V u j _
  · erw [pdCompletion_map_of, stageReindex_variable]

private theorem stageMix_one (n : ℕ) :
    stageMix A V (fun _ : Fin (n+1) => 1) = toPDCompletion (stageRing A V n) := by
  apply stageRing_ext
  intro j i
  rw [stageMix_variable, mixedVariable, ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]

/-- Paper: Proposition 7.2.2, p. 15. Replace every block variable by the
chosen lift of its label in that block. -/
def stageProjection : completedStage A V ⟶ completedStage A V where
  app a := pdModules.map (liftPD (stageMix A V (fun _ : Fin (a.len+1) => 0)))
  naturality {_ _} u := by
    have he := congrArg pdModules.map (stageMix_natural A V u.toOrderHom (fun _ => 0))
    erw [Functor.map_comp, Functor.map_comp] at he
    exact he

open Opposite SSet

private def interpolateStage (a : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op a)) :
    (completedStage A V).obj a ⟶ (completedStage A V).obj a :=
  pdModules.map (liftPD (stageMix A V (stdSimplex.objEquiv s).toOrderHom))

/-- Paper: Proposition 7.2.2, p. 15. The two ends of the simplex homotopy
are the simultaneous substitution and the identity. -/
theorem stageProjection_homotopy :
    Nonempty (Homotopy ((Alt).map (stageProjection A V)) (𝟙 _)) := by
  rw [← (Alt).map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨interpolateStage A V, ?_, ?_, ?_⟩
  · intro a b u s
    have he := congrArg pdModules.map
      (stageMix_natural A V u.toOrderHom (stdSimplex.objEquiv s).toOrderHom)
    erw [Functor.map_comp, Functor.map_comp] at he
    exact he
  · intro a
    rfl
  · intro a
    change pdModules.map (liftPD (stageMix A V (fun _ : Fin (a.len+1) => 1))) = _
    rw [stageMix_one, liftPD_toPDCompletion]
    exact pdModules.map_id _

end Interpolation

section Projection

/-- At the first endpoint, every polynomial generator is replaced by its lifted label. -/
theorem stageProjection_X (n : ℕ) (j : Fin (n+1)) (i : Fin d) :
    (stageProjection A V).app ⦋n⦌ (toPDCompletion (stageRing A V n) (stageVariable A V j i)) =
      stageLift A V j (V.val.equivFin.symm i).val := by
  let c : Fin (n+1) → Fin 2 := fun _ => 0
  exact (liftPD_apply_of (stageMix A V c) _).trans (stageMix_variable A V c j i)

private theorem stageMix_evaluate (n : ℕ) :
    liftPD (stageMix A V (fun _ : Fin (n+1) => 0)) ≫ pdCompletionFunctor.map (stagePD A V n) =
      pdCompletionFunctor.map (stagePD A V n) := by
  apply pdCompletion_hom_ext ((liftPD_continuous _).comp (liftPD_continuous _)) (liftPD_continuous _)
  rw [← Category.assoc, toPDCompletion_liftPD]
  apply stageRing_ext
  intro j i
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, stageMix_variable,
    pdCompletion_map_of, stagePD_variable]
  exact stageLift_evaluate A V j (V.val.equivFin.symm i).val

/-- The substitution leaves the actual completed evaluation unchanged. -/
theorem stageProjection_evaluation :
    stageProjection A V ≫ completedStageEvaluation A V = completedStageEvaluation A V := by
  apply NatTrans.ext
  funext a
  have he := congrArg pdModules.map (stageMix_evaluate A V a.len)
  erw [Functor.map_comp] at he
  exact he

end Projection

section Tensor

local notation "Power(" A "," n ")" => ⨂[ℤ] (_ : Fin ((n : ℕ) + 1)), A

/-- The identification of each vertex with the image of the corresponding
tensor inclusion in the ordinary envelope. This is the defining equation
of `vertex` in `Sec7f_Classical`. The equation is an explicit argument here
because the defining module does not expose it. -/
@[expose] def VertexPresentation : Prop :=
  ∀ (n : ℕ) (i : Fin (n+1)), vertex A i = (envelope A n).algebraMap.toRingHom.comp
    (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin (n+1) => A.obj) i).toRingHom

variable {n : ℕ}

private def tensorInclusion (i : Fin (n+1)) : A.obj →+* Power(A.obj,n) :=
  (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : Fin (n+1) => A.obj) i).toRingHom

private theorem tensorMap_ext {T : Type} [CommRing T] (f g : Power(A.obj,n) →+* T)
    (he : ∀ i x, f (tensorInclusion A i x) = g (tensorInclusion A i x)) : f = g := by
  let lift (p : Power(A.obj,n) →+* T) : Power(A.obj,n) →ₐ[ℤ] T :=
    { p with commutes' := RingHom.congr_fun (RingHom.ext_int
        (p.comp (algebraMap ℤ (Power(A.obj,n)))) (algebraMap ℤ T)) }
  have he' : lift f = lift g := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    exact he i
  exact congrArg AlgHom.toRingHom he'

private theorem tensorMap_exists {T : Type} [CommRing T] (f : Fin (n+1) → A.obj →+* T) :
    ∃ a : Power(A.obj,n) →+* T, ∀ i x, a (tensorInclusion A i x) = f i x := by
  let m := (MultilinearMap.mkPiAlgebra ℤ (Fin (n+1)) T).compLinearMap
    (fun i => (f i).toIntAlgHom.toLinearMap)
  have hm (x : Fin (n+1) → A.obj) : m x = ∏ i, f i (x i) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨a.toRingHom, fun i x => ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod ℤ (MonoidHom.mulSingle _ i x)) = f i x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The ordinary diagonal envelope maps to any PD ring receiving a family of
vertices equal modulo its PD ideal. Collapse supplies the residue factorization. -/
theorem exists_vertexLift (hA : VertexPresentation A) (T : DividedPowerRing.{0})
    (f : Fin (n+1) → A.obj →+* T)
    (hf : ∀ i j x, Ideal.Quotient.mk T.ideal (f i x) = Ideal.Quotient.mk _ (f j x)) :
    ∃ t : (envelope A n).object ⟶ T, ∀ i x, t (vertex A i x) = f i x := by
  obtain ⟨p, hp⟩ := tensorMap_exists A f
  obtain ⟨b, hb⟩ := exists_collapse A n
  let E := envelope A n
  let q := Ideal.Quotient.mk T.ideal
  let r : E.object →+* T ⧸ T.ideal := (q.comp (f 0)).comp b.toRingHom
  have he : q.comp p = r.comp E.algebraMap.toRingHom := by
    apply tensorMap_ext A
    intro i x
    have hv : E.algebraMap.toRingHom (tensorInclusion A i x) = vertex A i x :=
      (RingHom.congr_fun (hA n i) x).symm
    change q (p _) = q (f 0 (b (E.algebraMap.toRingHom _)))
    rw [hp, hv, hb]
    exact hf i 0 x
  have hc : (RingHom.ker (diagonal A n)).map p ≤ T.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change p x ∈ T.ideal
    have hz : b (E.algebraMap.toRingHom x) = 0 :=
      b.ideal_comp (Ideal.mem_map_of_mem _ (E.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ hx)))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    refine (RingHom.congr_fun he x).trans ?_
    exact (congrArg (q.comp (f 0)) hz).trans (map_zero _)
  obtain ⟨t, ht⟩ := exists_lift E T p hc
  refine ⟨t, fun i x => ?_⟩
  rw [hA n i]
  exact (RingHom.congr_fun ht (tensorInclusion A i x)).trans (hp i x)

end Tensor

section Inverse

/-- Paper: Proposition 7.2.2, p. 15. Use the ordinary envelope universal
property with target the completed polynomial stage. -/
def stageSectionPD (hA : VertexPresentation A) (n : ℕ) :
    (envelope A n).object ⟶ pdCompletion (stageRing A V n) :=
  (exists_vertexLift A hA _ (stageLift A V) (stageLift_mod A V)).choose

/-- The map on the ordinary diagonal envelope restricts to the specified lift. -/
theorem stageSectionPD_vertex (hA : VertexPresentation A) {n : ℕ} (j : Fin (n+1)) (x : A.obj) :
    stageSectionPD A V hA n (vertex A j x) = stageLift A V j x :=
  (exists_vertexLift A hA _ (stageLift A V) (stageLift_mod A V)).choose_spec j x

/-- Naturality after extension follows from the vertex formula before completion. -/
theorem stageSectionPD_natural (hA : VertexPresentation A) {n m : ℕ}
    (u : Fin (n+1) → Fin (m+1)) :
    pdCompletionFunctor.map (reindex (𝟙 A) u) ≫ liftPD (stageSectionPD A V hA m) =
      liftPD (stageSectionPD A V hA n) ≫ pdCompletionFunctor.map (stageReindex A V u) := by
  symm
  apply liftPD_naturality
  apply vertex_ext
  intro j x
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, stageSectionPD_vertex,
    reindex_vertex, stageSectionPD_vertex]
  exact stageLift_natural A V u j x

/-- Paper: Proposition 7.2.2, p. 15. The cosimplicial section associated to
the single smooth lift, extended using the original factorial levels. -/
@[expose] def completedStageSection (hA : VertexPresentation A) :
    completedNerve A ⟶ completedStage A V where
  app a := pdModules.map (liftPD (stageSectionPD A V hA a.len))
  naturality {_ _} u := by
    have he := congrArg pdModules.map (stageSectionPD_natural A V hA u.toOrderHom)
    erw [Functor.map_comp, Functor.map_comp] at he
    exact he

/-- The section at a given precision uses just the representative at that precision. -/
theorem completedStageSection_val (hA : VertexPresentation A) (a : SimplexCategory)
    (z : pdCompletion (envelope A a.len).object) (k : ℕ) (r : (envelope A a.len).object)
    (hr : z.val k = Ideal.Quotient.mk _ r) :
    (show pdCompletion (stageRing A V a.len) from (completedStageSection A V hA).app a z).val k =
      (stageSectionPD A V hA a.len r).val k :=
  liftPD_val _ _ _ _ hr.symm

/-- The completed section carries a vertex to the chosen lift in its block. -/
theorem completedStageSection_vertex (hA : VertexPresentation A) (n : ℕ)
    (j : Fin (n+1)) (x : A.obj) :
    (completedStageSection A V hA).app ⦋n⦌
      (toPDCompletion (envelope A n).object (vertex A j x)) = stageLift A V j x :=
  (liftPD_apply_of (stageSectionPD A V hA n) _).trans (stageSectionPD_vertex A V hA j x)

private theorem stageSectionPD_retraction (hA : VertexPresentation A) (n : ℕ) :
    liftPD (stageSectionPD A V hA n) ≫ pdCompletionFunctor.map (stagePD A V n) =
      𝟙 (pdCompletion (envelope A n).object) := by
  apply pdCompletion_hom_ext ((liftPD_continuous _).comp (liftPD_continuous _))
    (fun k => ⟨k, fun _ _ h => h⟩)
  rw [← Category.assoc, toPDCompletion_liftPD, Category.comp_id]
  apply vertex_ext
  intro j x
  erw [ConcreteCategory.comp_apply, stageSectionPD_vertex]
  exact stageLift_evaluate A V j x

/-- Evaluation is a strict retraction on the completed nerve. -/
theorem completedStageSection_evaluation (hA : VertexPresentation A) :
    completedStageSection A V hA ≫ completedStageEvaluation A V = 𝟙 (completedNerve A) := by
  apply NatTrans.ext
  funext a
  have he := congrArg pdModules.map (stageSectionPD_retraction A V hA a.len)
  erw [Functor.map_comp, pdModules.map_id] at he
  exact he

private theorem stageSectionPD_projection (hA : VertexPresentation A) (n : ℕ) :
    pdCompletionFunctor.map (stagePD A V n) ≫ liftPD (stageSectionPD A V hA n) =
      liftPD (stageMix A V (fun _ : Fin (n+1) => 0)) := by
  change liftPD (stagePD A V n ≫ toPDCompletion _) ≫ _ = _
  erw [liftPD_comp, Category.assoc, toPDCompletion_liftPD]
  apply congrArg liftPD
  apply stageRing_ext
  intro j i
  erw [ConcreteCategory.comp_apply, stagePD_variable, stageSectionPD_vertex, stageMix_variable]
  rfl

/-- The other composite is the endpoint of the stage homotopy. -/
theorem completedStageEvaluation_section (hA : VertexPresentation A) :
    completedStageEvaluation A V ≫ completedStageSection A V hA = stageProjection A V := by
  apply NatTrans.ext
  funext a
  have he := congrArg pdModules.map (stageSectionPD_projection A V hA a.len)
  erw [Functor.map_comp] at he
  exact he

/-- Paper: Proposition 7.2.2, p. 15. The alternating cofaces of the polynomial
stage retract onto those of the nerve up to the vertexwise homotopy. -/
theorem completedStageEvaluation_homotopy (hA : VertexPresentation A) :
    Nonempty (Homotopy ((Alt).map (completedStageEvaluation A V) ≫
      (Alt).map (completedStageSection A V hA)) (𝟙 _)) := by
  rw [← Functor.map_comp, completedStageEvaluation_section]
  exact stageProjection_homotopy A V

/-- The reverse homotopy is constant because the composite on the nerve is the identity. -/
theorem completedStageSection_homotopy (hA : VertexPresentation A) :
    Nonempty (Homotopy ((Alt).map (completedStageSection A V hA) ≫
      (Alt).map (completedStageEvaluation A V)) (𝟙 _)) := by
  rw [← Functor.map_comp, completedStageSection_evaluation, (Alt).map_id]
  exact ⟨Homotopy.refl _⟩

/-- Paper: Proposition 7.2.2, p. 15. Objectwise homotopy equivalence for the
classical stage comparison, with the actual evaluation as forward map. -/
@[expose] def completedStageHomotopyEquiv (hA : VertexPresentation A) :
    HomotopyEquiv ((Alt).obj (completedStage A V)) ((Alt).obj (completedNerve A)) where
  hom := (Alt).map (completedStageEvaluation A V)
  inv := (Alt).map (completedStageSection A V hA)
  homotopyHomInvId := (completedStageEvaluation_homotopy A V hA).some
  homotopyInvHomId := (completedStageSection_homotopy A V hA).some

/-- Paper: Proposition 7.2.2, p. 15. The map induced by evaluation of the
completed classical stage is a quasi-isomorphism on alternating cofaces. -/
theorem quasiIso_completedStageEvaluation (hA : VertexPresentation A) :
    QuasiIso ((Alt).map (completedStageEvaluation A V)) :=
  (completedStageHomotopyEquiv A V hA).quasiIso_hom

end Inverse

end Masullo.ADII.Affine.ClassicalCech
