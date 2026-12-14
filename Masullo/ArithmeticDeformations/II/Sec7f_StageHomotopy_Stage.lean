module

public import Masullo.ArithmeticDeformations.II.Sec7f_Evaluation
public import Masullo.ArithmeticDeformations.II.Sec7b_PDCompletion
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Masullo.ArithmeticDeformations.II.Sec7b_SmoothSection

/-!
# The objectwise classical comparison at a finite stage

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, lines 887–896). Work over
the integers throughout. A section at a single vertex determines a section
on the nerve. The homotopy uses the original factorial quotient towers.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Crystalline DividedPowers
open scoped TensorProduct PiTensorProduct Simplicial
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable (A : SmoothZ) (V : generatingSets A.obj)
local notation "B[" n "]" => ToricPresentation.blocks (stage A V) n
local notation "d" => V.val.card

/-- Paper: Proposition 7.2.2, p. 15. The ordinary special envelope of the
polynomial stage in cosimplicial degree `n`, before factorial completion. -/
@[expose] def stageRing (n : ℕ) : DividedPowerRing.{0} :=
  (B[n]).specialEnvelope.object

/-- The variable with label `i` in block `j`, viewed in the ordinary envelope. -/
@[expose] def stageVariable {n : ℕ} (j : Fin (n+1)) (i : Fin d) : stageRing A V n :=
  algebraMap P[(n+1)*d] (B[n]).C (MvPolynomial.X (finProdFinEquiv (j,i)))

/-- Evaluation on the ordinary stage generators. -/
theorem stagePD_variable {n : ℕ} (j : Fin (n+1)) (i : Fin d) :
    stagePD A V n (stageVariable A V j i) = vertex A j (V.val.equivFin.symm i).val :=
  stagePD_X A V n j i

section Special

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private theorem special_q_one : algebraMap P[e] U.C (MvPolynomial.C Polynomial.X) = 1 := by
  have hh : algebraMap P[e] U.C (MvPolynomial.C h) = 0 := by
    let Q := trunc (CommAlgCat.of P[e] P[e]) 1
    have he : algebraMap P[e] Q (MvPolynomial.C h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [level, pow_one]; exact Ideal.mem_span_singleton_self _)
    exact (congrArg U.specialEnvelope.algebraMap.toRingHom he).trans (map_zero _)
  rwa [h, map_sub, map_one, map_sub, map_one, sub_eq_zero] at hh

private theorem special_map_ext {T : DividedPowerRing.{0}} (f g : U.specialEnvelope.object ⟶ T)
    (he : ∀ i, f (algebraMap P[e] U.C (MvPolynomial.X i)) =
      g (algebraMap P[e] U.C (MvPolynomial.X i))) : f = g := by
  have hp : f.toRingHom.comp (algebraMap P[e] U.C) = g.toRingHom.comp (algebraMap P[e] U.C) := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · exact ((congrArg f.toRingHom (special_q_one U)).trans (map_one _)).trans
          ((congrArg g.toRingHom (special_q_one U)).trans (map_one _)).symm
    · exact he
  apply lift_ext
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun hp p

end Special

section Reindex

variable {n m k : ℕ}

/-- PD maps from a stage are determined by the block variables. -/
theorem stageRing_ext {T : DividedPowerRing.{0}} (f g : stageRing A V n ⟶ T)
    (he : ∀ j i, f (stageVariable A V j i) = g (stageVariable A V j i)) : f = g := by
  apply special_map_ext (B[n])
  intro x
  obtain ⟨⟨j,i⟩, rfl⟩ := finProdFinEquiv.surjective x
  exact he j i

private theorem exists_stageReindex (u : Fin (n+1) → Fin (m+1)) :
    ∃ t : stageRing A V n ⟶ stageRing A V m,
      (∀ j i, t (stageVariable A V j i) = stageVariable A V (u j) i) ∧
      ∀ z : coefficient (B[n]), completeMap t (specialize (B[n]) z) =
        specialize (B[m]) ((stage A V).blockMap u z) := by
  let a := (B[n]).exists_rename (B[m]) (ToricPresentation.blockIndex u)
    ((stage A V).blockIndex_eval u)
  obtain ⟨t, ht, hc⟩ := specialize_natural (B[n]) (B[m]) a.choose
  refine ⟨t, ?_, hc⟩
  intro j i
  refine (ht _).trans ?_
  rw [a.choose_spec]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
    ToricPresentation.blockIndex, Equiv.symm_apply_apply, stageVariable]
  rfl

/-- Reindex the blocks of the ordinary special envelope by any function. -/
def stageReindex (u : Fin (n+1) → Fin (m+1)) : stageRing A V n ⟶ stageRing A V m :=
  (exists_stageReindex A V u).choose

/-- The reindexing fixes labels, even when vertices coalesce. -/
theorem stageReindex_variable (u : Fin (n+1) → Fin (m+1)) (j) (i) :
    stageReindex A V u (stageVariable A V j i) = stageVariable A V (u j) i :=
  (exists_stageReindex A V u).choose_spec.1 j i

/-- Specialization before or after relabelling gives the same family. -/
theorem stageReindex_specialize (u : Fin (n+1) → Fin (m+1)) (z : coefficient (B[n])) :
    completeMap (stageReindex A V u) (specialize (B[n]) z) =
      specialize (B[m]) ((stage A V).blockMap u z) :=
  (exists_stageReindex A V u).choose_spec.2 z

/-- Relabellings compose on the ordinary special envelopes. -/
theorem stageReindex_comp (u : Fin (n+1) → Fin (m+1)) (v : Fin (m+1) → Fin (k+1)) :
    stageReindex A V u ≫ stageReindex A V v = stageReindex A V (v ∘ u) := by
  apply stageRing_ext
  intro j i
  rw [ConcreteCategory.comp_apply, stageReindex_variable, stageReindex_variable,
    stageReindex_variable, Function.comp_apply]

/-- The ordinary comparison commutes with every function of the vertices. -/
theorem stagePD_natural (u : Fin (n+1) → Fin (m+1)) :
    stageReindex A V u ≫ stagePD A V m = stagePD A V n ≫ reindex (𝟙 A) u := by
  apply stageRing_ext
  intro j i
  change stagePD A V m (stageReindex A V u _) = reindex (𝟙 A) u (stagePD A V n _)
  erw [stageReindex_variable, stagePD_variable, stagePD_variable, reindex_vertex]
  rfl

end Reindex

section Forward

/-- Forget a PD ring to its underlying integral module. -/
@[expose] def pdModules : DividedPowerRing.{0} ⥤ ModuleCat.{0} ℤ where
  obj D := ModuleCat.of ℤ D
  map f := ModuleCat.ofHom f.toRingHom.toAddMonoidHom.toIntLinearMap

/-- The ordinary special envelopes with their maps of vertices. -/
@[expose] def stageEnvelopes : CosimplicialObject DividedPowerRing.{0} where
  obj a := stageRing A V a.len
  map u := stageReindex A V u.toOrderHom
  map_id _ := stageRing_ext A V _ _ (fun j i => stageReindex_variable A V id j i)
  map_comp u v := (stageReindex_comp A V u.toOrderHom v.toOrderHom).symm

/-- The ordinary diagonal envelopes with their maps of vertices. -/
@[expose] def nerveEnvelopes : CosimplicialObject DividedPowerRing.{0} where
  obj a := (envelope A a.len).object
  map u := reindex (𝟙 A) u.toOrderHom
  map_id a := reindex_id A a.len
  map_comp u v := by
    rw [reindex_comp, Category.id_comp]
    rfl

/-- Paper: Proposition 7.2.2, p. 15. The completed classical envelopes in a
single polynomial stage, viewed as cosimplicial integral modules. -/
@[expose] def completedStage : CosimplicialObject (ModuleCat.{0} ℤ) :=
  stageEnvelopes A V ⋙ pdCompletionFunctor ⋙ pdModules

/-- Paper: Proposition 7.2.2, p. 15. The integral modules of the completed nerve. -/
@[expose] def completedNerve : CosimplicialObject (ModuleCat.{0} ℤ) :=
  nerveEnvelopes A ⋙ pdCompletionFunctor ⋙ pdModules

private theorem pd_apply {D E : DividedPowerRing.{0}} (f : D ⟶ E) (x : pdCompletion D) :
    pdCompletionFunctor.map f x = completeMap f x :=
  RingHom.congr_fun (pdCompletionFunctor_map f) x

/-- On every simplex map the target action is the action of the existing nerve. -/
theorem completedNerve_map {a b : SimplexCategory} (u : a ⟶ b) (x : complete (envelope A a.len).object) :
    (completedNerve A).map u x = (nerve A).map u x :=
  pd_apply (reindex (𝟙 A) u.toOrderHom) x

/-- A structure map acts on representatives by the ordinary block reindexing. -/
theorem completedStage_map {a b : SimplexCategory} (u : a ⟶ b) (x : complete (stageRing A V a.len)) :
    (completedStage A V).map u x = completeMap (stageReindex A V u.toOrderHom) x :=
  pd_apply (stageReindex A V u.toOrderHom) x

/-- The map on a specialized coefficient is the specialization of the finite
Čech structure map. -/
theorem completedStage_map_specialize {a b : SimplexCategory} (u : a ⟶ b)
    (z : coefficient (B[a.len])) :
    (completedStage A V).map u (specialize (B[a.len]) z) =
      specialize (B[b.len]) ((finiteCech (stage A V)).map u z) :=
  (completedStage_map A V u _).trans (stageReindex_specialize A V u.toOrderHom z)

/-- The strict cosimplicial map on ordinary envelopes. -/
@[expose] def stagePDTransformation : stageEnvelopes A V ⟶ nerveEnvelopes A where
  app a := stagePD A V a.len
  naturality {_ _} u := stagePD_natural A V u.toOrderHom

/-- Paper: Proposition 7.2.2, p. 15. The forward morphism is obtained by
factorial completion of the actual evaluations `stagePD`. -/
@[expose] def completedStageEvaluation : completedStage A V ⟶ completedNerve A :=
  Functor.whiskerRight (stagePDTransformation A V) (pdCompletionFunctor ⋙ pdModules)

/-- The component on a compatible family agrees with `completeMap`. -/
theorem completedStageEvaluation_app (a : SimplexCategory) (x : complete (stageRing A V a.len)) :
    (completedStageEvaluation A V).app a x = completeMap (stagePD A V a.len) x :=
  pd_apply (stagePD A V a.len) x

/-- The image at precision `k` can be computed using any representative in
the ordinary special envelope at precisely that level. -/
theorem completedStageEvaluation_val (a : SimplexCategory) (x : complete (stageRing A V a.len))
    (k : ℕ) (r : stageRing A V a.len) (hr : x.val k = Ideal.Quotient.mk _ r) :
    (show complete (envelope A a.len).object from (completedStageEvaluation A V).app a x).val k =
      Ideal.Quotient.mk _ (stagePD A V a.len r) := by
  exact (congrArg (fun z : complete (envelope A a.len).object => z.val k)
    (completedStageEvaluation_app A V a x)).trans (completeMap_val _ _ k r hr)

/-- Evaluation of an arbitrary element from the ordinary special envelope. -/
theorem completedStageEvaluation_of (n : ℕ) (r : stageRing A V n) :
    (completedStageEvaluation A V).app ⦋n⦌ (toPDCompletion (stageRing A V n) r) =
      toPDCompletion (envelope A n).object (stagePD A V n r) :=
  liftPD_apply_of (stagePD A V n ≫ toPDCompletion _) r

/-- A generator maps to its label at the indicated vertex in the completed nerve. -/
theorem completedStageEvaluation_X (n : ℕ) (j : Fin (n+1)) (i : Fin d) :
    (completedStageEvaluation A V).app ⦋n⦌
        (toPDCompletion (stageRing A V n) (stageVariable A V j i)) =
      toPDCompletion (envelope A n).object (vertex A j (V.val.equivFin.symm i).val) :=
  (completedStageEvaluation_of A V n _).trans
    (congrArg (toPDCompletion (envelope A n).object) (stagePD_variable A V j i))

/-- Precomposing with specialization gives the original finite stage evaluation. -/
theorem completedStageEvaluation_specialize (a : SimplexCategory)
    (z : coefficient (B[a.len])) :
    (completedStageEvaluation A V).app a (specialize (B[a.len]) z) =
      (stageEvaluation A V).app a z :=
  (completedStageEvaluation_app A V a _).trans (stageEvaluation_app A V a z).symm

end Forward

section Lift

private theorem exists_stageAug (n : ℕ) :
    ∃ p : stageRing A V n →+* A.obj, Function.Surjective p ∧
      RingHom.ker p = (stageRing A V n).ideal ∧
      ∀ j i, p (stageVariable A V j i) = (V.val.equivFin.symm i).val := by
  let R := S ⊗[ℤ] A.obj
  have hl : level (algebraMap S R h) 1 = Ideal.span {algebraMap S R h} := pow_one _
  let e := (Ideal.quotEquivOfEq hl).trans (fiberEquiv A)
  let b := (B[n]).toPresentation
  have hs : Function.Surjective b.specialAug := by
    have hcomp : Function.Surjective (b.specialAug.comp (algebraMap P[(n+1)*d] b.C)) := by
      rw [b.specialAug_spec.1]
      exact Ideal.Quotient.mk_surjective.comp b.onto
    exact Function.Surjective.of_comp hcomp
  refine ⟨e.toRingHom.comp b.specialAug, e.surjective.comp hs,
    (RingHom.ker_comp_of_injective _ (f := e.toRingHom) e.injective).trans b.ker_specialAug, ?_⟩
  intro j i
  let X : P[(n+1)*d] := MvPolynomial.X (finProdFinEquiv (j,i))
  refine (congrArg e (RingHom.congr_fun b.specialAug_spec.1 X)).trans ?_
  change fiberEquiv A (Ideal.quotEquivOfEq hl (Ideal.Quotient.mk _ ((B[n]).ε X))) = _
  rw [Ideal.quotEquivOfEq_mk, ToricPresentation.blocks_eval, ToricPresentation.blockEval]
  simp only [X, MvPolynomial.aeval_X, Equiv.symm_apply_apply]
  exact stage_label A V i

/-- The variables with a fixed label agree modulo the stage PD ideal. -/
theorem stageVariable_mod {n : ℕ} (j k : Fin (n+1)) (i : Fin d) :
    Ideal.Quotient.mk (stageRing A V n).ideal (stageVariable A V j i) =
      Ideal.Quotient.mk _ (stageVariable A V k i) := by
  obtain ⟨p, _, hk, hp⟩ := exists_stageAug A V n
  rw [Ideal.Quotient.eq, ← hk, RingHom.mem_ker, map_sub, hp, hp, sub_self]

/-- Paper: Proposition 7.2.2, p. 15. Smoothness lifts the labels at one
vertex to a single ring homomorphism into the completed stage. -/
theorem exists_stageLiftZero :
    ∃ s : A.obj →+* pdCompletion (stageRing A V 0), ∀ i : Fin d,
      s (V.val.equivFin.symm i).val - toPDCompletion (stageRing A V 0)
        (stageVariable A V (0 : Fin 1) i) ∈ (pdCompletion (stageRing A V 0)).ideal := by
  let _ : Algebra.Smooth ℤ A.obj := A.property
  obtain ⟨p, hs, hk, hp⟩ := exists_stageAug A V 0
  let D := stageRing A V 0
  refine ⟨factorialSection D p hs hk, fun i => ?_⟩
  let x := stageVariable A V (0 : Fin 1) i
  have he := factorialSection_val_one D p hs hk x
  rw [hp] at he
  apply (mem_pdCompletion_ideal_iff D _).mpr
  exact sub_eq_zero.mpr he

/-- The chosen lift at vertex zero. Only its value on the residue ring is prescribed. -/
def stageLiftZero : A.obj →+* pdCompletion (stageRing A V 0) :=
  (exists_stageLiftZero A V).choose

/-- Transport the one choice of section along the inclusion of vertex `j`. -/
def stageLift {n : ℕ} (j : Fin (n+1)) : A.obj →+* pdCompletion (stageRing A V n) :=
  (pdCompletionFunctor.map (stageReindex A V (fun _ : Fin 1 => j))).toRingHom.comp
    (stageLiftZero A V)

/-- The induced map of completed PD rings acts as the original map on canonical images. -/
theorem pdCompletion_map_of {D E : DividedPowerRing.{0}} (f : D ⟶ E) (x : D) :
    pdCompletionFunctor.map f (toPDCompletion D x) = toPDCompletion E (f x) :=
  liftPD_apply_of (f ≫ toPDCompletion _) x

private theorem pd_sub_mem {D E : DividedPowerRing.{0}} (f : D ⟶ E) {x y : D}
    (hxy : x - y ∈ D.ideal) : f x - f y ∈ E.ideal := by
  change f.toRingHom x - f.toRingHom y ∈ _
  rw [← map_sub]
  exact f.ideal_comp (Ideal.mem_map_of_mem _ hxy)

/-- The chosen lifts commute with all maps of the vertices. -/
theorem stageLift_natural {n m : ℕ} (u : Fin (n+1) → Fin (m+1)) (j) (x : A.obj) :
    pdCompletionFunctor.map (stageReindex A V u) (stageLift A V j x) = stageLift A V (u j) x := by
  have he := congrArg pdCompletionFunctor.map
    (stageReindex_comp A V (fun _ : Fin 1 => j) u)
  rw [Functor.map_comp] at he
  exact ConcreteCategory.congr_hom he (stageLiftZero A V x)

/-- The lifted label is congruent to the original variable in its own block. -/
theorem stageLift_variable {n : ℕ} (j : Fin (n+1)) (i : Fin d) :
    stageLift A V j (V.val.equivFin.symm i).val -
      toPDCompletion (stageRing A V n) (stageVariable A V j i) ∈
      (pdCompletion (stageRing A V n)).ideal := by
  have he := pd_sub_mem (pdCompletionFunctor.map (stageReindex A V (fun _ : Fin 1 => j)))
    ((exists_stageLiftZero A V).choose_spec i)
  rw [pdCompletion_map_of, stageReindex_variable] at he
  exact he

private theorem label_ext {T : Type} [CommRing T] (f g : A.obj →+* T)
    (he : ∀ i : Fin d, f (V.val.equivFin.symm i).val = g (V.val.equivFin.symm i).val) : f = g := by
  suffices h : f.toIntAlgHom = g.toIntAlgHom from congrArg AlgHom.toRingHom h
  apply AlgHom.ext_of_adjoin_eq_top (s := (V.val : Set A.obj)) V.property
  intro x hx
  obtain ⟨i, hi⟩ := V.val.equivFin.symm.surjective ⟨x, hx⟩
  have h := he i
  rw [hi] at h
  exact h

/-- The lifted vertices all agree modulo the completed PD ideal. -/
theorem stageLift_mod {n : ℕ} (j k : Fin (n+1)) (x : A.obj) :
    Ideal.Quotient.mk (pdCompletion (stageRing A V n)).ideal (stageLift A V j x) =
      Ideal.Quotient.mk _ (stageLift A V k x) := by
  let q := Ideal.Quotient.mk (pdCompletion (stageRing A V n)).ideal
  suffices he : q.comp (stageLift A V j) = q.comp (stageLift A V k) from RingHom.congr_fun he x
  apply label_ext A V
  intro i
  exact (Ideal.Quotient.eq.mpr (stageLift_variable A V j i)).trans
    ((Ideal.Quotient.eq.mpr (pd_sub_mem (toPDCompletion (stageRing A V n))
      (Ideal.Quotient.eq.mp (stageVariable_mod A V j k i)))).trans
        (Ideal.Quotient.eq.mpr (stageLift_variable A V k i)).symm)

end Lift

section Retraction

private theorem nerve_zero_ideal (x : (envelope A 0).object)
    (hx : x ∈ (envelope A 0).object.ideal) : x = 0 := by
  let D := (envelope A 0).object
  obtain ⟨p, hp⟩ := exists_collapse A 0
  have hd : (botDPRing A.obj).dividedPowers.IsDPMorphism D.dividedPowers
      (vertex A (0 : Fin 1)) := by
    apply IsDPMorphism.on_span _ _ Ideal.span_empty.symm <;> intro <;> simp
  let i : botDPRing A.obj ⟶ D := DPMorphism.mk' hd
  have hip : p ≫ i = 𝟙 D := by
    apply vertex_ext (A := A) (n := 0)
    intro j a
    change vertex A (0 : Fin 1) (p (vertex A j a)) = vertex A j a
    rw [hp, show j = 0 by omega]
  have hz : p x = 0 := p.ideal_comp (Ideal.mem_map_of_mem _ hx)
  exact (ConcreteCategory.congr_hom hip x).symm.trans
    ((congrArg i.toRingHom hz).trans (map_zero _))

private theorem completed_nerve_zero_ideal (x : pdCompletion (envelope A 0).object)
    (hx : x ∈ (pdCompletion (envelope A 0).object).ideal) : x = 0 := by
  apply Subtype.ext
  funext n
  obtain ⟨y, hy, he⟩ := (mem_completedPDIdeal_iff (envelope A 0).object.dividedPowers x).mp hx n
  rw [nerve_zero_ideal A y hy, map_zero] at he
  exact he.symm

private theorem stageLiftZero_evaluate (x : A.obj) :
    pdCompletionFunctor.map (stagePD A V 0) (stageLiftZero A V x) =
      toPDCompletion (envelope A 0).object (vertex A (0 : Fin 1) x) := by
  suffices he : (pdCompletionFunctor.map (stagePD A V 0)).toRingHom.comp (stageLiftZero A V) =
      (toPDCompletion (envelope A 0).object).toRingHom.comp (vertex A (0 : Fin 1)) from
    RingHom.congr_fun he x
  apply label_ext A V
  intro i
  have he := pd_sub_mem (pdCompletionFunctor.map (stagePD A V 0))
    ((exists_stageLiftZero A V).choose_spec i)
  erw [pdCompletion_map_of, stagePD_variable] at he
  exact sub_eq_zero.mp (completed_nerve_zero_ideal A _ he)

/-- The evaluated lift is exactly the corresponding completed vertex.
In degree zero the target PD ideal vanishes, and the other vertices follow
by naturality. -/
theorem stageLift_evaluate {n : ℕ} (j : Fin (n+1)) (x : A.obj) :
    pdCompletionFunctor.map (stagePD A V n) (stageLift A V j x) =
      toPDCompletion (envelope A n).object (vertex A j x) := by
  let u : Fin 1 → Fin (n+1) := fun _ => j
  have he := congrArg pdCompletionFunctor.map (stagePD_natural A V u)
  erw [Functor.map_comp, Functor.map_comp] at he
  refine (ConcreteCategory.congr_hom he (stageLiftZero A V x)).trans ?_
  change pdCompletionFunctor.map (reindex (𝟙 A) u)
    (pdCompletionFunctor.map (stagePD A V 0) (stageLiftZero A V x)) = _
  rw [stageLiftZero_evaluate, pdCompletion_map_of, reindex_vertex]
  rfl

end Retraction

end Masullo.ADII.Affine.ClassicalCech
