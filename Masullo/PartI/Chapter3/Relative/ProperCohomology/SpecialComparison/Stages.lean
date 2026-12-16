module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Labels

/-! ADII 9.3.1, p. 26, and Complete I.3.5.4.1, p. 106.
Evaluation in the identity presentation on the actual relative stages. -/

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

open MvPolynomial AlgebraicTopology

/-- The arrow of identity presentations, with scalars restricted along F. -/
@[expose] def change (f : E ⟶ E') : (identity F E).Change (identity F E') :=
  let g : (base F E).R →ₐ[Z₀] (base F E').R :=
    { f.hom.hom.toRingHom with commutes' := fun x => f.hom.hom.commutes (F.x x) }
  ⟨g,g,rfl⟩

/-- The completed diagonal envelope, before normalization, as a strict diagram. -/
@[expose] def diagonals : Sm ⥤ CosimplicialObject (CommAlgCat.{0} A₀) where
  obj E := (identity F E).nerve
  map f := Presentation.map (change F f)
  map_id _ := Presentation.map_refl _
  map_comp f g := (Presentation.map_trans (change F f) (change F g)).symm

variable (V : generators F E) (a : SimplexCategory)
local notation "O(" V "," a ")" => DividedPowerEnvelope.object (ordinary F V a)
local notation "D(" E "," a ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) (SimplexCategory.len a))

theorem smooth_labels : Algebra.Smooth Z₀ (labels F V).base.R := smooth F E

attribute [local instance] smooth_labels

/-- Evaluate the moving variables in the specified copies of E. -/
def evaluatePD : O(V,a) ⟶ D(E,a) :=
  (blocksIso F V a).hom ≫ Presentation.substitution (labels F V).eval (id : Fin (a.len+1) → _)

theorem evaluatePD_X (j : Fin (a.len+1)) (v : V.val) :
    evaluatePD F V a ((ordinary F V a).algebraMap.toRingHom (X (j,v))) =
      (identity F E).vertex j v.val := by
  let g := Presentation.substitution (labels F V).eval (id : Fin (a.len+1) → _)
  exact (congrArg g (blocksIso_X F V a j v)).trans
    ((Presentation.substitution_vertex (labels F V).eval id j (X v)).trans
      (congrArg ((identity F E).vertex j) (labels_X F V v)))

theorem evaluatePD_C (t : A₀) :
    evaluatePD F V a ((ordinary F V a).algebraMap.toRingHom (C t)) =
      (identity F E).vertex (0 : Fin (a.len+1)) (algebraMap Z₀ (base F E).R t) := by
  let g := Presentation.substitution (labels F V).eval (id : Fin (a.len+1) → _)
  exact (congrArg g (blocksIso_C F V a t)).trans
    ((Presentation.substitution_vertex (labels F V).eval id (0 : Fin (a.len+1)) (C t)).trans
      (congrArg ((identity F E).vertex (0 : Fin (a.len+1))) ((labels F V).π.commutes t)))

variable {a} {b : SimplexCategory}

private theorem substitution_base {K : Type} [CommRing K] {U W : Presentation K}
    {n m : ℕ} (g : U.Change W) (u : Fin (n+1) → Fin (m+1)) (t : botDPRing K) :
    W.vertex (0 : Fin (m+1)) (algebraMap (botDPRing K) W.P t) =
      Presentation.substitution g u
        (U.vertex (0 : Fin (n+1)) (algebraMap (botDPRing K) U.P t)) := by
  rw [Presentation.substitution_vertex, AlgHom.commutes, W.vertex_base, W.vertex_base]

theorem evaluatePD_natural (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    ordinaryMap F f V W hw θ ≫ evaluatePD F W b =
      evaluatePD F V a ≫ Presentation.substitution (change F f) θ.toOrderHom := by
  apply ordinary_ext
  let i := (ordinary F V a).algebraMap.toRingHom
  let g := ordinaryMap F f V W hw θ
  let r := Presentation.substitution (change F f) θ.toOrderHom
  suffices h : (evaluatePD F W b).toRingHom.comp (g.toRingHom.comp i) =
      r.toRingHom.comp ((evaluatePD F V a).toRingHom.comp i) from RingHom.congr_fun h
  apply MvPolynomial.ringHom_ext
  · intro t
    have h₁ : g (i (C t)) = (ordinary F W b).algebraMap.toRingHom (C t) :=
      (ordinaryMap_apply F f V W hw θ _).trans
        (congrArg (ordinary F W b).algebraMap.toRingHom (rename_C _ _))
    refine (congrArg (evaluatePD F W b) h₁).trans ((evaluatePD_C F W b t).trans ?_)
    refine Eq.trans ?_ (congrArg r (evaluatePD_C F V a t)).symm
    exact substitution_base (change F f) θ.toOrderHom t
  · rintro ⟨j,v⟩
    let w : W.val := ⟨f.hom.hom v.val, hw _ v.property⟩
    have h₁ : g (i (X (j,v))) =
        (ordinary F W b).algebraMap.toRingHom (X (θ.toOrderHom j,w)) :=
      (ordinaryMap_apply F f V W hw θ _).trans
        (congrArg (ordinary F W b).algebraMap.toRingHom (rename_X _ _))
    exact (congrArg (evaluatePD F W b) h₁).trans
      ((evaluatePD_X F W b _ w).trans ((Presentation.substitution_vertex (change F f)
        θ.toOrderHom j v.val).symm.trans (congrArg r (evaluatePD_X F V a j v)).symm))

variable (a)

/-- The evaluation map on the entire factorial completion. -/
@[expose] def evaluate : complete O(V,a) →+* (identity F E).term a.len :=
  (completeMap (evaluatePD F V a)).hom.toRingHom

theorem evaluate_coefficient (p : B[V,a]) :
    evaluate F V a (pdCoefficient F V a p) =
      (pdSystem D(E,a).dividedPowers).of
        (evaluatePD F V a ((ordinary F V a).algebraMap.toRingHom p)) := by
  apply Subtype.ext
  funext n
  exact completeMap_val (evaluatePD F V a) _ n _ rfl

theorem evaluate_base (t : A₀) :
    evaluate F V a (pdCoefficient F V a (C t)) = (identity F E).scalar a.len t := by
  refine (evaluate_coefficient F V a _).trans ?_
  exact congrArg (pdSystem D(E,a).dividedPowers).of
    ((evaluatePD_C F V a t).trans ((identity F E).vertex_base _ t))

theorem evaluate_label (j : Fin (a.len+1)) (v : V.val) :
    evaluate F V a (pdCoefficient F V a (X (j,v))) =
      (pdSystem D(E,a).dividedPowers).of ((identity F E).vertex j v.val) :=
  (evaluate_coefficient F V a _).trans
    (congrArg (pdSystem D(E,a).dividedPowers).of (evaluatePD_X F V a j v))

/-- The completed substitution formula, also when vertices or labels coalesce. -/
theorem evaluate_substitution {a : SimplexCategory} (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (x : complete O(V,a)) :
    evaluate F W b (pdSubstitution F f V W hw θ x) =
      Presentation.changeMap (change F f) θ.toOrderHom (evaluate F V a x) :=
  ConcreteCategory.congr_hom ((completeMap_comp _ _).symm.trans
    ((congrArg completeMap (evaluatePD_natural F V f W hw θ)).trans (completeMap_comp _ _))) x

section Stage

/-- The common block action on the actual finite stage. -/
@[expose] def stageScalar : A₀ →+* complete O(V,a) :=
  (pdCoefficient F V a).comp C

/-- The ordinary stage with its coefficient action. -/
@[expose] def pdAlgebra : CommAlgCat.{0} A₀ :=
  over (complete O(V,a)) (stageScalar F V a)

variable {a}

/-- The PD ring substitutions are algebra maps over the common block. -/
@[expose] def pdArrow (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) :
    pdAlgebra F V a ⟶ pdAlgebra F W b :=
  overMap _ _ (completeMap (ordinaryMap F f V W hw θ)) (fun t =>
    (completeMap_coefficient F f V W hw θ (C t)).trans
      (congrArg (pdCoefficient F W b) (rename_C _ _)))

/-- Paper: Complete (I.3.5.4.2), p. 106. A stage over the polynomial base. -/
@[expose] def pdAlgebras : CosimplicialObject (CommAlgCat.{0} A₀) where
  obj a := pdAlgebra F V a
  map θ := pdArrow F V (𝟙 E) V (fun _ h => h) θ
  map_id a := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((pdStage F V).map_id a) x)
  map_comp θ φ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((pdStage F V).map_comp θ φ) x)

/-- The evaluation from this stage as a linear cosimplicial algebra map. -/
@[expose] def stageEvaluation : pdAlgebras F V ⟶ (diagonals F).obj E where
  app a := ConcreteCategory.ofHom (C := CommAlgCat A₀)
    (show pdAlgebra F V a →ₐ[A₀] (identity F E).term a.len from
      { evaluate F V a with commutes' := evaluate_base F V a })
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    evaluate_substitution F V (𝟙 E) V (fun _ h => h) θ x)

private theorem blocks_simplex (θ : a ⟶ b) :
    ordinaryMap F (𝟙 E) V V (fun _ h => h) θ ≫ (blocksIso F V b).hom =
      (blocksIso F V a).hom ≫ Presentation.substitution (labels F V).refl θ.toOrderHom := by
  let g := ordinaryMap F (𝟙 E) V V (fun _ h => h) θ
  let r := Presentation.substitution (labels F V).refl θ.toOrderHom
  let i := (ordinary F V a).algebraMap.toRingHom
  apply ordinary_ext
  suffices h : (blocksIso F V b).hom.toRingHom.comp (g.toRingHom.comp i) =
      r.toRingHom.comp ((blocksIso F V a).hom.toRingHom.comp i) from RingHom.congr_fun h
  apply MvPolynomial.ringHom_ext
  · intro t
    have h₁ : g (i (C t)) = (ordinary F V b).algebraMap.toRingHom (C t) :=
      (ordinaryMap_apply F (𝟙 E) V V (fun _ h => h) θ _).trans
        (congrArg (ordinary F V b).algebraMap.toRingHom (rename_C _ _))
    refine (congrArg (blocksIso F V b).hom h₁).trans ((blocksIso_C F V b t).trans ?_)
    refine Eq.trans ?_ (congrArg r (blocksIso_C F V a t)).symm
    exact ((labels F V).vertex_base (0 : Fin (b.len+1)) t).trans
      (((labels F V).vertex_base (θ.toOrderHom 0) t).symm.trans
        (Presentation.substitution_vertex (labels F V).refl θ.toOrderHom 0 (C t)).symm)
  · rintro ⟨j,v⟩
    have h₁ : g (i (X (j,v))) =
        (ordinary F V b).algebraMap.toRingHom (X (θ.toOrderHom j,v)) :=
      (ordinaryMap_apply F (𝟙 E) V V (fun _ h => h) θ _).trans
        (congrArg (ordinary F V b).algebraMap.toRingHom (rename_X _ _))
    exact (congrArg (blocksIso F V b).hom h₁).trans
      ((blocksIso_X F V b _ v).trans ((Presentation.substitution_vertex (labels F V).refl
        θ.toOrderHom j (X v)).symm.trans (congrArg r (blocksIso_X F V a j v)).symm))

private def toTensor : pdAlgebras F V ⟶ (labels F V).nerve where
  app a := ConcreteCategory.ofHom (C := CommAlgCat A₀)
    (show pdAlgebra F V a →ₐ[A₀] (labels F V).term a.len from
      { (completeMap (blocksIso F V a).hom).hom.toRingHom with
        commutes' := fun t => by
          apply Subtype.ext
          funext n
          refine (completeMap_val (blocksIso F V a).hom (stageScalar F V a t) n
            ((ordinary F V a).algebraMap.toRingHom (C t)) rfl).trans ?_
          exact congrArg (Ideal.Quotient.mk _) ((blocksIso_C F V a t).trans
            ((labels F V).vertex_base _ t)) })
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((completeMap_comp _ _).symm.trans
      ((congrArg completeMap (blocks_simplex F V θ)).trans (completeMap_comp _ _))) x)

private theorem toTensor_iso : IsIso (toTensor F V) := by
  suffices ∀ a, IsIso ((toTensor F V).app a) from NatIso.isIso_of_isIso_app _
  intro a
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let e := blocksIso F V a
  refine Function.bijective_iff_has_inverse.mpr ⟨completeMap e.inv, ?_, ?_⟩
  · intro x
    exact ConcreteCategory.congr_hom (show completeMap e.hom ≫ completeMap e.inv = 𝟙 _ by
      rw [← completeMap_comp, e.hom_inv_id, Affine.ClassicalCech.completeMap_id]) x
  · intro x
    exact ConcreteCategory.congr_hom (show completeMap e.inv ≫ completeMap e.hom = 𝟙 _ by
      rw [← completeMap_comp, e.inv_hom_id, Affine.ClassicalCech.completeMap_id]) x

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The identification of
the entire finite-generator nerve with the GB nerve over A₀. -/
def stageIso : pdAlgebras F V ≅ (labels F V).nerve :=
  have := toTensor_iso F V
  asIso (toTensor F V)

theorem stageIso_eval :
    (stageIso F V).hom ≫ Presentation.map (labels F V).eval = stageEvaluation F V := by
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  exact ConcreteCategory.congr_hom (completeMap_comp (blocksIso F V a).hom
    (Presentation.substitution (labels F V).eval (id : Fin (a.len+1) → _))).symm x

/-- Paper: Complete Proposition I.3.5.4.1, p. 106. The finite-stage
evaluation is a quasi-isomorphism for the alternating differential. -/
theorem stageEvaluation_quasiIso :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{0} A₀)).map
      (Functor.whiskerRight (stageEvaluation F V) (algebraModules A₀))) := by
  let H := (Functor.whiskeringRight SimplexCategory _ _).obj (algebraModules A₀) ⋙
    alternatingCofaceMapComplex (ModuleCat.{0} A₀)
  change QuasiIso (H.map (stageEvaluation F V))
  erw [← stageIso_eval, H.map_comp]
  exact (quasiIso_iff_comp_left _ _).mpr (Presentation.eval_quasiIso (labels F V))

end Stage
end Masullo.ADII.Scholze.SpecialComparison
