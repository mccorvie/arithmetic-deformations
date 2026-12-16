module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Stages
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Fibre

/-! ADII 7.2.2 and 9.3.1, pp. 15 and 26. Complete I.3.5.4.1, p. 106.
Evaluate the actual special fibre in all vertices of the diagonal.
Take the filtered colimit after the factorial limits. -/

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

variable (E) (a : SimplexCategory)

/-- The ordinary nerve with the source viewed as a cosimplicial R-algebra. -/
@[expose] def toPD : X(E,a) ≃+* ↥(colimit (pdStages F E a)) :=
  nervePD F E a

theorem toPD_mk (x : (nerve F E).obj a) :
    toPD F E a (Ideal.Quotient.mk (fibreIdeal _) x) = nerveSpecialize F E a x :=
  nervePD_mk F E a x

theorem toPD_base (t : A₀) :
    toPD F E a (algebraMap R X(E,a) (F.x t)) = (pdBaseScalars F E).app a t := by
  let f := (toPD F E a).toRingHom.comp ((algebraMap R X(E,a)).comp F.x.toRingHom)
  suffices he : f = ((pdBaseScalars F E).app a).hom from RingHom.congr_fun he t
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro i
    change toPD F E a (algebraMap R X(E,a) (F.x (MvPolynomial.X i))) =
      nerveSpecialize F E a (nerveBase F E a (baseLift d (MvPolynomial.X i)))
    erw [specialNerve_coord, toPD_mk F E a, nerveCoefficient_base]
    exact congrArg (fun z => nerveSpecialize F E a (nerveBase F E a ((baseSystem d).of z)))
      (MvPolynomial.map_X _ _).symm

variable {E}
variable (V : generators F E)

/-- The inclusion of a completed stage in the special fibre, using the
actual scalar action on the original quotient. -/
@[expose] def stageι : complete O(V,a) →+* X(E,a) :=
  (toPD F E a).symm.toRingHom.comp (pdInclusion F V a).hom

theorem toPD_stageι (x : complete O(V,a)) :
    toPD F E a (stageι F a V x) = pdInclusion F V a x :=
  (toPD F E a).apply_symm_apply _

theorem stageι_base (t : A₀) :
    stageι F a V (stageScalar F V a t) = algebraMap R X(E,a) (F.x t) := by
  apply (toPD F E a).injective
  rw [toPD_stageι, toPD_base, pdBaseScalars_apply F V]
  rfl

theorem stageι_specialize (x : (toric F V a).habiroEnvelope) :
    stageι F a V (stageSpecialize F V a x) =
      Ideal.Quotient.mk (fibreIdeal _) ((RelativeNerve.inclusion F V).app a x) := by
  apply (toPD F E a).injective
  exact (toPD_stageι F a V _).trans ((nerveSpecialize_inclusion F V a x).symm.trans
    (toPD_mk F E a _).symm)

theorem exists_stage (x : X(E,a)) : ∃ V : generators F E, ∃ y, stageι F a V y = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (show (nerve F E).obj a ⧸ fibreIdeal _ from x)
  obtain ⟨V, y, rfl⟩ := exists_representative F a z
  exact ⟨V, _, stageι_specialize F a V y⟩

theorem stageι_simplex {a b : SimplexCategory} (θ : a ⟶ b) (x : complete O(V,a)) :
    ((specialNerve F).obj E).map θ (stageι F a V x) =
      stageι F b V ((pdStage F V).map θ x) := by
  obtain ⟨y, rfl⟩ := stageSpecialize_surjective F V a x
  have he : (pdStage F V).map θ (stageSpecialize F V a y) =
      stageSpecialize F V b ((stage F V).map θ y) :=
    stageSpecialize_natural F (𝟙 E) V V (fun _ h => h) θ y
  erw [he, stageι_specialize, specialNerve_simplex, simplex_inclusion_apply, stageι_specialize]
  rfl

theorem stageι_map (f : E ⟶ E') (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (x : complete O(V,a)) :
    ((specialNerve F).map f).app a (stageι F a V x) =
      stageι F a W ((pdStageMap F f V W hw).app a x) := by
  obtain ⟨y, rfl⟩ := stageSpecialize_surjective F V a x
  have he : (pdStageMap F f V W hw).app a (stageSpecialize F V a y) =
      stageSpecialize F W a ((stageMap F f V W hw).app a y) :=
    stageSpecialize_natural F f V W hw (𝟙 a) y
  erw [he, stageι_specialize, specialNerve_map, nerveMap_inclusion_apply F f V W hw,
    stageι_specialize]
  rfl

section

variable (E)

private def evaluationCocone : Cocone (pdStages F E a) where
  pt := CommRingCat.of Y(E,a)
  ι :=
    { app := fun V => CommRingCat.ofHom (evaluate F V a)
      naturality := fun V W u => CommRingCat.hom_ext (RingHom.ext fun x =>
        (evaluate_substitution F V (𝟙 E) W (fun _ h => leOfHom u h) (𝟙 a) x).trans
          (ConcreteCategory.congr_hom ((diagonals F).obj E |>.map_id a) _)) }

/-- Paper: ADII Proposition 7.2.2, p. 15, in the relative setup of
Complete I.3.5.4.1, p. 106. Evaluation of the actual quotient. -/
def fibreEvaluation : X(E,a) →+* Y(E,a) :=
  (colimit.desc _ (evaluationCocone F E a)).hom.comp (toPD F E a).toRingHom

end

theorem fibreEvaluation_stage (x : complete O(V,a)) :
    fibreEvaluation F E a (stageι F a V x) = evaluate F V a x := by
  let c := evaluationCocone F E a
  exact (congrArg (colimit.desc _ c) (toPD_stageι F a V x)).trans
    (ConcreteCategory.congr_hom (colimit.ι_desc c V) x)

theorem fibreEvaluation_simplex {a b : SimplexCategory} (θ : a ⟶ b) (x : X(E,a)) :
    fibreEvaluation F E b (((specialNerve F).obj E).map θ x) =
      ((diagonals F).obj E).map θ (fibreEvaluation F E a x) := by
  obtain ⟨V,y,rfl⟩ := exists_stage F a x
  erw [stageι_simplex, fibreEvaluation_stage, fibreEvaluation_stage]
  exact evaluate_substitution F V (𝟙 E) V (fun _ h => h) θ y

theorem fibreEvaluation_map (f : E ⟶ E') (x : X(E,a)) :
    fibreEvaluation F E' a (((specialNerve F).map f).app a x) =
      ((diagonals F).map f).app a (fibreEvaluation F E a x) := by
  obtain ⟨V,y,rfl⟩ := exists_stage F a x
  obtain ⟨W,hw⟩ := exists_target F f V
  erw [stageι_map F a V f W hw, fibreEvaluation_stage, fibreEvaluation_stage]
  exact evaluate_substitution F V f W hw (𝟙 a) y

/-- The scalar map is exactly the original common block. -/
theorem fibreEvaluation_base (E : Sm) (t : A₀) :
    fibreEvaluation F E a (algebraMap R X(E,a) (F.x t)) = algebraMap A₀ Y(E,a) t := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  rw [← stageι_base F a V, fibreEvaluation_stage]
  exact evaluate_base F V a t

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The action induced by the
specified Taylor lift on the evaluated nerve. -/
@[expose] def diagonalScalar (E : Sm) : R →+* Y(E,a) :=
  (fibreEvaluation F E a).comp (algebraMap R X(E,a))

/-- The evaluated nerve with the scalar action furnished by the base arrow. -/
@[expose] def diagonalAlgebras : Sm ⥤ CosimplicialObject (CommAlgCat.{0} R) :=
  overDiagram (diagonals F) (fun E a => diagonalScalar F a E)
    (fun E {_ b} g r => (fibreEvaluation_simplex F g _).symm.trans
      (congrArg (fibreEvaluation F E b) ((((specialNerve F).obj E).map g).hom.commutes r)))
    (fun {_ E'} f a r => (fibreEvaluation_map F a f _).symm.trans
      (congrArg (fibreEvaluation F E' a) ((((specialNerve F).map f).app a).hom.commutes r)))

/-- The relative evaluation is a strict map of diagrams of cosimplicial R-algebras. -/
@[expose] def comparison : specialNerve F ⟶ diagonalAlgebras F where
  app E :=
    { app := fun a => ConcreteCategory.ofHom (C := CommAlgCat R)
        (show X(E,a) →ₐ[R] ((diagonalAlgebras F).obj E).obj a from
          { fibreEvaluation F E a with commutes' := fun _ => rfl })
      naturality := fun _ _ θ => CommAlgCat.hom_ext (AlgHom.ext (fibreEvaluation_simplex F θ)) }
  naturality _ _ f := NatTrans.ext (funext fun a =>
    CommAlgCat.hom_ext (AlgHom.ext (fibreEvaluation_map F a f)))

end Masullo.ADII.Scholze.SpecialComparison
