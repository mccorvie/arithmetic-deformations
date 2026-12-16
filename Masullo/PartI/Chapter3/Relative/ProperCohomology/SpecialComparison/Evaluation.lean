module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Colimit
import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common_Imports
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Complete I.3.5.4.1, p. 106. Exactness of filtered colimits gives
the comparison on the original special fibre. Conservativity of restriction
of scalars lets us use the A₀-linear stage calculation. -/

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

open AlgebraicTopology HomologicalComplex

section Filtered

variable {K : Type} [CommRing K] {J : Type} [SmallCategory J] [IsFiltered J]
    (G : J ⥤ CosimplicialObject (ModuleCat.{0} K)) (c : Cocone G)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat K)

private theorem filtered (hc : IsColimit ((Alt).mapCocone c))
    {Y : CosimplicialObject (ModuleCat.{0} K)} (f : c.pt ⟶ Y)
    (hf : ∀ i, QuasiIso ((Alt).map (c.ι.app i ≫ f))) :
    QuasiIso ((Alt).map f) := by
  have ht {i j : J} (u : i ⟶ j) : QuasiIso ((Alt).map (G.map u)) := by
    have hi := hf i
    have hj := hf j
    apply (quasiIso_iff_comp_right _ ((Alt).map (c.ι.app j ≫ f))).mp
    rw [← Functor.map_comp, Cocone.w_assoc]
    exact hi
  obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
  have hi : QuasiIso ((Alt).map (c.ι.app i)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} K) (ComplexShape.up ℕ) n
    have : PreservesColimitsOfShape J H := inferInstanceAs (PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
    have h := isColimitOfPreserves H hc
    have hev : ((G ⋙ Alt) ⋙ H).IsEventuallyConstantFrom i := fun j u =>
      (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp (ht u) n)
    exact hev.isIso_ι_of_isColimit h
  apply (quasiIso_iff_comp_left ((Alt).map (c.ι.app i)) _).mp
  rw [← Functor.map_comp]
  exact hf i

end Filtered

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A₀ : Type 1)
local notation "res" => ModuleCat.restrictScalars F.x.toRingHom
local notation "M" => algebraModules A₀

variable (E)

private def transition {V W : generators F E} (u : V ⟶ W) :
    pdAlgebras F V ⟶ pdAlgebras F W where
  app a := pdArrow F V (𝟙 E) W (fun _ h => leOfHom u h) (𝟙 a)
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((pdStageMap F (𝟙 E) V W
      (fun _ h => leOfHom u h)).naturality θ) x)

private def stages : generators F E ⥤ CosimplicialObject (ModuleCat.{0} A₀) where
  obj V := pdAlgebras F V ⋙ M
  map u := Functor.whiskerRight (transition F E u) (M)
  map_id V := NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((pdStages F E a).map_id V) x))
  map_comp u v := NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((pdStages F E a).map_comp u v) x))

private def toFibre (V : generators F E) :
    (stages F E).obj V ⟶ (specialModules F).obj E ⋙ res where
  app a := ConcreteCategory.ofHom (C := ModuleCat A₀) (show ((stages F E).obj V).obj a →ₗ[A₀]
      (res).obj (((specialModules F).obj E).obj a) from
    { toFun := fun x => stageι F a V x
      map_add' := fun x y => map_add (stageι F a V) x y
      map_smul' := fun t x => by
        exact (map_mul (stageι F a V) (stageScalar F V a t) x).trans
          (congrArg (· * stageι F a V x) (stageι_base F a V t)) })
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (stageι_simplex F V θ x).symm)

private theorem stageι_transition {V W : generators F E} (u : V ⟶ W)
    (a : SimplexCategory) (x : complete O(V,a)) :
    stageι F a W ((pdStages F E a).map u x) = stageι F a V x := by
  apply (toPD F E a).injective
  erw [toPD_stageι, toPD_stageι]
  exact ConcreteCategory.congr_hom (colimit.w (pdStages F E a) u) x

private def stageCocone : Cocone (stages F E) where
  pt := (specialModules F).obj E ⋙ res
  ι :=
    { app := toFibre F E
      naturality := fun _ _ u => NatTrans.ext (funext fun a =>
        ModuleCat.hom_ext (LinearMap.ext fun x => stageι_transition F E u a x)) }

private def altColimit : IsColimit ((Alt).mapCocone (stageCocone F E)) := by
  let := generators_filtered F E
  apply HomologicalComplex.isColimitOfEval
  intro n
  apply isColimitOfReflects (forget (ModuleCat.{0} A₀))
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨V,y,hy⟩ := exists_stage F ⦋n⦌ (E := E) x
    exact ⟨V,y,hy.symm⟩
  · intro V W x y h
    have he : pdInclusion F V ⦋n⦌ x = pdInclusion F W ⦋n⦌ y :=
      (toPD_stageι F ⦋n⦌ V x).symm.trans
        ((congrArg (toPD F E ⦋n⦌) h).trans (toPD_stageι F ⦋n⦌ W y))
    have hc := isColimitOfPreserves (forget CommRingCat.{0})
      (colimit.isColimit (pdStages F E ⦋n⦌))
    exact (Types.FilteredColimit.isColimit_eq_iff _ hc).mp he

/-- The evaluated comparison on cosimplicial modules. -/
@[expose] def diagonalModules : Sm ⥤ CosimplicialObject (ModuleCat.{0} R) :=
  diagonalAlgebras F ⋙ (Functor.whiskeringRight SimplexCategory _ _).obj (algebraModules R)

/-- The R-linear map obtained by evaluating in every vertex. -/
@[expose] def moduleComparison : specialModules F ⟶ diagonalModules F :=
  Functor.whiskerRight (comparison F)
    ((Functor.whiskeringRight SimplexCategory _ _).obj (algebraModules R))

private def restrictionIso :
    (diagonalModules F).obj E ⋙ res ≅ (identity F E).modules :=
  NatIso.ofComponents (fun a => LinearEquiv.toModuleIso
    (show ((res).obj (((diagonalModules F).obj E).obj a)) ≃ₗ[A₀]
        ((identity F E).modules.obj a) from
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun t x => congrArg (fun z : Y(E,a) => z * (show Y(E,a) from x)) (fibreEvaluation_base F a E t) }))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private theorem restricted_stage (V : generators F E) :
    (stageCocone F E).ι.app V ≫
        Functor.whiskerRight ((moduleComparison F).app E) (res) ≫ (restrictionIso F E).hom =
      Functor.whiskerRight (stageEvaluation F V) (M) :=
  NatTrans.ext (funext fun a => ModuleCat.hom_ext
    (LinearMap.ext fun x => fibreEvaluation_stage F a V x))

/-- Paper: ADII Proposition 7.2.2, p. 15, and Theorem 9.3.1, p. 26.
The comparison from the filtered special fibre to the relative diagonal
is a quasi-isomorphism of R-linear alternating cochains. -/
theorem alternating_quasiIso :
    QuasiIso ((alternatingCofaceMapComplex (ModuleCat.{0} R)).map
      ((moduleComparison F).app E)) := by
  let := generators_filtered F E
  apply Presentation.reflect_alt (res)
  apply (quasiIso_iff_comp_right _ ((Alt).map (restrictionIso F E).hom)).mp
  rw [← Functor.map_comp]
  apply filtered (stages F E) (stageCocone F E) (altColimit F E)
  intro V
  erw [restricted_stage]
  exact stageEvaluation_quasiIso F V

/-- Paper: Complete, proof of Proposition I.3.5.4.1, p. 106. Evaluation
on the normalized special fibre is a natural R-linear quasi-isomorphism. -/
@[expose] def normalizedComparison :
    specialModules F ⋙ normalization R ⟶ diagonalModules F ⋙ normalization R :=
  Functor.whiskerRight (moduleComparison F) (normalization R)

theorem normalizedComparison_quasiIso :
    QuasiIso ((normalizedComparison F).app E) := by
  let f := (moduleComparison F).app E
  have h₁ := inclusion_quasiIso ((specialModules F).obj E)
  have h₂ := inclusion_quasiIso ((diagonalModules F).obj E)
  change QuasiIso ((normalization R).map f)
  apply (quasiIso_iff_comp_right _ ((RelativeTotal.inclusion R).app _)).mp
  rw [(RelativeTotal.inclusion R).naturality f]
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := alternating_quasiIso F E)

end Masullo.ADII.Scholze.SpecialComparison
