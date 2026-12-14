module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Evaluation
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts

/-! Proposition I.1.7.2.1, p. 50. Descent of evaluation to integral
normalized cochains. On the target the completed base already acts through ℤ. -/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech

open CategoryTheory Limits

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "baseChange" => Functor.mapHomologicalComplex (ModuleCat.extendScalars completedBaseAug)
  (ComplexShape.up ℕ)
local notation "restrict" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars completedBaseAug)
  (ComplexShape.up ℕ)
local notation "ints" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars (algebraMap ℤ Sh))
  (ComplexShape.up ℕ)

/-- Paper: Proposition I.1.7.2.1, p. 50. The integral normalized cochains of V.
The differential and the maps on these submodules are the alternating cofaces
and the restrictions of the completed PD maps. -/
@[expose] def integral : SmoothZ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  diagram ⋙ normalization ⋙ ints

section

private def scalarAdj : baseChange ⊣ restrict :=
  letI : (ModuleCat.extendScalars.{0,0,0} completedBaseAug).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{0} completedBaseAug).left_adjoint_additive
  (ModuleCat.extendRestrictScalarsAdj.{0} completedBaseAug).mapHomologicalComplex (.up ℕ)

private def viewOverBase (A : SmoothZ) :
    normalize (nerve A) ⟶ (restrict).obj (integral.obj A) where
  f n := ModuleCat.ofHom (R := Sh) (X := (normalize (nerve A)).X n)
    (Y := ((restrict).obj (integral.obj A)).X n)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun s x => by
        change s • x = algebraMap ℤ Sh (completedBaseAug s) • x
        apply Subtype.ext
        let z : complete (envelope A n).object := x.val
        change algebraMap Sh (complete (envelope A n).object) s * z =
          algebraMap Sh (complete (envelope A n).object) (algebraMap ℤ Sh (completedBaseAug s)) * z
        exact congrArg (fun b : ℤ => algebraMap ℤ (complete (envelope A n).object) b * z)
          (RingHom.congr_fun (RingHom.ext_int (RingHom.id ℤ) (completedBaseAug.comp (algebraMap ℤ Sh)))
            (completedBaseAug s)) }
  comm' _ _ _ := by ext x; rfl

private theorem viewOverBase_natural {A B : SmoothZ} (f : A ⟶ B) :
    normalizeMap (diagram.map f) ≫ viewOverBase B = viewOverBase A ≫ (restrict).map (integral.map f) := by
  ext n x
  rfl

end

section

variable {D E : SimplexCategory ⥤ CommAlgCat.{0} Sh} {A : SmoothZ}

/-- Descend any map to the classical nerve through extension of scalars. -/
def descend (g : D ⟶ nerve A) : (baseChange).obj (normalize D) ⟶ integral.obj A :=
  let adj := scalarAdj
  (adj.homEquiv _ _).symm (normalizeMap g ≫ viewOverBase A)

/-- The descent agrees with evaluation on normalized representatives. -/
theorem descend_unit (g : D ⟶ nerve A) (n : ℕ) (x : normalizedTerm D n) :
    let y : normalizedTerm (nerve A) n := (descend g).f n
      ((ModuleCat.extendRestrictScalarsAdj completedBaseAug).unit.app ((normalize D).X n) x)
    y = (normalizeMap g).f n x := by
  let adj := scalarAdj
  let e := adj.homEquiv (normalize D) (integral.obj A)
  have he : adj.unit.app (normalize D) ≫ (restrict).map (descend g) = normalizeMap g ≫ viewOverBase A :=
    (adj.homEquiv_apply _ _ (descend g)).symm.trans
      (e.apply_symm_apply (normalizeMap g ≫ viewOverBase A))
  have hx := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (HomologicalComplex.congr_hom he n)) x
  exact hx

/-- Descent commutes with precomposition. -/
theorem descend_comp (f : D ⟶ E) (g : E ⟶ nerve A) :
    (baseChange).map (normalizeMap f) ≫ descend g = descend (f ≫ g) := by
  let adj := scalarAdj
  have h := adj.homEquiv_naturality_left_symm (normalizeMap f) (normalizeMap g ≫ viewOverBase A)
  rw [← Category.assoc, ← normalizeMap_comp] at h
  exact h.symm

private theorem descend_post {B : SmoothZ} (g : D ⟶ nerve A) (f : A ⟶ B) :
    descend g ≫ integral.map f = descend (g ≫ diagram.map f) := by
  let adj := scalarAdj
  have h := adj.homEquiv_naturality_right_symm (normalizeMap g ≫ viewOverBase A) (integral.map f)
  erw [Category.assoc, ← viewOverBase_natural, ← Category.assoc, ← normalizeMap_comp] at h
  exact h.symm

end

/-- Paper: Proposition I.1.7.2.1, p. 50. Evaluation on reduced normalized cochains,
natural for every morphism of smooth integral algebras. -/
def comparison : cochains ⋙ baseChange ⟶ integral where
  app A := descend (A := A) (D := common A) (commonEvaluation.app A)
  naturality := by
    intro A B f
    exact (descend_comp (A := B) (commonFunctor.map f) (commonEvaluation.app B)).trans
      ((congrArg (descend (A := B) (D := common A)) (commonEvaluation.naturality f)).trans
        (descend_post (A := A) (commonEvaluation.app A) f).symm)

/-- The component at A is adjoint to normalization of the common evaluation. -/
theorem comparison_app (A : SmoothZ) :
    comparison.app A = descend (A := A) (D := common A) (commonEvaluation.app A) := by
  unfold comparison
  rfl

/-- Evaluation of any finite stage factors through this single natural cochain map. -/
theorem comparison_stage (A : SmoothZ) (V : generatingSets A.obj) :
    (baseChange).map (normalizeMap (colimit.ι (stages A) V)) ≫ comparison.app A =
      descend (stageEvaluation A V) := by
  exact (descend_comp (A := A) (colimit.ι (stages A) V) (commonEvaluation.app A)).trans
    (congrArg (descend (A := A) (D := finiteCech (stage A V))) (ι_commonEvaluation A V))

end Masullo.ADII.Affine.ClassicalCech
