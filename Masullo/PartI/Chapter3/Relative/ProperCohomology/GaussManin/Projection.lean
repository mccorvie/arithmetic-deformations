module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Differential
public import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy

/-! Complete I.3.5.5.2, p. 109. Compatibility with the chosen relative
comparison and with restrictions, including noninjective substitutions. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open Hab
variable (V : generators F E) (n : ℕ)
local notation "N[" E "," n "]" => (Functor.obj (nerve F E) ⦋n⦌ : CommAlgCat Habiro)
local notation "H[" V "," n "]" => ToricPresentation.habiroEnvelope (toric F V ⦋n⦌)

local notation "Z[" E "," n "]" =>
  (Functor.obj (Functor.obj (diagonalAlgebras F) E) ⦋n⦌ : CommAlgCat R)
local notation "Ωr[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))

/-- The ordinary projection which forgets base differentials. -/
@[expose] def project (E : Sm) : Ω[E,n] →ₗ[E.obj] Ωr[E,n] :=
  exteriorPower.map n (KaehlerDifferential.map ℤ R E.obj E.obj)

private def evaluateAt (E : Sm) : X[E,n] →+* Z[E,n] :=
  (((comparison F).app E).app ⦋n⦌).hom.toRingHom

private theorem evaluate_block (j : Fin (n+1)) (w : MvPolynomial V.val ℤ) :
    evaluateAt F n E (coeff F V n (block A₀ j w)) =
      vertex F E ⦋n⦌ j (label F V w) := by
  suffices h : (evaluateAt F n E).comp ((coeff F V n).comp (block A₀ j)) =
      (vertex F E ⦋n⦌ j).comp (label F V) from RingHom.congr_fun h w
  apply MvPolynomial.ringHom_ext'
  · exact RingHom.ext_int _ _
  · intro v
    rw [RingHom.comp_apply, RingHom.comp_apply, block, eval₂Hom_X',
      RingHom.comp_apply, label, eval₂Hom_X']
    exact (fibreEvaluation_stage F ⦋n⦌ V _).trans (evaluate_label F V ⦋n⦌ j v)

private theorem evaluate_tensor (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    evaluateAt F n E (stageι F ⦋n⦌ V (tensor F V n t w)) =
      F.x t • word F E (fun i => label F V (w i)) := by
  have h : evaluateAt F n E (coeff F V n (C t)) = algebraMap R Z[E,n] (F.x t) :=
    (congrArg (evaluateAt F n E) (stageι_base F ⦋n⦌ V t)).trans
      ((((comparison F).app E).app ⦋n⦌).hom.commutes (F.x t))
  change evaluateAt F n E (coeff F V n (C t * ∏ i, block A₀ i (w i))) = _
  rw [map_mul, map_prod, map_mul, map_prod, h, Algebra.smul_def]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => evaluate_block F V n i (w i))

private theorem project_tensor (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    project n E (absolute F n E (stageι F ⦋n⦌ V (tensor F V n t w))) =
      forms F E n (evaluateAt F n E (stageι F ⦋n⦌ V (tensor F V n t w))) := by
  rw [evaluate_tensor, map_smul, forms_word, absolute_tensor, map_smul, ordered, map_smul,
    project, exteriorPower.map_apply_ιMulti, scalar, RingHom.comp_apply, algebraMap_smul]
  simp only [Function.comp_def, map_D, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- Projecting the absolute lift gives the ordered form map after evaluation
on the smooth diagonal, without changing either comparison arrow. -/
theorem project_absolute (E : Sm) (z : X[E,n]) :
    project n E (absolute F n E z) =
      forms F E n ((((comparison F).app E).app ⦋n⦌) z) := by
  obtain ⟨V,x,rfl⟩ := exists_stage F ⦋n⦌ z
  refine tensor_ext F V n (forms_regular F E n)
    ((project n E).toAddMonoidHom.comp ((absolute F n E).comp (stageι F ⦋n⦌ V).toAddMonoidHom))
    ((forms F E n).toAddMonoidHom.comp
      ((evaluateAt F n E).comp (stageι F ⦋n⦌ V)).toAddMonoidHom)
    (2^n) (fun x y h => congrArg (project n E) (absolute_level F V n x y h)) ?_
    (project_tensor F V n) x
  intro x y h
  refine congrArg (forms F E n) (fibreEvaluation_stage F ⦋n⦌ V x) |>.trans ?_
  exact (forms_level F E n _ _ (readLevel_map (evaluatePD F V ⦋n⦌) h)).trans
    (congrArg (forms F E n) (fibreEvaluation_stage F ⦋n⦌ V y)).symm

local notation "Norm[" E "]" =>
  (Functor.obj (specialModules F ⋙ normalization R) E)

/-- Paper: Complete I.3.5.5.2, p. 109. The lift on normalized cochains
projects to the very map used in the relative special-fibre quasi-isomorphism. -/
theorem project_normalized (E : Sm) (z : Norm[E].X n) :
    project n E (absolute F n E (((RelativeTotal.inclusion R).app
      ((specialModules F).obj E)).f n z)) = ((specialToForms F).app E).f n z := by
  refine (project_absolute F n E _).trans ?_
  have h := (RelativeTotal.inclusion R).naturality ((moduleComparison F).app E)
  exact congrArg (forms F E n) (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h.symm n) z)

/-- Pullback of absolute forms along an arbitrary arrow of smooth algebras. -/
@[expose] def pull (f : E ⟶ E') : Ω[E,n] →+ Ω[E',n] :=
  letI : Algebra E.obj E'.obj := f.hom.hom.toRingHom.toAlgebra
  (mapExteriorPower ℤ E.obj E'.obj n).toAddMonoidHom

private theorem pull_ordered (f : E ⟶ E') (t : A₀) (a : Fin (n+1) → E.obj) :
    pull n f (scalar F E t • ordered n E a) =
      scalar F E' t • ordered n E' (fun i => f.hom.hom (a i)) := by
  let : Algebra E.obj E'.obj := f.hom.hom.toRingHom.toAlgebra
  have ht : algebraMap E.obj E'.obj (scalar F E t) = scalar F E' t := f.hom.hom.commutes (F.x t)
  change mapExteriorPower ℤ E.obj E'.obj n _ = _
  rw [ordered, map_smul, map_smul, mapExteriorPower_ιMulti, ← algebraMap_smul E'.obj,
    ← algebraMap_smul E'.obj (a 0), ht]
  simp only [map_D]
  rfl

/-- The absolute lift commutes with every chart map. -/
theorem absolute_map (f : E ⟶ E') (z : X[E,n]) :
    absolute F n E' (((specialNerve F).map f).app ⦋n⦌ z) =
      pull n f (absolute F n E z) := by
  obtain ⟨V,x,rfl⟩ := exists_stage F ⦋n⦌ z
  obtain ⟨W,hW⟩ := exists_target F f V
  let g := ordinaryMap F f V W hW (𝟙 ⦋n⦌)
  refine (congrArg (absolute F n E') (stageι_map F ⦋n⦌ V f W hW x)).trans ?_
  refine tensor_ext F V n (abs_regular F E' n)
    ((absolute F n E').comp ((stageι F ⦋n⦌ W).comp (completeMap g).hom.toRingHom).toAddMonoidHom)
    ((pull n f).comp ((absolute F n E).comp (stageι F ⦋n⦌ V).toAddMonoidHom))
    (2^n) (fun _ _ h => absolute_level F W n _ _ (readLevel_map g h))
    (fun x y h => congrArg (pull n f) (absolute_level F V n x y h)) ?_ x
  intro t w
  change absolute F n E' (stageι F ⦋n⦌ W (completeMap g (tensor F V n t w))) =
    pull n f (absolute F n E (stageι F ⦋n⦌ V (tensor F V n t w)))
  erw [tensor_map F V n f W hW, absolute_tensor, absolute_tensor, pull_ordered]
  exact congrArg (fun a => scalar F E' t • ordered n E' a)
    (funext fun i => label_relabel F V f W hW (w i))

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
