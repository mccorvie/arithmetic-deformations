module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Cochains
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra
public import Masullo.PartI.Chapter3.Relative.ProperCohomology
import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators

/-! Complete, Part I, Chapter 3.

ADII v1, Corollary 9.3.2, pp. 27–28, and Complete, Corollary I.3.5.5.2,
p. 109. Compare the base actions on the expanded nerve before normalization.
The two normalized models then map to the same alternating cochains over
the completed base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory AlgebraicGeometry Hab RelativeNerve
open scoped TensorProduct

local notation "S" => Polynomial ℤ

section Stages

variable {d k : ℕ} {T : Type} [CommRing T] [Algebra S T]

/-- The mixed coordinates of the Taylor coefficient comparison are the
original mixed coordinates, at every pair of precisions. -/
theorem mixed_coefficientEquiv (U : ToricPresentation k T) (x : U.coeff) :
    mixed U (coefficientEquiv U x) =
      (CompletionPair.localPolynomial U.toPresentation ⟨k, ⟨AlgEquiv.refl⟩⟩).mixedEquiv x := by
  apply Subtype.ext
  funext i
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (taylorIdeal U.habiroEnvelope) i.1 (coefficientEquiv U x))
  exact (mixed_eval U _ i w hw.symm).trans (coefficientEquiv_mixed_eval U x i w hw.symm).symm

local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S T h}) T

/-- Paper: Complete (I.3.2.3.2), p. 86. The base lift at a framed stage is the
completed formally étale section followed by the coefficient comparison. -/
theorem stageLift_eq_coefficientEquiv (G : FramedPresentation d k T) (r : Sh) :
    stageLift G r = coefficientEquiv G.presentation (G.sectionQ r) := by
  let e := coefficientEquiv G.presentation
  let u := e.symm.toRingHom.comp (stageLift G)
  have hu (x : T) : u (algebraMap T (Sh) x) = G.fromAdic (G.sectionMap x) := by
    apply e.symm_apply_eq.mpr
    refine (stageLift_of G x).trans ?_
    apply (mixed G.presentation).injective
    exact ((mixed G.presentation).apply_symm_apply _).trans
      (mixed_coefficientEquiv G.presentation (G.fromAdic (G.sectionMap x))).symm
  let v : (Sh) →ₐ[S] G.presentation.coeff :=
    { u with
      commutes' := fun s =>
        (congrArg u (IsScalarTower.algebraMap_apply S T (Sh) s)).trans
          ((hu (algebraMap S T s)).trans ((G.fromAdic.comp G.sectionMap).commutes s)) }
  have hv : v = G.sectionQ := G.exists_sectionQ.unique hu G.exists_sectionQ.exists.choose_spec
  exact e.symm_apply_eq.mp (AlgHom.congr_fun hv r)

end Stages

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)

/-- Both lifts on a finite presentation of the base use the fixed frame
and the same polynomial presentation of the nerve. -/
theorem stageLift_eq_stageSection (V : generators F (baseObject R)) (a : SimplexCategory) :
    stageLift (framed F V a) = stageSection F V a := by
  apply RingHom.ext
  intro r
  exact stageLift_eq_coefficientEquiv (framed F V a) r

section Scalars

private theorem completeAlgebra_map_eq_adicMap {B C : CommAlgCat.{0} Habiro} (g : B ⟶ C)
    (x : AdicCompletion (taylorIdeal B) B) : completeAlgebra.map g x = adicMap g x := by
  apply AdicCompletion.ext_evalₐ
  intro m
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (taylorIdeal B) m x)
  refine (AdicCompletion.evalₐ_mapₐ g.hom (map_ideal g) m x).trans ?_
  erw [← hb, Ideal.quotientMap_mk]
  exact (adicMap_eval g m x b hb.symm).symm

private theorem sectionAt_eq_baseSection (V : generators F (baseObject R)) (a : SimplexCategory)
    (r : A) :
    completeAlgebra.map ((RelativeNerve.inclusion F V).app a) (stageLift (framed F V a) r) =
      baseSection F a r := by
  let i := (RelativeNerve.inclusion F V).app a
  refine (completeAlgebra_map_eq_adicMap i _).trans ?_
  exact (congrArg (adicMap i) (RingHom.congr_fun (stageLift_eq_stageSection F V a) r)).trans
    (baseSection_apply F V a r).symm

/-- Paper: Complete, proof of Corollary I.3.5.5.2, p. 109. Multiplication by
a scalar from the completed base agrees in the two cosimplicial modules,
on every smooth algebra and in every simplex degree. -/
theorem scalars_eq_scalar (E : Sm) (a : SimplexCategory) :
    scalars F E a = scalar F E a := by
  let := generators_filtered F (baseObject R)
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F (baseObject R))
  apply RingHom.ext
  intro r
  let g := (RelativeNerve.nerveMap F (fromBase E)).app a
  refine (scalars_apply F E a V r).trans ?_
  exact (completeAlgebra_map_eq_adicMap g _).trans
    (congrArg (adicMap g) (sectionAt_eq_baseSection F V a r))

end Scalars

section Modules

private def taylorTermEquiv (E : Sm) (a : SimplexCategory) :
    taylorTerm F E a ≃ₗ[(A)] ((relativeModules F).obj E).obj a where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let B := ((expandedNerve F).obj E).obj a
    exact (taylorTerm_smul F E a r x).trans
      (congrArg (fun t : B => t * (show B from x))
        (RingHom.congr_fun (scalars_eq_scalar F E a).symm r))

/-- The identity on the completed coefficients is linear for the two
base actions and natural in both the simplex and the smooth algebra. -/
def taylorModulesIso : taylorFunctor F ≅ relativeModules F :=
  NatIso.ofComponents (fun E => NatIso.ofComponents
    (fun a => (taylorTermEquiv F E a).toModuleIso) (by
      intro a b g
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => (taylorModules_map F E g x).trans
        (completeAlgebra_map_eq_adicMap ((nerve F E).map g) x).symm)) (by
      intro E E' f
      apply NatTrans.ext
      funext a
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => (taylorMorphism_apply F f a x).trans
        (completeAlgebra_map_eq_adicMap ((nerveMap F f).app a) x).symm)

/-- The comparison leaves each Taylor coefficient unchanged. -/
theorem taylorModulesIso_hom_apply (E : Sm) (a : SimplexCategory) (x : taylorTerm F E a) :
    ((taylorModulesIso F).hom.app E).app a x = x := by rfl

end Modules

section Comparison

open AlgebraicTopology

private def jointKernelInclusion (B : Type) [CommRing B] :
    RelNormalization.functor B ⟶ alternatingCofaceMapComplex (ModuleCat.{0} B) where
  app := RelNormalization.inclusion
  naturality _ _ u := RelNormalization.map_inclusion u

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat (A))

/-- Paper: Complete, proof of Corollary I.3.5.5.2, p. 109. The normalized
Taylor cochains carrying the operators and the strict relative complex
both compare to alternating cochains of the expanded relative modules.
These maps are quasi-isomorphisms on all smooth algebras. -/
theorem relativeComplex_taylor_comparison :
    ∃ (u : RelativeNerve.normalized F ⟶ relativeModules F ⋙ (Alt))
      (v : relativeComplex F ⟶ relativeModules F ⋙ (Alt)),
      ∀ E, QuasiIso (u.app E) ∧ QuasiIso (v.app E) := by
  let e := Functor.isoWhiskerRight (taylorModulesIso F) (Alt)
  refine ⟨Functor.whiskerLeft (taylorFunctor F) (jointKernelInclusion (A)) ≫ e.hom,
    (relativeNormalizationIso F).inv ≫ Functor.whiskerLeft (relativeModules F) (inclusion (A)),
    fun E => ?_⟩
  have := RelNormalization.inclusion_quasiIso ((taylorFunctor F).obj E)
  have := inclusion_quasiIso ((relativeModules F).obj E)
  exact ⟨inferInstanceAs (QuasiIso (RelNormalization.inclusion ((taylorFunctor F).obj E) ≫
    (e.app E).hom)), inferInstanceAs (QuasiIso (((relativeNormalizationIso F).app E).inv ≫
      (inclusion (A)).app ((relativeModules F).obj E)))⟩

end Comparison

/-- Paper: ADII Corollary 9.3.2, pp. 27–28, and Complete, Corollary
I.3.5.5.2, p. 109 (existence). In every integer degree the relative étale
cohomology of the fixed nonnegative complex has a q-connection in the
base directions. Smoothness suffices for this construction. -/
theorem relCoh_connection {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ) :
    Nonempty (QConnection F (relCoh f (relativeComplex F) j)) := by
  obtain ⟨u, v, huv⟩ := relativeComplex_taylor_comparison F
  exact relCoh_connection_of_comparison F f u v (fun _ => (huv _).1) (fun _ => (huv _).2) j

end Masullo.ADII.Scholze.RelativeTotal
