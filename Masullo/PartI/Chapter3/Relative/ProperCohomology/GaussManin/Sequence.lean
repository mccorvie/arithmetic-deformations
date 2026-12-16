module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.HyperExact
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartOperators
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Multiplication by the formal parameter and the actual specialization
arrow give a short exact sequence of additive chart complexes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal GlobalFibre
open AlgebraicGeometry HomologicalComplex
open scoped TensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (j : ℤ)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "upN" => ComplexShape.up ℕ
local notation "ι₀" => RingHom.comp (constIncl R) (algebraMap ℤ R)
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X ι₀) upN
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ R)) upN
local notation "P" => relChartComplex f (RelativeNerve.normalized F)
local notation "K" => relChartComplex f (specialModules F ⋙ normalization R)
local notation "L" => relChartComplex f (relDeRham R)
local notation "H" => chartH X j
local notation "M" => relCoh f (relativeComplex F) j
local notation "N" => relDeRhamCoh f j
local notation "A₁" => ModuleCat.restrictScalars ι₀
local notation "R₁" => ModuleCat.restrictScalars (algebraMap ℤ R)
local notation "t" => algebraMap S Ah(R) h
local notation "θ" => (CategoryTheory.Functor.map W (chartScalar X P t))
local notation "T[" E "]" => (Functor.obj (RelativeNerve.normalized F) E)
local notation "p[" E "]" => (NatTrans.app (reduction F) E)
local notation "Sm" => (ObjectProperty.FullSubcategory (smoothAlgebras R))

theorem reduction_zero_iff (E : Sm) (n : ℕ) (x : T[E].X n) :
    p[E].f n x = 0 ↔ ∃ y : T[E].X n, t • y = x := by
  let a := (HomologicalComplex.Hom.isoApp ((modelIso F).app E) n).toLinearEquiv
  refine (reduceCochains_eq_zero F E n (a x)).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨a.symm y, a.injective (by rw [map_smul, a.apply_symm_apply, hy])⟩
  · rintro ⟨y, rfl⟩
    exact ⟨a y, (map_smul a _ _).symm⟩

theorem taylor_regular (E : Sm) (n : ℕ) : IsSMulRegular (T[E].X n) t :=
  ((HomologicalComplex.Hom.isoApp ((modelIso F).app E) n).toLinearEquiv.isSMulRegular_congr t).mpr
    (relativeComplex_regular F E n)

theorem chart_zero : θ ≫ chartReduction F f = 0 := by
  ext n : 1
  apply NatTrans.ext
  funext V
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (chartReduction_apply F f n V (t • (show ((P).X n).obj V from x))).trans
    ((reduction_zero_iff F ((relChartRings f).obj V) n _).mpr ⟨x, rfl⟩)

theorem chart_shortExact :
    (ShortComplex.mk θ (chartReduction F f) (chart_zero F f)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  apply ShortComplex.shortExact_of_app
  intro V
  let E := (relChartRings f).obj V
  refine ModuleCat.shortComplex_shortExact _ (fun x => ?_) (taylor_regular F E n) ?_
  · exact (Iff.of_eq (congrArg (· = 0) (chartReduction_apply F f n V x))).trans (reduction_zero_iff F E n x)
  · intro y
    obtain ⟨x, hx⟩ := reduction_onto F E n y
    exact ⟨x, (chartReduction_apply F f n V x).trans hx⟩

theorem chart_exact :
    ((ShortComplex.mk θ (chartReduction F f) (chart_zero F f)).map H).Exact ∧
      (Mono ((chartH X (j+1)).map θ) → Epi ((H).map (chartReduction F f))) := by
  let S₀ := ShortComplex.mk θ (chartReduction F f) (chart_zero F f)
  let A := (sheafify X ℤ).mapHomologicalComplex upN
  have ht : (S₀.map A).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact S₀).mp
      (chart_shortExact F f) n).map_of_exact (sheafify X ℤ)
  exact hyper_exact (sectionsFunctor X ℤ) j ht

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
