module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Sequence
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Global
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.RelativeComparison
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Lifting
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Complete Corollary I.3.5.5.2, p. 109. The specific specialization
induces an isomorphism on reduction of the global cohomology module. -/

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

private theorem mono_chart (hr : IsSMulRegular M t) : Mono ((H).map θ) := by
  let a := (taylor_identification F f j).val
  let g := (A₁).map (t • 𝟙 M)
  have hg : Mono g := (ModuleCat.mono_iff_injective _).mpr hr
  have ha : a.hom ≫ (H).map θ = g ≫ a.hom := ((taylor_identification F f j).property t).symm
  have : (H).map θ = a.inv ≫ g ≫ a.hom := by rw [← ha, a.inv_hom_id_assoc]
  rw [this]
  infer_instance

theorem globalReduction_surjective
    (hr : IsSMulRegular (relCoh f (relativeComplex F) (j+1)) t) :
    Function.Surjective (globalReduction F f j) := by
  have he : Epi ((H).map (chartReduction F f)) :=
    (chart_exact F f j).2 (mono_chart F f (j+1) hr)
  have hs : Epi (specializeGlobal F f j) := by
    rw [specializeGlobal_eq]
    infer_instance
  intro y
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp hs y
  exact ⟨x, (globalReduction_apply F f j x).trans hx⟩

private theorem transfer_kernel {B C D E : ModuleCat.{0} ℤ}
    (u : B ≅ C) (v : D ≅ E) (g : B ⟶ B) (l : C ⟶ C) (q : C ⟶ D)
    (h : g ≫ u.hom = u.hom ≫ l) (hk : ∀ y, q y = 0 → ∃ x, l x = y)
    (y : B) (hy : (u.hom ≫ q ≫ v.hom) y = 0) :
    ∃ x : B, g x = y := by
  have hv : Function.Injective v.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hu : Function.Injective u.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨z, hz⟩ := hk (u.hom y) (hv (hy.trans (map_zero v.hom.hom).symm))
  obtain ⟨x, hx⟩ := u.toLinearEquiv.surjective z
  exact ⟨x, hu ((ConcreteCategory.congr_hom h x).trans ((congrArg l hx).trans hz))⟩

theorem globalReduction_kernel (y : M) (hy : globalReduction F f j y = 0) :
    ∃ x : M, t • x = y := by
  let u := (taylor_identification F f j).val
  let v := formsIso F f j ≪≫ (deRham_identification F f j).val.symm
  let g := (A₁).map (t • 𝟙 M)
  have h : specializeGlobal F f j y = 0 := (globalReduction_apply F f j y).symm.trans hy
  rw [specializeGlobal_eq] at h
  exact transfer_kernel u v g ((H).map θ) ((H).map (chartReduction F f))
    ((taylor_identification F f j).property t)
    ((ShortComplex.moduleCat_exact_iff _).mp (chart_exact F f j).1) y h

local notation "adj" => ModuleCat.extendRestrictScalarsAdj (constAug R)

/-- The comparison on the special fibre is induced by the very same
specialization arrow as in the commutative square. -/
theorem reduction_isIso (hr : IsSMulRegular (relCoh f (relativeComplex F) (j+1)) t) :
    IsIso (((adj).homEquiv M N).symm (globalReduction F f j)) := by
  have ht : constAug R t = 0 := by
    change t ∈ RingHom.ker (constAug R)
    rw [Projectivity.ker_constAug R]
    exact Ideal.subset_span rfl
  exact Projectivity.isIso_specialFibre t (constAug R)
    (fun r => ⟨constIncl R r, RelativeTotal.constAug_constIncl r⟩) ht
    (globalReduction F f j) (globalReduction_surjective F f j hr)
    (globalReduction_kernel F f j)

private theorem regular_projective {B : Type} [CommRing B] {V : Type} [AddCommGroup V]
    [Module B V] (hp : Module.Projective B V) {r : B} (hr : IsRegular r) :
    IsSMulRegular V r := Module.Flat.isSMulRegular_of_isRegular hr

variable [IsProper f]

theorem proper_regular
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    IsSMulRegular M t := by
  exact regular_projective ((chainModel_and_properProjective F).2 X f hp j).2.1
    (Projectivity.regular_parameter R)

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. The actual comparison
gives an isomorphism carrying the reduced global connection to the
ordinary connecting operator, in each direction simultaneously. -/
theorem proper_boundary
    (hp : ∀ n : ℤ, Module.Finite R (relDeRhamCoh f n) ∧ Module.Projective R (relDeRhamCoh f n)) :
    let η := (adj).unit.app M
    ∃ e : (ModuleCat.extendScalars (constAug R)).obj M ≅ N,
      (∀ x : M, e.hom (η x) = globalReduction F f j x) ∧
      ∀ (i : Fin d) (x : M), ordinaryOperator F f j i (e.hom (η x)) =
        e.hom (η ((globalConnection F f j).D i x)) := by
  intro η
  have := reduction_isIso F f j (proper_regular F f (j+1) hp)
  let e := asIso (((adj).homEquiv M N).symm (globalReduction F f j))
  have he (x : M) : e.hom (η x) = globalReduction F f j x :=
    congrArg (fun g : M ⟶ (ModuleCat.restrictScalars (constAug R)).obj N => g x)
      (((adj).homEquiv M N).apply_symm_apply (globalReduction F f j))
  refine ⟨e, he, fun i x => ?_⟩
  erw [he, he, globalReduction_apply, globalReduction_apply]
  exact global_boundary F f j i x

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
