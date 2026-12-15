module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Classes
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Normalize
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Charts
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalFibre
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge

/-! Complete, Part I, Chapter 3.

ADII v1, Corollary 9.3.2, pp. 27–28, and Complete,
Corollary I.3.5.5.2, pp. 109–110. Apply the common base operators
on the relative nerve to étale hypercohomology. We use additive maps
of presheaves, lifting them through a resolution up to homotopy.

The functor here is the normalized, termwise Taylor-completed nerve.
Its comparison with the relative derived completion is a separate issue. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory AlgebraicGeometry GlobalFibre
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "upN" => ComplexShape.up ℕ
local notation "extN" => ComplexShape.embeddingUpNat

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]

section ChartOperators

private def integerMap (M : ModuleCat.{0} ℤ) (g : M →+ M) : M ⟶ M :=
  ModuleCat.ofHom (X := M) (Y := M)
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun z x => by
        have hx := Int.cast_smul_eq_zsmul ℤ z x
        have hy := Int.cast_smul_eq_zsmul ℤ z (g x)
        simp only [Int.cast_id] at hx hy
        exact (congrArg g hx).trans ((map_zsmul g z x).trans hy.symm) }

variable (ι : ℤ →+* Ah(R))
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex (forgetChartScalars X ι) upN
local notation "P" => relChartComplex f (normalized F)

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. The compatible
operators on the affine étale basis are chain maps over the integers. -/
def chartDerivative (i : Fin d) : (W).obj P ⟶ (W).obj P where
  f n :=
    { app := fun V => integerMap ((((W).obj P).X n).obj V)
        (((normalizedConnection F ((relChartRings f).obj V)).term n).D i)
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        (normalized_natural F ((relChartRings f).map g) n i x).symm) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (normalizedConnection F ((relChartRings f).obj V)).comm_d m n i x)

/-- Commutation before sheafification. -/
theorem chartDerivative_commute (i j : Fin d) :
    chartDerivative F f ι j ≫ chartDerivative F f ι i =
      chartDerivative F f ι i ≫ chartDerivative F f ι j := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((normalizedConnection F ((relChartRings f).obj V)).term n).comm i j x)

/-- The twisted Leibniz rule as an identity of additive endomorphisms,
which can therefore be passed through derived global sections. -/
theorem chartDerivative_leibniz (i : Fin d) (r : Ah(R)) :
    (W).map (chartScalar X P r) ≫ chartDerivative F f ι i =
      (W).map (chartScalar X P (F.lift.partialOp i r)) +
        chartDerivative F f ι i ≫ (W).map (chartScalar X P (F.lift.shift i r)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    ((normalizedConnection F ((relChartRings f).obj V)).term n).leibniz i r x)

private theorem induced_connection (M : ModuleCat.{0} Ah(R))
    (T : ((W).obj P ⟶ (W).obj P) →
      ((ModuleCat.restrictScalars ι).obj M ⟶ (ModuleCat.restrictScalars ι).obj M))
    (hadd : ∀ a b, T (a + b) = T a + T b) (hcomp : ∀ a b, T (a ≫ b) = T a ≫ T b)
    (hscalar : ∀ r : Ah(R), T ((W).map (chartScalar X P r)) =
      (ModuleCat.restrictScalars ι).map (r • 𝟙 M)) :
    Nonempty (QConnection F M) := by
  refine ⟨⟨fun i => (T (chartDerivative F f ι i)).hom.toAddMonoidHom, ?_, ?_⟩⟩
  · intro i j x
    have h := congrArg T (chartDerivative_commute F f ι i j)
    rw [hcomp, hcomp] at h
    exact ConcreteCategory.congr_hom h x
  · intro i r x
    have h := congrArg T (chartDerivative_leibniz F f ι i r)
    rw [hcomp, hadd, hcomp, hscalar, hscalar, hscalar] at h
    exact ConcreteCategory.congr_hom h x

end ChartOperators

/-- Paper: Complete Corollary I.3.5.5.2, p. 109, for the normalized Taylor
nerve. No properness or projectivity is needed to construct the operators.
The action is on the chosen relative étale cohomology in every integer degree. -/
theorem relCoh_connection (j : ℤ) :
    Nonempty (QConnection F (relCoh f (normalized F) j)) := by
  have : Algebra.Smooth ℤ R := zframe_smooth F
  let ι := (constIncl R).comp (algebraMap ℤ R)
  have hι : ι.Flat := RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr inferInstance) (flat_constIncl R)
  obtain ⟨I, i, hi, hI, h⟩ := chartSections_resolution f (normalized F)
  obtain ⟨T, hadd, hcomp, hscalar⟩ :=
    chart_actions X ι hι (relChartComplex f (normalized F)) I i hi hI j
  let K := (((sectionsFunctor X Ah(R)).mapHomologicalComplex upN).obj I).extend extN
  obtain ⟨C⟩ := induced_connection F f ι (K.homology j) T hadd hcomp hscalar
  have e : DerivedCategory.Q.obj K ≅ relEtaleSections f (normalized F) :=
    eqToIso ((relEtaleSections_eq_chartSections f (normalized F)).trans h).symm
  exact ⟨C.ofIso ((DerivedCategory.homologyFunctorFactors _ j).symm.app K ≪≫
    (DerivedCategory.homologyFunctor _ j).mapIso e)⟩

/-- Paper: Complete Corollary I.3.5.5.2, p. 109. To use a different functorial
model of the relative complex, a zigzag of quasi-isomorphisms on affine
charts suffices. No operators or comparisons on global sections are input. -/
theorem relCoh_connection_of_comparison
    {G L : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Ah(R)) ℕ}
    (u : normalized F ⟶ L) (v : G ⟶ L)
    (hu : ∀ V, QuasiIso (u.app ((relChartRings f).obj V)))
    (hv : ∀ V, QuasiIso (v.app ((relChartRings f).obj V))) (j : ℤ) :
    Nonempty (QConnection F (relCoh f G j)) := by
  obtain ⟨C⟩ := relCoh_connection F f j
  obtain ⟨a⟩ := chartSections_iso f u hu
  obtain ⟨b⟩ := chartSections_iso f v hv
  have e : relEtaleSections f (normalized F) ≅ relEtaleSections f G :=
    eqToIso (relEtaleSections_eq_chartSections f (normalized F)) ≪≫
      a ≪≫ b.symm ≪≫ eqToIso (relEtaleSections_eq_chartSections f G).symm
  exact ⟨C.ofIso ((DerivedCategory.homologyFunctor _ j).mapIso e)⟩

end Masullo.ADII.Scholze.RelativeNerve
