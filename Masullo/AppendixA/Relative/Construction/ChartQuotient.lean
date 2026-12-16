module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.ChartIdentification
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.HyperExact
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Layers
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit

/-! Cohomology of the termwise reduction at a regular element. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction

open CategoryTheory AlgebraicGeometry HomologicalComplex
open Masullo.ADII.Scholze GlobalFibre RelativeNerve SpecialComparison.GaussManin

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
  (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)
  (ι : ℤ →+* A) (π : A →+* B) (t : A)

local notation "upN" => ComplexShape.up ℕ
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex (forgetChartScalars X ι) upN
local notation "U" => CategoryTheory.Functor.mapHomologicalComplex
  (forgetChartScalars X (algebraMap ℤ B)) upN
local notation "P" => relChartComplex f G
local notation "Gπ" => G ⋙ CategoryTheory.Functor.mapHomologicalComplex (ModuleCat.extendScalars π) upN
local notation "L" => relChartComplex f Gπ
local notation "η" => (CategoryTheory.Adjunction.unit (ModuleCat.extendRestrictScalarsAdj π))
local notation "θ" => (CategoryTheory.Functor.map W (chartScalar X P t))

private def additiveMap (M N : ModuleCat.{0} ℤ) (g : M →+ N) : M ⟶ N :=
  ModuleCat.ofHom (X := M) (Y := N)
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun z x => by
        have hx := Int.cast_smul_eq_zsmul ℤ z x
        have hy := Int.cast_smul_eq_zsmul ℤ z (g x)
        simp only [Int.cast_id] at hx hy
        exact (congrArg g hx).trans ((map_zsmul g z x).trans hy.symm) }

/-- The adjunction unit on chart cochains, after forgetting to the integers. -/
def quotientChart : (W).obj P ⟶ (U).obj L where
  f n :=
    { app := fun V => additiveMap _ _
        ((η).app (((P).X n).obj V)).hom.toAddMonoidHom
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom ((η).naturality (((P).X n).map g)) x) }
  comm' m n _ := by
    apply NatTrans.ext
    funext V
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom ((η).naturality (((P).d m n).app V)).symm x)

theorem quotientChart_scalar (r : A) :
    (W).map (chartScalar X P r) ≫ quotientChart f G ι π =
      quotientChart f G ι π ≫ (U).map (chartScalar X L (π r)) := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    (((η).app (((P).X n).obj V)).hom.map_smul r x))

private theorem unit_kernel (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t})
    (M : ModuleCat.{0} A) (x : M) : (η).app M x = 0 ↔ ∃ y : M, t • y = x := by
  obtain ⟨e, he⟩ := Projectivity.scalar_quotient π hs M
  rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero, hk,
    Submodule.ideal_span_singleton_smul]
  exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Submodule.mem_top, hy⟩⟩

private theorem unit_surj (hs : Function.Surjective π) (M : ModuleCat.{0} A) :
    Function.Surjective ((η).app M) := by
  obtain ⟨e, he⟩ := Projectivity.scalar_quotient π hs M
  intro y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
  exact ⟨x, e.injective ((he x).trans hx)⟩

theorem quotientChart_zero (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t}) :
    θ ≫ quotientChart f G ι π = 0 := by
  ext n : 1
  apply NatTrans.ext
  funext V
  exact ModuleCat.hom_ext (LinearMap.ext fun x =>
    (unit_kernel π t hs hk (((P).X n).obj V) _).mpr ⟨x,rfl⟩)

theorem quotientChart_exact (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t})
    (hr : ∀ E n, IsSMulRegular ((G.obj E).X n) t) (j : ℤ) :
    ((ShortComplex.mk θ (quotientChart f G ι π) (quotientChart_zero f G ι π t hs hk)).map
      (chartH X j)).Exact ∧
      (Mono ((chartH X (j+1)).map θ) → Epi ((chartH X j).map (quotientChart f G ι π))) := by
  let S := ShortComplex.mk θ (quotientChart f G ι π) (quotientChart_zero f G ι π t hs hk)
  let F := (sheafify X ℤ).mapHomologicalComplex upN
  have ht : (S.map F).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    suffices h : (S.map (eval _ _ n)).ShortExact from h.map_of_exact (sheafify X ℤ)
    apply ShortComplex.shortExact_of_app
    intro V
    let M := ((P).X n).obj V
    exact ModuleCat.shortComplex_shortExact _ (unit_kernel π t hs hk M)
      (hr ((relChartRings f).obj V) n) (unit_surj π hs M)
  exact hyper_exact (sectionsFunctor X ℤ) j ht

end Masullo.ADI.Scholze.Construction
