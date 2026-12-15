module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.SiteTest
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Factor
import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Descent
import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Layers
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. Reduction of affine étale descent
to descent for the special fibre diagram over the base ring. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent SiteTest
open HomologicalComplex CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

variable {R A : Type} [CommRing R] [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f]
    (t : A) (π : A →+* R)

local notation "ModA" => (ModuleCat A : Type 1)
local notation "red" => ModuleCat.extendScalars π ⋙ ModuleCat.restrictScalars π
local notation "upN" => ComplexShape.up ℕ
local notation "Qn" => ComplexShape.embeddingUpNat.extendFunctor ModA ⋙ DerivedCategory.Q

private def chartMap
    {G H : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex ModA ℕ} (u : G ⟶ H) :
    relChartComplex f G ⟶ relChartComplex f H where
  f n := Functor.whiskerLeft (relChartRings f) (Functor.whiskerRight u (eval _ _ n))
  comm' i j _ := NatTrans.ext (funext fun Y => (u.app ((relChartRings f).obj Y)).comm i j)

private theorem satisfies_restrict_iff {U : X.AffineEtale} (T : SiteTest U)
    {D W : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ}
    (u : D ⟶ W) (hu : ∀ E, QuasiIso (u.app E)) :
    T.Satisfies (relChartComplex f (D ⋙ (ModuleCat.restrictScalars π).mapHomologicalComplex upN)) ↔
    T.Satisfies (relChartComplex f (W ⋙ (ModuleCat.restrictScalars π).mapHomologicalComplex upN)) := by
  apply T.satisfies_iff_of_quasiIso
    (chartMap f (Functor.whiskerRight u ((ModuleCat.restrictScalars π).mapHomologicalComplex upN)))
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro Y
  have := hu ((relChartRings f).obj Y)
  exact quasiIso_map_of_preservesHomology (u.app ((relChartRings f).obj Y))
    (ModuleCat.restrictScalars π)

variable (G : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} A) ℕ)

private def reduceDiagram : G ⟶ G ⋙ (red).mapHomologicalComplex upN where
  app E := reductionMap π (G.obj E)
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun n =>
    (ModuleCat.extendRestrictScalarsAdj π).unit.naturality ((G.map g).f n)

private theorem epi_reduction (hsur : Function.Surjective π) :
    Epi (chartMap f (reduceDiagram π G)) := by
  apply epi_of_epi_f
  intro n
  refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ ?_
  intro Y
  let M := (G.obj ((relChartRings f).obj Y)).X n
  apply (ModuleCat.epi_iff_surjective ((ModuleCat.extendRestrictScalarsAdj π).unit.app M)).mpr
  obtain ⟨e, he⟩ := scalar_quotient π hsur M
  intro y
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e y)
  exact ⟨x, e.injective ((he x).trans hx)⟩

private theorem smul_reduction_zero (hsur : Function.Surjective π)
    (hk : RingHom.ker π = Ideal.span {t}) :
    (t • 𝟙 _) ≫ chartMap f (reduceDiagram π G) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  refine NatTrans.ext (funext fun Y => ?_)
  let M := (G.obj ((relChartRings f).obj Y)).X n
  obtain ⟨e, he⟩ := scalar_quotient π hsur M
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : M) => ?_)
  change (ModuleCat.extendRestrictScalarsAdj π).unit.app M (t • x) = 0
  rw [← e.injective.eq_iff, map_zero, he, Submodule.Quotient.mk_eq_zero, hk,
    Submodule.ideal_span_singleton_smul]
  exact ⟨x, Submodule.mem_top, rfl⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. A single affine étale test lifts from
the relative de Rham diagram along a principal regular quotient. Only
the objectwise hypotheses and the natural zigzag are used. -/
theorem relChart_satisfies_of_deRham {U : X.AffineEtale} (T : SiteTest U)
    (hsur : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {t}) (hr : IsRegular t)
    (hc : ∀ E, IsDerivedComplete (Ideal.span {t}) ((Qn).obj (G.obj E)))
    (hcomp : ∀ E, IsIso ((totalDerivedExtensionScalars.{0,0,0} π).comparison.app
      ((G.obj E).extend ComplexShape.embeddingUpNat)))
    (W : (smoothAlgebras R).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} R) ℕ)
    (a : G ⋙ (ModuleCat.extendScalars π).mapHomologicalComplex upN ⟶ W)
    (b : relDeRham R ⟶ W) (hab : ∀ E, QuasiIso (a.app E) ∧ QuasiIso (b.app E))
    (hd : T.Satisfies (relChartComplex f
      (relDeRham R ⋙ (ModuleCat.restrictScalars π).mapHomologicalComplex upN))) :
    T.Satisfies (relChartComplex f G) := by
  let q := chartMap f (reduceDiagram π G)
  have : Epi q := epi_reduction f π G hsur
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
  let s := kernel.lift q (t • 𝟙 _) (smul_reduction_zero f t π G hsur hk)
  have hs (Y : X.AffineEtale) :=
    hS.map_of_exact (((evaluation _ ModA).obj (op Y)).mapHomologicalComplex upN)
  have hf (Y : X.AffineEtale) : evalMap s Y ≫ evalMap S.f Y = t • 𝟙 _ :=
    congrArg (fun g => evalMap g Y) (kernel.lift_ι q _ (smul_reduction_zero f t π G hsur hk))
  refine satisfies_of_parameter T t S hs s ?_ hf (fun Y => hc ((relChartRings f).obj (op Y))) ?_
  · intro Y
    exact quasiIso_reduction_factor t π hsur hk hr
      (K := G.obj ((relChartRings f).obj (op Y))) (evalMap S.f Y) (evalMap s Y)
      (hf Y) (hs Y) (hcomp _)
  · exact (satisfies_restrict_iff f π T a (fun E => (hab E).1)).mpr
      ((satisfies_restrict_iff f π T b (fun E => (hab E).2)).mp hd)

end Masullo.ADII.Scholze.Projectivity
