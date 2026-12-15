module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Resolved
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Model

/-!
# Comparison of the prismatic and crystalline coefficient diagrams

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
Use the same crystalline coefficient in the chart comparison, the
factorial limit on opens, and the enriched direct image.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ModuleCat
attribute [local instance] CrystalSpace.smooth specialFibre_smooth HasDerivedCategory.standard
universe u
variable {B : CrystalSpace.{u}}
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "q" => Ideal.Quotient.mk B.prism.I
local notation "π" => chartProjection B.toBase

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Reduction is induced by a single map
of ordinary diagrams with invertible derived lifts. The construction uses
the given adic realization and Taylor identification. -/
theorem reduction_on_charts (hc : B.prism.IsICrystalline)
    {F : Bundle} (H : CoefficientSheaf F) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F)) :
    ∃ k : completedDiagram H ⋙ extendScalars q ≅ crystallineLimit Y.charts Y.crystal,
      ∀ i, IsIso (liftReduction (G := B.prism) (k.hom.app i)) := by
  obtain ⟨P, w, a, hw, ha⟩ := completed_model H e he
  exact completed_crystalline_iso hc H e P w a hw ha Y

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The entire derived coefficient
diagram specializes to the factorial crystalline diagram of the crystal
associated to the chosen special-fibre connection. On the crystalline
side, taking the factorial limit first computes derived limits over every
open. The chain comparison here is before taking the chart limit. -/
theorem derived_crystalline_diagram (hc : B.prism.IsICrystalline)
    {F : Bundle} (H : CoefficientSheaf F) :
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ (V : FactorialCharts B) (E : GlobalCris.Crystal Sp),
      V.Compatible ∧ V.chart.op.Initial ∧ Nonempty (GlobalCris.Association E M conn) ∧
      (∀ T : GlobalCris.TwistedDeRham conn, EnrichedCrystallineComparison T E) ∧
      (∃ (k : completedDiagram H ⋙ extendScalars q ≅ crystallineLimit V E)
        (d : completedDiagram H ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} B.ring) 0 ⋙
          derivedReduction B.prism ≅
            crystallineLimit V E ⋙ DerivedCategory.singleFunctor (ModuleCat.{u} (A₀)) 0),
        ∀ i, d.hom.app i = liftReduction (G := B.prism) (k.hom.app i)) ∧
      Nonempty (InjectiveResolution (factorialDiagram V E)) ∧
      Nonempty (InjectiveResolution (crystallineLimit V E)) ∧
      ∀ K : InjectiveResolution (crystallineLimit V E),
        (∀ J : InjectiveResolution (completedDiagram H),
          ChainComparison B.prism J.cochainComplex.asFunctor K.cochainComplex.asFunctor) ∧
        ∀ I : InjectiveResolution (factorialDiagram V E),
          Nonempty (limitCochains π K ⋙ DerivedCategory.Q ≅
            limitCochains (CategoryTheory.Prod.fst Pairs ℕ+ᵒᵈ ⋙ π) I ⋙ DerivedCategory.Q) := by
  intro M conn
  obtain ⟨D, e, he, Y, hi, ht⟩ := coefficient_enriched_crystalline_comparison B hc F
  obtain ⟨k, hk⟩ := reduction_on_charts hc H e he Y
  have := diagram_injectives ((Pairs) × ℕ+ᵒᵈ) (A₀)
  let I := InjectiveResolution.of (factorialDiagram Y.charts Y.crystal)
  refine ⟨Y.charts, Y.crystal, Y.compatible, hi, ⟨Y.assoc⟩, ht,
    ⟨k, lift_diagram B.prism k.hom hk⟩, ⟨I⟩, ⟨crystallineResolution Y I⟩, fun K => ?_⟩
  exact ⟨fun J => resolved_chainComparison J B.prism K k.hom hk, crystalline_derived_limits Y K⟩

end Masullo.ADIV.CoefficientReduction
