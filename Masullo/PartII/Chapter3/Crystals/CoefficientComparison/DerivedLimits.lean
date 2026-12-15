module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.OpenDiagrams
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Projection
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DerivedLimits.Tensor

/-!
# Derived scalar extension for coefficient sections on opens

ADIV v1, Corollary 4.1.5, p. 21, and Complete II.3.4.1.4, p. 184.
Take the adic and factorial precisions on the prismatic side first.
The quotient is perfect, so reduction passes through the derived limit
over charts and simplices. We then restore the factorial index of the
crystalline diagram, keeping all restriction maps on the base.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] CrystalSpace.smooth specialFibre_smooth HasDerivedCategory.standard
universe u

variable {B : CrystalSpace.{u}}
local notation "Pairs" => DiagonalChart B.toBase × SimplexCategory
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "Sp" => specialFibreSituation B
local notation "π" => chartProjection B.toBase
local notation "πf" => CategoryTheory.Prod.fst Pairs ℕ+ᵒᵈ ⋙ π

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The comparison on completed chart
modules induces an isomorphism of derived-valued presheaves. Both sides
use the projection from the same category of charts and simplices. -/
theorem completed_crystalline_limits (hc : B.prism.IsICrystalline)
    {F : Bundle} (H : CoefficientSheaf F) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F))
    (J : InjectiveResolution (completedDiagram H))
    (K : InjectiveResolution (crystallineLimit Y.charts Y.crystal)) :
    Nonempty (limitCochains π J ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅
      limitCochains π K ⋙ DerivedCategory.Q) := by
  obtain ⟨k, hk⟩ := reduction_on_charts hc H e he Y
  exact derivedReduction_limits π (quotient_perfect B.normalization.principal) k.hom hk J K

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Compare the source of
`criterion_iff_completed` with the derived limit of the individual
crystalline evaluations, including every factorial precision. -/
theorem completed_factorial_limits (hc : B.prism.IsICrystalline)
    {F : Bundle} (H : CoefficientSheaf F) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F))
    (J : InjectiveResolution (completedDiagram H))
    (I : InjectiveResolution (factorialDiagram Y.charts Y.crystal)) :
    Nonempty (limitCochains π J ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅
      limitCochains (πf) I ⋙ DerivedCategory.Q) := by
  let K := crystallineResolution Y I
  obtain ⟨v⟩ := completed_crystalline_limits hc H e he Y J K
  obtain ⟨w⟩ := crystalline_derived_limits Y K I
  exact ⟨v ≪≫ w⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Start with the original prismatic
sections for any resolution of the given coefficient sheaf. The comparison
is simultaneous over all opens of X. -/
theorem coefficient_factorial_limits (hc : B.prism.IsICrystalline)
    {F : Bundle} (H : CoefficientSheaf F) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F))
    (R : InjectiveResolution H.sheaf)
    (I : InjectiveResolution (factorialDiagram Y.charts Y.crystal)) :
    Nonempty (coefficientCochains H R ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅
      limitCochains (πf) I ⋙ DerivedCategory.Q) := by
  obtain ⟨v⟩ := completed_factorial_limits hc H e he Y
    (completedResolution H (finiteResolution H R)) I
  exact ⟨Functor.isoWhiskerRight (completedCochainsIso H R)
    (DerivedCategory.Q ⋙ derivedReduction B.prism) ≪≫ v⟩

section
open scoped AlgebraicGeometry

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The remaining comparison in the
criterion is entirely over the residue ring. The coefficient action on
monomials and the resolution of the forms are the ones in
`criterion_iff_completed`. -/
@[expose] def FactorialCriterion (hc : B.prism.IsICrystalline) (F : Bundle)
    {W : FactorialCharts B} {E : GlobalCris.Crystal Sp}
    (I : InjectiveResolution (factorialDiagram W E)) : Prop :=
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ T : GlobalCris.TwistedDeRham conn,
    let f := B.toBase
    let U := baseModulePresheaf f
    letI := baseModulePresheaf_preservesZero f
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      (∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : B.ring ⧸ B.prism.I),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m)) ∧
      ∃ (L : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ) (q : Ω ⟶ L),
        QuasiIso q ∧ (∀ n, Injective (L.X n)) ∧
        let D := ((U.mapHomologicalComplex _).obj (L.extend ComplexShape.embeddingUpNat)).asFunctor
        Nonempty (limitCochains (πf) I ⋙ DerivedCategory.Q ≅ D ⋙ DerivedCategory.Q)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Replace the reduced prismatic
sections by the factorial diagram of the crystal from the specified
Taylor identification. The equivalence leaves every de Rham witness fixed. -/
theorem criterion_iff_factorial (hc : B.prism.IsICrystalline)
    (F : Bundle) {D : AdicCharts B}
    (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle)
    (he : IsAdicRealization D e.functor)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (Y : TaylorIdentification D M conn ((e.inverse ⋙ firstLevel D).obj F))
    (I : InjectiveResolution (factorialDiagram Y.charts Y.crystal)) :
    Criterion B hc F ↔ FactorialCriterion hc F I := by
  let H := CoefficientSheaf.ofBundle F
  have := diagram_injectives (Pairs) B.ring
  let J := InjectiveResolution.of (completedDiagram H)
  obtain ⟨v⟩ := completed_factorial_limits hc H e he Y J I
  rw [criterion_iff_completed B hc F H J]
  constructor
  · rintro ⟨T, Ω, ψ, hψ, L, q, hq, hL, h⟩
    obtain ⟨w⟩ := (chainComparison_iff B.prism _ _).mp h
    exact ⟨T, Ω, ψ, hψ, L, q, hq, hL, ⟨v.symm ≪≫ w⟩⟩
  · rintro ⟨T, Ω, ψ, hψ, L, q, hq, hL, ⟨w⟩⟩
    exact ⟨T, Ω, ψ, hψ, L, q, hq, hL, (chainComparison_iff B.prism _ _).mpr ⟨v ≪≫ w⟩⟩

end

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For the chosen special-fibre
connection one crystal and one family of charts work for every realization
of the prismatic sheaf. On each open their factorial diagram gives the
derived reduction both of the completed chart limits and of the original
site sections. The same crystal occurs in the enriched GB comparison. -/
theorem derived_crystalline_limits (hc : B.prism.IsICrystalline) (F : Bundle) :
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ (V : FactorialCharts B) (E : GlobalCris.Crystal Sp),
      V.Compatible ∧ V.chart.op.Initial ∧ Nonempty (GlobalCris.Association E M conn) ∧
      (∀ T : GlobalCris.TwistedDeRham conn, EnrichedCrystallineComparison T E) ∧
      Nonempty (InjectiveResolution (factorialDiagram V E)) ∧
      ∀ I : InjectiveResolution (factorialDiagram V E),
        (Criterion B hc F ↔ FactorialCriterion hc F I) ∧
        ∀ H : CoefficientSheaf F,
          (∀ J : InjectiveResolution (completedDiagram H),
            Nonempty (limitCochains π J ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅
              limitCochains (πf) I ⋙ DerivedCategory.Q)) ∧
          ∀ R : InjectiveResolution H.sheaf,
            Nonempty (coefficientCochains H R ⋙ DerivedCategory.Q ⋙ derivedReduction B.prism ≅
              limitCochains (πf) I ⋙ DerivedCategory.Q) := by
  intro M conn
  obtain ⟨D, e, he, Y, hi, ht⟩ := coefficient_enriched_crystalline_comparison B hc F
  have := diagram_injectives ((Pairs) × ℕ+ᵒᵈ) (B.ring ⧸ B.prism.I)
  exact ⟨Y.charts, Y.crystal, Y.compatible, hi, ⟨Y.assoc⟩, ht,
    ⟨InjectiveResolution.of (factorialDiagram Y.charts Y.crystal)⟩, fun I =>
      ⟨criterion_iff_factorial hc F e he Y I, fun H =>
        ⟨fun J => completed_factorial_limits hc H e he Y J I,
          fun R => coefficient_factorial_limits hc H e he Y R I⟩⟩⟩

end Masullo.ADIV.CoefficientReduction
