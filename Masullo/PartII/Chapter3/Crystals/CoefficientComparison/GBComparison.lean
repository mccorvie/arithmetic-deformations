module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Sections
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Forms
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.OpenDiagrams

/-! # The crystalline target in the completed criterion

ADIV v1, Corollary 4.1.5, p. 21. Complete II.3.4.1.4, p. 184.
We work on the Zariski site of the ADIV statement. Both sides use one
global resolution, including all the restriction maps on the opens.
-/

noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GlobalCris
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard CrystalSpace.smooth specialFibre_smooth
  GlobalCris.hasModuleSheafify GlobalCris.hasZariskiModuleSheafify
  GlobalCris.enoughModuleInjectives GlobalCris.enoughZariskiModuleInjectives
  GlobalCris.inverseImage_leftAdjoint ModuleCat.hasLimitsOfSize
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts openLimits_additive lift_additive
universe u
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "σ" => Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of (A₀)))
local notation "upZ" => ComplexShape.up ℤ
local notation "upN" => ComplexShape.up ℕ
local notation "JX" => Opens.grothendieckTopology B.scheme.carrier

open HomologicalComplex
attribute [local instance] toGB_zero baseModulePresheaf_preservesZero baseSheafify
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "π" => chartProjection B.toBase

private theorem localize {C : Type u} [SmallCategory C] {A : Type u} [CommRing A]
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℤ}
    (f : K ⟶ L) (hf : QuasiIso f) : Nonempty (L.asFunctor ⋙ DerivedCategory.Q ≅
      K.asFunctor ⋙ DerivedCategory.Q) := by
  let m := Functor.whiskerRight (complexOfFunctorsToFunctorToComplex.map f) DerivedCategory.Q
  have : IsIso m := by
    apply (NatTrans.isIso_iff_isIso_app m).mpr
    intro i
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_iff_evaluation f).mp hf i)
  exact ⟨(asIso m).symm⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Comparison with any injective
resolution of the specified forms descends to a single quasi-isomorphism
of small base-module presheaves. -/
public theorem factorial_forms
    (V : FactorialCharts B) (hv : V.Compatible)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (T : GlobalCris.TwistedDeRham conn)
    {E : GlobalCris.Crystal Sp} {D : TensorTower (selfEmbedding (Sp))}
    (L : LinearRealization D E)
    {Ω K : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) ℕ}
    (q : Ω ⟶ K) [QuasiIso q] [∀ n, Injective (K.X n)]
    (ha : GlobalCris.Association E M conn)
    (hc : IsLinearDeRham T (((toGB B).mapHomologicalComplex _).obj Ω))
    (I : InjectiveResolution (factorialDiagram V E)) :
    ∃ g : ((baseModulePresheaf B.toBase).mapHomologicalComplex upZ).obj
        (K.extend ComplexShape.embeddingUpNat) ⟶
      ((openLimits (factorialProjection B) (A₀)).mapHomologicalComplex upZ).obj I.cochainComplex,
        QuasiIso g := by
  apply descendLift σ
  obtain ⟨a,hα⟩ := resolvedForms T L q ha hc
  obtain ⟨b,hb⟩ := factorial_sections V hv L (injectiveResolution L.sheaf) I
  exact ⟨a ≫ b, (quasiIso_iff_comp_left a b).mpr hb⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Use the same Ω and the same monomial
action as the enriched comparison. The assertion holds for every choice
of resolution of Ω and of the factorial diagram. -/
public theorem target_of_enriched
    (V : FactorialCharts B) (hv : V.Compatible)
    {M : (Sp).X.Modules} {conn : GlobalCris.ZariskiConnection (H := Sp) M}
    (T : GlobalCris.TwistedDeRham conn) {E : GlobalCris.Crystal Sp}
    (ha : GlobalCris.Association E M conn)
    (ht : EnrichedCrystallineComparison T E) :
    let f := B.toBase
    let U := baseModulePresheaf f
    let V' := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V'.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V'.mapHomologicalComplex _).obj Ω ≅ T.complex),
      (∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : A₀),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m)) ∧
      ∀ (L : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ) (q : Ω ⟶ L),
        QuasiIso q → (∀ n, Injective (L.X n)) →
        ∀ I : InjectiveResolution (factorialDiagram V E),
          let D := ((U.mapHomologicalComplex _).obj (L.extend ComplexShape.embeddingUpNat)).asFunctor
          Nonempty (limitCochains (factorialProjection B) I ⋙ DerivedCategory.Q ≅
            D ⋙ DerivedCategory.Q) := by
  obtain ⟨D,L,Ω,ψ,hψ,hc,_⟩ := ht.2
  refine ⟨Ω,ψ,hψ,?_⟩
  intro K q hq hi I
  obtain ⟨g,hg⟩ := factorial_forms V hv T L q ha hc I
  exact localize g hg

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The actual reduction on the chart
diagram and the comparison of the openwise target refer to the same
crystal and the same global resolution of the completed crystalline
diagram. This uses the explicit self-embedding comparison of GB Sec6. -/
public theorem completed_target
    (hc : B.prism.IsICrystalline) {F : Bundle} (H : CoefficientSheaf F) :
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ (Y : FactorialCharts B) (E : GlobalCris.Crystal Sp)
      (K : InjectiveResolution (crystallineLimit Y E)),
    Y.Compatible ∧ Nonempty (GlobalCris.Association E M conn) ∧
    (∀ J : InjectiveResolution (completedDiagram H),
      ChainComparison B.prism J.cochainComplex.asFunctor K.cochainComplex.asFunctor) ∧
    ∀ T : GlobalCris.TwistedDeRham conn,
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
        Nonempty (limitCochains π K ⋙ DerivedCategory.Q ≅ D ⋙ DerivedCategory.Q) := by
  obtain ⟨Y,E,hy,_,ha,ht,_,⟨I⟩,⟨K⟩,hk⟩ := derived_crystalline_diagram hc H
  refine ⟨Y,E,K,hy,ha,(hk K).1,?_⟩
  intro T
  obtain ⟨Ω,ψ,hψ,ho⟩ := target_of_enriched Y hy T ha.some (ht T)
  have : EnoughInjectives (_root_.SheafOfModules.{u} (deRhamBaseRing B.toBase)) :=
    IsGrothendieckAbelian.enoughInjectives
  obtain ⟨L,hl,q,hq⟩ := resolveNonnegative Ω
  obtain ⟨a⟩ := (hk K).2 I
  obtain ⟨b⟩ := ho L q hq hl I
  exact ⟨Ω,ψ,hψ,L,q,hq,hl,⟨a ≪≫ b⟩⟩

/-- Interface to the source comparison. The remaining input transports
derived reduction through the chart limits. No comparison with forms is
required of that input. -/
public theorem criterion_of_limit_reduction
    (hc : B.prism.IsICrystalline) {F : Bundle} (H : CoefficientSheaf F)
    (J : InjectiveResolution (completedDiagram H))
    (source : ∀ (Y : FactorialCharts B) (E : GlobalCris.Crystal Sp)
      (K : InjectiveResolution (crystallineLimit Y E)),
      ChainComparison B.prism J.cochainComplex.asFunctor K.cochainComplex.asFunctor →
      ChainComparison B.prism (limitCochains π J) (limitCochains π K)) :
    Criterion B hc F := by
  obtain ⟨Y,E,K,_,_,hk,t⟩ := completed_target hc H
  have h := (specialFibre_connection B hc F).choose_spec.choose_spec
  obtain ⟨T⟩ := GlobalCris.twistedDeRham_exists _ h.1 _ h.2.1
  obtain ⟨Ω,ψ,hψ,L,q,hq,hl,⟨b⟩⟩ := t T
  obtain ⟨a⟩ := (chainComparison_iff _ _ _).mp (source Y E K (hk J))
  apply (criterion_iff_completed B hc F H J).mpr
  exact ⟨T,Ω,ψ,hψ,L,q,hq,hl,(chainComparison_iff _ _ _).mpr ⟨a ≪≫ b⟩⟩

end Masullo.ADIV.CoefficientReduction
