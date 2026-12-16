module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Lift
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Charts

/-!
ADIV 5.3.1, pp. 30–31. Complete II.3.8.2.1, pp. 207–208.

Both terms of the finite comparison are computed by the derived limit on
the same affine chart category, with coefficients in the same universe.
The source calculation uses ordinary relative forms of the sections on
the lift. The target calculation uses the ambient linear PD complex of
the structure crystal, evaluated on exactly the same inverse-image opens.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "R" m:arg => S ⧸ Iₚ ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

open Crystalline.GlobalCrystallineSituation.SmallSite
local instance finiteFact : Fact p.val.Prime := ⟨p.property⟩
variable [Smooth f] (n : ℕ)

local notation:max "q" m:arg => RingHom.comp (red m) ρ
local notation:max "l" m:arg => Spec.map (CommRingCat.ofHom (q m))
local notation:max "g" m:arg => pullback.fst f (l m)
local notation:max "h" m:arg => pullback.snd f (l m)
local notation:max "r" m:arg => chartOpens f (g m)

local notation "m" => n + 1
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "X₀" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N
local notation "Z" => canonicalLifting p f N n
local notation "T" => Situation07MW.crystallineThickening Z
local notation "e" => Iso.commRingCatIsoToRingEquiv (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R m))))

/-- Ordinary relative de Rham complex on the affine chart opens of
the canonical lifting, with values in the site's module universe. -/
@[expose] public def sourceCharts :
    CochainComplex.Plus (DiagonalChart f ⥤ ModuleCat.{u+1} (R m)) :=
  largeDiagram (assemble (liftForms p f m))

/-- Paper: ADIV 5.3.1, p. 30. The PD sections are the derived limit
of the ordinary relative forms on actual lift opens. -/
public def sourceChartIso (K : InjectiveResolution (PD m)) :
    pdLevel p f N n K ≅ chartLimit (sourceCharts p f n) :=
  (ModuleCat.uliftFunctor.{u+1,u} _).mapDerivedCategory.mapIso (pdLiftIso p f N K) ≪≫
    largeSectionsIso (assemble (liftForms p f m))

/-- Linear ambient de Rham complex of the structure crystal on the
same affine opens, with the Γ-Spec action used by the finite tower. -/
@[expose] public def targetCharts :
    CochainComplex.Plus (DiagonalChart f ⥤ ModuleCat.{u+1} (R m)) :=
  letI := crystallineBaseAlgebra p N
  ambientDiagram T (r m) e

/-- The base-linear de Rham target of the canonical crystalline comparison
is computed on affine opens, with no choice of resolutions on the charts. -/
public def deRhamChartIso :
    letI := crystallineBaseAlgebra p N
    Linear.quotientDeRham p γ ρ f n ≅ chartLimit (targetCharts p f N n) := by
  let := crystallineBaseAlgebra p N
  refine (ModuleCat.restrictScalars.{u+1} (RingEquiv.toRingHom e)).mapDerivedCategory.mapIso
    (DerivedCategory.Plus.ι.mapIso (transportIso Z)) ≪≫ ?_
  exact ambientChartIso T (r m) e (chartOpens_filtered f N (g m))
    (chartOpen_affine f (q m))

/-- Paper: ADIV 5.3.1, p. 30. The finite crystalline target on the
ordinary fibre is the derived limit of the linear PD forms on lift opens. -/
public def targetChartIso :
    letI := crystallineBaseAlgebra p N
    quotientLevel p γ X₀ n ≅ chartLimit (targetCharts p f N n) :=
  letI := crystallineBaseAlgebra p N
  Linear.canonicalQuotientIso p f N n ≪≫ deRhamChartIso p f N n

/-- The ordinary relative forms and the linear tensor complex agree as
complexes of diagrams on the actual lifting. -/
public def chartIso : sourceCharts p f n ≅ targetCharts p f N n := by
  let := crystallineBaseAlgebra p N
  have := (Z).isAffine
  let D := r m ⋙ ringsOn (h m)
  have ha := chartOpen_affine f (q m)
  let i : liftForms p f m ≅ r m ⋙ openPDForms T e :=
    openComparison e Z (r m) ha D
      (fun c => RingEquiv.refl (D.obj c)) (fun _ _ => rfl) (fun _ _ => rfl)
  exact largeAssembleIso i ≪≫ affineDiagramIso T (r m) e ha

/-- Paper: ADIV 5.3.1, pp. 30–31. Complete II.3.8.2.1, pp. 207–208.
Comparison of the finite PD calculation with the de Rham target of
the canonical smooth lifting, linear over the quotient at precision n+1. -/
@[expose] public def pdDeRhamIso (K : InjectiveResolution (PD m)) :
    letI := crystallineBaseAlgebra p N
    pdLevel p f N n K ≅ Linear.quotientDeRham p γ ρ f n :=
  letI := crystallineBaseAlgebra p N
  sourceChartIso p f N n K ≪≫ chartLimitIso (chartIso p f N n) ≪≫ (deRhamChartIso p f N n).symm

/-- Paper: ADIV 5.3.1, pp. 30–31. Complete II.3.8.2.1, pp. 207–208.
The fixed-level isomorphism for `crystalline_comparison_of_pdLevels`,
with arbitrary resolution of the finite PD diagram. -/
@[expose] public def finiteComparison (K : InjectiveResolution (PD m)) :
    letI := crystallineBaseAlgebra p N
    pdLevel p f N n K ≅ quotientLevel p γ X₀ n :=
  letI := crystallineBaseAlgebra p N
  pdDeRhamIso p f N n K ≪≫ (Linear.canonicalQuotientIso p f N n).symm

/-- The finite comparison followed by the canonical crystalline comparison
is precisely the comparison with the lift's de Rham calculation. -/
public theorem finiteComparison_canonical (K : InjectiveResolution (PD m)) :
    letI := crystallineBaseAlgebra p N
    (finiteComparison p f N n K).hom ≫ (Linear.canonicalQuotientIso p f N n).hom =
      (pdDeRhamIso p f N n K).hom :=
  letI := crystallineBaseAlgebra p N
  by
    simp only [finiteComparison, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
