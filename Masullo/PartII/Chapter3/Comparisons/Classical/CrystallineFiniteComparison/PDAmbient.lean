module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.PDLarge
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothSemilinear

/-! The map on PD forms for an open of a smooth scheme at two adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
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
local instance ambientPDStepFact : Fact p.val.Prime := ⟨p.property⟩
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
open Crystalline.GlobalCrystallineSituation

local notation "siteN" => finiteSite p γ X₀ n

variable (C : DiagonalChart f)
local notation:max "U" j:arg => Opposite.unop (Functor.obj (r j) C)


local notation "ι" => Nat.le_succ m
local notation "rs" => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (Ideal.Quotient.factorPow Iₚ ι)) (ComplexShape.up ℕ)
local notation "T'" => Situation07MW.crystallineThickening (canonicalLifting p f N (n+1))
local notation "e'" => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R (m+1)))))

open Opposite
local notation "q₀" => Ideal.Quotient.factorPow Iₚ ι
local notation "W" => Functor.obj (Functor.whiskeringRight (DiagonalChart f) _ _)
  (ModuleCat.restrictScalars q₀)
/-- The ambient comparison at the canonical smooth lift, over the finite quotient. -/
@[expose] def canonicalModelChartIso :
    largeDiagram (assemble (r m ⋙ openPDForms T e)) ≅ modelAmbientDiagram T (r m) e :=
  letI := crystallineBaseAlgebra p N
  smoothModelChartIso p γ ρ f n (r m) (chartOpen_affine f (q m))

/-- The semilinear map induced by actual reduction of the ambient complexes. -/
@[expose] def canonicalModelStep :
    modelAmbientDiagram T' (r (m+1)) e' ⟶
      (W).mapCochainComplexPlus.obj (modelAmbientDiagram T (r m) e) :=
  letI := crystallineBaseAlgebra p N
  smoothModelDiagramStep p γ ρ f n (r m) (r (m+1)) (liftMap_chart p f ι)

/-- The geometric square for the canonical lift in every integer degree. -/
theorem canonicalModelChartIso_step :
    (canonicalModelChartIso p f N (n+1)).hom ≫ canonicalModelStep p f N n =
      largeStep q₀ (assembleStep q₀ (liftOpenStep p f N n)) ≫
        (W).mapCochainComplexPlus.map (canonicalModelChartIso p f N n).hom := by
  let := crystallineBaseAlgebra p N
  exact smoothModelDiagramStep_square p γ ρ f n (r m) (r (m+1))
    (liftMap_chart p f ι) (chartOpen_affine f (q m)) (chartOpen_affine f (q (m+1)))
    (liftOpenStep p f N n) (fun _ c x => liftOpenStep_pullback p f N n c x)

/-- Actual comparison of the PD quotient cochains with the ambient
diagram used in reduction, in the larger module universe. -/
@[expose] def pdAmbientComparison :
    largeDiagram (simplexComplex.obj (PD m)) ⟶ modelAmbientDiagram T (r m) e :=
  pdLargeComparison p f N n ≫ (canonicalModelChartIso p f N n).hom

/-- The comparison against the ambient diagram is a quasi-isomorphism. -/
theorem pdAmbientComparison_quasiIso : QuasiIso (pdAmbientComparison p f N n).hom := by
  have hi : IsIso (canonicalModelChartIso p f N n).hom.hom :=
    (ObjectProperty.ι _).map_isIso (canonicalModelChartIso p f N n).hom
  exact (quasiIso_iff_comp_right _ (canonicalModelChartIso p f N n).hom.hom).mpr
    (pdLargeComparison_quasiIso p f N n)

private theorem joinSquares {C D : Type*} [Category* C] [Category* D] (F : D ⥤ C)
    {X Y Dst : C} {X' Y' Dst' : D}
    (a : X ⟶ F.obj X') (b : Y ⟶ F.obj Y') (c : Dst ⟶ F.obj Dst')
    (i : X ⟶ Y) (j : Y ⟶ Dst) (i' : X' ⟶ Y') (j' : Y' ⟶ Dst')
    (hi : a ≫ F.map i' = i ≫ b) (hj : j ≫ c = b ≫ F.map j') :
    a ≫ F.map (i' ≫ j') = (i ≫ j) ≫ c := by
  rw [Functor.map_comp, ← Category.assoc, hi, Category.assoc, Category.assoc, hj]

/-- The actual PD quotient transition and the actual ambient transition
are intertwined as maps of integer-indexed complexes of chart diagrams. -/
theorem pdAmbientComparison_step :
    largeStep q₀ (simplexStep q₀ (pdReduction p f N ι)) ≫
        (W).mapCochainComplexPlus.map (pdAmbientComparison p f N n) =
      pdAmbientComparison p f N (n+1) ≫ canonicalModelStep p f N n := by
  exact joinSquares (W).mapCochainComplexPlus
    (largeStep q₀ (simplexStep q₀ (pdReduction p f N ι)))
    (largeStep q₀ (assembleStep q₀ (liftOpenStep p f N n))) (canonicalModelStep p f N n)
    (pdLargeComparison p f N (n+1)) (canonicalModelChartIso p f N (n+1)).hom
    (pdLargeComparison p f N n) (canonicalModelChartIso p f N n).hom
    (pdLargeComparison_step p f N n) (canonicalModelChartIso_step p f N n)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
