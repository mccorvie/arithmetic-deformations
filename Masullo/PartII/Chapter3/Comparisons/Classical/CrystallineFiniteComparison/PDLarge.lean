module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenComputed
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.LargeSquare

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
local instance largePDStepFact : Fact p.val.Prime := ⟨p.property⟩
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

/-- The comparison on integer-indexed diagrams at the larger module universe. -/
@[expose] def pdLargeComparison :
    largeDiagram (simplexComplex.obj (PD m)) ⟶
      largeDiagram (assemble (r m ⋙ openPDForms T e)) :=
  largeMap (assembleMap (D := PD m) (pdOpenComparison p f N n))

/-- This actual large comparison is a quasi-isomorphism of complexes of diagrams. -/
theorem pdLargeComparison_quasiIso : QuasiIso (pdLargeComparison p f N n).hom :=
  largeMap_quasiIso _ (assembleMap_quasiIso (D := PD m) (pdOpenComparison p f N n)
    (pdOpenComparison_quasiIso p f N n))

/-- The semilinear comparison commutes with reduction on the integer-indexed
complexes in the universe used for the ambient sections. -/
theorem pdLargeComparison_step :
    largeStep q₀ (simplexStep q₀ (pdReduction p f N ι)) ≫
        (W).mapCochainComplexPlus.map (pdLargeComparison p f N n) =
      pdLargeComparison p f N (n+1) ≫ largeStep q₀ (assembleStep q₀ (liftOpenStep p f N n)) :=
  largeStep_commute q₀ _ _ _ _ (pdOpenComparison_assembled p f N n)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
