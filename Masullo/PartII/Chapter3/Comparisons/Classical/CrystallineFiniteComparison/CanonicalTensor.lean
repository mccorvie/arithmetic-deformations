module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothTensor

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
local instance tensorStepFact : Fact p.val.Prime := ⟨p.property⟩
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
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

local notation "σ" => Linear.Transition.step p γ ρ f n
local notation "O'" => SheafOfModules.unit (structureSheaf (finiteSite p γ X₀ (n+1)))
local notation:max "aff" j:arg => chartOpen_affine f (q j) C

/-- On each PD quotient cochain the comparison with the tensor model carries
reduction to geometric restriction followed by the actual morphism of sheaves. -/
theorem canonicalTensor_pull {d : ℕ} (x : ((chartPD p f N (m+1)).obj C).X d) :
    letI := crystallineBaseAlgebra p N
    (sheafMap σ d).hom.app (op ((T).restrictOpen (U m)))
      (((Model.forms O' d).obj.map
        (smoothArrow p γ ρ f n (U m) (U (m+1)) (liftMap_chart p f ι C)).op)
        ((smoothTensor p γ ρ f (n+1) (U (m+1)) (aff (m+1)) d).hom
          (ULift.up (((pdOpenComparison p f N (n+1)).app C).f d x)))) =
    (smoothTensor p γ ρ f n (U m) (aff m) d).hom
      (ULift.up (((pdOpenComparison p f N n).app C).f d (((chartPDStep p N ι f).app C).f d x))) := by
  let := crystallineBaseAlgebra p N
  let y := ((pdOpenComparison p f N (n+1)).app C).f d x
  refine (smoothTensor_pull p γ ρ f n (U m) (U (m+1)) (aff m) (aff (m+1))
    (liftMap_chart p f ι C) d y).trans ?_
  refine congrArg (smoothTensor p γ ρ f n (U m) (aff m) d).hom ?_
  refine congrArg ULift.up ?_
  refine (liftOpenStep_pullback p f N n C y).symm.trans ?_
  exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (NatTrans.congr_app (pdOpenComparison_step p f N n) C) d) x).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
