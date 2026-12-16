module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Lifted
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.SingleCompatibility
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficients

/-! The transition on injections of the structure crystal. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open DerivedCategory
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  instHasSheafifyOpensSpaceAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance compatiblePrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D] (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "cf" => (g ≫ Iso.inv (DividedPowerScheme.specClosedFiberIso (DividedPowerRing.of D P γ)))
local notation "nilp" => fibre_nilpotent p g (Ideal.mem_span_singleton_self _)

local notation "B" => site p γ g
local notation "T" n => finiteSite p γ g n

local notation "ι" n => inclusion p γ g n


variable (n : ℕ)

local notation "b" => pAdicLevelTransitionScheme P γ p.val (valid p γ n) (valid p γ (n+1)) (Nat.le_succ _)
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))
local notation "R" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S (T (n+1)))))))) (op ⊤))
local notation "J" => smallTopology (T n)
local notation "j" => stepInclusion p γ g n
local notation:max "sc" k:arg => finiteScalars p γ g k
local notation:max "L" k:arg => restrict p γ g k ⋙ coefficients (T k)

local notation "σ" => levelChange p γ g n
local notation "U" => sitePull σ
local notation "W" => scalars J r
local notation "I" => resolution p γ g
local notation:max "J₀" k:arg => restrictedResolution p γ g k
local notation:max "mc" H:arg => Functor.mapCochainComplexPlus H
local notation:max "O" k:arg => SheafOfModules.unit (structureSheaf (T k))
local notation:max "i" k:arg => singleResolvedChain (T k) (O k) (J₀ k)
local notation:max "e" k:arg => singleExtension (O k)
open Stacks.SheafOfModules (uliftUnit)

/-- Pullback of the lifted unit is the original unit, on the nose on
the underlying abelian sheaves. -/
theorem coefficientChange_unit (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) :
    (underlying R J).map ((coefficientChange p γ g n h he).app
      (uliftUnit.{u+1} (structureSheaf B))) = 𝟙 (abelianSheaf (O n)) := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun X => ?_))
  exact (coefficientChange_eval p γ g n h he _ X).trans (comparison_unit p γ g n X.unop)


/-- Naturality in degree zero on the common injective resolution. -/
theorem resolvedChange_zero (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) :
    (U).map ((coefficients (T (n+1))).map ((J₀ (n+1)).ι.f 0)) ≫
      (resolvedChange p γ g n h he).hom.f 0 =
      (coefficientChange p γ g n h he).app (uliftUnit.{u+1} (structureSheaf B)) ≫
        (W).map ((coefficients (T n)).map ((J₀ n).ι.f 0)) := by
  rw [finiteResolution_zero p γ g n, finiteResolution_zero p γ g (n+1)]
  exact (coefficientChange p γ g n h he).naturality ((I).ι.f 0)

/-- The semilinear change of the restricted resolution intertwines its two
maps from the linear single complexes. -/
theorem resolvedChange_comm (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) (ht : ActionCompatible (T (n+1)))
    (hs : ActionCompatible (T n))
    (φ : (mc U).obj (single (O (n+1))) ⟶ (mc W).obj (single (O n)))
    (hφ : RestrictsCoefficients σ ht hs φ) :
    (mc U).map (i (n+1)) ≫ resolvedChange p γ g n h he = φ ≫ (mc W).map (i n) := by
  exact unit_resolution_square σ (J₀ (n+1)) (J₀ n) ht hs φ hφ
    ((coefficientChange p γ g n h he).app (uliftUnit.{u+1} (structureSheaf B)))
    (coefficientChange_unit p γ g n h he) (resolvedChange p γ g n h he)
    (resolvedChange_zero p γ g n h he)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
