module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Derived
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Model

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Evaluation


/-!
Direct and successive restrictions of the coefficient sheaf on the small sites.
-/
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
local instance siteLevelFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

/-- The small-site change for arbitrary fibres. -/
@[expose] def levelChange : SiteChange (T n) (T (n+1)) :=
  ⟨b, 𝟙 Y, inferInstanceAs (IsOpenImmersion (𝟙 Y)), pAdicLevelStep_changeBase_condition P γ p.val (valid p γ n)
    (valid p γ (n+1)) (Nat.le_succ _) Y cf nilp⟩

local notation "U" => sitePull (levelChange p γ g n)
local notation "W" => scalars J r

/-- Comparison on the coefficients of any sheaf of modules on the original
site, natural before passing to resolutions. -/
@[expose] def coefficientChange (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) :
    (L (n+1)) ⋙ U ⟶ (L n) ⋙ W where
  app M := ObjectProperty.homMk (coefficientPresheaf p γ g n h he M)
  naturality _ _ f := Sheaf.hom_ext (NatTrans.ext (funext
    (coefficientPresheaf_natural p γ g n h he f)))

/-- After forgetting the action at the higher level, change of coefficients
is computed by evaluation at the comparison arrow. -/
theorem coefficientChange_eval (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) (M : ModuleSheaf B)
    (X : (CrystallineThickening (T n))ᵒᵖ) :
    (ab R).map (((coefficientChange p γ g n h he).app M).hom.app X) =
      ((toAbelianSheaf B).obj M).obj.map (stepComparison p γ g n X.unop).op :=
  coefficientAt_forget p γ g n M X ((j).op.obj X) (stepComparison p γ g n X.unop) h he


local notation "I" => resolution p γ g
local notation:max "J₀" k:arg => restrictedResolution p γ g k
local notation:max "Y₀" k:arg => Functor.obj (Functor.mapCochainComplexPlus (coefficients (T k)))
  (ObjectProperty.FullSubcategory.mk (CochainComplex.InjectiveResolution.cocomplex (J₀ k))
    (CochainComplex.InjectiveResolution.boundedBelow (J₀ k)))
local notation:max "mc" H:arg => Functor.mapCochainComplexPlus H
open Stacks.SheafOfModules (uliftUnit)

/-- On the restricted injective resolution, the inclusion of the lifted
crystal in degree zero is restriction of the same map on the full site. -/
theorem finiteResolution_zero :
    (J₀ n).ι.f 0 = (restrict p γ g n).map ((I).ι.f 0) := by
  let E := uliftUnit.{u+1} (structureSheaf B)
  let R₀ := restrict p γ g n
  change ((R₀.mapCochainComplexSingleFunctor 0).inv.app E).f 0 ≫ R₀.map ((I).ι.f 0) = _
  erw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change (𝟙 _ ≫ R₀.map (𝟙 E)) ≫ R₀.map ((I).ι.f 0) = _
  erw [R₀.map_id, Category.id_comp]

/-- Change of coefficients on the two restrictions of the chosen injective
resolution. -/
@[expose] def resolvedChange (h : Function.Surjective (sc (n+1)))
    (he : sc n = (r).comp (sc (n+1))) :
    (mc U).obj (Y₀ (n+1)) ⟶ (mc W).obj (Y₀ n) :=
  ObjectProperty.homMk
    (((coefficientChange p γ g n h he).mapHomologicalComplex _).app (I).cocomplex)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
