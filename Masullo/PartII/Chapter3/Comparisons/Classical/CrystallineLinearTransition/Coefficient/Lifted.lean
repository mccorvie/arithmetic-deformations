module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinear.Derived

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower.Sections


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
local instance liftedFactPrime : Fact p.val.Prime := ⟨p.property⟩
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
open Stacks.SheafOfModules (uliftUnit)

private theorem unit_map {S : GlobalCrystallineSituation.{u}} {X Y : CrystallineThickening S}
    (k : X ⟶ Y) :
    ((toAbelianSheaf S).obj (uliftUnit.{u+1} (structureSheaf S))).obj.map k.op =
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}).map
        k.hom.targetHom.hom.appTop := by
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)

private theorem unit_id (X : DividedPowerScheme.{u}) :
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}).map
      (DividedPowerScheme.Hom.hom (𝟙 X)).appTop = 𝟙 _ :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)

/-- On the structure crystal the comparison of the two inclusions is
the identity, since the target scheme is unchanged. -/
theorem comparison_unit (X : CrystallineThickening (T n)) :
    ((toAbelianSheaf B).obj (uliftUnit.{u+1} (structureSheaf B))).obj.map ((stepComparison p γ g n) X).op =
      𝟙 ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat ⋙
        AddCommGrpCat.uliftFunctor.{u+1,u}).obj (Γ(X.obj.thickening.target.scheme, ⊤))) := by
  erw [unit_map, stepComparison_target]
  exact unit_id _

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
