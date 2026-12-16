module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Adjacent
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Finite
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Injective

/-!
Naturality of the finite comparison from semilinearity on the restricted
injective resolutions and the action of the transition on the lifted units.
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

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance reductionFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "spec" k:arg => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation:max "stage" k:arg => overBase (red k) (spec k)
local notation "b" => baseStep p γ ρ f n
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))
local notation "η" => baseStep_scalars p γ ρ f n
local notation "mv" => overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η
local notation:max "O" k:arg => SheafOfModules.unit (structureSheaf (T k))
local notation:max "J" k:arg => restrictedResolution p γ fibre k
local notation:max "U" k:arg => baseModuleGlobalSections (T k)
local notation:max "F" k:arg => Functor.rightDerivedFunctorPlus (crystallineΓ (T k))
local notation:max "src" k:arg => sourceIso (T k) (O k)
local notation:max "d" k:arg => Functor.mapIso (F k) (singleResolved (T k) (O k) (J k))
local notation:max "w" k:arg => familiesUnit (T k) (O k) (J k)
local notation:max "on" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation:max "K" k:arg => Functor.obj (on (U k))
  (CochainComplex.InjectiveResolution.cocomplex (J k))
local notation:max "s" k:arg => finiteScalars p γ fibre k
local notation:max "rs" c:arg => ModuleCat.restrictScalars c
local notation "l" => DerivedCategory.Q
local notation:max "Z" k:arg => resolvedSections p γ fibre k
local notation "he" => finiteScalars_step p γ ρ f n
local notation "m" => resolutionStep p γ ρ f n
local notation "I" => resolution p γ fibre
local notation "H" => restrictions p γ fibre (CochainComplex.InjectiveResolution.cocomplex I)
  (CochainComplex.InjectiveResolution.injective I)
local notation "σ" => step p γ ρ f n
local notation:max "act" k:arg => actionCompatible (T k)
local notation "φ" => siteMap σ (stepCoefficients p γ ρ f n (act (n+1)) (act n))

/-- The linear step, after forgetting scalars, has the defining evaluation
of the actual transition on compatible families. -/
theorem step_restriction :
    (on (rs (s (n+1)))).map m ≫
      (NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsComp' (s (n+1)) r (s n) he)
        (ComplexShape.up ℤ)).inv.app (K n) = (H).step n := by
  refine HomologicalComplex.Hom.ext (funext fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun V => ?_)))
  exact (resolutionStep_evaluate p γ ρ f n i x V.unop).trans
    (step_evaluate p γ fibre (I).cocomplex (I).injective n i x V.unop).symm

/-- Descend the linear square and compare with the tower transition. -/
theorem coefficientSquare_of_resolved
    (i : Z (n+1) ⟶ (rs r).mapDerivedCategoryPlus.obj (Z n))
    (hi : φ ≫ (rs r).mapDerivedCategoryPlus.map (d n).hom = (d (n+1)).hom ≫ i)
    (eq : w (n+1) ≫ Plus.ι.map i =
      (l).map m ≫ (rs r).mapDerivedCategoryFactors.inv.app (K n) ≫
        (rs r).mapDerivedCategory.map (w n)) :
    CoefficientSquare p γ ρ f n (act (n+1)) (act n) := by
  exact quotientTransition_resolved p γ fibre n r η he m (step_restriction p γ ρ f n)
    i φ hi eq

/-- Paper: Complete II.3.8.2.1, p. 208. Compatibility of the finite comparison
from the arrow on the two linear resolutions and its two defining squares. -/
theorem quotient_natural_of_resolved
    (i : Z (n+1) ⟶ (rs r).mapDerivedCategoryPlus.obj (Z n))
    (hi : φ ≫ (rs r).mapDerivedCategoryPlus.map (d n).hom = (d (n+1)).hom ≫ i)
    (eq : w (n+1) ≫ Plus.ι.map i =
      (l).map m ≫ (rs r).mapDerivedCategoryFactors.inv.app (K n) ≫
        (rs r).mapDerivedCategory.map (w n)) :
    quotientTransition p γ fibre n ≫ (rs (red n)).mapDerivedCategory.map
        (quotientIso p γ ρ f n).hom =
      (rs (red (n+1))).mapDerivedCategory.map (quotientIso p γ ρ f (n+1)).hom ≫
        deRhamTransition p γ ρ f n (act (n+1)) (act n) :=
  quotient_naturality p γ ρ f n (levelFormulas p γ ρ f (n+1)) (levelFormulas p γ ρ f n)
    (coefficientSquare_of_resolved p γ ρ f n i hi eq)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
