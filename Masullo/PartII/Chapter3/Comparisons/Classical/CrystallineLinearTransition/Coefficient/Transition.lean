module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.Reduction
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.UnitStep
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficient.FamilyMap

/-! Naturality of the crystalline comparison at adjacent precisions. -/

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
local instance coeffTransitionPrime : Fact p.val.Prime := ⟨p.property⟩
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
local notation "h" => finiteScalars_surjective p γ ρ f (n+1)
local notation "α" => resolvedChange p γ fibre n h he
local notation "k" => stepCoefficients p γ ρ f n (act (n+1)) (act n)

/-- The semilinear map on derived sections of the restricted resolutions. -/
@[expose] def resolvedStep : Z (n+1) ⟶ (rs r).mapDerivedCategoryPlus.obj (Z n) :=
  siteMap σ α

/-- The map on resolutions is compatible with the map on the degree-zero
structure crystals. -/
theorem resolvedStep_single :
    φ ≫ (rs r).mapDerivedCategoryPlus.map (d n).hom =
      (d (n+1)).hom ≫ resolvedStep p γ ρ f n := by
  have ht := (stepCoefficients_iff p γ ρ f n (act (n+1)) (act n) k).mpr rfl
  have hc := resolvedChange_comm p γ fibre n h he (act (n+1)) (act n) k ht
  erw [Functor.mapIso_hom, Functor.mapIso_hom, singleResolved_hom, singleResolved_hom]
  exact (siteMap_natural σ k α (singleResolvedChain (T (n+1)) (O (n+1)) (J (n+1)))
    (singleResolvedChain (T n) (O n) (J n)) hc).symm

/-- The map on resolutions acts on compatible families by the actual
transition used in the Milnor tower. -/
theorem resolvedStep_families :
    w (n+1) ≫ Plus.ι.map (resolvedStep p γ ρ f n) =
      (l).map m ≫ (rs r).mapDerivedCategoryFactors.inv.app (K n) ≫
        (rs r).mapDerivedCategory.map (w n) := by
  refine familiesUnit_change σ (O (n+1)) (O n) (J (n+1)) (J n) α m ?_
  intro i x V
  exact (ConcreteCategory.congr_hom (coefficientChange_eval p γ fibre n h he
    ((I).cocomplex.X i) (op V)) (x.val (op ((stepInclusion p γ fibre n).obj V)))).trans
    (resolutionStep_evaluate p γ ρ f n i x V).symm

/-- The source comparison is compatible with the quotient transition. -/
theorem coefficientSquare :
    CoefficientSquare p γ ρ f n (act (n+1)) (act n) :=
  coefficientSquare_of_resolved p γ ρ f n (resolvedStep p γ ρ f n)
    (resolvedStep_single p γ ρ f n) (resolvedStep_families p γ ρ f n)

/-- Paper: Complete II.3.8.2.1, p. 208. The actual finite comparisons commute
with the quotient tower at successive precisions. -/
theorem quotient_natural :
    quotientTransition p γ fibre n ≫ (rs (red n)).mapDerivedCategory.map
        (quotientIso p γ ρ f n).hom =
      (rs (red (n+1))).mapDerivedCategory.map (quotientIso p γ ρ f (n+1)).hom ≫
        deRhamTransition p γ ρ f n (act (n+1)) (act n) :=
  quotient_natural_of_resolved p γ ρ f n (resolvedStep p γ ρ f n)
    (resolvedStep_single p γ ρ f n) (resolvedStep_families p γ ρ f n)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
