module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Natural
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Finite

/-!
The transition for the single complexes and linear de Rham complexes
after both restrictions of scalars.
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

/-- Transport a commutative square through compatible scalar functors. -/
theorem transport_square {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (H : C ⥤ E) (L : D ⥤ E) (R : D ⥤ C) (z : R ⋙ H ≅ L)
    {X Y : C} {X' Y' : D} {a : X ⟶ R.obj X'} {b : Y ⟶ R.obj Y'}
    {c : X ⟶ Y} {d : X' ⟶ Y'} (h : a ≫ R.map d = c ≫ b) :
    move H L R z a ≫ L.map d = H.map c ≫ move H L R z b := by
  rw [move, move, Category.assoc, ← z.hom.naturality, Functor.comp_map,
    ← Category.assoc, ← H.map_comp, h, H.map_comp, Category.assoc]

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance finiteGeometricFactPrime : Fact p.val.Prime := ⟨p.property⟩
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
local notation "σ" => step p γ ρ f n
local notation "g" => stepReduction p γ ρ f n
local notation "η" => baseStep_scalars p γ ρ f n
local notation "mv" => overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η

local notation:max "res" k:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars (red k))


/-- Smooth comparison from the actual complex concentrated in degree zero,
after restriction to the original ring. -/
@[expose] def finiteGeometricIso :
    (stage n).obj (singleSections (T n)) ≅ (res n).obj (quotientDeRham p γ ρ f n) :=
  (stage n).mapIso (geometricIso (L n))

/-- Transition on the linear crystalline coefficient complexes over D. -/
@[expose] def coefficientsTransition
    (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    (stage (n+1)).obj (singleSections (T (n+1))) ⟶ (stage n).obj (singleSections (T n)) :=
  mv (siteMap σ (stepCoefficients p γ ρ f n h₁ h₀))

/-- The linear derived square for the geometric comparison uses only
the single-site action identifications required for the transition. -/
theorem finiteGeometricIso_natural (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    coefficientsTransition p γ ρ f n h₁ h₀ ≫ (finiteGeometricIso p γ ρ f n).hom =
      (finiteGeometricIso p γ ρ f (n+1)).hom ≫ deRhamTransition p γ ρ f n h₁ h₀ :=
  transport_square (stage (n+1)) (stage n) (ModuleCat.restrictScalars r).mapDerivedCategoryPlus
    (overBaseIso (red (n+1)) (spec (n+1)) (red n) (spec n) r η)
    (geometricIso_natural σ (L n) (L (n+1)) g (actualStep p γ ρ f n h₁ h₀))

/-- Recover the original linear comparison from the source identification
and the geometric comparison under the single-level formulas. -/
theorem quotientIso_factor (h : LevelFormulas p γ ρ f n) :
    (res n).map (quotientIso p γ ρ f n).hom =
      (stage n).map (sourceIso (T n) (SheafOfModules.unit (structureSheaf (T n)))).hom ≫
        (finiteGeometricIso p γ ρ f n).hom := by
  have e := (stage n).congr_map (comparison_geometricIso (L n) h.projection h.restriction)
  exact e.trans ((stage n).map_comp
    (sourceIso (T n) (SheafOfModules.unit (structureSheaf (T n)))).hom
    (geometricIso (L n)).hom)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
