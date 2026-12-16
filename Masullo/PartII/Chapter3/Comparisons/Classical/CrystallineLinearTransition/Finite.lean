module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Resolution
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Step

/-!
The finite comparison square. The inputs consist of single-level
formulas for the imported definitions and a square involving only the
coefficient complexes on the small sites.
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
local instance finiteStepFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "B" n:arg => Situation07MW.crystallineThickening (L n)
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "spec" k:arg => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation:max "stage" k:arg => overBase (red k) (spec k)
local notation "b" => baseStep p γ ρ f n
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))
local notation "σ" => step p γ ρ f n
local notation "g" => stepReduction p γ ρ f n
local notation "C" => B (n+1)
local notation "A" => B n
local notation:max "O" k:arg => SheafOfModules.unit (structureSheaf (T k))
local notation:max "ho" k:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf (T k))
local notation:max "mc" F:arg => Functor.mapCochainComplexPlus F
local notation "U" => sitePull σ
local notation "W" => scalars (smallTopology (T n)) r
local notation "η" => baseStep_scalars p γ ρ f n
local notation "mv" => overBaseMap (red (n+1)) (spec (n+1)) (red n) (spec n) r η

local notation "z" => overBaseIso (red (n+1)) (spec (n+1)) (red n) (spec n) r η
local notation "t" => quotientTransition p γ fibre n
local notation:max "src" k:arg => sourceIso (T k) (O k)
local notation:max "res" k:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars (red k))

/-- Single-level formulas for the linear complex, projection and restriction.
None involves a change of precision. -/
structure LevelFormulas : Prop where
  action : ActionCompatible (T n)
  projection : ProjectionFormula (T n)
  restriction : RestrictionUnit (B n)

/-- The action, projection and restriction formulas for every finite level.
The action is determined by its values on the presheaf of tensor forms. -/
theorem levelFormulas : LevelFormulas p γ ρ f n where
  action := actionCompatible (T n)
  projection := augmentation_eq_map_truncation (T n)
  restriction := fun K _ => restriction_unit (B n) K

/-- The transition of the degree-zero linear coefficient complexes
induced by reducing the sheafified forms on the small sites. -/
@[expose] def stepCoefficients (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    (mc U).obj (single (O (n+1))) ⟶ (mc W).obj (single (O n)) :=
  coefficientMap σ (actualStep p γ ρ f n h₁ h₀)

/-- Projection compatibility on the actual ambient complexes. -/
theorem finiteForms_projection (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    (mc (pull g)).map ((mc (restrictAmbient C)).map (truncation (ho (n+1)))) ≫
        reduce g (single (O (n+1))) ≫ transfer σ A (stepCoefficients p γ ρ f n h₁ h₀) =
      finiteForms p γ ρ f n h₁ h₀ ≫
        (mc (scalars (Opens.grothendieckTopology (A).obj.thickening.target.scheme) r)).map
          ((mc (restrictAmbient A)).map (truncation (ho n))) :=
  forms_projection σ A g (actualStep p γ ρ f n h₁ h₀)

/-- The remaining source square involves the derived sections of the
single complexes, with no smooth-lifting comparison or ambient maps. -/
@[expose] def CoefficientSquare (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) : Prop :=
  t ≫ (stage n).map (src n).hom =
    (stage (n+1)).map (src (n+1)).hom ≫
      mv (siteMap σ (stepCoefficients p γ ρ f n h₁ h₀))

/-- A characterization of the induced coefficient map using only its
action on the underlying structure sheaf. Equality of maps is tested
before deriving. -/
theorem stepCoefficients_iff (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n))
    (k : (mc U).obj (single (O (n+1))) ⟶ (mc W).obj (single (O n))) :
    RestrictsCoefficients σ h₁ h₀ k ↔ k = stepCoefficients p γ ρ f n h₁ h₀ :=
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  coefficient_characterization σ h₁ h₀ k

/-- To verify the source condition it suffices to compute the tower map
using any linear map on the single complexes that acts on sections by
restriction. This version does not require the map on differential forms. -/
theorem coefficientSquare_iff (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    CoefficientSquare p γ ρ f n h₁ h₀ ↔
      ∃ k : (mc U).obj (single (O (n+1))) ⟶ (mc W).obj (single (O n)),
        RestrictsCoefficients σ h₁ h₀ k ∧
        t ≫ (stage n).map (src n).hom =
          (stage (n+1)).map (src (n+1)).hom ≫ mv (siteMap σ k) := by
  constructor
  · intro h
    exact ⟨_, (stepCoefficients_iff p γ ρ f n h₁ h₀ _).mpr rfl, h⟩
  · rintro ⟨k, hk, eq⟩
    rw [(stepCoefficients_iff p γ ρ f n h₁ h₀ k).mp hk] at eq
    exact eq

/-- Paper: ADIV §5.3, p. 30 and Complete II.3.8.2.1, p. 207.
Naturality in D(D) follows from the indicated formulas and the
coefficient square for the small crystalline sites. -/
theorem quotient_naturality
    (h₁ : LevelFormulas p γ ρ f (n+1)) (h₀ : LevelFormulas p γ ρ f n)
    (hi : CoefficientSquare p γ ρ f n h₁.action h₀.action) :
    t ≫ (res n).map (quotientIso p γ ρ f n).hom =
      (res (n+1)).map (quotientIso p γ ρ f (n+1)).hom ≫
        deRhamTransition p γ ρ f n h₁.action h₀.action :=
  comparison_naturality σ A g (stage (n+1)) (stage n) z
    (actualStep p γ ρ f n h₁.action h₀.action) t h₁.projection h₀.projection
    h₁.restriction h₀.restriction hi

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
