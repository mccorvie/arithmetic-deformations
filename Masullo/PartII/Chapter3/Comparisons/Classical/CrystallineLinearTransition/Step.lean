module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Precision
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Coefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Derived

/-!
The geometric transition between consecutive smooth liftings, at the
level of sheaf complexes and after linear derived sections.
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

/-- Linear derived sections of the explicit presentation on the lifting. -/
@[expose] def modelSections {S : GlobalCrystallineSituation.{u}} (B : CrystallineThickening S) :
    Plus (ModuleCat.{u+1} Γ(S.S.scheme, ⊤)) :=
  (ambientΓ B).rightDerivedFunctorPlus.obj (Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj
    ((restrictAmbient B).mapCochainComplexPlus.obj
      (model (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S))))))

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance stepReductionFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "B" n:arg => Situation07MW.crystallineThickening (L n)
local notation "ι" => stepInclusion p γ fibre n
local notation "E" => Functor.obj ι (B n)
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "spec" k:arg => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation:max "stage" k:arg => overBase (red k) (spec k)
local notation "b" => baseStep p γ ρ f n
local notation "x" => fibreStep p γ ρ f n
local notation "hx" => baseStep_condition p γ ρ f n
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))
local notation "sr" => Functor.mapDerivedCategoryPlus (ModuleCat.restrictScalars r)

/-- Change of base at adjacent precisions. -/
@[expose] def step : SiteChange (T n) (T (n+1)) :=
  ⟨b, x, openFibreStep p γ ρ f n, hx⟩

/-- Reduction of the lifting in the higher site, with its ambient homeomorphism. -/
@[expose] def stepReduction : Reduction E (B (n+1)) :=
  ⟨liftReduction p γ ρ f n, liftReduction_homeomorph p γ ρ f n⟩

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

/-- The site part of reduction on the explicit complex. -/
@[expose] def stepMap : (mc U).obj (model (ho (n+1))) ⟶ (mc W).obj (model (ho n)) :=
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  modelMap σ

local notation:max "modelOn" k:arg =>
  Functor.obj (mc (restrictAmbient (B k))) (model (ho k))
/-- Reduction on the explicit ambient sheaves of forms, before deriving. -/
@[expose] def modelForms :
    (mc (pull g)).obj (modelOn (n+1)) ⟶
      (mc (scalars (Opens.grothendieckTopology (A).obj.thickening.target.scheme) r)).obj
        (modelOn n) :=
  reduce g (model (ho (n+1))) ≫ transfer σ A (stepMap p γ ρ f n)

local notation:max "md" k:arg => modelSections (B k)

/-- Reduction of the explicit linear de Rham complexes on derived sections,
over the original ring D. -/
@[expose] def modelTransition : (stage (n+1)).obj (md (n+1)) ⟶ (stage n).obj (md n) :=
  mv (descend σ A g (stepMap p γ ρ f n))

/-- The ambient part of the actual linear transition in every degree,
while the lower lifting is still viewed as a higher-site object. -/
@[expose] def ambientStep :
    (mc (pull g)).obj (ambientComplex C) ⟶ ambientComplex E := reduceForms g

/-- The first part respects the actual degree-zero projections. -/
theorem ambientStep_projection :
    (mc (pull g)).map ((mc (restrictAmbient C)).map (truncation (ho (n+1)))) ≫
        reduce g (single (O (n+1))) =
      ambientStep p γ ρ f n ≫ (mc (restrictAmbient E)).map (truncation (ho (n+1))) :=
  reduceForms_truncation g

/-- The genuine semilinear map of crystalline de Rham complexes,
using the single-level identifications of scalar actions. -/
@[expose] def actualStep (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    (mc U).obj (complex (ho (n+1))) ⟶ (mc W).obj (complex (ho n)) :=
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  onComplex σ h₁ h₀

/-- Reduction on both the liftings and their linear sheaf complexes. -/
@[expose] def finiteForms (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    (mc (pull g)).obj (ambientComplex C) ⟶
      (mc (scalars (Opens.grothendieckTopology (A).obj.thickening.target.scheme) r)).obj
        (ambientComplex A) :=
  ambientStep p γ ρ f n ≫ transfer σ A (actualStep p γ ρ f n h₁ h₀)

/-- Reduction on derived sections, linear over the higher base. -/
@[expose] def finiteSections (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    ambientSections C ⟶ (sr).obj (ambientSections A) :=
  descend σ A g (actualStep p γ ρ f n h₁ h₀)

/-- Paper: ADIV §5.3, p. 30 and Complete II.3.8.2.1, p. 207.
The geometric transition on the quotient de Rham objects over D. -/
@[expose] def deRhamTransition (h₁ : ActionCompatible (T (n+1))) (h₀ : ActionCompatible (T n)) :
    (ModuleCat.restrictScalars (red (n+1))).mapDerivedCategory.obj
        (quotientDeRham p γ ρ f (n+1)) ⟶
      (ModuleCat.restrictScalars (red n)).mapDerivedCategory.obj (quotientDeRham p γ ρ f n) :=
  mv (finiteSections p γ ρ f n h₁ h₀)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
