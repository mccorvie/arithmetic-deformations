module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Refine
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Precision

/-!
The actual transition on the injective resolution is linear over the
higher base. This is proved before passing to the derived category.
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

private theorem gamma_surj (M : Type u) [CommRing M] :
    Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of M)).inv.hom := by
  intro y
  let e := Scheme.ΓSpecIso (CommRingCat.of M)
  exact ⟨e.hom y, ConcreteCategory.congr_hom e.hom_inv_id y⟩

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance restrictionStepFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation "b" => baseStep p γ ρ f n
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))

local notation "I" => resolution p γ fibre
local notation "H" => restrictions p γ fibre (CochainComplex.InjectiveResolution.cocomplex I)
  (CochainComplex.InjectiveResolution.injective I)
local notation:max "g" k:arg => finiteScalars p γ fibre k
local notation:max "F" k:arg => restrict p γ fibre k ⋙ baseModuleGlobalSections (T k)
local notation:max "on" G:arg => Functor.mapHomologicalComplex G (ComplexShape.up ℤ)
local notation:max "res" c:arg => ModuleCat.restrictScalars c

/-- All base scalars at a finite stage come from the original ring. -/
theorem finiteScalars_surjective : Function.Surjective (g n) := by
  rw [finiteScalars_eq]
  exact (gamma_surj (Q n)).comp Ideal.Quotient.mk_surjective

/-- The two scalar structures agree over the original base. -/
theorem finiteScalars_step : (g n) = (r).comp (g (n+1)) := by
  rw [finiteScalars_eq, finiteScalars_eq]
  exact baseStep_scalars p γ ρ f n

/-- The actual map on the full site's restricted injective resolution,
lifted to a linear chain map over the higher base. -/
def resolutionStep :
    (on (F (n+1))).obj (I).cocomplex ⟶
      (on (res r)).obj ((on (F n)).obj (I).cocomplex) :=
  raiseSections (g (n+1)) (g n) r (F (n+1)) (F n) (I).cocomplex
    (finiteScalars_surjective p γ ρ f (n+1)) (finiteScalars_step p γ ρ f n) ((H).step n)

local notation "lower" => lowerSections (g (n+1)) (g n) r (F (n+1)) (F n)
  (CochainComplex.InjectiveResolution.cocomplex I)
  (finiteScalars_step p γ ρ f n)

/-- The higher-linear map computes precisely the step used in the Milnor tower. -/
theorem resolutionStep_comp :
    lower (resolutionStep p γ ρ f n) = (H).step n :=
  lower_raise (g (n+1)) (g n) r (F (n+1)) (F n) (I).cocomplex
    (finiteScalars_surjective p γ ρ f (n+1)) (finiteScalars_step p γ ρ f n) ((H).step n)

/-- On a compatible family, evaluate at the included thickening and
transport along the canonical comparison in the full site. -/
theorem resolutionStep_evaluate (q : ℤ)
    (s : ((restrict p γ fibre (n+1)).obj ((I).cocomplex.X q)).sections)
    (V : CrystallineThickening (T n)) :
    (((resolutionStep p γ ρ f n).f q).hom s).val (op V) =
      ((I).cocomplex.X q).val.presheaf.map (stepComparison p γ fibre n V).op
        (s.val (op ((stepInclusion p γ fibre n).obj V))) := by
  have eq := raiseSections_apply (g (n+1)) (g n) r (F (n+1)) (F n) (I).cocomplex
    (finiteScalars_surjective p γ ρ f (n+1)) (finiteScalars_step p γ ρ f n) ((H).step n) q s
  exact (congrArg (fun x : ((restrict p γ fibre n).obj ((I).cocomplex.X q)).sections =>
    x.val (op V)) eq).trans (step_evaluate p γ fibre (I).cocomplex (I).injective n q s V)

/-- The derived transition on the quotient levels is computed by the
higher-linear chain map, with scalar restriction before localization. -/
theorem quotientTransition_resolution :
    quotientTransition p γ fibre n =
      (levelIso p γ fibre (n+1)).inv ≫
        ((finiteIso p γ fibre (n+1)).hom ≫
          DerivedCategory.Q.map (lower (resolutionStep p γ ρ f n)) ≫
            (finiteIso p γ fibre n).inv) ≫ (levelIso p γ fibre n).hom := by
  rw [resolutionStep_comp]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
