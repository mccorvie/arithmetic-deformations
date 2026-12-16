module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Lifts
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Transport
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.Action

/-!
Adjacent finite bases and scalar transport on the canonical quotients.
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
local instance precisionFactPrime : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" n:arg => finiteSite p γ fibre n
local notation "ι" => stepInclusion p γ fibre n
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "spec" k:arg => CommRingCat.Hom.hom
  (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation:max "stage" k:arg => overBase (red k) (spec k)

/-- The PD morphism of bases underlying the step inclusion. -/
@[expose] def baseStep : (T n).S ⟶ (T (n+1)).S :=
  pAdicLevelTransitionScheme P γ p.val (valid p γ n) (valid p γ (n+1)) (Nat.le_succ _)

local notation "b" => baseStep p γ ρ f n
/-- The common fibre, regarded as a morphism of the two sites' closed schemes. -/
@[expose] def fibreStep : (T n).X ⟶ (T (n+1)).X := 𝟙 _

local notation "x" => fibreStep p γ ρ f n

instance openFibreStep : IsOpenImmersion x :=
  inferInstanceAs (IsOpenImmersion (𝟙 (T n).X))

/-- Compatibility on the common fibre. -/
theorem baseStep_condition :
    (T n).toClosedFiber ≫ DividedPowerScheme.closedFiberMap b =
      (x) ≫ (T (n+1)).toClosedFiber :=
  pAdicLevelStep_changeBase_condition P γ p.val (valid p γ n) (valid p γ (n+1))
    (Nat.le_succ _) _ (fibre ≫ (DividedPowerScheme.specClosedFiberIso
      (DividedPowerRing.of D P γ)).inv)
    (fibre_nilpotent p fibre (Ideal.mem_span_singleton_self _))

local notation "hx" => baseStep_condition p γ ρ f n
local notation "r" => CommRingCat.Hom.hom (Scheme.Hom.appTop (DividedPowerScheme.Hom.hom b))

/-- The site functor used for reduction is the actual step inclusion. -/
theorem baseStep_functor : smallChangeBase (T n) (T (n+1)) b x hx = ι := by rfl

/-- Restricting the higher action along the transition gives the lower
action on the nose as a ring homomorphism. -/
theorem baseStep_scalars :
    (spec n).comp (red n) = (r).comp ((spec (n+1)).comp (red (n+1))) := by
  rw [← finiteScalars_eq p γ fibre n, ← finiteScalars_eq p γ fibre (n+1)]
  have hc := congrArg (fun i => DividedPowerScheme.Hom.hom i)
    (pAdicLevelTransitionScheme_comp_proj P γ p.val (valid p γ n) (valid p γ (n+1))
      (Nat.le_succ _))
  rw [DividedPowerScheme.Hom.comp_hom] at hc
  have ha := congrArg (fun m => Scheme.Hom.appTop m) hc
  rw [Scheme.Hom.comp_appTop] at ha
  exact congrArg (fun φ => (CommRingCat.Hom.hom φ).comp
    (CrystallineTower.scalars p γ fibre)) ha.symm

private theorem int_spec (M : Type u) [CommRing M]
    (h : Function.Surjective (Int.castRingHom M)) :
    Function.Surjective (Int.castRingHom Γ(Spec (CommRingCat.of M), ⊤)) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of M)
  intro y
  obtain ⟨z, hz⟩ := h (e.hom y)
  refine ⟨z, ?_⟩
  change (z : Γ(Spec (CommRingCat.of M), ⊤)) = y
  rw [← map_intCast e.inv.hom]
  exact (congrArg (fun a => e.inv.hom a) hz).trans (ConcreteCategory.congr_hom e.hom_inv_id y)

/-- The scalar action identification at a finite stage when the quotient
is generated as a ring by the image of the integers. -/
theorem finite_action (h : Function.Surjective (Int.castRingHom (Q n))) :
    ActionCompatible (T n) :=
  actionCompatible_of_int (T n) (int_spec (Q n) h)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
