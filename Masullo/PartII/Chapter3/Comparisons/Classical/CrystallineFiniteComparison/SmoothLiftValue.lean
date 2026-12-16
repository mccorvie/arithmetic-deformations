module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothTensor
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothModel

/-! The map on PD forms for an open of a smooth scheme at two adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothLiftValueFact : Fact p.val.Prime := ⟨p.property⟩
local notation "P" => Ideal.span {(p.val : D)}
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)})) (ρ : R →+* D) {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (n : ℕ)

local notation:max "L" n:arg => smoothLifting p γ ρ f n
local notation:max "Tk" n:arg => Situation07MW.crystallineThickening (L n)
local notation:max "Q" k:arg => D ⧸ P ^ (k+1)
local notation:max "e" k:arg => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (Q k))))
local notation "a" => Linear.Transition.liftReduction p γ ρ f n
local notation "σ" => Linear.Transition.step p γ ρ f n
local notation "φ" => liftMap ρ f (Ideal.pow_le_pow_right (I := P) (Nat.le_succ (n+1)))

variable {J : Type u} [Category.{u} J]
local notation:max "π" k:arg => pullback.snd f
  (Spec.map (CommRingCat.ofHom (RingHom.comp (Ideal.Quotient.mk (P ^ (k+1))) ρ)))
local notation:max "Dr" k:arg r:arg => Functor.comp r (ringsOn (π k))

open Opposite
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

local notation "κ" => RingHom.comp (Ideal.Quotient.mk P) ρ
local notation "fibre" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation:max "T" k:arg => finiteSite p γ fibre k
local notation:max "O" k:arg => SheafOfModules.unit (structureSheaf (T k))


/-- The value of a PD form in the extended ambient complex. -/
@[expose] def smoothLiftValue (V : (L n).Y.Opens) (hV : IsAffineOpen V) (d : ℕ)
    (x : pdTerm ((Tk n).obj.restrictOpen V) (e n) d) :=
  smoothModelValue p γ ρ f n V d
    ((smoothTensor p γ ρ f n V hV d).hom (ULift.up x))

/-- Reduction of the extended complex on an arbitrary form over an affine open. -/
theorem smoothLiftValue_step (V : (L n).Y.Opens) (W : (L (n+1)).Y.Opens)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (i : V ≤ (φ) ⁻¹ᵁ W) (d : ℕ)
    (x : pdTerm ((Tk (n+1)).obj.restrictOpen W) (e (n+1)) d) :
    smoothModelStep p γ ρ f n V W (pull_sub (liftReduction_target p γ ρ f n) W V i) d
        (smoothLiftValue p γ ρ f (n+1) W hW d x) =
      smoothLiftValue p γ ρ f n V hV d (pullbackAction p γ ρ f n V W i d x) := by
  refine (smoothModelStep_apply p γ ρ f n V W
    (pull_sub (liftReduction_target p γ ρ f n) W V i) d
      ((smoothTensor p γ ρ f (n+1) W hW d).hom (ULift.up x))).trans ?_
  exact congrArg (smoothModelValue p γ ρ f n V d) (smoothTensor_pull p γ ρ f n V W hV hW i d x)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
