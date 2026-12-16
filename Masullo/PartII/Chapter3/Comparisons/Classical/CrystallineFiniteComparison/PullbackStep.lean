module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenGenerator

/-! The map on PD forms for an open of a smooth scheme at two adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

/-- A preimage inclusion can be checked on an equal scheme morphism. -/
theorem pull_sub {X Y : Scheme.{u}} {f g : X ⟶ Y} (eq : f = g)
    (W : Y.Opens) (V : X.Opens) (i : V ≤ g ⁻¹ᵁ W) : V ≤ f ⁻¹ᵁ W := by
  subst eq
  exact i

private theorem same_application {X₁ Y₁ : Scheme.{u}} {u₁ u₂ : X₁ ⟶ Y₁} (eq : u₁ = u₂)
    (W : Y₁.Opens) (V : X₁.Opens) (i : V ≤ u₁ ⁻¹ᵁ W) (j : V ≤ u₂ ⁻¹ᵁ W)
    (x : Γ(Y₁, W)) : u₁.appLE W V i x = u₂.appLE W V j x := by
  subst eq
  rfl

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance pullbackOpenFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

variable (V : (smoothLifting p γ ρ f n).Y.Opens)
  (W : (smoothLifting p γ ρ f (n+1)).Y.Opens)

/-- Reduction of actual PD forms on any compatible pair of opens in the liftings. -/
@[expose] def pullbackAction (i : V ≤ (φ) ⁻¹ᵁ W) (d : ℕ) :
    pdTerm ((Tk (n+1)).obj.restrictOpen W) (e (n+1)) d →+
      pdTerm ((Tk n).obj.restrictOpen V) (e n) d :=
  openAction σ (Tk n) (B := Tk (n+1)) a V W (e n) (e (n+1))
    (pull_sub (liftReduction_target p γ ρ f n) W V i) d

/-- The map on the functions in an ordered generator is the geometric lift map. -/
theorem pullbackAction_gen (i : V ≤ (φ) ⁻¹ᵁ W) {d : ℕ}
    (x : Fin (d+1) → Γ((L (n+1)).Y, W)) :
    pullbackAction p γ ρ f n V W i d (openGenerator (Tk (n+1)) (e (n+1)) W d x) =
      openGenerator (Tk n) (e n) V d (fun j => (φ).appLE W V i (x j)) := by
  let j := pull_sub (liftReduction_target p γ ρ f n) W V i
  refine (openGenerator_pull (Tk n) (e n) V σ (B := Tk (n+1)) a W (e (n+1)) j x).trans ?_
  exact congrArg (openGenerator (Tk n) (e n) V d) (funext fun k =>
    same_application (liftReduction_target p γ ρ f n) W V j i (x k))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
