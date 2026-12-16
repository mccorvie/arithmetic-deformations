module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartModelStep
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothSemilinear

/-! Descent along a smooth lifting and the transition of the linear model. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance chartSmoothPrime : Fact p.val.Prime := ⟨p.property⟩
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
local notation "g" => Linear.Transition.stepReduction p γ ρ f n
local notation:max "ho" k:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf (T k))
local notation:max "E" k:arg => Linear.Transition.model (ho k)

local notation "q" => Ideal.Quotient.factorPow P (Nat.le_succ (n+1))

attribute [local instance] HasDerivedCategory.standard openLimits
local notation:max "red" k:arg => Ideal.Quotient.mk (P ^ (k+1))
local notation:max "res" k:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars (red k))

variable {C : Type u} [Preorder C] (s : C ⥤ (smoothLifting p γ ρ f n).Y.Opensᵒᵖ)
    (t : C ⥤ (smoothLifting p γ ρ f (n+1)).Y.Opensᵒᵖ)

/-- The transition recovered from chart sections equals the actual transition
of the linear model on the smooth lifts. -/
theorem smoothModelDiagramStep_descent
    (i : ∀ c, (s.obj c).unop ≤ (φ) ⁻¹ᵁ (t.obj c).unop)
    (hs : ∀ x : (L n).Y, IsFiltered {c : C // x ∈ (s.obj c).unop})
    (ht : ∀ x : (L (n+1)).Y, IsFiltered {c : C // x ∈ (t.obj c).unop})
    (us : ∀ c, IsAffineOpen (s.obj c).unop) (ut : ∀ c, IsAffineOpen (t.obj c).unop) :
    chartOverBase (red (n+1)) q (chartLimitStep q (smoothModelDiagramStep p γ ρ f n s t i)) ≫
        (res n).map (chartModelSectionsIso (Tk n) s (e n) hs us).hom =
      (res (n+1)).map (chartModelSectionsIso (Tk (n+1)) t (e (n+1)) ht ut).hom ≫
        modelTransition p γ ρ f n := by
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  exact modelDiagramStep_descent σ (Tk n) g s t q (e (n+1)) (e n) (red (n+1))
    (fun c => pull_sub (liftReduction_target p γ ρ f n) _ _ (i c))
    (smoothDiagramScalars p γ ρ f n) hs ht us ut

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
