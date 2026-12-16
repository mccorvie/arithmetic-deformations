module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.PresentationStep

/-!
Comparison of the two inverse sequences attached to the
explicit linear presentation over the original ring.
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
local instance ambientSequenceFact : Fact p.val.Prime := ⟨p.property⟩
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

/-- Level isomorphisms compatible at adjacent precisions induce an isomorphism of towers. -/
def chartSequenceIso {C : Type*} [Category* C] {X Y : ℕ → C}
    (f : ∀ n, X (n+1) ⟶ X n) (g : ∀ n, Y (n+1) ⟶ Y n)
    (e : ∀ n, X n ≅ Y n) (he : ∀ n, f n ≫ (e n).hom = (e (n+1)).hom ≫ g n) :
    Functor.ofOpSequence f ≅ Functor.ofOpSequence g := by
  let a : Functor.ofOpSequence f ⟶ Functor.ofOpSequence g :=
    NatTrans.ofOpSequence (fun n => (e n).hom) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact he n)
  exact NatIso.ofComponents (fun n => e n.unop) (fun k => a.naturality k)

local notation:max "res" k:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars (red k))
local notation:max "Z" k:arg => Functor.obj (res k) (quotientDeRham p γ ρ f k)
local notation:max "B" k:arg => Situation07MW.crystallineThickening (L k)
local notation:max "act" k:arg => actionCompatible (T k)

/-- The presentation comparison at all precisions for an arbitrary smooth lift. -/
def deRhamSequenceIso :
    Functor.ofOpSequence (X := fun k => Z k)
      (fun k => deRhamTransition p γ ρ f k (act (k+1)) (act k)) ≅
    Functor.ofOpSequence (X := fun k => (stage k).obj (modelSections (B k)))
      (modelTransition p γ ρ f) :=
  chartSequenceIso (X := fun k => Z k)
    (Y := fun k => (stage k).obj (modelSections (B k)))
    (fun k => deRhamTransition p γ ρ f k (act (k+1)) (act k)) (modelTransition p γ ρ f)
    (fun k => (stage k).mapIso (ambientPresentation (L k) (act k)))
    (fun k => ambientPresentation_step p γ ρ f k (act (k+1)) (act k))

end Masullo.ADIV.PrimeComparison.CrystallineTower.Linear.Transition
