module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothModel
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.RestrictedDiagram

/-! Evaluating ambient reduction on the extended complex of a smooth lifting. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothDiagramFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

variable {C : Type u} [Preorder C] (s : C ⥤ (smoothLifting p γ ρ f n).Y.Opensᵒᵖ)
    (t : C ⥤ (smoothLifting p γ ρ f (n+1)).Y.Opensᵒᵖ)
    (i : ∀ c, (s.obj c).unop ≤ (Linear.Transition.liftReduction p γ ρ f n).hom.targetHom.hom ⁻¹ᵁ
      (t.obj c).unop)

/-- Transition in the integer-indexed complexes of diagrams on a pair of liftings. -/
@[expose] def smoothDiagram :=
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  restrictedDiagram σ (Tk n) g s t i

/-- In every nonnegative degree this map evaluates to the restriction
of ambient reduction on the corresponding chart. -/
theorem smoothDiagram_app (c : C) (d : ℕ) :
    ((smoothDiagram p γ ρ f n s t i).hom.f (d : ℤ)).app c =
      smoothModelStep p γ ρ f n (s.obj c).unop (t.obj c).unop (i c) d := by
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
