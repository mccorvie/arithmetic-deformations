module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothDiagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothLiftValue

/-! Evaluating ambient reduction on the extended complex of a smooth lifting. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothValueStepFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

/-- The diagram component in ordinary coordinates of the two affine
opens of the lifting, evaluated on an arbitrary PD form. -/
@[expose] def smoothDiagramValue
    (ht : ∀ c, IsAffineOpen (t.obj c).unop)
    (c : C) (d : ℕ)
    (x : pdTerm ((Tk (n+1)).obj.restrictOpen (t.obj c).unop) (e (n+1)) d) :=
  (((smoothDiagram p γ ρ f n s t i).hom.f (d : ℤ)).app c)
    (smoothLiftValue p γ ρ f (n+1) (t.obj c).unop (ht c) d x)

/-- After tensoring and passage to the extended complex, the transition
of diagrams sends each form to its actual crystalline pullback. -/
theorem smoothDiagramValue_step
    (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (ht : ∀ c, IsAffineOpen (t.obj c).unop)
    (c : C) (d : ℕ)
    (h : (s.obj c).unop ≤ (φ) ⁻¹ᵁ (t.obj c).unop)
    (x : pdTerm ((Tk (n+1)).obj.restrictOpen (t.obj c).unop) (e (n+1)) d) :
    smoothDiagramValue p γ ρ f n s t i ht c d x =
      smoothLiftValue p γ ρ f n (s.obj c).unop (hs c) d
        (pullbackAction p γ ρ f n (s.obj c).unop (t.obj c).unop h d x) :=
  smoothLiftValue_step p γ ρ f n _ _ (hs c) (ht c) h d x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
