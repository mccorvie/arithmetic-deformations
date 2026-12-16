module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.GeometricStep
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Model
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.RestrictedValue

/-! Evaluating ambient reduction on the extended complex of a smooth lifting. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothModelFactPrime : Fact p.val.Prime := ⟨p.property⟩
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
local notation "g" => Linear.Transition.stepReduction p γ ρ f n
local notation:max "ho" k:arg => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf (T k))
local notation:max "E" k:arg => Linear.Transition.model (ho k)

/-- View a section of the tensor sheaf as a section of the extended complex. -/
@[expose] def smoothModelValue (V : (L n).Y.Opens) (d : ℕ)
    (x : (Model.forms (O n) d).obj.obj (op ((Tk n).restrictOpen V))) :=
  asModel (T n) ((Tk n).restrictOpen V) d x

variable (V : (smoothLifting p γ ρ f n).Y.Opens)
    (W : (smoothLifting p γ ρ f (n+1)).Y.Opens)
    (i : V ≤ (Linear.Transition.liftReduction p γ ρ f n).hom.targetHom.hom ⁻¹ᵁ W)

/-- Restrict to the image of the smaller open, then evaluate the ambient
transition on this open in the integer-indexed linear complex. -/
@[expose] def smoothModelStep (d : ℕ) :=
  ((E (n+1)).obj.X (d : ℤ)).obj.map
    (CrystallineThickening.restrictOpenLE (Tk (n+1)) (image_le σ (Tk n) g V W i)).op ≫
      ((modelForms p γ ρ f n).hom.f (d : ℤ)).hom.app (op V)

/-- On sections the extended transition is computed by the geometric
pullback on the sheaf of tensor forms. -/
theorem smoothModelStep_apply (d : ℕ)
    (x : (Model.forms (O (n+1)) d).obj.obj (op ((Tk (n+1)).restrictOpen W))) :
    smoothModelStep p γ ρ f n V W i d (smoothModelValue p γ ρ f (n+1) W d x) =
      smoothModelValue p γ ρ f n V d ((sheafMap σ d).hom.app (op ((Tk n).restrictOpen V))
        (((Model.forms (O (n+1)) d).obj.map
          (openArrow σ (Tk n) (B := Tk (n+1)) a V W i).op) x)) := by
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  exact restrictedComponent_apply σ (Tk n) g V W i d x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
