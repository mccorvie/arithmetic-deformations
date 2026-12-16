module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenTensor
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenComputed

/-! The map on PD forms for an open of a smooth scheme at two adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance smoothTensorFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

/-- Restriction of the genuine lift reduction over the larger crystalline base. -/
@[expose] def smoothArrow (V : (L n).Y.Opens) (W : (L (n+1)).Y.Opens)
    (i : V ≤ (φ) ⁻¹ᵁ W) :=
  openArrow σ (Tk n) (B := Tk (n+1)) a V W (pull_sub (liftReduction_target p γ ρ f n) W V i)

/-- The image of a PD section on an affine open of the lifting in the
base-linear model of the structure crystal. -/
@[expose] def smoothTensor (V : (L n).Y.Opens) (hV : IsAffineOpen V) (d : ℕ) :=
  have : IsAffine (T n).S.scheme := (L n).isAffine
  chartTensor (Tk n) (e n) V hV d

/-- Affine restriction of the actual tensor model along the two-sided
map of lifts agrees with the pullback on the open PD complexes. -/
theorem smoothTensor_pull (V : (L n).Y.Opens) (W : (L (n+1)).Y.Opens)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (i : V ≤ (φ) ⁻¹ᵁ W) (d : ℕ)
    (x : pdTerm ((Tk (n+1)).obj.restrictOpen W) (e (n+1)) d) :
    (sheafMap σ d).hom.app (op ((Tk n).restrictOpen V))
      (((Model.forms (O (n+1)) d).obj.map (smoothArrow p γ ρ f n V W i).op)
        ((smoothTensor p γ ρ f (n+1) W hW d).hom (ULift.up x))) =
    (smoothTensor p γ ρ f n V hV d).hom (ULift.up (pullbackAction p γ ρ f n V W i d x)) := by
  have : IsAffine (T n).S.scheme := (L n).isAffine
  have : IsAffine (T (n+1)).S.scheme := (L (n+1)).isAffine
  exact chartTensor_pull (Tk n) (e n) V σ (B := Tk (n+1)) a W (e (n+1)) hV hW
    (pull_sub (liftReduction_target p γ ρ f n) W V i) d x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
