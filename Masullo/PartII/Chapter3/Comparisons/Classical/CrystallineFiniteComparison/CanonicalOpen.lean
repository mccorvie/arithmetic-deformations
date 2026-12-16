module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenGenerator

/-! Compatibility on the actual crystalline opens of the chosen liftings. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "Iₚ" => Ideal.span {(p.val : S)}
local notation:max "R" m:arg => S ⧸ Iₚ ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (Iₚ ^ m)
local notation:max "PD" m:arg => finitePDQuotientDiagram p N f m

open Crystalline.GlobalCrystallineSituation.SmallSite
local instance canonicalOpenFact : Fact p.val.Prime := ⟨p.property⟩
variable [Smooth f] (n : ℕ)

local notation:max "q" m:arg => RingHom.comp (red m) ρ
local notation:max "l" m:arg => Spec.map (CommRingCat.ofHom (q m))
local notation:max "g" m:arg => pullback.fst f (l m)
local notation:max "h" m:arg => pullback.snd f (l m)
local notation:max "r" m:arg => chartOpens f (g m)

local notation "m" => n + 1
local notation "κ" => RingHom.comp (Ideal.Quotient.mk Iₚ) ρ
local notation "X₀" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))
local notation "γ" => crystallineBasePowers p N
local notation "Z" => canonicalLifting p f N n
local notation "T" => Situation07MW.crystallineThickening Z
local notation "e" => Iso.commRingCatIsoToRingEquiv (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R m))))
open Crystalline.GlobalCrystallineSituation

local notation:max "D" j:arg => Functor.comp (r j) (ringsOn (h j))
local notation "siteN" => finiteSite p γ X₀ n

/-- The ordinary-to-PD isomorphism used inside the chart comparison. -/
@[expose] public def liftOpenIso :
    liftForms p f m ≅ r m ⋙ openPDForms T e :=
  openComparison e Z (r m) (chartOpen_affine f (q m)) (D m)
    (fun c => RingEquiv.refl ((D m).obj c)) (fun _ _ => rfl) (fun _ _ => rfl)

variable (C : DiagonalChart f)
local notation:max "U" j:arg => Opposite.unop (Functor.obj (r j) C)

/-- Formula on the generators of the ordinary de Rham complex on this actual chart. -/
public theorem liftOpenIso_wedge {d : ℕ} (x : Fin (d+1) → (D m).obj C) :
    ((liftOpenIso p f N n).hom.app C).f d (wedge (R m) x) =
      openGenerator T e (U m) d x := by
  exact openComparison_generator e Z (r m) (chartOpen_affine f (q m)) (D m)
    (fun c => RingEquiv.refl ((D m).obj c)) (fun _ _ => rfl) (fun _ _ => rfl) C d x

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
