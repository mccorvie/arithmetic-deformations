module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.CanonicalOpen
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SmoothCharts

/-! Compatibility on the actual crystalline opens of the chosen liftings. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem wedge_additive {R₀ L E : Type u} [CommRing R₀] [CommRing L]
    [Algebra R₀ L] [AddCommGroup E] {d : ℕ}
    (b c : (KaehlerDifferential.deRhamComplex R₀ L).X d →+ E)
    (w : ∀ x : Fin (d+1) → L, b (wedge R₀ x) = c (wedge R₀ x)) :
    ∀ y, b y = c y := by
  have k : b.toIntLinearMap = c.toIntLinearMap :=
    LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ)
      (KaehlerDifferential.D R₀ L) (KaehlerDifferential.span_range_derivation R₀ L) d)
      (by rintro _ ⟨x,rfl⟩; exact w x)
  exact fun y => LinearMap.congr_fun k y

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
local instance canonicalStepFact : Fact p.val.Prime := ⟨p.property⟩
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

variable (C : DiagonalChart f)
local notation:max "U" j:arg => Opposite.unop (Functor.obj (r j) C)


local notation "ι" => Nat.le_succ m
local notation "φ" => liftMap ρ f (Ideal.pow_le_pow_right (I := Iₚ) ι)

/-- The actual crystalline reduction in ordinary coordinates on a canonical chart. -/
@[expose] public def canonicalOpenAction (d : ℕ) :
    ((liftForms p f (m+1)).obj C).X d →+ ((liftForms p f m).obj C).X d :=
  letI := crystallineBaseAlgebra p N
  smoothAction p γ ρ f n (r m) (chartOpen_affine f (q m)) (r (m+1))
    (chartOpen_affine f (q (m+1))) C (liftMap_chart p f ι C) d

/-- The ordinary reduction from the tensor chart and the pullback of the
PD forms on the two actual thickenings give identical maps in every degree. -/
public theorem canonicalOpenAction_apply {d : ℕ}
    (x : ((liftForms p f (m+1)).obj C).X d) :
    canonicalOpenAction p f N n C d x = ((liftFormsStep p f ι).app C).f d x := by
  let := crystallineBaseAlgebra p N
  refine wedge_additive (R₀ := R (m+1)) (L := (D (m+1)).obj C)
    (canonicalOpenAction p f N n C d)
    (((liftFormsStep p f ι).app C).f d).hom.toAddMonoidHom ?_ x
  intro y
  exact (smoothAction_wedge p γ ρ f n (r m) (chartOpen_affine f (q m)) (r (m+1))
    (chartOpen_affine f (q (m+1))) C (liftMap_chart p f ι C) y).trans
      (liftFormsStep_wedge p f ι C y).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
