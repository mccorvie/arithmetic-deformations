module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.OpenTransition

/-! The map on PD forms for an open of a smooth scheme at two adjacent precisions. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear.Transition
universe u

section General

variable {R D : Type u} [CommRing R] [CommRing D] (p : Nat.Primes)
local instance computedPullbackFactPrime : Fact p.val.Prime := ⟨p.property⟩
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

/-- The pullback on all PD forms computed using ordinary coordinates. -/
theorem smoothAction_inv (r : J ⥤ (L n).Y.Opensᵒᵖ) (hr : ∀ c, IsAffineOpen (r.obj c).unop)
    (s : J ⥤ (L (n+1)).Y.Opensᵒᵖ) (hs : ∀ c, IsAffineOpen (s.obj c).unop)
    (c : J) (i : (r.obj c).unop ≤ (φ) ⁻¹ᵁ (s.obj c).unop)
    {d : ℕ} (x : ((s ⋙ openPDForms (Tk (n+1)) (e (n+1))).obj c).X d) :
    ((smoothIso p γ ρ f n r hr).hom.app c).f d (smoothAction p γ ρ f n r hr s hs c i d
        (((smoothIso p γ ρ f (n+1) s hs).inv.app c).f d x)) =
    pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d x := by
  let t := (smoothIso p γ ρ f (n+1) s hs).app c
  refine (smoothAction_hom p γ ρ f n r hr s hs c i (t.inv.f d x)).trans ?_
  exact congrArg (pullbackAction p γ ρ f n (r.obj c).unop (s.obj c).unop i d)
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom t.inv_hom_id d) x)

end General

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
local instance computedStepFact : Fact p.val.Prime := ⟨p.property⟩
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

local notation "siteN" => finiteSite p γ X₀ n

variable (C : DiagonalChart f)
local notation:max "U" j:arg => Opposite.unop (Functor.obj (r j) C)


local notation "ι" => Nat.le_succ m
local notation "rs" => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (Ideal.Quotient.factorPow Iₚ ι)) (ComplexShape.up ℕ)
local notation "T'" => Situation07MW.crystallineThickening (canonicalLifting p f N (n+1))
local notation "e'" => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R (m+1)))))

/-- The differential-compatible map on the open PD diagrams is precisely
the change of base applied after crystalline restriction. -/
theorem liftOpenStep_pullback {d : ℕ} (x : ((r (m+1) ⋙ openPDForms T' e').obj C).X d) :
    letI := crystallineBaseAlgebra p N
    ((liftOpenStep p f N n).app C).f d x =
      pullbackAction p γ ρ f n (U m) (U (m+1)) (liftMap_chart p f ι C) d x := by
  let := crystallineBaseAlgebra p N
  refine (liftOpenStep_apply p f N n C x).trans ?_
  exact smoothAction_inv p γ ρ f n (r m) (chartOpen_affine f (q m)) (r (m+1))
    (chartOpen_affine f (q (m+1))) C (liftMap_chart p f ι C) x

/-- On the actual complex of chart diagrams the alternating map of PD
reductions intertwines the comparison and geometric pullback. -/
theorem pdOpenComparison_assembled :
    simplexStep (Ideal.Quotient.factorPow Iₚ ι) (pdReduction p f N ι) ≫
        (((Functor.whiskeringRight (DiagonalChart f) _ _).obj
          (ModuleCat.restrictScalars (Ideal.Quotient.factorPow Iₚ ι))).mapHomologicalComplex _).map
            (assembleMap (D := PD m) (pdOpenComparison p f N n)) =
      assembleMap (D := PD (m+1)) (pdOpenComparison p f N (n+1)) ≫
        assembleStep (Ideal.Quotient.factorPow Iₚ ι) (liftOpenStep p f N n) := by
  apply HomologicalComplex.hom_ext
  intro d
  refine NatTrans.ext (funext fun C => ?_)
  change _ ≫ (ModuleCat.restrictScalars (Ideal.Quotient.factorPow Iₚ ι)).map
    (((assembleMap (D := PD m) (pdOpenComparison p f N n)).f d).app C) =
    ((assembleMap (D := PD (m+1)) (pdOpenComparison p f N (n+1))).f d).app C ≫
      ((liftOpenStep p f N n).app C).f d
  erw [assembleMap_app (D := PD m) (pdOpenComparison p f N n) d C,
    assembleMap_app (D := PD (m+1)) (pdOpenComparison p f N (n+1)) d C]
  exact congrArg (fun z => z.f d) (NatTrans.congr_app (pdOpenComparison_step p f N n) C)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
