module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.CanonicalSquare

/-! Compatibility on the actual crystalline opens of the chosen liftings. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

private theorem compare_conjugate {J E F : Type*} [Category* J] [Category* E] [Category* F]
    {A B C : J ⥤ E} {A' B' C' : J ⥤ F} {H : F ⥤ E}
    (u : A ⟶ A' ⋙ H) (v : B ⟶ B' ⋙ H) (a : A ⟶ B) (b : A' ⟶ B')
    (eq : u ≫ Functor.whiskerRight b H = a ≫ v) (i : B ≅ C) (j : B' ≅ C') :
    u ≫ Functor.whiskerRight (b ≫ j.hom) H =
      (a ≫ i.hom) ≫ i.inv ≫ v ≫ Functor.whiskerRight j.hom H := by
  rw [Functor.whiskerRight_comp, ← Category.assoc, eq,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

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
local instance openStepFact : Fact p.val.Prime := ⟨p.property⟩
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
local notation "rs" => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (Ideal.Quotient.factorPow Iₚ ι)) (ComplexShape.up ℕ)
local notation "T'" => Situation07MW.crystallineThickening (canonicalLifting p f N (n+1))
local notation "e'" => Iso.commRingCatIsoToRingEquiv
  (Iso.symm (Scheme.ΓSpecIso (CommRingCat.of (R (m+1)))))

/-- The transition of PD cochain diagrams on the restricted liftings. -/
@[expose] public def liftOpenStep :
    r (m+1) ⋙ openPDForms T' e' ⟶ (r m ⋙ openPDForms T e) ⋙ rs :=
  (liftOpenIso p f N (n+1)).inv ≫ liftFormsStep p f ι ≫
    Functor.whiskerRight (liftOpenIso p f N n).hom rs

/-- In ordinary coordinates this map is the actual crystalline action
on the restrictions of the thickenings. -/
public theorem liftOpenStep_apply {d : ℕ}
    (x : ((r (m+1) ⋙ openPDForms T' e').obj C).X d) :
    ((liftOpenStep p f N n).app C).f d x =
      ((liftOpenIso p f N n).hom.app C).f d
        (canonicalOpenAction p f N n C d (((liftOpenIso p f N (n+1)).inv.app C).f d x)) := by
  exact congrArg (((liftOpenIso p f N n).hom.app C).f d)
    (canonicalOpenAction_apply p f N n C (((liftOpenIso p f N (n+1)).inv.app C).f d x)).symm

/-- The comparison into PD forms on the restricted crystalline lifting. -/
@[expose] public def pdOpenComparison :
    chartPD p f N m ⟶ r m ⋙ openPDForms T e :=
  toLiftForms p f N m ≫ (liftOpenIso p f N n).hom

/-- The finite PD quotient comparison is compatible with crystalline restriction. -/
public theorem pdOpenComparison_step :
    chartPDStep p N ι f ≫ Functor.whiskerRight (pdOpenComparison p f N n) rs =
      pdOpenComparison p f N (n+1) ≫ liftOpenStep p f N n := by
  exact compare_conjugate (chartPDStep p N ι f) (liftFormsStep p f ι)
    (toLiftForms p f N (m+1)) (toLiftForms p f N m) (toLiftForms_reduction p f N ι)
    (liftOpenIso p f N (n+1)) (liftOpenIso p f N n)

/-- The comparison to the PD forms on restricted liftings is a quasi-isomorphism. -/
public theorem pdOpenComparison_quasiIso :
    QuasiIso ((pdOpenComparison p f N n).app C) :=
  (quasiIso_iff_comp_right ((toLiftForms p f N m).app C)
    (((liftOpenIso p f N n).app C).hom)).mpr (toLiftForms_quasiIso p f N m C)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
