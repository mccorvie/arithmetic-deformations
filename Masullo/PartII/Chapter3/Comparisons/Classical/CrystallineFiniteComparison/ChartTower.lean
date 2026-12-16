module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ChartScalars
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-! Inverse systems obtained by restricting the derived chart limits to a common base. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
universe u
local notation:max "res" f:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars f)

section
variable {S R D : Type u} [CommRing S] [CommRing R] [CommRing D]
  (q : S →+* R) (r : R →+* D)
  {X X' : DerivedCategory (ModuleCat.{u+1} R)} {Y Y' : DerivedCategory (ModuleCat.{u+1} D)}

/-- Restrict a semilinear map of large derived objects to the common base. -/
@[expose] def chartOverBase (a : X ⟶ (res r).obj Y) :
    (res q).obj X ⟶ (res (r.comp q)).obj Y :=
  (res q).map a ≫ (derivedRestrictScalarsCompIso.{u,u+1} q r).hom.app Y

theorem chartOverBase_square (a : X ⟶ (res r).obj Y) (b : X' ⟶ (res r).obj Y')
    (i : X ⟶ X') (j : Y ⟶ Y') (h : a ≫ (res r).map j = i ≫ b) :
    chartOverBase q r a ≫ (res (r.comp q)).map j = (res q).map i ≫ chartOverBase q r b := by
  let c := derivedRestrictScalarsCompIso.{u,u+1} q r
  rw [chartOverBase, chartOverBase, Category.assoc, ← c.hom.naturality j, ← Category.assoc,
    Functor.comp_map, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

end

variable {C : Type u} [SmallCategory C] {S : Type u} [CommRing S] (I : Ideal S)
local notation:max "R" n:arg => S ⧸ I ^ (n+1)
local notation:max "q" n:arg => Ideal.Quotient.mk (I ^ (n+1))
local notation:max "r" n:arg => Ideal.Quotient.factorPow I (Nat.le_succ (n+1))
local notation:max "V" n:arg => Functor.obj (Functor.whiskeringRight C _ _)
  (ModuleCat.restrictScalars (r n))

/-- The tower on the derived chart limits over the base ring. -/
@[expose] def chartTower (U : ∀ n : ℕ, CochainComplex.Plus (C ⥤ ModuleCat.{u+1} (R n)))
    (t : ∀ n : ℕ, U (n+1) ⟶ (V n).mapCochainComplexPlus.obj (U n)) : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} S) :=
  Functor.ofOpSequence (X := fun n => (res (q n)).obj (chartLimit (U n)))
    (fun n => chartOverBase (q (n+1)) (r n) (chartLimitStep (r n) (t n)))

/-- A compatible sequence of quasi-isomorphisms of the diagrams gives a
natural isomorphism of the towers of derived limits. -/
def chartTowerIso (X Y : ∀ n : ℕ, CochainComplex.Plus (C ⥤ ModuleCat.{u+1} (R n)))
  (a : ∀ n : ℕ, X (n+1) ⟶ (V n).mapCochainComplexPlus.obj (X n))
  (b : ∀ n : ℕ, Y (n+1) ⟶ (V n).mapCochainComplexPlus.obj (Y n))
    (i : ∀ n : ℕ, X n ⟶ Y n) (hi : ∀ n : ℕ, QuasiIso (i n).hom)
    (h : ∀ n : ℕ, a n ≫ (V n).mapCochainComplexPlus.map (i n) = i (n+1) ≫ b n) :
    chartTower I X a ≅ chartTower I Y b := by
  have (n : ℕ) : IsIso (chartLimitMap (i n)) := chartLimitMap_isIso _ (hi n)
  let e := fun n => (res (q n)).mapIso (asIso (chartLimitMap (i n)))
  let α : chartTower I X a ⟶ chartTower I Y b :=
    NatTrans.ofOpSequence (fun n => (e n).hom) (fun n => by
      unfold chartTower
      erw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ]
      exact chartOverBase_square (q (n+1)) (r n) _ _ _ _
        (chartLimitStep_square (r n) (a n) (b n) (i (n+1)) (i n) (h n)))
  exact NatIso.ofComponents (fun n => e n.unop) (fun k => α.naturality k)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
