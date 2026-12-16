module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Fibre

/-! Complete II.3.8.3.1. Cup and wedge on the sections of the
module-valued sheaves on the special fibre. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

section Products
variable {D : Type*} [Category* D] [HasBinaryProducts D]
    {A B C A' B' C' X Y Z X' Y' Z' : D}

private theorem move_inv (e : A ≅ X) (f : A' ≅ X')
    (a : A ⟶ A') (b : X ⟶ X') (ha : a ≫ f.hom = e.hom ≫ b) :
    e.inv ≫ a = b ≫ f.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem move_mul (i : A ≅ X) (j : B ≅ Y) (k : C ≅ Z)
    (i' : A' ≅ X') (j' : B' ≅ Y') (k' : C' ≅ Z')
    (m : A ⨯ B ⟶ C) (n : A' ⨯ B' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')
    (ha : a ≫ i'.hom = i.hom ≫ x) (hb : b ≫ j'.hom = j.hom ≫ y)
    (hc : c ≫ k'.hom = k.hom ≫ z) (h : m ≫ c = prod.map a b ≫ n) :
    (prod.map i.inv j.inv ≫ m ≫ k.hom) ≫ z =
      prod.map x y ≫ prod.map i'.inv j'.inv ≫ n ≫ k'.hom := by
  rw [Category.assoc, Category.assoc, ← hc, ← Category.assoc m, h, Category.assoc,
    prod.map_map_assoc, prod.map_map_assoc, move_inv i i' a x ha, move_inv j j' b y hb]

end Products

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "gₚ" => fibreToScheme p f
local notation "Rₓ" => etaleRings f
local notation "Mₓ" => etalePresentation f N p

local notation "U" => underlyingSheaf C (adamsFibre p f)
local notation "forms" n:arg => twistedForms p Rₓ n
local notation "classes" n:arg => classPresheaf Rₓ Mₓ n
local notation "ιC" => chartUnderlying gₚ C

/-- The wedge on the underlying sections of the twisted forms, induced
by the chart-level wedge. -/
public def moduleWedge (i j : ℕ) :
    (U).obj ((chartModules gₚ C).obj (forms i)) ⨯
      (U).obj ((chartModules gₚ C).obj (forms j)) ⟶
      (U).obj ((chartModules gₚ C).obj (forms (i+j))) :=
  prod.map ((ιC).inv.app (forms i)) ((ιC).inv.app (forms j)) ≫
    fibrePair gₚ (wedgePair Rₓ Mₓ i j) ≫ (ιC).hom.app (forms (i+j))

/-- The cup product on the underlying sections of the sheaves of Cartier
classes, induced by the chart-level cup product. -/
public def moduleCup (i j : ℕ) :
    (U).obj ((chartModules gₚ C).obj (classes i)) ⨯
      (U).obj ((chartModules gₚ C).obj (classes j)) ⟶
      (U).obj ((chartModules gₚ C).obj (classes (i+j))) :=
  prod.map ((ιC).inv.app (classes i)) ((ιC).inv.app (classes j)) ≫
    fibrePair gₚ (cupPair Rₓ Mₓ i j) ≫ (ιC).hom.app (classes (i+j))

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Multiplicativity of the
actual module comparison on the small étale site for the sheaves
obtained from the affine diagrams. -/
public theorem moduleComparison_mul (i j : ℕ) :
    moduleWedge f N p i j ≫ (U).map (fibreComparison f N p (i+j)).hom =
      prod.map ((U).map (fibreComparison f N p i).hom)
        ((U).map (fibreComparison f N p j).hom) ≫ moduleCup f N p i j :=
  move_mul ((ιC).app (forms i)) ((ιC).app (forms j)) ((ιC).app (forms (i+j)))
    ((ιC).app (classes i)) ((ιC).app (classes j)) ((ιC).app (classes (i+j)))
    _ _ _ _ _ _ _ _ (fibreComparison_forget f N p i) (fibreComparison_forget f N p j)
    (fibreComparison_forget f N p (i+j)) (fibreComparison_mul f N p i j)

end Masullo.ADIV.PrimeComparison.HodgeTateCup
