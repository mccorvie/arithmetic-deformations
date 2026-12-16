module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Inverse
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Etale

/-! Complete II.3.8.3.1 on the étale site of the Adams special fibre,
using the chart description of both graded objects. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

section Operation

variable {X Y : Scheme.{u}} (g : Y ⟶ X)
  {F G H F' G' H' : X.AffineEtaleᵒᵖ ⥤ Type u}

/-- Product induced by a pairing on the charts. -/
public def fibrePair (m : F ⨯ G ⟶ H) :
    (chartInverseImage g).obj F ⨯ (chartInverseImage g).obj G ⟶
      (chartInverseImage g).obj H :=
  inv (prodComparison (chartInverseImage g) F G) ≫ (chartInverseImage g).map m

private theorem fibrePair_natural (m : F ⨯ G ⟶ H) (n : F' ⨯ G' ⟶ H')
    (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : m ≫ c = prod.map a b ≫ n) :
    fibrePair g m ≫ (chartInverseImage g).map c =
      prod.map ((chartInverseImage g).map a) ((chartInverseImage g).map b) ≫
        fibrePair g n := by
  rw [fibrePair, fibrePair, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    ← Category.assoc, prodComparison_inv_natural, Category.assoc]

end Operation

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G) (p : Nat.Primes)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "gₚ" => fibreToScheme p f
local notation "Rₓ" => etaleRings f
local notation "Mₓ" => etalePresentation f N p

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. On the special fibre's
small étale site, compare the sheaves defined by twisted completed forms
and by the Cartier cohomology of the affine Adams diagrams. -/
@[expose] public def fibreComparison (j : ℕ) :
    (chartModules gₚ C).obj (twistedForms p Rₓ j) ≅
      (chartModules gₚ C).obj (classPresheaf Rₓ Mₓ j) :=
  (chartModules gₚ C).mapIso (comparisonIso Rₓ Mₓ j)

/-- The same chart maps on sections, extended to the special fibre. -/
public def fibreComparisonSets (j : ℕ) :
    (chartInverseImage gₚ).obj (twistedForms p Rₓ j ⋙ forget _) ≅
      (chartInverseImage gₚ).obj (classPresheaf Rₓ Mₓ j ⋙ forget _) :=
  (chartInverseImage gₚ).mapIso (comparisonSets Rₓ Mₓ j)

/-- Paper: Complete Theorem II.3.8.3.1, p. 209. Multiplicativity on
the full étale site of the special fibre for the chart-defined sheaves. -/
public theorem fibreComparison_mul (i j : ℕ) :
    fibrePair gₚ (wedgePair Rₓ Mₓ i j) ≫ (fibreComparisonSets f N p (i+j)).hom =
      prod.map (fibreComparisonSets f N p i).hom (fibreComparisonSets f N p j).hom ≫
        fibrePair gₚ (cupPair Rₓ Mₓ i j) :=
  fibrePair_natural gₚ _ _ _ _ _ (comparisonSets_mul Rₓ Mₓ i j)

/-- On the small étale site of the special fibre, the identification of
the two extensions carries the module comparison to the set comparison. -/
public theorem fibreComparison_forget (j : ℕ) :
    (fibreComparisonSets f N p j).hom ≫ (chartUnderlying gₚ C).hom.app (classPresheaf Rₓ Mₓ j) =
      (chartUnderlying gₚ C).hom.app (twistedForms p Rₓ j) ≫
        (underlyingSheaf C _).map (fibreComparison f N p j).hom :=
  (chartUnderlying gₚ C).hom.naturality (comparisonIso Rₓ Mₓ j).hom

end Masullo.ADIV.PrimeComparison.HodgeTateCup
