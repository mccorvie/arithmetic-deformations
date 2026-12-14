module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Total
public import Masullo.PartI.Chapter3.Absolute.Frobenius.StarAugmentation
public import Masullo.PartI.Chapter3.Absolute.Frobenius.CechFrobenius

/-! Complete I.3.5.2.2. The two completed augmentation squares. -/

noncomputable section
namespace Masullo.ADII.Scholze.FrobeniusTotal
open CategoryTheory Masullo.ADII.Affine ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "F(" p ")" => hCompletion ⋙ modulePrimeCompletion p
local notation "T(" p ")" => ModuleCat.restrictScalars (qPow (p : ℕ))
local notation "G(" p ")" => (F(p)) ⋙ (T(p))
local notation "Hh" => hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "P(" p ")" => Functor.mapHomologicalComplex (modulePrimeCompletion p) (ComplexShape.up ℕ)
local notation "σC(" p ")" => Functor.mapHomologicalComplex (T(p)) (ComplexShape.up ℕ)

variable (p : Nat.Primes) {l : ℕ} {R : Type} [CommRing R] [Algebra S R]
  (U : ToricPresentation l R)
attribute [local instance] affineTensorSigns

private theorem paste_column {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] (F G : C₁ ⥤ C₂)
    {X Y Z : C₁} (f : X ⟶ Y) (g : Y ⟶ Z) (m : X ⟶ Z) (e : m = f ≫ g)
    (u : F.obj X ⟶ G.obj X) (v : F.obj Y ⟶ G.obj Y) (w : F.obj Z ⟶ G.obj Z)
    (hf : F.map f ≫ v = u ≫ G.map f) (hg : F.map g ≫ w = v ≫ G.map g) :
    F.map m ≫ w = u ≫ G.map m := by
  rw [e, F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private theorem eta_f (b : ℕ) :
    (F(p)).map (U.eta.f b) ≫ (totalFrobenius p U).f b =
      (FrobeniusK.cochain p U).f b ≫ (G(p)).map (U.eta.f b) :=
  paste_column (F(p)) (G(p)) (firstColumn U b)
    (U.bicomplex.ιTotal (.up ℕ) 0 b b (Nat.zero_add b)) (U.eta.f b)
    (eta_firstColumn U b) ((FrobeniusK.cochain p U).f b)
    (component p U 0 b) ((totalFrobenius p U).f b)
    (firstColumn_phi p U b) (ιTotal_frobenius p U 0 b b (Nat.zero_add b))

/-- Paper: Proposition I.3.5.2.2, p. 101. The completed toric augmentation
intertwines the Jackson and total cochain actions. -/
public theorem eta_frobenius :
    (P(p)).map ((Hh).map U.eta) ≫ totalFrobenius p U =
      FrobeniusK.cochain p U ≫ (σC(p)).map ((P(p)).map ((Hh).map U.eta)) := by
  apply HomologicalComplex.hom_ext
  intro b
  exact eta_f p U b

/-- Paper: Proposition I.3.5.2.2, p. 101. The other augmentation square
with the specified Čech cochain action, before localization. -/
public theorem iota_cechFrobenius :
    (P(p)).map ((Hh).map U.iota) ≫ totalFrobenius p U =
      cechFrobenius p U ≫ (σC(p)).map ((P(p)).map ((Hh).map U.iota)) := by
  rw [cechFrobenius_formula]
  exact iota_frobenius p U

end Masullo.ADII.Scholze.FrobeniusTotal
