module

public import Masullo.AppendixA.Relative.Construction.ReadWeight

/-! Evaluation of the chosen relative chain algebra before normalization. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.AW

open CategoryTheory AlgebraicTopology Masullo.ADII.Higher Masullo.ADII.Higher.Weighted
open Masullo.ADII.Scholze.RelativeAlgebra
open scoped Simplicial

variable {B : Type} [CommRing B] (X : SimplexCategory ⥤ CommAlgCat.{0} B)
local notation "oneI" => FintypeCat.of (Fin 1)
local notation "twoI" => FintypeCat.of (Fin 1 ⊕ Fin 1)
local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat B)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "coeff" => SimplexWeights.coefficients
local notation "DX" => X ⋙ DiscreteAlgebras.embed (discrete B)

local notation "AltX" => HomologicalComplex.extend
  (CategoryTheory.Functor.obj (Alt) (CategoryTheory.Functor.obj (modules B) X)) emb
local notation "e₀" => (Function.Embedding.mk Fin.elim0 (fun x => Fin.elim0 x) : emptyI ↪ oneI)
variable (D : WeightDiagram (CommRingCat.of B)) (W : D.Products)
variable (O : D.toSimplexWeights.Operations)
local notation "s" => HomotopyEquiv.inv (WeightDiagram.simplexEquiv D oneI ⟨0⟩)
local notation "Alg" => CategoryTheory.Functor.obj (SimplexWeights.functor _ O) (DX)

theorem weight_unit (hu : O.unit = D.unit) :
    readAlt X 0 ((weightEvaluation B X oneI (s)).f 0
      ((((Alg).rename e₀).f 0) (Alg).unit)) = 1 := by
  erw [read_weight]
  unfold sample
  change ((discrete B).value (X.obj ⦋0⦌) oneI).hom ((1:ℤ) •
    projection (D.K oneI) ((DX) ⋙ coeff oneI) 0 0 0 rfl ⦋0⦌
    (((D.toSimplexWeights.rename e₀).app (DX)).f 0 (O.unit (DX)))
    (((s).f 0).app _ (simplexChainGen B (𝟙 ⦋0⦌)))) = 1
  rw [one_smul, hu, WeightDiagram.Products.projection_rename, D.projection_unit]
  have hv : (show B from ((D.ε emptyI).f 0).app ⦋0⦌
      (((D.pull e₀).f 0).app ⦋0⦌ (((s).f 0).app _ (simplexChainGen B (𝟙 ⦋0⦌))))) = 1 := by
    change ((((s) ≫ D.pull e₀ ≫ D.ε emptyI).f 0).app ⦋0⦌ (simplexChainGen B (𝟙 ⦋0⦌))) = (1 : B)
    rw [D.pull_ε, D.simplexEquiv_inv_ε]
    exact simplexChainsAugmentation_gen B _
  erw [hv, one_smul]
  exact (ConcreteCategory.congr_hom ((discrete B).injection (X.obj ⦋0⦌) e₀)
    ((DX).obj ⦋0⦌).unit).trans ((discrete B).unit_value _)

/-- The binary comparison obtained by cutting the standard simplex
in the product weight. -/
def binary : (D.toSimplexWeights.level twoI).obj (DX) ⟶ AltX := by
  have := D.bounded twoI ⟨Sum.inl 0⟩
  exact weightEvaluation B X twoI (comparison (pulled (W.pair oneI oneI) (s) (s)))

theorem weight_product (hm : O.mul = W.mul)
    (p q : ℕ) (x : ((Alg).level oneI).X p) (y : ((Alg).level oneI).X q) :
    readAlt X (p+q) ((binary X D W).f (p+q : ℕ)
      ((((Alg).level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom
        ((Alg).mul oneI oneI p q x y))) =
      (X.map (front (show p+q=p+q from rfl))).hom
        (readAlt X p ((weightEvaluation B X oneI (s)).f p x)) *
      (X.map (back (show p+q=p+q from rfl))).hom
        (readAlt X q ((weightEvaluation B X oneI (s)).f q y)) := by
  have := D.bounded twoI ⟨Sum.inl 0⟩
  unfold binary
  erw [read_weight, read_weight_map, read_weight_map]
  change ((discrete B).value (X.obj ⦋p+q⦌) twoI).hom
    (sample (X := (DX) ⋙ coeff twoI) _
      (p+q) ((((total (D.K twoI)).obj ((DX) ⋙ coeff twoI)).XIsoOfEq (Nat.cast_add p q).symm).hom
        (O.mul (DX) oneI oneI p q x y))) = _
  rw [hm, WeightDiagram.Products.mul]
  erw [sample_product (X := (DX) ⋙ coeff oneI) (Y := (DX) ⋙ coeff oneI)
    (Z := (DX) ⋙ coeff twoI) _ _ _ (W.rep oneI oneI)
      (coefficientPairing (DX) oneI oneI) p q x y
        (fun a n hn => (discrete B).zero_off (X.obj a) oneI n hn)]
  exact (discrete B).mul_value _ oneI oneI _ _

/-- Comparison data for the external product: signed singleton comparison
and a binary comparison to the same alternating cochains. -/
@[expose] def IsCup (A : ChainAlgebra (CommRingCat.of B)) (f : A.level oneI ⟶ AltX) : Prop :=
  readAlt X 0 (f.f 0 (((A.rename e₀).f 0) A.unit)) = 1 ∧
  ∃ g : A.level twoI ⟶ AltX,
    ∀ (p q : ℕ) (x : (A.level oneI).X p) (y : (A.level oneI).X q),
      readAlt X (p+q) (g.f (p+q : ℕ)
        (((A.level twoI).XIsoOfEq (Nat.cast_add p q).symm).hom (A.mul oneI oneI p q x y))) =
        (X.map (front (show p+q=p+q from rfl))).hom (readAlt X p (f.f p x)) *
        (X.map (back (show p+q=p+q from rfl))).hom (readAlt X q (f.f q y))

/-- The particular comparison used by the relative chain model carries
the unit to one, and the external product to the Alexander–Whitney cup
product by the paired weight comparison. -/
theorem toAlternating_isCup :
    IsCup X ((functor B).obj X) ((toAlternating B).app X) :=
  of_weightPresentation B X (IsCup X) fun D W O hu hm =>
    ⟨weight_unit X D O hu, binary X D W, weight_product X D W O hm⟩

end Masullo.ADI.Scholze.Construction.AW
