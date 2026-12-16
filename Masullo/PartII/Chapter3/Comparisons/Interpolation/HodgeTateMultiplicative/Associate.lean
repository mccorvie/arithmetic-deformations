module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateMultiplicative.Diagram
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! Extending a binary pairing through sheafification. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory Limits
universe u v w

variable {S : Type v} [Category.{w} S]
    {F G H F' G' H' : Sᵒᵖ ⥤ Type u}

/-- A natural operation on sections gives a pairing of presheaves of sets. -/
@[expose] public def pairing (m : ∀ U, F.obj U → G.obj U → H.obj U)
    (h : ∀ {U V} (i : U ⟶ V) (x : F.obj U) (y : G.obj U),
      H.map i (m U x y) = m V (F.map i x) (G.map i y)) :
    F ⨯ G ⟶ H where
  app U := ↾fun t => m U ((prod.fst : F ⨯ G ⟶ F).app U t) ((prod.snd : F ⨯ G ⟶ G).app U t)
  naturality U V i := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    exact (congrArg₂ (m V) (ConcreteCategory.congr_hom ((prod.fst : F ⨯ G ⟶ F).naturality i) t)
      (ConcreteCategory.congr_hom ((prod.snd : F ⨯ G ⟶ G).naturality i) t)).trans (h i _ _).symm

/-- The pairing of sheaves induced by a pairing of presheaves. -/
public def associatePair (J : GrothendieckTopology S) [HasSheafify J (Type u)]
    (m : F ⨯ G ⟶ H) :
    (presheafToSheaf J _).obj F ⨯ (presheafToSheaf J _).obj G ⟶
      (presheafToSheaf J _).obj H :=
  inv (prodComparison (presheafToSheaf J _) F G) ≫ (presheafToSheaf J _).map m

/-- A multiplicative comparison remains multiplicative on the associated sheaves. -/
public theorem associatePair_natural (J : GrothendieckTopology S) [HasSheafify J (Type u)]
    (m : F ⨯ G ⟶ H) (n : F' ⨯ G' ⟶ H')
    (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H')
    (h : m ≫ c = prod.map a b ≫ n) :
    associatePair J m ≫ (presheafToSheaf J _).map c =
      prod.map ((presheafToSheaf J _).map a) ((presheafToSheaf J _).map b) ≫
        associatePair J n := by
  rw [associatePair, associatePair, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    ← Category.assoc, prodComparison_inv_natural, Category.assoc]

end Masullo.ADIV.PrimeComparison.HodgeTateCup
