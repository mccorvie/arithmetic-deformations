module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceContraction
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.BaseOpen.SingleRing
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. Equivariant maps on the integral fixed
complex and independence of the chosen vertex of the nerve. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open CategoryTheory CategoryTheory.Pretriangulated CochainComplex
open PrimeComparison ArtinSchreier FiniteFixed HomologicalComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u

variable {X Y Z : CosimplicialObject CommRingCat.{u}}
    (φ : X ⟶ X) (ψ : Y ⟶ Y) (χ : Z ⟶ Z)

/-- The integral Frobenius fibre in the universe of étale sections. -/
@[expose] public def fixedObject : DerivedCategory AddCommGrpCat.{u+1} :=
  FiniteFixed.lift.{u}.obj (mappingCocone (𝟙 _ - cochains.map φ))

private theorem square (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ) :
    cochains.map φ ≫ cochains.map f = cochains.map f ≫ cochains.map ψ := by
  rw [← Functor.map_comp, ← Functor.map_comp, hf]

/-- Effect of an equivariant map on the fixed complex. -/
public def induced (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ) :
    fixedObject φ ⟶ fixedObject ψ :=
  FiniteFixed.lift.map (fibreMap _ _ _ (square φ ψ f hf))

/-- The value on an equivariant map, allowing any proof of the
corresponding square of cochains. -/
public theorem induced_eq (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ)
    (h : cochains.map φ ≫ cochains.map f = cochains.map f ≫ cochains.map ψ) :
    induced φ ψ f hf = FiniteFixed.lift.map (fibreMap _ _ _ h) := by
  unfold induced
  exact congrArg FiniteFixed.lift.map
    (show fibreMap _ _ _ (square φ ψ f hf) = fibreMap _ _ _ h from rfl)

/-- Identities give identities on the fixed fibre. -/
public theorem induced_id : induced φ φ (𝟙 X) (by simp) = 𝟙 _ := by
  unfold induced fixedObject
  have hh (f : _ ⟶ _) (hf : cochains.map φ ≫ f = f ≫ cochains.map φ) (he : f = 𝟙 _) :
      FiniteFixed.lift.map (fibreMap (cochains.map φ) _ f hf) = 𝟙 _ := by
    subst f
    rw [fibreMap_id, CategoryTheory.Functor.map_id]
  exact hh _ _ (cochains.map_id X)

/-- Composition of the integral maps before reduction. -/
public theorem induced_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : φ ≫ f = f ≫ ψ)
    (hg : ψ ≫ g = g ≫ χ) :
    induced φ ψ f hf ≫ induced ψ χ g hg =
      induced φ χ (f ≫ g) (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]) := by
  unfold induced fixedObject
  rw [← Functor.map_comp, ← fibreMap_comp]
  simp only [Functor.map_comp]

/-- A quasi-isomorphism on the underlying alternating complex suffices. -/
public theorem induced_iso (f : X ⟶ Y) (hf : φ ≫ f = f ≫ ψ)
    (hq : QuasiIso (cochains.map f)) : IsIso (induced φ ψ f hf) := by
  simp only [induced, fixedObject, FiniteFixed.lift, Functor.comp_map, isIso_Q_map_iff_quasiIso,
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology]
  exact BaseOpen.quasiIso_cocone _ _ _ (sub_comm _ _ _ (square φ ψ f hf)) hq

variable (I : Type u) {E : Type u} [CommRing E] (F : E →+* E)
/-- The constant diagram endomorphism induced by a coefficient endomorphism. -/
@[expose, implicit_reducible] public def constant :
    (Functor.const SimplexCategory).obj (CommRingCat.of E) ⟶
      (Functor.const SimplexCategory).obj (CommRingCat.of E) :=
  (Functor.const SimplexCategory).map (CommRingCat.ofHom F)

/-- The nerve computes the same integral fixed complex as the single ring. -/
public theorem diagonal_iso [Nonempty I] :
    IsIso (induced (constant F) (post I F) (diagonal I E) (diagonal_post I F).symm) := by
  apply induced_iso
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  exact (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr (quasiIso_diagonal E I U)

variable {I}

/-- Integral evaluations on any two vertices coincide. In particular
their images agree simultaneously under all derived coefficient reductions. -/
public theorem pick_eq (i j : I) :
    induced (post I F) (constant F) (pick E i) (post_pick I F i) =
    induced (post I F) (constant F) (pick E j) (post_pick I F j) := by
  have : Nonempty I := ⟨i⟩
  have := diagonal_iso I F
  apply (cancel_epi (induced (constant F) (post I F) (diagonal I E) (diagonal_post I F).symm)).mp
  have h (k : I) :
      induced (constant F) (post I F) (diagonal I E) (diagonal_post I F).symm ≫
        induced (post I F) (constant F) (pick E k) (post_pick I F k) = 𝟙 _ := by
    rw [induced_comp]
    exact induced_id _
  exact (h i).trans (h j).symm

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
