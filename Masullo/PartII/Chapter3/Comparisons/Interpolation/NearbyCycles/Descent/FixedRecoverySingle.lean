module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryBottom
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryTransfer

/-! Complete II.3.8.4.1. Comparison of the alternating complex
and the total complex of the single presheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
open CategoryTheory Limits Opposite HomologicalComplex CochainComplex AlgebraicTopology Generic
attribute [local instance] AffineCris.cochainSigns
universe u

variable {C : Type (u+1)} [Category.{u} C] (S : SimplexCategory ⥤ Cᵒᵖ)
    (M : Cᵒᵖ ⥤ AddCommGrpCat.{u+1})

private def place (a : SimplexCategory) :
    (single₀ _).obj (M.obj (S.obj a)) ≅ ((single₀ _).obj M).asFunctor.obj (S.obj a) :=
  ((singleMapHomologicalComplex ((evaluation _ _).obj (S.obj a)) (.up ℕ) 0).app M).symm

private def places : (S ⋙ M) ⋙ single₀ _ ≅ S ⋙ ((single₀ _).obj M).asFunctor :=
  NatIso.ofComponents (place S M) (by
    intro a b θ
    apply from_single_hom_ext
    rfl)

private theorem places_natural (g : M ⟶ M) :
    Functor.whiskerRight (Functor.whiskerLeft S g) (single₀ _) ≫ (places S M).hom =
      (places S M).hom ≫ restrictMap S ((single₀ _).map g) := by
  apply NatTrans.ext
  funext a
  apply from_single_hom_ext
  rfl

/-- Include alternating cochains into total cochains on the single
complex, with the extension in the presheaf category. -/
public def singleEdge :
    (alternatingCofaceMapComplex _).obj (S ⋙ M) ⟶
      (totalCochains _).obj (S ⋙ ((single₀ _).obj M).asFunctor) :=
  bottom.app (S ⋙ M) ≫ (totalCochains _).map (places S M).hom

/-- The inclusion is a quasi-isomorphism. -/
public theorem singleEdge_quasi : QuasiIso (singleEdge S M) := by
  have := bottom_quasi (S ⋙ M)
  unfold singleEdge
  infer_instance

/-- Endomorphisms of the presheaf act compatibly on both complexes. -/
public theorem singleEdge_natural (g : M ⟶ M) :
    (alternatingCofaceMapComplex _).map (Functor.whiskerLeft S g) ≫ singleEdge S M =
      singleEdge S M ≫ (totalCochains _).map (restrictMap S ((single₀ _).map g)) := by
  unfold singleEdge
  erw [← Category.assoc, bottom.naturality, Category.assoc, Category.assoc]
  exact congrArg (bottom.app (S ⋙ M) ≫ ·)
    (((totalCochains _).map_comp _ _).symm.trans
      ((congrArg (totalCochains _).map (places_natural S M g)).trans
        ((totalCochains _).map_comp _ _)))

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedRecovery
