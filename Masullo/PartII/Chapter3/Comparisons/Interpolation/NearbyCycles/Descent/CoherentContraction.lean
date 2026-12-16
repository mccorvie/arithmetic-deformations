module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentAugment
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. On the refinements of X a vertex on X
supplies a coherent contraction by transport along each arrow out of X. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite SSet
open scoped Simplicial
universe u

variable {C : Type (u+1)} [Category.{u} C] (V : C ⥤ Type u) (A : C ⥤ CommRingCat.{u})
    (X : C) (i : V.obj X)

private def slide (a : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op a)) :
    (resolution V A X).obj a ⟶ (resolution V A X).obj a :=
  CommRingCat.ofHom <| assemble V A X a (fun Y f v ↦ value V A a f (fun j ↦
    if (stdSimplex.objEquiv s).toOrderHom j = 1 then v j else V.map f i)) (by
      intro Y Z f g v x
      refine Eq.trans (x.property Y Z f g (fun j ↦
        if (stdSimplex.objEquiv s).toOrderHom j = 1 then v j else V.map f i)) ?_
      apply congrArg (x.val Z (f ≫ g))
      funext j
      dsimp only
      split
      · rfl
      · rw [V.map_comp]
        rfl)

private theorem slide_zero (a : SimplexCategory) :
    slide V A X i a (stdSimplex.const 1 0 (op a)) =
      (project V A X i ≫ (augmentation V A).app X).app a := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply ext
  intro Y f v
  change x.val Y f (fun j ↦ if (0 : Fin 2) = 1 then v j else V.map f i) =
    (A.map f).hom (x.val X (𝟙 X) (fun _ ↦ i))
  have h := x.property X Y (𝟙 X) f (fun _ ↦ i)
  rw [Category.id_comp] at h
  simpa only [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)] using h.symm

private theorem slide_one (a : SimplexCategory) :
    slide V A X i a (stdSimplex.const 1 1 (op a)) = 𝟙 _ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply ext
  intro Y f v
  change x.val Y f (fun j ↦ if (1 : Fin 2) = 1 then v j else V.map f i) = x.val Y f v
  simp only [ite_true]

private theorem slide_natural {a b : SimplexCategory} (θ : a ⟶ b)
    (s : (Δ[1] : SSet.{0}).obj (op b)) :
    (resolution V A X).map θ ≫ slide V A X i b s =
      slide V A X i a ((Δ[1] : SSet.{0}).map θ.op s) ≫ (resolution V A X).map θ := rfl

/-- A vertex on each test gives an objectwise quasi-isomorphism even
though the vertex itself need not vary functorially. -/
public theorem quasiIso_augmentation [Nonempty (V.obj X)]
    {B : Type*} [Category* B] [Abelian B] (W : CommRingCat.{u+1} ⥤ B) :
    QuasiIso ((alternatingCofaceMapComplex B).map
      (Functor.whiskerRight ((augmentation V A).app X) W)) := by
  obtain ⟨k⟩ := ‹Nonempty (V.obj X)›
  apply homotopyEquivalences_le_quasiIso _ (.up ℕ)
  apply homotopyEquivalences_alternatingCofaceMapComplex_map
  refine ⟨Functor.whiskerRight (project V A X k) W, ?_, ?_⟩
  · erw [← Functor.whiskerRight_comp, augmentation_project, Functor.whiskerRight_id']
    exact Relation.EqvGen.refl _
  · erw [← Functor.whiskerRight_comp]
    apply Relation.EqvGen.rel
    refine ⟨fun a s ↦ W.map (slide V A X k a s), ?_, ?_, ?_⟩
    · intro a b θ s
      exact (W.map_comp _ _).symm.trans
        ((congrArg W.map (slide_natural V A X k θ s)).trans (W.map_comp _ _))
    · intro a
      exact congrArg W.map (slide_zero V A X k a)
    · intro a
      exact (congrArg W.map (slide_one V A X k a)).trans (W.map_id _)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
