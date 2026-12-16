module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ChoiceNerve
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial

/-! Complete II.3.8.4.1. The nerve of a nonempty set of choices
contracts onto any choice, also after applying a coefficient functor. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite SSet
open scoped Simplicial
universe u

variable {I : Type u} (E : Type u) [CommRing E]

private def slide (i : I) (a : SimplexCategory) (s : (Δ[1] : SSet.{0}).obj (op a)) :
    (nerve I E).obj a ⟶ (nerve I E).obj a :=
  CommRingCat.ofHom (RingHom.pi fun v : Fin (a.len+1) → I ↦
    Pi.evalRingHom (fun _ : Fin (a.len+1) → I ↦ E)
      (fun j ↦ if (stdSimplex.objEquiv s).toOrderHom j = 1 then v j else i))

private theorem slide_zero (i : I) (a : SimplexCategory) :
    slide E i a (stdSimplex.const 1 0 (op a)) = (pick E i ≫ diagonal I E).app a := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  funext v
  change x (fun j ↦ if (0 : Fin 2) = 1 then v j else i) = x (fun _ ↦ i)
  simp only [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide)]

private theorem slide_one (i : I) (a : SimplexCategory) :
    slide E i a (stdSimplex.const 1 1 (op a)) = 𝟙 _ := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  funext v
  change x (fun j ↦ if (1 : Fin 2) = 1 then v j else i) = x v
  simp only [ite_true]

private theorem slide_natural (i : I) {a b : SimplexCategory} (θ : a ⟶ b)
    (s : (Δ[1] : SSet.{0}).obj (op b)) :
    (nerve I E).map θ ≫ slide E i b s =
      slide E i a ((Δ[1] : SSet.{0}).map θ.op s) ≫ (nerve I E).map θ := rfl

/-- The constants map gives a quasi-isomorphism on alternating cochains
for any functor into an abelian category, including the additive groups. -/
public theorem quasiIso_diagonal (I : Type u) [Nonempty I]
    {C : Type*} [Category* C] [Abelian C] (W : CommRingCat.{u} ⥤ C) :
    QuasiIso ((alternatingCofaceMapComplex C).map (Functor.whiskerRight (diagonal I E) W)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply homotopyEquivalences_le_quasiIso _ (.up ℕ)
  apply homotopyEquivalences_alternatingCofaceMapComplex_map
  refine ⟨Functor.whiskerRight (pick E i) W, ?_, ?_⟩
  · rw [← Functor.whiskerRight_comp, diagonal_pick, Functor.whiskerRight_id']
    exact Relation.EqvGen.refl _
  · rw [← Functor.whiskerRight_comp]
    apply Relation.EqvGen.rel
    refine ⟨fun a s ↦ W.map (slide E i a s), ?_, ?_, ?_⟩
    · intro a b θ s
      exact (W.map_comp _ _).symm.trans
        ((congrArg W.map (slide_natural E i θ s)).trans (W.map_comp _ _))
    · intro a
      exact congrArg W.map (slide_zero E i a)
    · intro a
      exact (congrArg W.map (slide_one E i a)).trans (W.map_id _)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Choices
