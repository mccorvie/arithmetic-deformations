module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InvariantMap

/-! Complete I.3.5.7. Naturality on the source pair and the second chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {M N : QObj F} (g : M ⟶ N)
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

theorem sourceIso_natural (x : (extendScalars B.left).obj M.M) :
    invariantMap g (includePair B D) ((sourceIso M B D).hom x) =
    (sourceIso N B D).hom ((extendScalars B.left).map (ModuleCat.ofHom g.f) x) := by
  rw [sourceIso_hom,sourceIso_hom]
  apply Subtype.ext
  exact (congrArg (pointMap g (triple D)) (sectionMap_val M (sourceArrow B D) x)).trans
    ((pointMap_move g (sourceArrow B D) x).trans
      (sectionMap_val N (sourceArrow B D) ((extendScalars B.left).map (ModuleCat.ofHom g.f) x)).symm)

theorem invariantMap_restrict (a : pair A ⟶ pair B) (x : (system p M).fibre A E) :
    invariantMap g (includePair B D) ((system p M).restrict A E B D a x) =
      (system p N).restrict A E B D a (invariantMap g (includePair A E) x) := by
  obtain ⟨f,⟨hf,_⟩,_⟩ := factor A E (X := triple D) (a ≫ includePair B D)
  rw [System.restrict_eq _ _ _ _ _ a f hf,System.restrict_eq _ _ _ _ _ a f hf]
  exact invariantMap_descend g _ _ _ _ hf x

/-- The ordinary map in the single completed chart. -/
@[expose] def singleMap :
    (system p M).single H A E ⟶ (system p N).single H A E :=
  (extendScalars (H.project A)).map (invariantMap g (includePair A E))

theorem singleMap_reduce (x : (system p M).fibre A E) :
    singleMap g H A E ((system p M).reduce H A E x) =
      (system p N).reduce H A E (invariantMap g (includePair A E) x) := by
  rfl

end Masullo.ADII.Scholze.TaylorCrystal
