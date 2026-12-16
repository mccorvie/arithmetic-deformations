module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.NaturalRepresentative
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ComparisonDilation

/-! Complete I.3.5.6.1. A natural family of chart coordinates on
generators gives a mixed comparison of functors. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R}
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
  (Φ : QObj F ⥤ QObj G)
  (k : ∀ X : QObj F, (extendScalars H.a).obj (Φ.obj X).M ≅ (system p X).single H A E)

theorem chart_iso_natural
    (hnat : ∀ {X Y : QObj F} (g : X ⟶ Y) (v : (Φ.obj X).M),
      singleMap g H A E ((k X).hom (gen H.a (Φ.obj X).M v)) =
        (k Y).hom (gen H.a (Φ.obj Y).M ((Φ.map g).f v))) :
    ∃ u : (Φ ⋙ QObj.forget G) ⋙ extendScalars B.right ≅ QObj.forget F ⋙ extendScalars B.left,
      ∀ X v, u.hom.app X (gen B.right (Φ.obj X).M v) =
        targetGen X B D H A E ((k X).hom (gen H.a (Φ.obj X).M v)) := by
  let e (X : QObj F) := chartComparison X (Φ.obj X) B D H A E (k X)
  have he (X : QObj F) (v : (Φ.obj X).M) :
      (e X).hom (gen B.right (Φ.obj X).M v) =
        targetGen X B D H A E ((k X).hom (gen H.a (Φ.obj X).M v)) :=
    chartComparison_gen X (Φ.obj X) B D H A E (k X) v
  refine ⟨NatIso.ofComponents e ?_,he⟩
  intro X Y g
  apply ExtendScalars.hom_ext
  intro v
  change (e Y).hom (gen B.right (Φ.obj Y).M ((Φ.map g).f v)) =
    (extendScalars B.left).map (ModuleCat.ofHom g.f) ((e X).hom (gen B.right (Φ.obj X).M v))
  refine (he Y _).trans ?_
  refine Eq.trans ?_ (congrArg ((extendScalars B.left).map (ModuleCat.ofHom g.f))
    (he X v).symm)
  exact (congrArg (targetGen Y B D H A E) (hnat g v).symm).trans
    (targetGen_natural g B D H A E _).symm

end Masullo.ADII.Scholze.TaylorCrystal
