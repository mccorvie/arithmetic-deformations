module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairMap

/-! Complete I.3.5.7. The comparison is natural in the source object on the mixed chart. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {M N : QObj F} (g : M ⟶ N)
  (B : MixedTest F G p) (D : MixedTriple F F G p)
  (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

theorem singleIso_natural :
    ((system p M).singleIso H A E B D).hom ≫ invariantMap g (includePair B D) =
    (extendScalars (H.right B)).map (singleMap g H A E) ≫
      ((system p N).singleIso H A E B D).hom := by
  let P := (system p M).fibre A E
  let e := (extendScalarsComp (H.project A) (H.right B)).app P
  apply (cancel_epi e.hom).mp
  refine ExtendScalars.hom_ext fun x => ?_
  have he : e.hom (gen ((H.right B).comp (H.project A)) P x) =
      gen (H.right B) _ ((system p M).reduce H A E x) :=
    extendScalarsComp_hom_app_one_tmul _ _ _ _
  change invariantMap g (includePair B D)
      (((system p M).singleIso H A E B D).hom (e.hom (gen _ P x))) =
    ((system p N).singleIso H A E B D).hom
      ((extendScalars (H.right B)).map (singleMap g H A E) (e.hom (gen _ P x)))
  rw [he,System.singleIso_gen]
  change _ = ((system p N).singleIso H A E B D).hom (gen (H.right B) _
    (singleMap g H A E ((system p M).reduce H A E x)))
  rw [singleMap_reduce]
  exact (invariantMap_restrict g B D A E (toRight H A B) x).trans
    ((system p N).singleIso_gen H A E B D (invariantMap g (includePair A E) x)).symm

theorem mixedIso_natural (x : (extendScalars (H.right B)).obj ((system p M).single H A E)) :
    (extendScalars B.left).map (ModuleCat.ofHom g.f) ((mixedIso M B D H A E).hom x) =
      (mixedIso N B D H A E).hom ((extendScalars (H.right B)).map (singleMap g H A E) x) := by
  apply (ConcreteCategory.bijective_of_isIso (sourceIso N B D).hom).injective
  rw [← sourceIso_natural,mixedIso_section,mixedIso_section]
  exact ConcreteCategory.congr_hom (singleIso_natural g B D H A E) x

end Masullo.ADII.Scholze.TaylorCrystal
