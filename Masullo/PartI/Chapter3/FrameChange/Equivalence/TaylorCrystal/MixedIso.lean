module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Single
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Split

/-! Complete I.3.5.7. The comparison between the second single
chart and the source object on the actual mixed pair. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal

open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F)
  (B : MixedTest F G p) (D : MixedTriple F F G p)

/-- A mixed pair already carrying a source point is itself a framed test. -/
@[expose] def sourcePair (B : MixedTest F G p) : (framed F p).FullSubcategory :=
  ⟨pair B,B.endpoints.x⟩

/-- The covering arrow over a source pair. -/
@[expose] def sourceArrow : sourcePair B ⟶ triple D :=
  ObjectProperty.homMk (includePair B D)

theorem source_section_isIso : IsIso (sectionMap X (sourceArrow B D)) := by
  obtain ⟨w,⟨hw,_⟩,_⟩ := factor B D (X := sourcePair B) (𝟙 (pair B))
  apply sectionMap_isIso X (sourceArrow B D) w
  apply ObjectProperty.hom_ext
  exact hw

/-- Identification of the source evaluation with the descended value. -/
def sourceIso :
    (extendScalars B.left).obj X.M ≅ (system p X).pairObj B D :=
  letI := source_section_isIso X B D
  let e := asIso (sectionMap X (sourceArrow B D))
  e

variable (C : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)

/-- The two integral coordinates of the same cartesian module, compared
on the mixed test by passage through the invariant module. -/
def mixedIso :
    (extendScalars (C.right B)).obj ((system p X).single C A E) ≅ (extendScalars B.left).obj X.M :=
  (system p X).singleIso C A E B D ≪≫ (sourceIso X B D).symm

theorem mixedIso_section (v : (extendScalars (C.right B)).obj ((system p X).single C A E)) :
    (sourceIso X B D).hom ((mixedIso X B D C A E).hom v) =
      ((system p X).singleIso C A E B D).hom v := by
  exact congrArg (fun z => z (((system p X).singleIso C A E B D).hom v))
    (sourceIso X B D).inv_hom_id


/-- On a source-framed pair the descended comparison uses the Taylor section map. -/
theorem sourceIso_hom : (sourceIso X B D).hom = sectionMap X (sourceArrow B D) := by rfl

end Masullo.ADII.Scholze.TaylorCrystal
