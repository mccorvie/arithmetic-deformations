module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MixedIso
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PlaceNatural

/-! Complete I.3.5.7. The integral action on a mixed pair, computed
on the generator maps from the source and target charts. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
variable {p d e : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} (X : QObj F)
  (B : MixedTest F G p) (D : MixedTriple F F G p)


@[expose] def pairMove (a : pair B ⟶ pair B) : ((extendScalars B.left).obj X.M) →+ ((extendScalars B.left).obj X.M) :=
  (res X (X := sourcePair B) (Y := sourcePair B) (ObjectProperty.homMk a)).hom.toAddMonoidHom

theorem pairMove_smul (a : pair B ⟶ pair B) (b : B.test.B) (x : ((extendScalars B.left).obj X.M)) :
    pairMove X B a (b • x) = (show B.test.B from a.map b) • pairMove X B a x :=
  (res X (X := sourcePair B) (Y := sourcePair B) (ObjectProperty.homMk a)).hom.map_smul b x

theorem source_move (a : pair B ⟶ pair B) (x : ((extendScalars B.left).obj X.M)) :
    (sourceIso X B D).hom (pairMove X B a x) =
      (show (system p X).pairObj B D from (system p X).restrict B D B D a
        ((sourceIso X B D).hom x)) := by
  obtain ⟨g,⟨hg,_⟩,_⟩ := factor B D (X := triple D) (a ≫ includePair B D)
  let u := sourceArrow B D
  let f : sourcePair B ⟶ sourcePair B := ObjectProperty.homMk a
  have he : f ≫ u = u ≫ g := by apply ObjectProperty.hom_ext; exact hg.symm
  rw [sourceIso_hom,(system p X).restrict_eq B D B D a g hg]
  apply Subtype.ext
  change (show invariant X u.hom from sectionMap X u _).val =
    move X g (show invariant X u.hom from sectionMap X u x).val
  erw [sectionMap_val,sectionMap_val]
  exact (move_comp X f u x).symm.trans ((congrArg (fun b => move X b x) he).trans
    (move_comp X u g x))

variable (H : Chart G p) (A : MixedTest G G p) (E : MixedTriple F G G p)
local notation "V" => System.single (system p X) H A E

@[expose] def targetGen : V →+ ((extendScalars B.left).obj X.M) :=
  (mixedIso X B D H A E).hom.hom.toAddMonoidHom.comp
    ((extendRestrictScalarsAdj (H.right B)).unit.app V).hom.toAddMonoidHom

theorem targetGen_smul (a : H.T.B) (v : V) :
    targetGen X B D H A E (a • v) = H.right B a • targetGen X B D H A E v := by
  have he : gen (H.right B) V (a • v) = H.right B a • gen (H.right B) V v :=
    ((extendRestrictScalarsAdj (H.right B)).unit.app V).hom.map_smul _ _
  exact (congrArg (mixedIso X B D H A E).hom he).trans (map_smul _ _ _)

theorem targetGen_place (v : V) :
    (sourceIso X B D).hom (targetGen X B D H A E v) = (system p X).place H A E B D v :=
  mixedIso_section X B D H A E _

theorem target_move_left (i : Fin d) (v : V) :
    pairMove X B (leftShift B i) (targetGen X B D H A E v) = targetGen X B D H A E v := by
  apply (ModuleCat.mono_iff_injective (sourceIso X B D).hom).mp inferInstance
  rw [source_move,targetGen_place]
  exact (system p X).place_leftShift H A E B D i v

theorem target_move_right (j : Fin e) (v : V) :
    pairMove X B (rightShift B j) (targetGen X B D H A E v) =
      targetGen X B D H A E ((system p X).shiftSingle H A E j v) := by
  apply (ModuleCat.mono_iff_injective (sourceIso X B D).hom).mp inferInstance
  rw [source_move,targetGen_place,targetGen_place]
  exact ((system p X).place_shift H A E B D j v).symm

end Masullo.ADII.Scholze.TaylorCrystal
