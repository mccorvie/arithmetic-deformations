module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.MixedEffective
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.DescendCartesian
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairAverage

/-! Complete I.3.5.7, pp. 112–115. Cartesian restriction between
arbitrary mixed pairs by descent of Taylor transport. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.System
open TauCeti CategoryTheory ModuleCat MixedTest

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  (S : System F p)
  {i j k l m n : ℕ} {G : ZFrame i R} {H : ZFrame j R}
  {J : ZFrame k R} {K : ZFrame l R} {L : ZFrame m R} {N : ZFrame n R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
  (B : MixedTest J K p) (D : MixedTriple F J K p)
  (C : MixedTest L N p) (U : MixedTriple F L N p)

private def over (a : pair A ⟶ pair B) : triple E ⟶ triple D :=
  (factor A E (X := triple D) (a ≫ includePair B D)).exists.choose

private theorem over_comm (a : pair A ⟶ pair B) :
    includePair A E ≫ (over A E B D a).hom = a ≫ includePair B D :=
  (factor A E (X := triple D) (a ≫ includePair B D)).exists.choose_spec.1

/-- Restriction to another mixed pair. Its value is independent of
the lift to a square between the covering triples. -/
def restrict (a : pair A ⟶ pair B) :
    S.down (includePair A E) ⟶ (restrictScalars a.map).obj (S.down (includePair B D)) :=
  S.descend _ _ a _ (over_comm A E B D a)

theorem restrict_eq (a : pair A ⟶ pair B) (f : triple E ⟶ triple D)
    (hf : includePair A E ≫ f.hom = a ≫ includePair B D) :
    S.restrict A E B D a = S.descend _ _ a f hf :=
  S.descend_independent _ _ a _ (over_comm A E B D a) f hf

theorem restrict_id (x : S.down (includePair A E)) :
    S.restrict A E A E (𝟙 (pair A)) x = x := by
  rw [S.restrict_eq A E A E _ (𝟙 (triple E))
    ((Category.comp_id _).trans (Category.id_comp _).symm)]
  exact S.descend_id (includePair A E) x

theorem restrict_comp (a : pair A ⟶ pair B) (b : pair B ⟶ pair C)
    (x : S.down (includePair A E)) :
    S.restrict A E C U (a ≫ b) x =
      S.restrict B D C U b (S.restrict A E B D a x) := by
  have h : includePair A E ≫ (over A E B D a ≫ over B D C U b).hom =
      (a ≫ b) ≫ includePair C U := by
    change includePair A E ≫ (over A E B D a).hom ≫ (over B D C U b).hom = _
    rw [← Category.assoc,over_comm,Category.assoc,over_comm,Category.assoc]
  rw [S.restrict_eq A E C U _ _ h]
  exact S.descend_comp _ _ _ a _ (over_comm A E B D a) b _ (over_comm B D C U b) h x

/-- The descended module is carried to the new one by extension of scalars. -/
theorem restrict_cartesian (a : pair A ⟶ pair B) :
    IsIso (extension a.map (S.restrict A E B D a)) :=
  S.descend_cartesian _ _ _ _ (over_comm A E B D a)
    (mixed_fixed_effective A E S).2.2 (mixed_fixed_effective B D S).2.2
    (Relative.linear_retraction B D)

end Masullo.ADII.Scholze.TaylorCrystal.System
