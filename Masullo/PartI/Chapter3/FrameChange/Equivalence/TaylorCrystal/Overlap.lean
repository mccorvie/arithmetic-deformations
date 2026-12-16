module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.FreePoint
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairAverage
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RelationChange
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Diagonal
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.EtalePoint

/-! Complete I.3.5.7, p. 112. The overlap of the mixed cover and any
labelled source chart over its base. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "Fr" => ObjectProperty.FullSubcategory (framed F p)

private theorem post {T U : PDTest p} {a b : Ah(R) →+* T.B} (h : Endpoints T F G a b)
    (f : T.B →+* U.B) (hd : IsDeltaMap p f) (hq : f T.q = U.q) (hi : T.J ≤ U.J.comap f) :
    Endpoints U F G (f.comp a) (f.comp b) := by
  refine ⟨(congrArg f h.first).trans hq,(congrArg f h.second).trans hq,?_,?_,?_⟩
  · intro r
    rw [RingHom.comp_apply,RingHom.comp_apply,← map_sub]
    exact hi (h.agree r)
  · intro i
    rw [RingHom.comp_apply,← hd.map_delta,h.x,map_zero]
  · intro i
    rw [RingHom.comp_apply,← hd.map_delta,h.y,map_zero]

theorem triple_ext {T : Fr} (f g : triple E ⟶ T)
    (hu : includePair A E ≫ f.hom = includePair A E ≫ g.hom)
    (hx : ∀ i, f.hom.map (E.left (F.lift.t i)) = g.hom.map (E.left (F.lift.t i))) :
    f = g := by
  have ha := post E.ab f.hom.map f.hom.delta f.hom.toric f.hom.ideal
  have hb := post E.bc f.hom.map f.hom.delta f.hom.toric f.hom.ideal
  have hc := post E.ab g.hom.map g.hom.delta g.hom.toric g.hom.ideal
  have hl : g.hom.map.comp E.left = f.hom.map.comp E.left := by
    apply Endpoints.eq_of_coordinates _ (fun i => (hx i).symm)
    refine ⟨hc.first,ha.first,fun r => ?_,hc.x,ha.x⟩
    change g.hom.map ((triple E).obj.lift r) - f.hom.map ((triple E).obj.lift r) ∈ T.obj.test.J
    simpa only [sub_sub_sub_cancel_right] using
      T.obj.test.J.sub_mem (g.hom.label r) (f.hom.label r)
  have hm : f.hom.map.comp (A.toTest E.bc) = g.hom.map.comp (A.toTest E.bc) :=
    congrArg PDChart.Hom.map hu
  apply ObjectProperty.hom_ext
  apply PDChart.Hom.ext
  apply (E.universal _ _ _ _ ha hb).unique
  · exact ⟨f.hom.delta,f.hom.ideal,rfl,rfl,rfl⟩
  · refine ⟨g.hom.delta,g.hom.ideal,hl,?_,?_⟩
    · rw [← (A.toTest_spec E.bc).2.2.1]
      exact congrArg (fun m : A.test.B →+* T.obj.test.B => m.comp A.left) hm.symm
    · rw [← (A.toTest_spec E.bc).2.2.2]
      exact congrArg (fun m : A.test.B →+* T.obj.test.B => m.comp A.right) hm.symm

/-- A common refinement of two arrows into the source diagram. -/
structure Square {Z : Fr} (a : pair A ⟶ Z.obj) where
  W : Fr
  i : Z ⟶ W
  j : triple E ⟶ W
  comm : a ≫ i.hom = includePair A E ≫ j.hom
  lift : ∀ {T : Fr} (f : Z ⟶ T) (g : triple E ⟶ T),
    a ≫ f.hom = includePair A E ≫ g.hom →
      ∃ w : W ⟶ T, i ≫ w = f ∧ j ≫ w = g
  bound : DivisionBound (I(W.obj.test)) (QCrys.qInteger W.obj.test.q p)
  poly : MvPolynomial (Fin d × ℕ) Z.obj.test.B →+* W.obj.test.B
  coeff : ∀ x, poly (MvPolynomial.C x) = i.hom.map x
  change : ∀ x, poly (MvPolynomial.map a.map x) = j.hom.map (tripleEval A E x)
  dense : ∀ n : ℕ, ∀ y : W.obj.test.B, ∃ x, y - poly x ∈ I(W.obj.test) ^ n
  ker : ∀ n : ℕ, ∀ x, poly x ∈ I(W.obj.test) ^ n →
    x ∈ (I(Z.obj.test) ^ n).map MvPolynomial.C ⊔
      (integral A.test.preg A.test.q (fun i => A.left (F.lift.t i))).map (MvPolynomial.map a.map)

end Masullo.ADII.Scholze.TaylorCrystal
