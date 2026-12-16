module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TripleInterpolation

/-! Complete I.3.5.7. Change the first toric point one coordinate at a
time on a framed test with regular Frobenius translates. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti DeltaRing CategoryTheory MixedTest Relative
open scoped TensorProduct
variable {p d e k : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)
  {T : (framed F p).FullSubcategory}
local notation "S" => Polynomial ℤ
local notation "Ah" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

theorem replace_point (f : triple E ⟶ T) (t : Fin d → T.obj.test.B)
    (ht : ∀ i, delta p (t i) = 0)
    (ha : ∀ i, t i - T.obj.lift (F.lift.t i) ∈ T.obj.test.J) :
    ∃ g : triple E ⟶ T, includePair A E ≫ g.hom = includePair A E ≫ f.hom ∧
      ∀ i, g.hom.map (E.left (F.lift.t i)) = t i := by
  obtain ⟨l,hl,hlt,he⟩ := point_lift F T.obj.test T.obj.lift T.obj.base t ha
  let W : (framed F p).FullSubcategory :=
    ⟨⟨T.obj.test,l,hl⟩,fun i => by change delta p (l (F.lift.t i)) = 0; rw [hlt,ht]⟩
  let w : T ⟶ W := ObjectProperty.homMk ⟨RingHom.id _,⟨fun _ => rfl⟩,le_rfl,rfl,
    fun x => by
      change T.obj.lift x - l x ∈ T.obj.test.J
      rw [← neg_sub]
      exact neg_mem (he x)⟩
  let v : W ⟶ T := ObjectProperty.homMk ⟨RingHom.id _,⟨fun _ => rfl⟩,le_rfl,rfl,he⟩
  obtain ⟨g,⟨hg,hgl⟩,_⟩ := factor A E (X := W) ((includePair A E ≫ f.hom) ≫ w.hom)
  refine ⟨g ≫ v,?_,fun i => (RingHom.congr_fun hgl _).trans (hlt i)⟩
  change includePair A E ≫ g.hom ≫ v.hom = _
  rw [← Category.assoc,hg,Category.assoc,show w.hom ≫ v.hom = 𝟙 _ from rfl,Category.comp_id]

theorem fixed_on_regular (hT : RegularTranslates T.obj.test)
    (x : E.test.B) (hx : ∀ i, E.moveLeft i x = x)
    (f g : triple E ⟶ T) (h : includePair A E ≫ f.hom = includePair A E ≫ g.hom) :
    f.hom.map x = g.hom.map x := by
  suffices ∀ s : Finset (Fin d), ∀ f : triple E ⟶ T,
      includePair A E ≫ f.hom = includePair A E ≫ g.hom →
      (∀ j ∉ s, f.hom.map (E.left (F.lift.t j)) = g.hom.map (E.left (F.lift.t j))) →
      f.hom.map x = g.hom.map x from
    this Finset.univ f h (fun j hj => (hj (Finset.mem_univ j)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha hz
    rw [triple_ext A E a g ha (fun j => hz j (Finset.notMem_empty j))]
  | @insert i s _ ih =>
    intro a ha hz
    let t := fun j => if j = i then g.hom.map (E.left (F.lift.t j))
      else a.hom.map (E.left (F.lift.t j))
    have ht (j) : delta p (t j) = 0 := by
      dsimp only [t]
      split
      · erw [← g.hom.delta.map_delta,E.ab.x,map_zero]
      · erw [← a.hom.delta.map_delta,E.ab.x,map_zero]
    have hn (j) : t j - T.obj.lift (F.lift.t j) ∈ T.obj.test.J := by
      dsimp only [t]
      split
      · exact g.hom.label _
      · exact a.hom.label _
    obtain ⟨b,hb,hbt⟩ := replace_point A E a t ht hn
    refine Eq.trans ?_ (ih b (hb.trans ha) ?_)
    · refine fixed_coord A E hT i a.hom.map b.hom.map a.hom.delta b.hom.delta
        a.hom.toric b.hom.toric (congrArg PDChart.Hom.map hb.symm) ?_ ?_ x (hx i)
      · have hh := T.obj.test.J.sub_mem (b.hom.label (F.lift.t i)) (a.hom.label (F.lift.t i))
        rw [sub_sub_sub_cancel_right] at hh
        exact hh
      · intro j hj
        erw [hbt]
        exact (ite_eq_right hj).symm
    · intro j hj
      rw [hbt]
      by_cases hji : j = i
      · exact ite_eq_left hji
      · exact (ite_eq_right hji).trans (hz j (by simp only [Finset.mem_insert,not_or]; exact ⟨hji,hj⟩))

end Masullo.ADII.Scholze.TaylorCrystal
