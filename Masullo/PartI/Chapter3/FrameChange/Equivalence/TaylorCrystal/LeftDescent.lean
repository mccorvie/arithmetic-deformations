module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.InterpolateFramed
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.RegularPoint
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ScalarDescent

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

/-- Compare two specializations through a regular relative envelope before
evaluating in the possibly nonregular test. -/
theorem regular_overlap (f g : triple E ⟶ T)
    (h : includePair A E ≫ f.hom = includePair A E ≫ g.hom) :
    ∃ (W : (framed F p).FullSubcategory) (i j : triple E ⟶ W) (v : W ⟶ T),
      RegularTranslates W.obj.test ∧ includePair A E ≫ i.hom = includePair A E ≫ j.hom ∧
      i ≫ v = f ∧ j ≫ v = g := by
  let Z := triple E
  let a := includePair A E
  let c := fun i => a.map (A.left (F.lift.t i))
  let x := fun i => g.hom.map (E.left (F.lift.t i))
  have hd (i) : delta p (x i) = 0 := by
    unfold x
    erw [← g.hom.delta.map_delta,E.ab.x,map_zero]
  have hc (i) : x i - f.hom.map (c i) ∈ T.obj.test.J := by
    have he : f.hom.map.comp a.map = g.hom.map.comp (A.toTest E.bc) := congrArg PDChart.Hom.map h
    have h' := RingHom.congr_fun he (A.left (F.lift.t i))
    change f.hom.map (c i) = g.hom.map _ at h'
    erw [← RingHom.comp_apply (A.toTest E.bc) A.left,(A.toTest_spec E.bc).2.2.1] at h'
    unfold x
    erw [h',← map_sub]
    exact g.hom.ideal (E.ab.agree _)
  obtain ⟨M,hM⟩ := regular_point (T := Z.obj.test) (U := T.obj.test)
    (triple_translates E) f.hom.map c x (triple_bound A E) f.hom.delta f.hom.toric hd hc
  let W : (framed F p).FullSubcategory :=
    ⟨⟨M.V,M.j.comp Z.obj.lift,(congrArg M.j Z.obj.base).trans M.jq⟩,
      fun i => by
        change delta p (M.j (Z.obj.lift (F.lift.t i))) = 0
        rw [← M.jd.map_delta,Z.property,map_zero]⟩
  let i : Z ⟶ W := ObjectProperty.homMk ⟨M.j,M.jd,fun z hz => M.ji z hz (f.hom.ideal hz),
    M.jq,fun r => by change M.j _ - M.j _ ∈ M.V.J; rw [sub_self]; exact M.V.J.zero_mem⟩
  have ht (j) : M.t j - W.obj.lift (F.lift.t j) ∈ W.obj.test.J := by
    rw [← sub_add_sub_cancel _ (M.j (c j))]
    apply M.V.J.add_mem (M.ti j)
    have hz : M.j (a.map (A.left (F.lift.t j)) - Z.obj.lift (F.lift.t j)) ∈ M.V.J :=
      i.hom.ideal (a.label _)
    rw [map_sub] at hz
    exact hz
  obtain ⟨b,hb,hbt⟩ := replace_point A E i M.t M.td ht
  have vq : M.g M.V.q = T.obj.test.q :=
    (congrArg M.g M.jq.symm).trans ((RingHom.congr_fun M.gj _).trans f.hom.toric)
  let v : W ⟶ T := ObjectProperty.homMk ⟨M.g,M.gd,fun z hz => M.gi z hz,vq,fun r => by
    change (M.g.comp M.j) (Z.obj.lift r) - _ ∈ _
    rw [M.gj]; exact f.hom.label _⟩
  have iv : i ≫ v = f := by apply ObjectProperty.hom_ext; exact PDChart.Hom.ext M.gj
  refine ⟨W,i,b,v,hM,hb.symm,iv,triple_ext A E _ _ ?_ ?_⟩
  · change includePair A E ≫ (b.hom ≫ v.hom) = _
    rw [← Category.assoc,hb,Category.assoc]
    exact (congrArg (fun z : Z ⟶ T => a ≫ z.hom) iv).trans h
  · intro r
    exact (congrArg M.g (hbt r)).trans (M.gt r)

theorem left_descends (x : E.test.B) (hx : ∀ i, E.moveLeft i x = x) :
    ∃! y, A.toTest E.bc y = x := by
  apply scalar_descent A E x
  intro T f g h
  obtain ⟨W,i,j,v,hW,hij,rfl,rfl⟩ := regular_overlap A E f g h
  exact congrArg v.hom.map (fixed_on_regular A E hW x hx i j hij)

end Masullo.ADII.Scholze.TaylorCrystal
