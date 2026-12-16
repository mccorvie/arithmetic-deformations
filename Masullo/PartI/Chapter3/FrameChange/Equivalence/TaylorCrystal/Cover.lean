module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Attachment

/-! Complete I.3.5.7, p. 112. Adjoin a source-frame point to a
mixed pair without identifying either of the two given points. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open TauCeti CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
variable {d e k p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}
  (A : MixedTest G H p) (E : MixedTriple F G H p)

/-- Label a pair of target lifts by the first endpoint. -/
@[expose] def pair : PDChart R p := ⟨A.test, A.left, A.endpoints.first⟩

/-- The mixed triple already carries a source-frame toric point. -/
@[expose] def triple : (framed F p).FullSubcategory :=
  ⟨⟨E.test, E.left, E.ab.first⟩, E.ab.x⟩

/-- The candidate cover uses the last two projections of the triple. -/
@[expose] def includePair : pair A ⟶ (triple E).obj := by
  obtain ⟨hd, hi, hl, _⟩ := A.toTest_spec E.bc
  refine ⟨A.toTest E.bc, hd, hi, ?_, ?_⟩
  · exact (congrArg (A.toTest E.bc) A.endpoints.first.symm).trans
      ((RingHom.congr_fun hl _).trans E.bc.first)
  · intro x
    change A.toTest E.bc (A.left x) - E.left x ∈ E.test.J
    rw [← RingHom.comp_apply, hl, ← neg_sub]
    exact neg_mem (E.ab.agree x)

variable {X : (framed F p).FullSubcategory} (f : pair A ⟶ X.obj)

private theorem source :
    Endpoints X.obj.test F G X.obj.lift (f.map.comp A.left) := by
  refine ⟨X.obj.base, ?_, ?_, X.property, ?_⟩
  · erw [RingHom.comp_apply, A.endpoints.first]
    exact f.toric
  · intro a
    rw [← neg_sub]
    exact neg_mem (f.label a)
  · intro i
    erw [RingHom.comp_apply, ← f.delta.map_delta, A.endpoints.x, map_zero]

private theorem target :
    Endpoints X.obj.test G H (f.map.comp A.left) (f.map.comp A.right) := by
  refine ⟨(source A f).second, ?_, ?_, (source A f).y, ?_⟩
  · erw [RingHom.comp_apply, A.endpoints.second]
    exact f.toric
  · intro a
    erw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact f.ideal (A.endpoints.agree a)
  · intro i
    erw [RingHom.comp_apply, ← f.delta.map_delta, A.endpoints.y, map_zero]

/-- For every map into a source-frame chart, there is a unique
factorization preserving its specified source point exactly. -/
theorem factor :
    ∃! u : triple E ⟶ X, includePair A E ≫ u.hom = f ∧
      u.hom.map.comp E.left = X.obj.lift := by
  let t := E.toTest (source A f) (target A f)
  obtain ⟨hd, hi, hl, hm, hr⟩ := E.toTest_spec (source A f) (target A f)
  have ht : t E.test.q = X.obj.test.q :=
    (congrArg t E.ab.first.symm).trans ((RingHom.congr_fun hl _).trans X.obj.base)
  have hlab (x) : t (E.left x) - X.obj.lift x ∈ X.obj.test.J := by
    erw [show t (E.left x) = X.obj.lift x from RingHom.congr_fun hl x, sub_self]
    exact X.obj.test.J.zero_mem
  let u : triple E ⟶ X := ObjectProperty.homMk ⟨t, hd, hi, ht, hlab⟩
  obtain ⟨hd', hi', ha, hb⟩ := A.toTest_spec E.bc
  refine ⟨u, ⟨PDChart.Hom.ext ?_, hl⟩, ?_⟩
  · apply (A.universal _ _ _ (target A f)).unique _ ⟨f.delta, f.ideal, rfl, rfl⟩
    refine ⟨hd.comp hd', fun _ hx => hi (hi' hx), ?_, ?_⟩
    · exact (congrArg (RingHom.comp t) ha).trans hm
    · exact (congrArg (RingHom.comp t) hb).trans hr
  · rintro v ⟨hv, hv'⟩
    apply ObjectProperty.hom_ext
    apply PDChart.Hom.ext
    apply (E.universal _ _ _ _ (source A f) (target A f)).unique _
      (E.toTest_spec (source A f) (target A f))
    have hmap : v.hom.map.comp (A.toTest E.bc) = f.map := congrArg PDChart.Hom.map hv
    refine ⟨v.hom.delta, v.hom.ideal, hv', ?_, ?_⟩
    · exact (congrArg (RingHom.comp v.hom.map) ha.symm).trans
        (congrArg (fun z => RingHom.comp z A.left) hmap)
    · exact (congrArg (RingHom.comp v.hom.map) hb.symm).trans
        (congrArg (fun z => RingHom.comp z A.right) hmap)

end Masullo.ADII.Scholze.TaylorCrystal
