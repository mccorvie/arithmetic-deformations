module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. Refinement of two open charts in a common affine. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

namespace ChartFibre
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

section
variable {Z : Scheme.{u}} {U V W D : SmoothChart g}

private theorem affine (U : SmoothChart g) : IsAffine U.test := by
  have : IsIso U.chart.U.ι := by
    rw [U.whole]
    exact inferInstanceAs (IsIso U.test.topIso.hom)
  have : IsAffine U.chart.U.toScheme := U.chart.affine
  exact IsAffine.of_isIso (inv U.chart.U.ι)

private theorem lands (p : Z ⟶ U.test) : (⊤ : Z.Opens) ≤ p ⁻¹ᵁ U.chart.U := by
  rw [U.whole]
  exact le_top

private theorem range_in (p : Z ⟶ U.test) (y : Z ⟶ Y) (h : p ≫ U.point = y)
    (S : Finset Γ(Z, ⊤))
    (hs : ∀ x ∈ U.chart.V, p.appLE _ ⊤ (lands (U := U) p) x ∈ S) :
    Set.range p.appTop ⊆
      (MvPolynomial.eval₂Hom (openScalars (y ≫ g) ⊤) (Subtype.val : S → Γ(Z, ⊤))).range := by
  let l := p.appLE _ ⊤ (lands (U := U) p)
  have he : ∀ z : Γ(U.test, ⊤), ∃ t : Γ(U.test, U.chart.U), l t = p.appTop z := by
    intro z
    refine ⟨U.test.presheaf.map (homOfLE le_top).op z, ?_⟩
    have e := Scheme.Hom.appLE_comp_appLE p (𝟙 U.test) ⊤ U.chart.U ⊤ le_top (lands (U := U) p)
    have el : p.appLE ⊤ ⊤ le_top = p.appTop := p.appLE_eq_app
    erw [Category.comp_id, el, Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] at e
    exact ConcreteCategory.congr_hom e z
  have e := Scheme.Hom.appLE_comp_appLE p (U.point ≫ g) ⊤ U.chart.U ⊤ le_top (lands (U := U) p)
  rw [← Category.assoc, h] at e
  have hs' : openScalars (y ≫ g) ⊤ = l.hom.comp (openScalars (U.point ≫ g) U.chart.U) :=
    (congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ v).hom) e).symm
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, ht⟩ := he z
  obtain ⟨a, ha⟩ := U.chart.generates t
  let v (b : U.chart.V) : S := ⟨l b, hs _ b.property⟩
  refine ⟨MvPolynomial.rename v a, ?_⟩
  rw [MvPolynomial.eval₂Hom_rename, hs']
  exact (MvPolynomial.map_eval₂Hom _ _ l.hom a).symm.trans
    ((congrArg (fun b => l b) ha).trans ht)

private theorem joint_members (p : Z ⟶ U.test) (a : SmoothChart.Arrow g U D)
    (t : D.test ⟶ Z) (h : t ≫ p = a.map)
    (x : Γ(U.test, U.chart.U)) (hx : x ∈ U.chart.V) :
    t.appLE ⊤ D.chart.U le_top (p.appLE _ _ (lands (U := U) p) x) ∈ D.chart.V := by
  obtain ⟨f, hf, hle, hmem⟩ := a
  change t ≫ p = f at h
  subst f
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact hmem x hx

private theorem immersion (i : SmoothChart.Arrow g W U)
    [IsOpenImmersion U.point] [IsOpenImmersion W.point] : IsOpenImmersion i.map := by
  have : IsOpenImmersion (i.map ≫ W.point) := by rw [i.over]; infer_instance
  exact IsOpenImmersion.of_comp i.map W.point

/-- Two affine open charts over a common affine chart admit a joint
refinement through which the given smooth test still factors. The generators
of the intersection can be taken to be precisely the two pulled-back lists. -/
public theorem joint_chart [IsOpenImmersion U.point] [IsOpenImmersion V.point]
    [IsOpenImmersion W.point] (i : SmoothChart.Arrow g W U) (j : SmoothChart.Arrow g W V)
    (a : SmoothChart.Arrow g U D) (b : SmoothChart.Arrow g V D) :
    ∃ (P : SmoothChart g), IsOpenImmersion P.point ∧
      Nonempty (SmoothChart.Arrow g U P) ∧ Nonempty (SmoothChart.Arrow g V P) ∧
        Nonempty (SmoothChart.Arrow g P D) := by
  classical
  have := affine U
  have := affine V
  have := affine W
  have := immersion i
  have := immersion j
  let Z := pullback i.map j.map
  let p := pullback.fst i.map j.map
  let q := pullback.snd i.map j.map
  let y := p ≫ U.point
  have hy : q ≫ V.point = y := by
    dsimp only [y, p, q]
    rw [← j.over, ← i.over, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hab : a.map ≫ i.map = b.map ≫ j.map := by
    rw [← cancel_mono W.point, Category.assoc, Category.assoc, i.over, j.over, a.over, b.over]
  let t := pullback.lift a.map b.map hab
  have ht : t ≫ p = a.map := pullback.lift_fst _ _ _
  have ht' : t ≫ q = b.map := pullback.lift_snd _ _ _
  let l := p.appLE _ ⊤ (lands (U := U) p)
  let r := q.appLE _ ⊤ (lands (U := V) q)
  let S : Finset Γ(Z, ⊤) := U.chart.V.image (fun x => l x) ∪ V.chart.V.image (fun x => r x)
  have hl (x) (hx : x ∈ U.chart.V) : l x ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hr (x) (hx : x ∈ V.chart.V) : r x ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  have hg : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars (y ≫ g) ⊤) (Subtype.val : S → Γ(Z, ⊤))) := by
    let E := MvPolynomial.eval₂Hom (openScalars (y ≫ g) ⊤) (Subtype.val : S → Γ(Z, ⊤))
    have hpush := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback i.map j.map)
    have htop : ⊤ ≤ E.range := by
      rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout hpush]
      exact Subring.closure_le.mpr (Set.union_subset (range_in (U := U) p y rfl S hl)
        (range_in (U := V) q y hy S hr))
    exact fun z => htop (Subring.mem_top z)
  have hs : Smooth (y ≫ g) := by
    have := U.smooth
    dsimp only [y]
    rw [Category.assoc]
    infer_instance
  let P : SmoothChart g := ⟨Z, y, hs, ⟨⊤, isAffineOpen_top _, S, hg⟩, rfl⟩
  have hp : IsOpenImmersion y := by dsimp only [y]; infer_instance
  refine ⟨P, hp, ⟨⟨p, rfl, lands (U := U) p, hl⟩⟩, ⟨⟨q, hy, lands (U := V) q, hr⟩⟩,
    ⟨⟨t, (Category.assoc t p U.point).symm.trans (by rw [ht, a.over]), le_top, ?_⟩⟩⟩
  intro x hx
  rcases Finset.mem_union.mp (show x ∈ S from hx) with hx | hx
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact joint_members p a t ht z hz
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact joint_members q b t ht' z hz

end
end ChartFibre
end Masullo.ADIV.RelativeDiagonal.SmoothTests
