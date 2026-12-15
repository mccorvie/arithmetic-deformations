module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedCharts

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Factorization of a chart arrow over
an isomorphism of affine tests by adjoining the missing generators. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

private theorem app_self {Z : Scheme.{u}} {f : Z ⟶ Z} (hf : f = 𝟙 Z)
    (U : Z.Opens) (l : U ≤ f ⁻¹ᵁ U) : f.appLE U U l = 𝟙 _ := by
  subst f
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Z.presheaf.map_id _

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Factor the given arrow as a refinement
of the generators on the source test followed by an isomorphism in the
category with marked generators. -/
public theorem factor_generators :
    letI := charts g
    ∀ {X W : SmoothChart g} (a : X ⟶ W), IsIso (SmoothChart.Arrow.map a) →
      ∃ (D : DiagonalChart (X.point ≫ g)) (b : D.U = ⊤), X.chart.Refines D ∧
        ∃ (i : X ⟶ (⟨X.test, X.point, X.smooth, D, b⟩ : SmoothChart g))
          (k : (⟨X.test, X.point, X.smooth, D, b⟩ : SmoothChart g) ⟶ W),
          SmoothChart.Arrow.map i = 𝟙 X.test ∧ IsIso k ∧ i ≫ k = a := by
  classical
  let := charts g
  intro X W a ha
  let f : SmoothChart.Arrow g X W := a
  let p := inv f.map
  have e : f.map ≫ p = 𝟙 _ := IsIso.hom_inv_id _
  have l : X.chart.U ≤ p ⁻¹ᵁ W.chart.U := by rw [W.whole]; exact le_top
  let R := p.appLE W.chart.U X.chart.U l
  let S := X.chart.V ∪ W.chart.V.image (fun y => R y)
  have hg : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U)
        (Subtype.val : S → Γ(X.test, X.chart.U))) := by
    let u : X.chart.V → S := fun x => ⟨x.val, Finset.mem_union_left _ x.property⟩
    intro z
    obtain ⟨q, hq⟩ := X.chart.generates z
    refine ⟨MvPolynomial.rename u q, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hq
  let D : DiagonalChart (X.point ≫ g) := ⟨X.chart.U, X.chart.affine, S, hg⟩
  let J : SmoothChart g := ⟨X.test, X.point, X.smooth, D, X.whole⟩
  have href : X.chart.Refines D :=
    ⟨le_rfl, fun z hz => Finset.mem_union_left _ (X.chart.refines_refl.members z hz)⟩
  let i : SmoothChart.Arrow g X J :=
    ⟨𝟙 _, Category.id_comp _, le_rfl, fun z hz =>
      Finset.mem_union_left _ ((show SmoothChart.Arrow g X X from 𝟙 X).members z hz)⟩
  have hm (z) (hz : z ∈ S) : f.map.appLE X.chart.U W.chart.U f.lands z ∈ W.chart.V := by
    rcases Finset.mem_union.mp hz with hx | hx
    · exact f.members z hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    change f.map.appLE _ _ _ (p.appLE _ _ l y) ∈ _
    erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE, app_self e]
    exact hy
  let k : SmoothChart.Arrow g J W := ⟨f.map, f.over, f.lands, hm⟩
  let j : SmoothChart.Arrow g W J :=
    { map := p
      over := by
        change inv f.map ≫ W.point = X.point
        rw [← f.over, IsIso.inv_hom_id_assoc]
      lands := l
      members := fun y hy => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy) }
  refine ⟨D, X.whole, href, i, k, rfl, ?_, arrow_ext (Category.comp_id f.map)⟩
  exact ⟨j, arrow_ext (IsIso.inv_hom_id f.map), arrow_ext e⟩

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
