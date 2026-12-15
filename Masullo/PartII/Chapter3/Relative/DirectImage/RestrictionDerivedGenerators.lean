module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedTotal
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedContract
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The affine contraction on actual charts.
Compare Complete II.3.5.1.2, p. 187. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u


namespace ChartDiagram
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}


section
variable {P X Z : SmoothChart g}

private theorem pulled_member (p : X.test ⟶ P.test) (l : X.chart.U ≤ p ⁻¹ᵁ P.chart.U)
    (k : SmoothChart.Arrow g P Z) (f : SmoothChart.Arrow g X Z) (h : f.map ≫ p = k.map)
    (y : Γ(P.test, P.chart.U)) (hy : y ∈ P.chart.V) :
    f.map.appLE X.chart.U Z.chart.U f.lands (p.appLE _ _ l y) ∈ Z.chart.V := by
  obtain ⟨t, _, _, hm⟩ := k
  change f.map ≫ p = t at h
  subst t
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact hm y hy

/-- The universal extension of X in which the generators on the affine
base P are also marked. The underlying scheme of X does not change. -/
private theorem enlarge (P : SmoothChart g) [IsIso P.point] (X : SmoothChart g) :
    letI := charts g
    ∃ (J : SmoothChart g) (a : X ⟶ J) (_ : P ⟶ J),
      IsIso (SmoothChart.Arrow.map a) ∧
      ∀ (W : SmoothChart g) (f : X ⟶ W) (_ : P ⟶ W), ∃ h : J ⟶ W, a ≫ h = f := by
  classical
  let := charts g
  let p := X.point ≫ inv P.point
  have h : p ≫ P.point = X.point := by
    dsimp only [p]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have l : X.chart.U ≤ p ⁻¹ᵁ P.chart.U := by rw [P.whole]; exact le_top
  let R := p.appLE P.chart.U X.chart.U l
  let S := X.chart.V ∪ P.chart.V.image (fun z => R z)
  have hg : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U)
        (Subtype.val : S → Γ(X.test, X.chart.U))) := by
    let i : X.chart.V → S := fun x => ⟨x.val, Finset.mem_union_left _ x.property⟩
    intro z
    obtain ⟨f, hf⟩ := X.chart.generates z
    refine ⟨MvPolynomial.rename i f, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hf
  let J : SmoothChart g :=
    ⟨X.test, X.point, X.smooth, ⟨X.chart.U, X.chart.affine, S, hg⟩, X.whole⟩
  let a : SmoothChart.Arrow g X J :=
    { map := 𝟙 _
      over := Category.id_comp _
      lands := le_rfl
      members := fun x hx => Finset.mem_union_left _
        ((show SmoothChart.Arrow g X X from 𝟙 X).members x hx) }
  let b : SmoothChart.Arrow g P J :=
    { map := p
      over := h
      lands := l
      members := fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx) }
  refine ⟨J, a, b, inferInstanceAs (IsIso (𝟙 X.test)), ?_⟩
  intro W f k
  let f' : SmoothChart.Arrow g X W := f
  let k' : SmoothChart.Arrow g P W := k
  have e : f'.map ≫ p = k'.map := by
    rw [← cancel_mono P.point, Category.assoc, h, f'.over, k'.over]
  have hm (z) (hz : z ∈ S) : f'.map.appLE X.chart.U W.chart.U f'.lands z ∈ W.chart.V := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact f'.members z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    change f'.map.appLE _ _ _ (p.appLE _ _ l y) ∈ _
    exact pulled_member p l k' f' e y hy
  let c : SmoothChart.Arrow g J W := ⟨f'.map, f'.over, f'.lands, hm⟩
  exact ⟨c, arrow_ext (Category.comp_id f'.map)⟩

end

section
variable {B : Type*} [Category* B] {p : B}

/-- The extension under p is functorial since the structure maps are epi. -/
private theorem contract_of_extensions (R : ObjectProperty B) (hp : R p)
    (hu : ∀ {X : B} (f g : p ⟶ X), f = g)
    (J : B → B) (a : ∀ X, X ⟶ J X) (b : ∀ X, p ⟶ J X)
    (ha : ∀ X, Epi (a X)) (hs : ∀ X, R X → R (J X))
    (hj : ∀ X W (f : X ⟶ W) (_ : p ⟶ W), ∃ h : J X ⟶ W, a X ≫ h = f)
    [HasLimitsOfShape B (ModuleCat.{u} A)] [HasLimitsOfShape R.FullSubcategory (ModuleCat.{u} A)]
    (K : CochainComplex (B ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (h : ∀ X, QuasiIso (K.asFunctor.map (a X))) : QuasiIso (pre R.ι K) := by
  let k {X Y : B} (f : X ⟶ Y) := (hj X (J Y) (f ≫ a Y) (b Y)).choose
  have hk {X Y : B} (f : X ⟶ Y) : a X ≫ k f = f ≫ a Y :=
    (hj X (J Y) (f ≫ a Y) (b Y)).choose_spec
  let F : B ⥤ B :=
    { obj := J
      map := k
      map_id := fun X => by rw [← cancel_epi (a X), hk, Category.id_comp, Category.comp_id]
      map_comp := fun {X Y Z} f g => by
        rw [← cancel_epi (a X), hk, ← Category.assoc, hk, Category.assoc, Category.assoc, hk] }
  let α : 𝟭 B ⟶ F := ⟨a, fun {_ _} f => (hk f).symm⟩
  let β : (Functor.const B).obj p ⟶ F := ⟨b, fun {_ _} _ => hu _ _⟩
  have hi (X : B) (m : p ⟶ X) : IsIso (a X) := by
    obtain ⟨r, hr⟩ := hj X X (𝟙 X) m
    exact ⟨r, hr, (cancel_epi (a X)).mp (by
      rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])⟩
  refine pre_quasi_of_enlargement R ⟨p, hp⟩ F α β hs ?_
    (fun X => hi _ (b X)) (hi p (𝟙 p)) K hK h
  exact fun X => (cancel_epi (a X)).mp (hk (a X))

end

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. When the target itself carries a smooth
affine chart, the comparison on a diagram of injectives follows from
invariance under changing generators on an unchanged test scheme. -/
public theorem affine_restriction (P : SmoothChart g) [IsIso P.point] :
    letI := charts g
    ∀ [HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A)]
      [HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A)]
      (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ),
      (∀ n, Injective (K.X n)) →
      (∀ {X Y : SmoothChart g} (a : X ⟶ Y), IsIso (SmoothChart.Arrow.map a) →
        QuasiIso (K.asFunctor.map a)) → QuasiIso (pre (openCharts g).ι K) := by
  let := charts g
  intro _ _ K hK h
  choose J a b hi hj using enlarge P
  refine contract_of_extensions (p := P) (openCharts g)
    (inferInstanceAs (IsOpenImmersion P.point)) ?_ J a b ?_ ?_ hj K hK (fun X => h (a X) (hi X))
  · intro X f g
    exact arrow_ext ((cancel_mono P.point).mp
      ((SmoothChart.Arrow.over f).trans (SmoothChart.Arrow.over g).symm))
  · intro X
    constructor
    intro W f g he
    have e := congrArg (fun z : X ⟶ W => SmoothChart.Arrow.map z) he
    exact arrow_ext ((cancel_mono (SmoothChart.Arrow.map (a X))).mp e)
  · intro X hx
    change IsOpenImmersion X.point at hx
    change IsOpenImmersion (J X).point
    rw [← SmoothChart.Arrow.over (a X)]
    infer_instance

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
