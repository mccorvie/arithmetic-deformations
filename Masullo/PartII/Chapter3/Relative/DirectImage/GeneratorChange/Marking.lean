module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedCharts
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Polynomial
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The actual maps of sections on the smooth site
and the maps of §3 agree on each whole affine with varying generators. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

attribute [local instance] charts
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y Z : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    (T : SmoothSite g N)

section
variable {x : Z ⟶ Y} {C D : DiagonalChart (x ≫ g)}

private theorem app_id {U V : Z.Opens} (i : V ≤ U) :
    (𝟙 Z : Z ⟶ Z).appLE U V i = Z.presheaf.map (homOfLE i).op := by
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact Category.id_comp _

/-- Paper: Complete Definition II.3.5.1.1, p. 186. The arrow given by a refinement
on a fixed affine smooth test. -/
@[expose] public def enlargement (s : Smooth (x ≫ g)) (c : C.U = ⊤) (b : D.U = ⊤)
    (h : C.Refines D) :
    SmoothChart.Arrow g ⟨Z, x, s, C, c⟩ ⟨Z, x, s, D, b⟩ where
  map := 𝟙 Z
  over := Category.id_comp _
  lands := h.subset
  members z hz := by
    change (𝟙 Z : Z ⟶ Z).appLE C.U D.U h.subset z ∈ D.V
    rw [app_id]
    exact h.members z hz

/-- Paper: Complete Definition II.3.5.1.1, p. 186. For the identity map of the
test, the substitution supplied by the site is the coefficient map of §3. -/
public theorem enlargement_substitution (s : Smooth (x ≫ g)) (c : C.U = ⊤) (b : D.U = ⊤)
    (h : C.Refines D) {i j : Δ} {p q : Prec} (θ : i ⟶ j) (d : p ⟶ q) :
    letI := s
    T.subst (t := ⟨⟨Z, x, s, C, c⟩, i, p.1, p.2, ⊤⟩)
        (s := ⟨⟨Z, x, s, D, b⟩, j, q.1, q.2, ⊤⟩) (enlargement s c b h) θ
        (leOfHom d).1 (leOfHom d).2 =
      DiagonalChart.coefficientMap N h θ (leOfHom d).1 (leOfHom d).2 := by
  let := s
  let U : SmoothOpen g N := ⟨⟨Z, x, s, C, c⟩, i, p.1, p.2, ⊤⟩
  let V : SmoothOpen g N := ⟨⟨Z, x, s, D, b⟩, j, q.1, q.2, ⊤⟩
  have H := T.polynomial (s := V) (t := U) (enlargement s c b h) θ
    (leOfHom d).1 (leOfHom d).2
  let l : C.envelope i.len N →+* D.envelope j.len N := H.choose
  have he : l.comp (C.polynomialMap i.len N) =
      (D.polynomialMap j.len N).comp (DiagonalChart.substitution h θ).toRingHom := by
    let a := enlargement s c b h
    let σ : Fin (i.len+1) × C.V → Fin (j.len+1) × D.V := fun v =>
      (θ.toOrderHom v.1, ⟨a.map.appLE _ _ a.lands v.2.val, a.members _ v.2.property⟩)
    have e : σ = fun v => (θ.toOrderHom v.1,
        (⟨Z.presheaf.map (homOfLE h.subset).op v.2.val, h.members _ v.2.property⟩ : D.V)) := by
      funext v
      exact Prod.ext rfl (Subtype.ext (ConcreteCategory.congr_hom (app_id h.subset) v.2.val))
    exact H.choose_spec.1.trans (congrArg (fun u : Fin (i.len+1) × C.V → Fin (j.len+1) × D.V =>
      (D.polynomialMap j.len N).comp (MvPolynomial.rename u).toRingHom) e)
  exact coefficient_unique (N := N) h θ (leOfHom d).1 (leOfHom d).2
    (T.subst (s := V) (t := U) (enlargement s c b h) θ (leOfHom d).1 (leOfHom d).2)
    l he H.choose_spec.2

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Substitution
