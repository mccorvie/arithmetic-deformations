module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Finite
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Comparison of actual finite chart maps. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "R₀" => A ⧸ G.I

private theorem via_polynomial (N : Normalization G) (a : X ⟶ Z) (θ : i ⟶ j)
    {m m' r r' : ℕ+} {n : ℕ} (hn : n ≤ r.val) (hn' : n ≤ r'.val)
    (l : X.chart.envelope i.len N →+* Z.chart.envelope j.len N)
    (f : X.chart.coefficient i.len N m r →+* Z.chart.coefficient j.len N m' r')
    (h : (pd a θ).comp (X.chart.reduction i.len N) = (Z.chart.reduction j.len N).comp l)
    (hf : f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp l)
    (x : X.chart.coefficient i.len N m r) :
    reduce N Z j m' r' hn' (f x) = pdLevel a θ n (reduce N X i m r hn x) := by
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (I := X.chart.precisionIdeal i.len N m r) x
  rw [← hv, reduce_mk]
  exact (congrArg (reduce N Z j m' r' hn') (RingHom.congr_fun hf v)).trans
    ((reduce_mk N Z j m' r' hn' (l v)).trans
      (congrArg (Ideal.Quotient.mk (F[Z,j].level n)) (RingHom.congr_fun h v).symm))


private theorem via_lift (N : Normalization G) (a : X ⟶ Z) (θ : i ⟶ j)
    {m m' r r' : ℕ+} {n : ℕ} (hn : n ≤ r.val) (hn' : n ≤ r'.val)
    (f : X.chart.coefficient i.len N m r →+* Z.chart.coefficient j.len N m' r')
    (h : ∃ l : X.chart.envelope i.len N →+* Z.chart.envelope j.len N,
      l.comp (X.chart.polynomialMap i.len N) =
        (Z.chart.polynomialMap j.len N).comp (MvPolynomial.rename
          (fun x : Fin (i.len+1) × X.chart.V => (θ.toOrderHom x.1,
            (⟨a.map.appLE _ _ a.lands x.2.val, a.members _ x.2.property⟩ : Z.chart.V)))).toRingHom ∧
      f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp l)
    (x : X.chart.coefficient i.len N m r) :
    reduce N Z j m' r' hn' (f x) = pdLevel a θ n (reduce N X i m r hn x) := by
  obtain ⟨l, hl, hf⟩ := h
  exact via_polynomial N a θ hn hn' l f (reduction_natural N a θ l hl) hf x

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For every arrow on the actual whole
finite charts, ordinary reduction intertwines its action on sections
with PD pullback. The precision may decrease independently in both
indices, and the common PD order can be any lower bound. -/
public theorem finite_natural (T : SmoothSite g N) (a : X ⟶ Z) (θ : i ⟶ j)
    {p q : Prec} (d : p ⟶ q) {n : ℕ} (hn : n ≤ q.2.val)
    (x : (Substitution.finite T).obj (X, i, p)) :
    reduce N Z j q.1 q.2 hn ((Substitution.coordinates T Z j q).hom
      ((Substitution.finite T).map (X := (X,i,p)) (Y := (Z,j,q)) (a, θ, d) x)) =
    pdLevel a θ n
      (reduce N X i p.1 p.2 (hn.trans (leOfHom d).2)
        ((Substitution.coordinates T X i p).hom x)) := by
  let t : SmoothOpen g N := ⟨X, i, p.1, p.2, ⊤⟩
  let s : SmoothOpen g N := ⟨Z, j, q.1, q.2, ⊤⟩
  have h := T.polynomial (s := s) (t := t) a θ (leOfHom d).1 (leOfHom d).2
  have k := Substitution.coordinate_map T a θ d x
  refine (congrArg (reduce N Z j q.1 q.2 hn) k).trans ?_
  exact via_lift N a θ (m := p.1) (m' := q.1) (r := p.2) (r' := q.2)
    (hn.trans (leOfHom d).2) hn
    (T.subst (s := s) (t := t) a θ (leOfHom d).1 (leOfHom d).2)
    h ((Substitution.coordinates T X i p).hom x)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
