module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Open
public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris
public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartIntersections
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Choose the two denominators in
one polynomial presentation of the source affine. The product works
on the intersection with the union of the restricted markings. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline
open scoped AlgebraicGeometry
attribute [local instance] charts SmoothChart.smooth
universe u
local notation "Δ" => SimplexCategory
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    {X Z W : SmoothChart g} {i j k : Δ}
local notation "P[" X "," i "]" => DiagonalChart.pdEnvelope (SmoothChart.chart X) (SimplexCategory.len i)
local notation "D[" X "," i "]" => DividedPowerEnvelope.object P[X,i]
local notation "F[" X "," i "]" => pdSystem (DividedPowerRing.dividedPowers D[X,i])
local notation "Q[" X "," i "," n "]" => D[X,i] ⧸ System.level F[X,i] n
local notation "R₀" => A ⧸ G.I
local notation "Poly[" X "]" => MvPolynomial (DiagonalChart.V (SmoothChart.chart X)) (R₀)
local notation "L[" X "," i "," n "," u "]" => Localization.Away (atSlot X i n 0 u)

private theorem represents {a : X ⟶ Z} (ha : IsBasicTest a) :
    ∃ u : Poly[X], Set.range a.map = (X.test.basicOpen (evaluate X u) : Set X.test) := by
  obtain ⟨r, hr⟩ := ha.2
  let e := homOfLE (le_top : X.chart.U ≤ ⊤)
  obtain ⟨u, hu⟩ := X.chart.generates (X.test.presheaf.map e.op r)
  refine ⟨u, ?_⟩
  rw [show evaluate X u = _ from hu, Scheme.basicOpen_res]
  exact hr.trans (congrArg (fun V : X.test.Opens => (V : Set X.test))
    (inf_eq_right.mpr (by rw [X.whole]; exact le_top)).symm)

/-- A restriction to a principal open inverts its defining section. -/
public theorem unit_of_range (a : X ⟶ Z) {r : Γ(X.test, X.chart.U)}
    (ha : Set.range a.map ⊆ (X.test.basicOpen r : Set X.test)) :
    IsUnit (a.map.appLE _ _ a.lands r) := by
  rw [← Ideal.span_singleton_eq_top, ← Z.chart.affine.self_le_iSup_basicOpen_iff]
  intro t ht
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨⟨_, Set.mem_singleton _⟩, ?_⟩
  change t ∈ Z.test.basicOpen (a.map.appLE _ _ a.lands r)
  rw [Scheme.basicOpen_appLE]
  exact ⟨ht, ha ⟨t, rfl⟩⟩

/-- The two given tests can use one pair of polynomials throughout the
simplex and precision diagrams. The product defines the actual overlap. -/
public theorem cover_polynomials (a : X ⟶ Z) (b : X ⟶ W)
    (ha : IsBasicTest a) (hb : IsBasicTest b) (h : CoversTest (testPair a b)) :
    ∃ u v : Poly[X], IsCoprime (evaluate X u) (evaluate X v) ∧
      Set.range a.map = (X.test.basicOpen (evaluate X u) : Set X.test) ∧
      Set.range b.map = (X.test.basicOpen (evaluate X v) : Set X.test) ∧
      Set.range (SmoothChart.Arrow.map (a ≫ Intersection.inl a b ha.1)) =
        (X.test.basicOpen (evaluate X (u*v)) : Set X.test) := by
  obtain ⟨u, hu⟩ := represents ha
  obtain ⟨v, hv⟩ := represents hb
  refine ⟨u, v, ?_, hu, hv, ?_⟩
  · apply Ideal.mem_span_pair.mp
    rw [← Ideal.eq_top_iff_one, ← X.chart.affine.self_le_iSup_basicOpen_iff]
    intro t _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    obtain ⟨i, hi⟩ := h t
    cases i with
    | none => exact ⟨⟨evaluate X v, by simp⟩, hv ▸ (show t ∈ Set.range b.map from hi)⟩
    | some _ => exact ⟨⟨evaluate X u, by simp⟩, hu ▸ (show t ∈ Set.range a.map from hi)⟩
  · rw [Intersection.range_comp, hu, hv, map_mul, Scheme.basicOpen_mul]
    rfl

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
