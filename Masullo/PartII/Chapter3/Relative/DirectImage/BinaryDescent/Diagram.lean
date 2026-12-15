module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Patch
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The comparison from principal
localizations commutes with restriction to the overlap, as well as with
simplex substitutions. -/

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
local notation "L[" X "," i "," n "," u "]" => away X i n u

/-- The square from the localized presentation to the test presentations
commutes on every overlap at every finite PD order. -/
public theorem toTest_comp {u v : Poly[X]} (h : u ∣ v)
    (a : X ⟶ Z) (b : Z ⟶ W) (c : X ⟶ W) (e : a ≫ b = c)
    (r : IsUnit (a.map.appLE _ _ a.lands (evaluate X u)))
    (s : IsUnit (c.map.appLE _ _ c.lands (evaluate X v)))
    (θ : i ⟶ j) (η : j ⟶ k) (n : ℕ) :
    (pdLevel b η n).comp (toTest a θ n r) =
      (toTest c (θ ≫ η) n s).comp (further i n h) := by
  apply loc_ext (i := i) (n := n) (u := u)
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, toTest_loc, further_loc, toTest_loc,
    ← e, pdLevel_comp]
  rfl

/-- The same square commutes after passage to compatible families. -/
public theorem toTestLimit_comp {u v : Poly[X]} (h : u ∣ v)
    (a : X ⟶ Z) (b : Z ⟶ W) (c : X ⟶ W) (e : a ≫ b = c)
    (r : IsUnit (a.map.appLE _ _ a.lands (evaluate X u)))
    (s : IsUnit (c.map.appLE _ _ c.lands (evaluate X v)))
    (θ : i ⟶ j) (η : j ⟶ k) :
    (pdLimit b η).comp (toTestLimit a θ r) =
      (toTestLimit c (θ ≫ η) s).comp (furtherLimit i h) := by
  apply RingHom.ext
  intro z
  apply Subtype.ext
  funext n
  rw [RingHom.comp_apply, RingHom.comp_apply, pdLimit_val, toTestLimit_val,
    toTestLimit_val, furtherLimit_val]
  exact RingHom.congr_fun (toTest_comp h a b c e r s θ η n) (z.val n)

private theorem same_section (X : SmoothChart g) (u : Poly[X]) :
    evaluate X (pull (𝟙 X) u) = evaluate X u := by
  rw [evaluate_pull]
  change (𝟙 X.test : X.test ⟶ X.test).appLE X.chart.U X.chart.U le_rfl _ = _
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change X.test.presheaf.map (𝟙 _) _ = _
  rw [X.test.presheaf.map_id]
  rfl

private theorem inverts (θ : i ⟶ j) (n : ℕ) (u : Poly[X]) :
    IsUnit (((loc X j n u).comp (pdLevel (𝟙 X) θ n)) (atSlot X i n 0 u)) := by
  rw [RingHom.comp_apply, pdLevel_slot]
  exact loc_unit _ _ _ (same_section X u)

/-- Restriction of a simplex substitution to the principal open. -/
public def changeSlot (θ : i ⟶ j) (n : ℕ) (u : Poly[X]) :
    L[X,i,n,u] →+* L[X,j,n,u] :=
  IsLocalization.Away.lift (atSlot X i n 0 u) (g := (loc X j n u).comp (pdLevel (𝟙 X) θ n))
    (inverts θ n u)

/-- Simplex substitution acts on numerators by the chart's PD substitution. -/
public theorem changeSlot_loc (θ : i ⟶ j) (n : ℕ) (u : Poly[X]) (x : Q[X,i,n]) :
    changeSlot θ n u (loc X i n u x) = loc X j n u (pdLevel (𝟙 X) θ n x) :=
  IsLocalization.Away.lift_eq (S := L[X,i,n,u]) (g := (loc X j n u).comp (pdLevel (𝟙 X) θ n))
    (atSlot X i n 0 u) (inverts θ n u) x

private theorem identity_pd (X : SmoothChart g) (i : Δ) (n : ℕ) (x : Q[X,i,n]) :
    pdLevel (𝟙 X) (𝟙 i) n x = x := by
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := NatTrans.congr_app ((special g).map_id X) i
  have e : pdLimit (𝟙 X) (𝟙 i) (F[X,i].of d) = F[X,i].of d :=
    ConcreteCategory.congr_hom h (F[X,i].of d)
  exact congrArg (fun z => z.val n) e

private theorem changeSlot_id (i : Δ) (n : ℕ) (u : Poly[X]) :
    changeSlot (𝟙 i) n u = RingHom.id _ := by
  apply loc_ext (i := i) (n := n) (u := u)
  intro x
  rw [changeSlot_loc, identity_pd]
  rfl

private theorem changeSlot_comp (θ : i ⟶ j) (η : j ⟶ k) (n : ℕ) (u : Poly[X]) :
    changeSlot (θ ≫ η) n u = (changeSlot η n u).comp (changeSlot θ n u) := by
  apply loc_ext (i := i) (n := n) (u := u)
  intro x
  have h := pdLevel_comp (𝟙 X) (𝟙 X) θ η n
  rw [Category.id_comp] at h
  rw [RingHom.comp_apply, changeSlot_loc, changeSlot_loc, changeSlot_loc, h]
  rfl

private theorem changeSlot_step (θ : i ⟶ j) (n : ℕ) (u : Poly[X]) :
    (locStep X j u n).comp (changeSlot θ (n+1) u) =
      (changeSlot θ n u).comp (locStep X i u n) := by
  apply loc_ext (i := i) (n := n+1) (u := u)
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, changeSlot_loc, locStep_loc, locStep_loc,
    changeSlot_loc]
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Simplex substitution on the compatible localized residues. -/
public def changeLimit (θ : i ⟶ j) (u : Poly[X]) :
    localized X i u →+* localized X j u where
  toFun x := ⟨fun n => changeSlot θ n u (x.val n), TauCeti.mem_ringTowerLimit.mpr fun n =>
    (RingHom.congr_fun (changeSlot_step θ n u) (x.val (n+1))).trans
      (congrArg (changeSlot θ n u) (TauCeti.mem_ringTowerLimit.mp x.property n))⟩
  map_one' := Subtype.ext (funext fun n => map_one (changeSlot θ n u))
  map_mul' _ _ := Subtype.ext (funext fun n => map_mul (changeSlot θ n u) _ _)
  map_zero' := Subtype.ext (funext fun n => map_zero (changeSlot θ n u))
  map_add' _ _ := Subtype.ext (funext fun n => map_add (changeSlot θ n u) _ _)


/-- Simplex substitution on localized residues is computed order by order. -/
public theorem changeLimit_val (θ : i ⟶ j) (u : Poly[X]) (x : localized X i u) (n : ℕ) :
    (changeLimit θ u x).val n = changeSlot θ n u (x.val n) := by rfl

/-- The localized simplex action preserves identities. -/
public theorem changeLimit_id (i : Δ) (u : Poly[X]) :
    changeLimit (𝟙 i) u = RingHom.id _ := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [changeLimit_val, changeSlot_id]
  rfl

/-- The localized simplex action respects composition. -/
public theorem changeLimit_comp (θ : i ⟶ j) (η : j ⟶ k) (u : Poly[X]) :
    changeLimit (θ ≫ η) u = (changeLimit η u).comp (changeLimit θ u) := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [RingHom.comp_apply, changeLimit_val, changeLimit_val, changeLimit_val, changeSlot_comp]
  rfl

/-- Compatibility of localization with the simplex operators. -/
public theorem changeLimit_loc (θ : i ⟶ j) (u : Poly[X]) :
    (changeLimit θ u).comp (locLimit X i u) = (locLimit X j u).comp (pdLimit (𝟙 X) θ) := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, changeLimit_val, locLimit_val, locLimit_val,
    pdLimit_val, changeSlot_loc]

/-- Restriction to the smaller open is cosimplicial. -/
public theorem changeLimit_further (θ : i ⟶ j) {u v : Poly[X]} (h : u ∣ v) :
    (changeLimit θ v).comp (furtherLimit i h) = (furtherLimit j h).comp (changeLimit θ u) := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, changeLimit_val, furtherLimit_val, furtherLimit_val,
    changeLimit_val]
  suffices e : (changeSlot θ n v).comp (further i n h) =
      (further j n h).comp (changeSlot θ n u) from RingHom.congr_fun e (x.val n)
  apply loc_ext (i := i) (n := n) (u := u)
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, further_loc, changeSlot_loc, changeSlot_loc, further_loc]

/-- The comparison to the actual test is cosimplicial. -/
public theorem changeLimit_test (θ : i ⟶ j) {u : Poly[X]} (a : X ⟶ Z)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    (toTestLimit a (𝟙 j) h).comp (changeLimit θ u) =
      (pdLimit (𝟙 Z) θ).comp (toTestLimit a (𝟙 i) h) := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, toTestLimit_val, changeLimit_val, pdLimit_val,
    toTestLimit_val]
  suffices e : (toTest a (𝟙 j) n h).comp (changeSlot θ n u) =
      (pdLevel (𝟙 Z) θ n).comp (toTest a (𝟙 i) n h) from RingHom.congr_fun e (x.val n)
  apply loc_ext (i := i) (n := n) (u := u)
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, changeSlot_loc, toTest_loc, toTest_loc,
    ← RingHom.comp_apply, ← RingHom.comp_apply (pdLevel (𝟙 Z) θ n), ← pdLevel_comp,
    ← pdLevel_comp, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
