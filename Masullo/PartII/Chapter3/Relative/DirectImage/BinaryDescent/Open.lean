module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Limits
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.RingTheory.Localization.Away.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Principal localization of the
finite factorial PD diagonal. Lift a function to the polynomial
presentation in slot zero. A change of slot changes this lift by a
nilpotent at every order, so all simplex substitutions extend. -/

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

/-- Evaluate a polynomial in the marked sections on the underlying test. -/
@[expose] public def evaluate (X : SmoothChart g) : Poly[X] →+* Γ(X.test, X.chart.U) :=
  MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U) Subtype.val

/-- The lift in a chosen position of a finite PD diagonal. -/
@[expose] public def atSlot (X : SmoothChart g) (i : Δ) (n : ℕ) (s : Fin (i.len+1)) :
    Poly[X] →+* Q[X,i,n] :=
  (Ideal.Quotient.mk _).comp (P[X,i].algebraMap.toRingHom.comp
    (MvPolynomial.rename (Prod.mk s)).toRingHom)

private theorem slot_nil (X : SmoothChart g) (i : Δ) (n : ℕ)
    (s t : Fin (i.len+1)) (u v : Poly[X]) (h : evaluate X u = evaluate X v) :
    IsNilpotent (atSlot X i n s u - atSlot X i n t v) := by
  let B := D[X,i]
  let f := P[X,i].algebraMap.toRingHom
  let d := MvPolynomial.rename (Prod.mk s) u - MvPolynomial.rename (Prod.mk t) v
  have hd : f d ∈ B.ideal := by
    apply P[X,i].algebraMap.ideal_comp
    apply Ideal.mem_map_of_mem
    change MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U)
      (fun v : Fin (i.len+1) × X.chart.V => v.2.val) d = 0
    dsimp only [d]
    rw [map_sub, MvPolynomial.eval₂Hom_rename, MvPolynomial.eval₂Hom_rename]
    exact sub_eq_zero.mpr h
  refine ⟨n, ?_⟩
  change (Ideal.Quotient.mk _ (f _) - Ideal.Quotient.mk _ (f _)) ^ n = _
  rw [← map_sub, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  change f d ^ n ∈ (pdSystem B.dividedPowers).level n
  rw [← B.dividedPowers.factorial_mul_dpow_eq_pow hd]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨_, B.dividedPowers.dpow_mem_pdFiltration hd, rfl⟩

private theorem unit_of_nil {B : Type*} [CommRing B] {x y : B}
    (h : IsNilpotent (x - y)) (hu : IsUnit y) : IsUnit x := by
  simpa only [sub_add_cancel] using h.isUnit_add_right_of_commute hu (Commute.all _ _)

/-- A lift of a unit on the test is a unit in every factorial quotient. -/
public theorem atSlot_unit (i : Δ) (n : ℕ) (s : Fin (i.len+1))
    {u : Poly[X]} (hu : IsUnit (evaluate X u)) : IsUnit (atSlot X i n s u) := by
  obtain ⟨v, hv⟩ := X.chart.generates (↑hu.unit⁻¹)
  have e : evaluate X (u * v) = evaluate X 1 := by
    rw [map_mul, show evaluate X v = _ from hv, IsUnit.mul_val_inv, map_one]
  have h := unit_of_nil (slot_nil X i n s s _ _ e) (isUnit_one.map _)
  rw [map_mul] at h
  exact (IsUnit.mul_iff.mp h).1

/-- A covering pair remains comaximal in each factorial quotient, even
when the chosen polynomial lifts are not comaximal before truncation. -/
public theorem atSlot_coprime (i : Δ) (n : ℕ) {u v : Poly[X]}
    (h : IsCoprime (evaluate X u) (evaluate X v)) :
    IsCoprime (atSlot X i n 0 u) (atSlot X i n 0 v) := by
  obtain ⟨r, t, h⟩ := h
  obtain ⟨p, hp⟩ := X.chart.generates r
  obtain ⟨q, hq⟩ := X.chart.generates t
  have he : IsUnit (evaluate X (p * u + q * v)) := by
    rw [map_add, map_mul, map_mul, show evaluate X p = r from hp, show evaluate X q = t from hq,
      h]
    exact isUnit_one
  let l := atSlot X i n 0
  have hi := atSlot_unit i n 0 he
  rw [map_add, map_mul, map_mul] at hi
  refine ⟨↑hi.unit⁻¹ * l p, ↑hi.unit⁻¹ * l q, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact hi.val_inv_mul

/-- The restriction of a polynomial is given by renaming the marked sections. -/
@[expose] public def pull (a : X ⟶ Z) : Poly[X] →ₐ[R₀] Poly[Z] :=
  MvPolynomial.rename (fun v => ⟨a.map.appLE _ _ a.lands v.val, a.members _ v.property⟩)

/-- Evaluation commutes with pullback, even if some markings coalesce. -/
public theorem evaluate_pull (a : X ⟶ Z) (u : Poly[X]) :
    evaluate Z (pull a u) = a.map.appLE _ _ a.lands (evaluate X u) := by
  have e := Scheme.Hom.appLE_comp_appLE a.map (X.point ≫ g) ⊤ X.chart.U Z.chart.U le_top a.lands
  rw [← Category.assoc, a.over] at e
  have h : openScalars (Z.point ≫ g) Z.chart.U =
      (a.map.appLE _ _ a.lands).hom.comp (openScalars (X.point ≫ g) X.chart.U) :=
    (congrArg (fun v => ((Scheme.ΓSpecIso (CommRingCat.of (R₀))).inv ≫ v).hom) e).symm
  rw [evaluate, pull, MvPolynomial.eval₂Hom_rename, h]
  exact (MvPolynomial.map_eval₂Hom _ _ (a.map.appLE _ _ a.lands).hom u).symm

/-- Substitution carries the lift to the corresponding new slot. -/
public theorem pdLevel_slot (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ) (s : Fin (i.len+1)) (u : Poly[X]) :
    pdLevel a θ n (atSlot X i n s u) = atSlot Z j n (θ.toOrderHom s) (pull a u) := by
  change Ideal.Quotient.mk _ ((pd a θ).comp P[X,i].algebraMap.toRingHom
    (MvPolynomial.rename (Prod.mk s) u)) = _
  rw [pd_polynomial]
  apply congrArg (Ideal.Quotient.mk (F[Z,j].level n))
  apply congrArg P[Z,j].algebraMap.toRingHom
  let r := fun v : X.chart.V => (⟨a.map.appLE _ _ a.lands v.val, a.members _ v.property⟩ : Z.chart.V)
  exact (MvPolynomial.rename_rename (Prod.mk s)
    (fun v => (θ.toOrderHom v.1, r v.2)) u).trans
      (MvPolynomial.rename_rename r (Prod.mk (θ.toOrderHom s)) u).symm


/-- The distinguished open in one finite PD ring. -/
@[expose] public def away (X : SmoothChart g) (i : Δ) (n : ℕ) (u : Poly[X]) : Type u :=
  Localization.Away (atSlot X i n 0 u)

public instance awayRing (X : SmoothChart g) (i : Δ) (n : ℕ) (u : Poly[X]) :
    CommRing (away X i n u) :=
  inferInstanceAs (CommRing (Localization.Away (atSlot X i n 0 u)))

public instance awayAlgebra (X : SmoothChart g) (i : Δ) (n : ℕ) (u : Poly[X]) :
    Algebra Q[X,i,n] (away X i n u) :=
  inferInstanceAs (Algebra Q[X,i,n] (Localization.Away (atSlot X i n 0 u)))

public instance awayLocalization (X : SmoothChart g) (i : Δ) (n : ℕ) (u : Poly[X]) :
    IsLocalization.Away (atSlot X i n 0 u) (away X i n u) :=
  inferInstanceAs (IsLocalization.Away (atSlot X i n 0 u) (Localization.Away (atSlot X i n 0 u)))

local notation "L[" X "," i "," n "," u "]" => away X i n u

/-- The localization map in one simplex degree and one PD order. -/
@[expose] public def loc (X : SmoothChart g) (i : Δ) (n : ℕ) (u : Poly[X]) :
    Q[X,i,n] →+* L[X,i,n,u] := algebraMap _ _

/-- Every lift of the same section in any slot becomes invertible. -/
public theorem loc_unit (n : ℕ) (u : Poly[X]) (s : Fin (i.len+1)) {v : Poly[X]}
    (h : evaluate X v = evaluate X u) :
    IsUnit (loc X i n u (atSlot X i n s v)) := by
  have hn := (slot_nil X i n s 0 v u h).map (loc X i n u)
  rw [map_sub] at hn
  exact unit_of_nil hn (IsLocalization.Away.algebraMap_isUnit (S := L[X,i,n,u]) _)

/-- The transition in the factorial order after inverting the same lift. -/
@[expose] public def locStep (X : SmoothChart g) (i : Δ) (u : Poly[X]) (n : ℕ) :
    L[X,i,n+1,u] →+* L[X,i,n,u] :=
  IsLocalization.Away.lift (atSlot X i (n+1) 0 u)
    (g := (loc X i n u).comp (F[X,i].step n)) (loc_unit n u 0 rfl)

/-- The local transitions agree with the original transitions on numerators. -/
public theorem locStep_loc {u : Poly[X]} (n : ℕ) (b : Q[X,i,n+1]) :
    locStep X i u n (loc X i (n+1) u b) = loc X i n u (F[X,i].step n b) :=
  IsLocalization.Away.lift_eq (S := L[X,i,n+1,u]) (g := (loc X i n u).comp (F[X,i].step n))
    (atSlot X i (n+1) 0 u) (loc_unit (i := i) n u 0 rfl) b

/-- Restriction to a smaller principal open. -/
@[expose] public def further {u v : Poly[X]} (i : Δ) (n : ℕ) (h : u ∣ v) :
    L[X,i,n,u] →+* L[X,i,n,v] :=
  IsLocalization.Away.lift (atSlot X i n 0 u) (g := loc X i n v) (isUnit_of_dvd_unit (map_dvd (loc X i n v) (map_dvd
    (atSlot X i n 0) h)) (loc_unit n v 0 rfl))

/-- Restriction preserves the numerators. -/
public theorem further_loc {u v : Poly[X]} (i : Δ) (n : ℕ) (h : u ∣ v) (b : Q[X,i,n]) :
    further i n h (loc X i n u b) = loc X i n v b :=
  IsLocalization.Away.lift_eq (S := L[X,i,n,u]) (g := loc X i n v) (atSlot X i n 0 u)
    (isUnit_of_dvd_unit (map_dvd (loc X i n v) (map_dvd (atSlot X i n 0) h)) (loc_unit n v 0 rfl)) b

/-- The map to an actual test on which the indicated section is invertible. -/
@[expose] public def toTest {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    L[X,i,n,u] →+* Q[Z,j,n] :=
  IsLocalization.Away.lift (atSlot X i n 0 u) (g := pdLevel a θ n) (by
    rw [pdLevel_slot]
    apply atSlot_unit
    rwa [evaluate_pull])

/-- On the original numerator this is precisely the PD substitution. -/
public theorem toTest_loc {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j) (n : ℕ)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) (b : Q[X,i,n]) :
    toTest a θ n h (loc X i n u b) = pdLevel a θ n b :=
  IsLocalization.Away.lift_eq (S := L[X,i,n,u]) (g := pdLevel a θ n)
    (atSlot X i n 0 u) (by rw [pdLevel_slot]; apply atSlot_unit; rwa [evaluate_pull]) b

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
