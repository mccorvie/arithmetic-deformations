module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Open
import TauCeti.RingTheory.Localization.Away.MayerVietoris
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The Mayer–Vietoris sequence on
principal localizations of a common PD presentation. Surjectivity
on the intersection passes to the limit by correcting lifts using
global sections at the next order. -/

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

/-- The algebraic Mayer–Vietoris sequence for a specified square of rings. -/
@[expose] public def ExactSquare {B C D E : Type u}
    [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    (a : B →+* C) (b : B →+* D) (p : C →+* E) (q : D →+* E) : Prop :=
  Function.Injective (fun x => (a x, b x)) ∧
  Function.Exact (fun x => (a x, b x)) (fun x => p x.1 - q x.2) ∧
  Function.Surjective (fun x : C × D => p x.1 - q x.2)

section Towers
open TauCeti
variable {B C D E : ℕ → Type u} [∀ n, CommRing (B n)] [∀ n, CommRing (C n)]
    [∀ n, CommRing (D n)] [∀ n, CommRing (E n)]

private def towerMap {s : ∀ n, B (n+1) →+* B n} {t : ∀ n, C (n+1) →+* C n}
    (a : ∀ n, B n →+* C n) (e : ∀ n x, t n (a (n+1) x) = a n (s n x)) :
    ringTowerLimit s →+* ringTowerLimit t where
  toFun x := ⟨fun n => a n (x.val n), mem_ringTowerLimit.mpr fun n =>
    (e n _).trans (congrArg (a n) (mem_ringTowerLimit.mp x.property n))⟩
  map_one' := Subtype.ext (funext fun n => map_one (a n))
  map_mul' _ _ := Subtype.ext (funext fun n => map_mul (a n) _ _)
  map_zero' := Subtype.ext (funext fun n => map_zero (a n))
  map_add' _ _ := Subtype.ext (funext fun n => map_add (a n) _ _)

private theorem towers_exact {s : ∀ n, B (n+1) →+* B n} {t : ∀ n, C (n+1) →+* C n}
    {r : ∀ n, D (n+1) →+* D n} {l : ∀ n, E (n+1) →+* E n}
    (a : ∀ n, B n →+* C n) (b : ∀ n, B n →+* D n)
    (p : ∀ n, C n →+* E n) (q : ∀ n, D n →+* E n)
    (ea : ∀ n x, t n (a (n+1) x) = a n (s n x))
    (eb : ∀ n x, r n (b (n+1) x) = b n (s n x))
    (ep : ∀ n x, l n (p (n+1) x) = p n (t n x))
    (eq : ∀ n x, l n (q (n+1) x) = q n (r n x))
    (hs : ∀ n, Function.Surjective (s n))
    (hex : ∀ n, ExactSquare (a n) (b n) (p n) (q n)) :
    ExactSquare (towerMap a ea) (towerMap b eb) (towerMap p ep) (towerMap q eq) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (funext fun n => (hex n).1 (Prod.ext
      (congrArg (fun z => z.1.val n) h) (congrArg (fun z => z.2.val n) h)))
  · rintro ⟨x,y⟩
    constructor
    · intro h
      have H (n : ℕ) : ∃ z, a n z = x.val n ∧ b n z = y.val n := by
        obtain ⟨z, hz⟩ := ((hex n).2.1 (x.val n, y.val n)).mp
          (congrArg (fun z => z.val n) h)
        exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
      choose z ha hb using H
      have hz : z ∈ ringTowerLimit s := by
        refine mem_ringTowerLimit.mpr fun n => (hex n).1 (Prod.ext ?_ ?_)
        · exact (ea n _).symm.trans ((congrArg (t n) (ha _)).trans
            ((mem_ringTowerLimit.mp x.property n).trans (ha _).symm))
        · exact (eb n _).symm.trans ((congrArg (r n) (hb _)).trans
            ((mem_ringTowerLimit.mp y.property n).trans (hb _).symm))
      exact ⟨⟨z, hz⟩, Prod.ext (Subtype.ext (funext ha)) (Subtype.ext (funext hb))⟩
    · rintro ⟨z, he⟩
      rw [← he]
      exact Subtype.ext (funext fun n => (hex n).2.1.apply_apply_eq_zero (z.val n))
  · intro z
    let V (n : ℕ) := {w : C n × D n // p n w.1 - q n w.2 = z.val n}
    have next (n : ℕ) (w : V n) :
        ∃ w' : V (n+1), t n w'.val.1 = w.val.1 ∧ r n w'.val.2 = w.val.2 := by
      obtain ⟨⟨x,y⟩, h⟩ := (hex (n+1)).2.2 (z.val (n+1))
      change p _ x - q _ y = _ at h
      have hd : p n (t n x - w.val.1) - q n (r n y - w.val.2) = 0 := by
        rw [map_sub, map_sub, sub_sub_sub_comm, ← ep, ← eq, ← map_sub, h,
          mem_ringTowerLimit.mp z.property n, w.property, sub_self]
      obtain ⟨d, ed⟩ := ((hex n).2.1 (t n x - w.val.1, r n y - w.val.2)).mp hd
      obtain ⟨c, hc⟩ := hs n d
      refine ⟨⟨(x - a _ c, y - b _ c), ?_⟩, ?_, ?_⟩
      · change p _ (x - _) - q _ (y - _) = _
        have e : p _ (a _ c) - q _ (b _ c) = 0 := (hex _).2.1.apply_apply_eq_zero c
        rw [map_sub, map_sub, sub_sub_sub_comm, e, sub_zero, h]
      · change t n (x - _) = _
        rw [map_sub, ea, hc, show a n d = _ from congrArg Prod.fst ed, sub_sub_cancel]
      · change r n (y - _) = _
        rw [map_sub, eb, hc, show b n d = _ from congrArg Prod.snd ed, sub_sub_cancel]
    obtain ⟨w₀, hw⟩ := (hex 0).2.2 (z.val 0)
    let w := Nat.rec (motive := V) ⟨w₀, hw⟩ (fun n x => (next n x).choose)
    have hw' (n : ℕ) : t n (w (n+1)).val.1 = (w n).val.1 ∧
        r n (w (n+1)).val.2 = (w n).val.2 := (next n (w n)).choose_spec
    exact ⟨(⟨fun n => (w n).val.1, mem_ringTowerLimit.mpr fun n => (hw' n).1⟩,
      ⟨fun n => (w n).val.2, mem_ringTowerLimit.mpr fun n => (hw' n).2⟩),
      Subtype.ext (funext fun n => (w n).property)⟩

end Towers

private theorem exact_of_away {B C D E : Type u}
    [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    [Algebra B C] [Algebra B D] [Algebra B E]
    {f g : B} [IsLocalization.Away f C] [IsLocalization.Away g D]
    [IsLocalization.Away (f * g) E] (h : IsCoprime f g)
    (p : C →+* E) (q : D →+* E)
    (hp : ∀ x, p (algebraMap B C x) = algebraMap B E x)
    (hq : ∀ x, q (algebraMap B D x) = algebraMap B E x) :
    ExactSquare (algebraMap B C) (algebraMap B D) p q :=
  ⟨IsLocalization.Away.mayerVietoris_injective h,
    IsLocalization.Away.mayerVietoris_exact h hp hq,
    IsLocalization.Away.mayerVietoris_surjective h hp hq⟩

/-- The actual finite order localizations form an exact square. -/
public theorem finite_exact (i : Δ) (n : ℕ) {u v : Poly[X]}
    (h : IsCoprime (evaluate X u) (evaluate X v)) :
    ExactSquare (loc X i n u) (loc X i n v)
      (further i n (dvd_mul_right u v)) (further i n (dvd_mul_left v u)) := by
  have hc := atSlot_coprime i n h
  have : IsLocalization.Away (atSlot X i n 0 u * atSlot X i n 0 v) L[X,i,n,u*v] := by
    rw [← map_mul]
    infer_instance
  exact exact_of_away (C := L[X,i,n,u]) (D := L[X,i,n,v]) (E := L[X,i,n,u*v]) hc
    (further i n (dvd_mul_right u v)) (further i n (dvd_mul_left v u))
    (further_loc i n (dvd_mul_right u v)) (further_loc i n (dvd_mul_left v u))

/-- Compatible families on the principal open of the PD diagonal. -/
@[expose] public def localized (X : SmoothChart g) (i : Δ) (u : Poly[X]) :
    Subring (∀ n, L[X,i,n,u]) := TauCeti.ringTowerLimit (locStep X i u)

/-- Restrict completed coefficients to the principal open at each order. -/
public def locLimit (X : SmoothChart g) (i : Δ) (u : Poly[X]) :
    X.chart.completedPD i.len →+* localized X i u :=
  towerMap (B := fun n => Q[X,i,n]) (C := fun n => L[X,i,n,u])
    (s := F[X,i].step) (t := locStep X i u) (fun n => loc X i n u) (locStep_loc (i := i) (u := u))

/-- Restriction is computed on numerators at each order. -/
public theorem locLimit_val (i : Δ) (u : Poly[X]) (z : X.chart.completedPD i.len) (n : ℕ) :
    (locLimit X i u z).val n = loc X i n u (z.val n) := by rfl

/-- Maps out of a finite localization are determined on numerators. -/
public theorem loc_ext {n : ℕ} {u : Poly[X]} {B : Type u} [CommRing B]
    {f g : L[X,i,n,u] →+* B} (h : ∀ z, f (loc X i n u z) = g (loc X i n u z)) :
    f = g :=
  IsLocalization.ringHom_ext (.powers (atSlot X i n 0 u)) (RingHom.ext h)

private theorem further_step {u v : Poly[X]} (i : Δ) (h : u ∣ v) (n : ℕ)
    (x : L[X,i,n+1,u]) :
    locStep X i v n (further i (n+1) h x) = further i n h (locStep X i u n x) := by
  suffices e : (locStep X i v n).comp (further i (n+1) h) =
      (further i n h).comp (locStep X i u n) from RingHom.congr_fun e x
  apply loc_ext (u := u) (i := i) (n := n+1)
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, further_loc, locStep_loc, locStep_loc, further_loc]

/-- Restrict completed localizations to a smaller principal open. -/
public def furtherLimit {u v : Poly[X]} (i : Δ) (h : u ∣ v) :
    localized X i u →+* localized X i v :=
  towerMap (B := fun n => L[X,i,n,u]) (C := fun n => L[X,i,n,v])
    (s := locStep X i u) (t := locStep X i v) (fun n => further i n h) (further_step i h)

/-- Coordinates of the completed restriction map. -/
public theorem furtherLimit_val {u v : Poly[X]} (i : Δ) (h : u ∣ v)
    (x : localized X i u) (n : ℕ) :
    (furtherLimit i h x).val n = further i n h (x.val n) := by rfl

/-- Mayer–Vietoris for the completed localizations. This includes
surjectivity of the difference on the completed overlap. -/
public theorem localized_exact (i : Δ) {u v : Poly[X]}
    (h : IsCoprime (evaluate X u) (evaluate X v)) :
    ExactSquare (locLimit X i u) (locLimit X i v)
      (furtherLimit i (dvd_mul_right u v)) (furtherLimit i (dvd_mul_left v u)) := by
  have hs (n : ℕ) : Function.Surjective (F[X,i].step n) := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  exact towers_exact (B := fun n => Q[X,i,n]) (C := fun n => L[X,i,n,u])
    (D := fun n => L[X,i,n,v]) (E := fun n => L[X,i,n,u*v])
    (s := F[X,i].step) (t := locStep X i u) (r := locStep X i v)
    (l := locStep X i (u*v)) (fun n => loc X i n u) (fun n => loc X i n v)
    (fun n => further i n (dvd_mul_right u v)) (fun n => further i n (dvd_mul_left v u))
    (locStep_loc (i := i) (u := u)) (locStep_loc (i := i) (u := v))
    (further_step i (dvd_mul_right u v)) (further_step i (dvd_mul_left v u)) hs (fun n => finite_exact i n h)

private theorem test_step {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) (n : ℕ) (x : L[X,i,n+1,u]) :
    F[Z,j].step n (toTest a θ (n+1) h x) = toTest a θ n h (locStep X i u n x) := by
  suffices e : (F[Z,j].step n).comp (toTest a θ (n+1) h) =
      (toTest a θ n h).comp (locStep X i u n) from RingHom.congr_fun e x
  apply loc_ext (u := u) (i := i) (n := n+1)
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, toTest_loc, locStep_loc, toTest_loc]
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The comparison from a localized presentation to the actual
presentation chosen on a test over that principal open. -/
public def toTestLimit {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    localized X i u →+* Z.chart.completedPD j.len :=
  towerMap (B := fun n => L[X,i,n,u]) (C := fun n => Q[Z,j,n])
    (s := locStep X i u) (t := F[Z,j].step) (fun n => toTest a θ n h) (test_step a θ h)

/-- Coordinates of the comparison with the chart over the open. -/
public theorem toTestLimit_val {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) (x : localized X i u) (n : ℕ) :
    (toTestLimit a θ h x).val n = toTest a θ n h (x.val n) := by rfl

/-- The actual completed map factors through this localization. -/
public theorem toTestLimit_loc {u : Poly[X]} (a : X ⟶ Z) (θ : i ⟶ j)
    (h : IsUnit (a.map.appLE _ _ a.lands (evaluate X u))) :
    (toTestLimit a θ h).comp (locLimit X i u) = pdLimit a θ := by
  apply RingHom.ext
  intro z
  exact Subtype.ext (funext fun n => toTest_loc a θ n h (z.val n))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
