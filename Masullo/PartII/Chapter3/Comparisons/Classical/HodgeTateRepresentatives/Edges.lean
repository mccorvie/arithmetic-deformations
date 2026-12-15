module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Line
public import StacksFrontier.RingTheory.DeRham.Complex
import Mathlib.Data.Finset.Max

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32 (Complete II.3.8.3.1, p. 209).
Evaluation of successive edges by the ordered comparison. At a missing
positive vertex the derivative of the inserted unit vanishes. In particular
the difference on each edge has the sign of its terminal endpoint. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open Crystalline HodgeTateForms

universe u

section Products

variable {P T M : Type u} [CommRing P] [CommRing T] [AddCommGroup M]
    {n : ℕ} (v : Fin (n+1) → P →+* T) (g : T →+ M)

local notation:max "W" a:arg => ∏ j, v j (a j)
local notation:max "δ" w:arg i:arg => (v (Fin.succ i) (w i) - v (Fin.castSucc i) (w i))

private theorem vertex_mul (a : Fin (n+1) → P) (i : Fin (n+1)) (x : P) :
    (W a) * v i x = W (Function.update a i (a i * x)) := by
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
  simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _),
    map_mul, mul_right_comm (v i (a i)) _ (v i x)]

private theorem missing_vertex
    (hg : ∀ a : Fin (n+1) → P, ∀ i : Fin n, a i.succ = 1 → g (W a) = 0)
    (w : Fin n → P) (k : Fin n) (t : Finset (Fin n)) (ht : ∀ i ∈ t, i < k)
    (a : Fin (n+1) → P) (ha : a k.succ = 1) :
    g ((W a) * ∏ i ∈ t, δ w i) = 0 := by
  induction t using Finset.induction_on generalizing a with
  | empty => rw [Finset.prod_empty, mul_one, hg a k ha]
  | @insert i t hi ih =>
    have h := ht i (Finset.mem_insert_self ..)
    have h' : ∀ j ∈ t, j < k := fun j hj => ht j (Finset.mem_insert_of_mem hj)
    have hs : k.succ ≠ i.succ := (Fin.succ_lt_succ_iff.mpr h).ne'
    have hc : k.succ ≠ i.castSucc :=
      (Fin.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.mpr h)).ne'
    rw [Finset.prod_insert hi, ← mul_assoc, mul_sub, sub_mul, map_sub, vertex_mul, vertex_mul,
      ih h' _ (by rw [Function.update_of_ne hs, ha]),
      ih h' _ (by rw [Function.update_of_ne hc, ha]), sub_self]

private theorem terminal_factors
    (hg : ∀ a : Fin (n+1) → P, ∀ i : Fin n, a i.succ = 1 → g (W a) = 0)
    (w : Fin n → P) (t : Finset (Fin n))
    (a : Fin (n+1) → P) (ha : ∀ i ∈ t, a i.succ = 1) :
    g ((W a) * ∏ i ∈ t, δ w i) = g ((W a) * ∏ i ∈ t, v i.succ (w i)) := by
  induction t using Finset.induction_on_max generalizing a with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]
  | insert k t ht ih =>
    have hk : k ∉ t := fun h => (lt_irrefl k) (ht k h)
    have hc : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
    rw [Finset.prod_insert hk, Finset.prod_insert hk, ← mul_assoc, mul_sub, sub_mul,
      map_sub, vertex_mul, vertex_mul, missing_vertex v g hg w k t ht
        (Function.update a k.castSucc (a k.castSucc * w k)) (by rw [Function.update_of_ne hc]; exact ha _ (Finset.mem_insert_self ..)),
      sub_zero, ← mul_assoc, vertex_mul]
    exact ih _ fun i hi => (Function.update_of_ne (Fin.succ_lt_succ_iff.mpr (ht i hi)).ne
      _ _).trans (ha i (Finset.mem_insert_of_mem hi))

private theorem edge_differences
    (hg : ∀ a : Fin (n+1) → P, ∀ i : Fin n, a i.succ = 1 → g (W a) = 0)
    (b : P) (w : Fin n → P) :
    g (v 0 b * ∏ i, δ w i) = g (W (Fin.cons (α := fun _ : Fin (n+1) => P) b w)) := by
  have h := terminal_factors v g hg w Finset.univ (Fin.cons (α := fun _ : Fin (n+1) => P) b (fun _ => 1))
    (fun _ _ => Fin.cons_succ ..)
  have he : (W (Fin.cons (α := fun _ : Fin (n+1) => P) b (fun _ => 1))) = v 0 b := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_one, Finset.prod_const_one, mul_one]
  rw [he] at h
  refine h.trans ?_
  rw [Fin.prod_univ_succ (n := n)]
  simp only [Fin.cons_zero, Fin.cons_succ]

end Products

section Forms

variable {S L P T : Type u} [CommRing S] [CommRing L] [Algebra S L]
    [CommRing P] [CommRing T] {n : ℕ} (x : P →+* L)

local notation "Ω" => KaehlerDifferential S L
local notation "D" => KaehlerDifferential.D S L
local notation "wedge" => exteriorPower.ιMulti L n (M := Ω)

/-- A product of ordinary differences on successive edges gives the
ordered wedge with the initial factor left undifferentiated. -/
theorem ordered_edge_product (v : Fin (n+1) → P →+* T) (g : T →+ ⋀[L]^n Ω)
    (hg : ∀ a : Fin (n+1) → P, g (∏ i, v i (a i)) =
      x (a 0) • wedge (fun i => D (x (a i.succ)))) (b : P) (w : Fin n → P) :
    g (v 0 b * ∏ i, (v i.succ (w i) - v i.castSucc (w i))) =
      x b • wedge (fun i => D (x (w i))) := by
  have hz (a : Fin (n+1) → P) (i : Fin n) (h : a i.succ = 1) :
      g (∏ j, v j (a j)) = 0 := by
    rw [hg]
    apply smul_eq_zero_of_right
    apply AlternatingMap.map_coord_zero _ i
    rw [h, map_one, Derivation.map_one_eq_zero]
  rw [edge_differences v g hz b w, hg]
  simp only [Fin.cons_zero, Fin.cons_succ]

private theorem divided_product (p : ℕ) (b : T) (z : Fin n → T) :
    (p ^ n) • (b * ∏ i, z i) = b * ∏ i, ((p : T) * z i) := by
  rw [nsmul_eq_mul, Nat.cast_pow, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_left_comm]

private theorem wedge_pow (p : ℕ) (w : Fin n → L) :
    wedge (fun i => D (w i ^ p)) =
      (p ^ n) • wedge (fun i => w i ^ (p-1) • D (w i)) := by
  simp only [Derivation.leibniz_pow]
  simp_rw [← Nat.cast_smul_eq_nsmul L]
  rw [AlternatingMap.map_smul_univ (wedge) (fun _ => (p : L)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]

/-- Integral product of divided increments on adjacent edges. The
only cancellation takes place in the ordinary forms over S. -/
theorem ordered_increment_product (p : ℕ) [Fact p.Prime] (M : DividedPowerRing.{u})
    (v : Fin (n+1) → P →+* M) (g : M →+ ⋀[L]^n Ω)
    (hg : ∀ a : Fin (n+1) → P, g (∏ i, v i (a i)) =
      x (a 0) • wedge (fun i => D (x (a i.succ))))
    (hr : IsSMulRegular (⋀[L]^n Ω) (p : S)) (b : P) (w : Fin n → P)
    (hw : ∀ i, v i.succ (w i) - v i.castSucc (w i) ∈ M.ideal) :
    g (v 0 b * ∏ i, increment p M (v i.castSucc (w i)) (v i.succ (w i))) =
      x b • wedge (fun i => x (w i) ^ (p-1) • D (x (w i))) := by
  apply hr.pow n
  change (p : S) ^ n • g _ = (p : S) ^ n • (x b • _)
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    ← map_nsmul, divided_product, smul_comm (p ^ n : ℕ) (x b)]
  have h := ordered_edge_product x v g hg b (fun i => w i ^ p)
  simp only [map_pow, increment_mul p M (hw _)] at h
  rw [h, wedge_pow p (fun i => x (w i))]

end Forms

end Masullo.ADIV.PrimeComparison.HodgeTateCup
