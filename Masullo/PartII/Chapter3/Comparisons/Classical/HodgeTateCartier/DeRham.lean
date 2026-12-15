module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Exterior
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Verify the de Rham rule for
the coefficient differential on arbitrary products of exact one-forms
on the root quotient. Expansion along the first row of a determinant
gives the signs of the ordered wedge formula. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial Set.powersetCard

universe u

section Order

variable {W : Type u} [LinearOrder W] {j : ℕ}

/-- Delete the coordinate in position `k` of an increasing wedge. -/
@[expose] def omitIndex (s : Set.powersetCard W (j+1)) (k : Fin (j+1)) :
    Set.powersetCard W j :=
  ofCard (s := s.val.erase (ofFinEmbEquiv.symm s k)) (by
    have hk : ofFinEmbEquiv.symm s k ∈ s.val := s.val.orderEmbOfFin_mem s.prop k
    rw [Finset.card_erase_of_mem hk, card_eq, Nat.add_sub_cancel])

theorem omitIndex_apply (s : Set.powersetCard W (j+1)) (k : Fin (j+1)) (i : Fin j) :
    ofFinEmbEquiv.symm (omitIndex s k) i = ofFinEmbEquiv.symm s (k.succAbove i) := by
  let e := ofFinEmbEquiv.symm s
  have he : (fun l => e (k.succAbove l)) = ⇑(ofFinEmbEquiv.symm (omitIndex s k)) := by
    refine Finset.orderEmbOfFin_unique (card_eq (omitIndex s k)) ?_
      (e.strictMono.comp (Fin.strictMono_succAbove k))
    intro l
    exact Finset.mem_erase.mpr ⟨e.injective.ne (Fin.succAbove_ne k l),
      s.val.orderEmbOfFin_mem s.prop _⟩
  exact congrFun he.symm i

private theorem count_before (s : Set.powersetCard W j) (k : Fin j) :
    (s.val.filter (· < ofFinEmbEquiv.symm s k)).card = k.val := by
  let e := ofFinEmbEquiv.symm s
  have he : Finset.univ.map e.toEmbedding = s.val :=
    s.val.map_orderEmbOfFin_univ s.prop
  have hfilter : Finset.univ.filter ((· < e k) ∘ e.toEmbedding) = Finset.Iio k := by
    ext l
    rw [Finset.mem_filter, Finset.mem_Iio, and_iff_right (Finset.mem_univ _)]
    exact e.lt_iff_lt
  change (s.val.filter (· < e k)).card = _
  rw [← he, Finset.filter_map, hfilter, Finset.card_map, Fin.card_Iio]

variable {Z A : Type u} [CommRing Z] [CommRing A] [Algebra Z A] (D : W → Derivation Z A A)

/-- The usual ordered formula, indexed by positions in the output wedge. -/
theorem dTo_ordered (a : Set.powersetCard W j → A) (s : Set.powersetCard W (j+1)) :
    dTo D (j+1) a s = ∑ k : Fin (j+1), (-1 : A) ^ k.val *
      D (ofFinEmbEquiv.symm s k) (a (omitIndex s k)) := by
  rw [dTo_apply, Finset.attach_eq_univ]
  symm
  refine Fintype.sum_equiv (s.val.orderIsoOfFin s.prop).toEquiv _ _ fun k => ?_
  change _ = wedgeSign Z s.val (ofFinEmbEquiv.symm s k) •
    D (ofFinEmbEquiv.symm s k) (a (omitIndex s k))
  rw [wedgeSign, count_before, Algebra.smul_def, map_pow, map_neg, map_one]

end Order

section Jacobians

variable {Z W A : Type u} [CommRing Z] [CommRing A] [Algebra Z A] [LinearOrder W]
  (D : W → Derivation Z A A)

/-- The minors of the matrix of coordinate derivatives of a tuple. -/
@[expose] def minors {j : ℕ} (u : Fin j → A) (s : Set.powersetCard W j) : A :=
  (Matrix.of fun i k => D (ofFinEmbEquiv.symm s k) (u i)).det

private theorem minors_cons {j : ℕ} (a : A) (u : Fin j → A)
    (s : Set.powersetCard W (j+1)) :
    minors D (Fin.cons a u) s = ∑ k : Fin (j+1), (-1 : A) ^ k.val *
      D (ofFinEmbEquiv.symm s k) a * minors D u (omitIndex s k) := by
  rw [minors, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.of_apply, Fin.cons_zero, minors]
  refine congrArg (_ * ·) (congrArg Matrix.det ?_)
  ext i l
  rw [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Matrix.of_apply, omitIndex_apply]

private theorem dTo_mul_minors {j : ℕ} (a : A) (u : Fin j → A) :
    dTo D (j+1) (a • minors D u) =
      a • dTo D (j+1) (minors D u) + minors D (Fin.cons a u) := by
  funext s
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dTo_ordered, dTo_ordered, minors_cons,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

end Jacobians

section Exact

variable {Z W : Type u} [CommRing Z] [LinearOrder W] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
  (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y) (MvPolynomial W Z ⧸ rootIdeal p y))
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)

/-- Every wedge of exact differentials is closed. -/
theorem minors_closed (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    {j : ℕ} (u : Fin j → U) : dTo D (j+1) (minors D u) = 0 := by
  induction j with
  | zero =>
    funext s
    rw [Pi.zero_apply, dTo_ordered]
    exact Finset.sum_eq_zero fun k _ => by
      have h0 : IsEmpty (Fin (0 + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
      rw [minors, Matrix.det_isEmpty, Derivation.map_one_eq_zero, mul_zero]
  | succ j ih =>
    have he := dTo_mul_minors D (u 0) (Fin.tail u)
    rw [ih, smul_zero, zero_add, Fin.cons_self_tail] at he
    rw [← he, root_dTo_dTo p y D hx]

/-- Leibniz rule in coordinates for `a du₁ ∧ ⋯ ∧ duⱼ`. -/
theorem dTo_minors (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    {j : ℕ} (a : U) (u : Fin j → U) :
    dTo D (j+1) (a • minors D u) = minors D (Fin.cons a u) := by
  rw [dTo_mul_minors, minors_closed p y D hx, smul_zero, zero_add]

variable [Fintype W]

/-- Ordered coefficients of a product of exact forms are the corresponding
Jacobian minors, with no factorial in the formula. -/
theorem wedgeCoefficients_exact (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) {j : ℕ} (u : Fin j → U) :
    wedgeCoefficients p y hz j
      (exteriorPower.ιMulti U j (fun i => KaehlerDifferential.D Z U (u i))) = minors D u := by
  funext s
  rw [wedgeCoefficients_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, minors]
  apply congrArg Matrix.det
  ext i k
  rw [Matrix.of_apply, Matrix.of_apply, Module.Basis.coord_apply, rootKaehlerBasis_repr_D p y hz D hx]

/-- The coefficient differential sends `a du₁ ∧ ⋯ ∧ duⱼ` to
`da ∧ du₁ ∧ ⋯ ∧ duⱼ` in every degree. -/
theorem dTo_wedgeCoefficients (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    {j : ℕ} (a : U) (u : Fin j → U) :
    dTo D (j+1) (wedgeCoefficients p y hz j
      (a • exteriorPower.ιMulti U j (fun i => KaehlerDifferential.D Z U (u i)))) =
      wedgeCoefficients p y hz (j+1) (exteriorPower.ιMulti U (j+1)
        (fun i => KaehlerDifferential.D Z U (Fin.cons (α := fun _ => U) a u i))) := by
  rw [map_smul, wedgeCoefficients_exact p y D hz hx,
    wedgeCoefficients_exact p y D hz hx, dTo_minors p y D hx]

end Exact

section Forms

variable {Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
  (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
  (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y) (MvPolynomial W Z ⧸ rootIdeal p y))
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "Ω" j:arg => (⋀[U]^j (KaehlerDifferential Z U))

/-- Differential into the indicated exterior degree on the relative Kähler
forms of the root quotient. As for `dTo`, the map into degree zero is zero. -/
def formDTo (hz : (p : Z) = 0) (j : ℕ) : Ω (j-1) →ₗ[Z] Ω j :=
  ((wedgeCoefficients p y hz j).symm.restrictScalars Z).toLinearMap.comp
    ((dTo D j).comp ((wedgeCoefficients p y hz (j-1)).restrictScalars Z).toLinearMap)

theorem wedgeCoefficients_formDTo (hz : (p : Z) = 0) (j : ℕ) (η : Ω (j-1)) :
    wedgeCoefficients p y hz j (formDTo p y D hz j η) =
      dTo D j (wedgeCoefficients p y hz (j-1) η) :=
  (wedgeCoefficients p y hz j).apply_symm_apply _

/-- The defining de Rham rule on decomposable products of differentials. -/
theorem formDTo_ιMulti (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    {j : ℕ} (a : U) (u : Fin j → U) :
    formDTo p y D hz (j+1)
      (a • exteriorPower.ιMulti U j (fun i => KaehlerDifferential.D Z U (u i))) =
      exteriorPower.ιMulti U (j+1)
        (fun i => KaehlerDifferential.D Z U (Fin.cons (α := fun _ => U) a u i)) := by
  apply (wedgeCoefficients p y hz (j+1)).injective
  rw [wedgeCoefficients_formDTo]
  exact dTo_wedgeCoefficients p y D hz hx a u

theorem formDTo_zero (hz : (p : Z) = 0) : formDTo p y D hz 0 = 0 := by
  apply LinearMap.ext
  intro η
  apply (wedgeCoefficients p y hz 0).injective
  rw [wedgeCoefficients_formDTo, dTo_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem formDTo_formDTo (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0) (j : ℕ) (η : Ω (j-1)) :
    formDTo p y D hz (j+1) (formDTo p y D hz j η) = 0 := by
  apply (wedgeCoefficients p y hz (j+1)).injective
  rw [wedgeCoefficients_formDTo, map_zero]
  change dTo D (j+1) (wedgeCoefficients p y hz j (formDTo p y D hz j η)) = 0
  rw [wedgeCoefficients_formDTo, root_dTo_dTo p y D hx]

/-- The sum of the ordered Cartier wedges as an actual relative form. -/
@[expose] def cartierForm (j : ℕ) (z : Set.powersetCard W j → Z) : Ω j :=
  ∑ s, z s • exteriorPower.ιMulti_family U j
    (fun i : W => (x i) ^ (p-1) • KaehlerDifferential.D Z U (x i)) s

theorem wedgeCoefficients_cartierForm (hz : (p : Z) = 0)
    (j : ℕ) (z : Set.powersetCard W j → Z) :
    wedgeCoefficients p y hz j (cartierForm p y j z) = representativeAt p y j z := by
  rw [cartierForm, map_sum]
  have hs (v : Z) (ω : Ω j) : wedgeCoefficients p y hz j (v • ω) =
      v • wedgeCoefficients p y hz j ω :=
    ((wedgeCoefficients p y hz j).restrictScalars Z).map_smul v ω
  simp only [hs, wedgeCoefficients_cartier, ← map_smul (representativeAt p y j)]
  rw [← map_sum]
  apply congrArg (representativeAt p y j)
  simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
    (Pi.basisFun Z (Set.powersetCard W j)).sum_repr z

theorem cartierForm_closed (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (j : ℕ) (z : Set.powersetCard W j → Z) :
    formDTo p y D hz (j+1) (cartierForm p y j z) = 0 := by
  apply (wedgeCoefficients p y hz (j+1)).injective
  rw [wedgeCoefficients_formDTo, map_zero]
  change dTo D (j+1) (wedgeCoefficients p y hz j (cartierForm p y j z)) = 0
  rw [wedgeCoefficients_cartierForm, representativeAt_closed p y D hx]

/-- Integration on the exterior powers of relative Kähler differentials.
A closed `j`-form is a boundary plus a sum of ordered Cartier wedges.
The scalar coefficients are unique, with no uniqueness asserted for the primitive. -/
theorem root_integrate_forms (hz : (p : Z) = 0)
    (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (j : ℕ) (ω : Ω j) (hω : formDTo p y D hz (j+1) ω = 0) :
    ∃! z : Set.powersetCard W j → Z, ∃ η : Ω (j-1),
      ω = formDTo p y D hz j η + cartierForm p y j z := by
  let a := wedgeCoefficients p y hz j ω
  have ha : dTo D (j+1) a = 0 :=
    (wedgeCoefficients_formDTo p y D hz (j+1) ω).symm.trans
      ((congrArg _ hω).trans (map_zero _))
  obtain ⟨g,hg⟩ := root_integrate_degree p y D hz hx j a ha
  refine ⟨residueAt p y j a, ⟨(wedgeCoefficients p y hz (j-1)).symm g, ?_⟩, ?_⟩
  · apply (wedgeCoefficients p y hz j).injective
    rw [map_add, wedgeCoefficients_formDTo, LinearEquiv.apply_symm_apply,
      wedgeCoefficients_cartierForm]
    exact hg
  · rintro z ⟨η,hη⟩
    have he := congrArg (wedgeCoefficients p y hz j) hη
    rw [map_add, wedgeCoefficients_formDTo, wedgeCoefficients_cartierForm] at he
    unfold a
    rw [he, map_add, residueAt_dTo p y D hz hx, zero_add, residueAt_representativeAt]

end Forms

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
