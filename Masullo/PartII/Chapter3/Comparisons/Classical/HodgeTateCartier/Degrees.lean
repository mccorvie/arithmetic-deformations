module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Homotopy
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Quotient.Defs

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Restrict the Cartier homotopy
calculation to each exterior degree. A form of degree `j` is specified by
its coefficients on increasing wedges, indexed by `Set.powersetCard W j`. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial

universe u

section Grades

variable {W A : Type u} [AddCommGroup A]

private def extend (Z : Type u) [CommRing Z] [Module Z A] (j : ℕ) :
    (Set.powersetCard W j → A) →ₗ[Z] (Finset W → A) where
  toFun a s := if h : s.card = j then a (Set.powersetCard.ofCard h) else 0
  map_add' a b := by
    funext s
    rw [Pi.add_apply]
    split_ifs <;> simp only [Pi.add_apply, add_zero]
  map_smul' z a := by
    funext s
    rw [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp only [Pi.smul_apply, smul_zero]

private def restrict (Z : Type u) [CommRing Z] [Module Z A] (j : ℕ) :
    (Finset W → A) →ₗ[Z] (Set.powersetCard W j → A) where
  toFun a s := a s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem extend_card (Z : Type u) [CommRing Z] [Module Z A] {j : ℕ}
    (a : Set.powersetCard W j → A) {s : Finset W} (hs : s.card = j) :
    extend Z j a s = a (Set.powersetCard.ofCard hs) := dite_eq_left hs

private theorem extend_apply (Z : Type u) [CommRing Z] [Module Z A] {j : ℕ}
    (a : Set.powersetCard W j → A) (s : Set.powersetCard W j) :
    extend Z j a s.val = a s := by
  simp only [extend, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left (Set.powersetCard.card_eq s),
    Set.powersetCard.ofCard_coe]

private theorem restrict_extend (Z : Type u) [CommRing Z] [Module Z A] {j : ℕ}
    (a : Set.powersetCard W j → A) : restrict Z j (extend Z j a) = a :=
  funext fun s => extend_apply Z a s

end Grades

section Derivative

variable {Z W A : Type u} [CommRing Z] [CommRing A] [Algebra Z A] [LinearOrder W]
  (D : W → Derivation Z A A)

/-- Differential into degree `j`. At `j = 0` this is the zero map from
functions, so that its range is the degree-zero boundary submodule. -/
def dTo (j : ℕ) :
    (Set.powersetCard W (j-1) → A) →ₗ[Z] (Set.powersetCard W j → A) :=
  (restrict Z j).comp ((d D).comp (extend Z (j-1)))

/-- The signed sum of partial derivatives after deleting one wedge index. -/
theorem dTo_apply (j : ℕ) (a : Set.powersetCard W (j-1) → A) (s : Set.powersetCard W j) :
    dTo D j a s = ∑ i ∈ s.val.attach, wedgeSign Z s.val i.val • D i.val
      (a (Set.powersetCard.ofCard ((Finset.card_erase_of_mem i.property).trans
        (congrArg (· - 1) (Set.powersetCard.card_eq s))))) := by
  change d D (extend Z (j-1) a) s.val = _
  rw [d_apply, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun i _ => by
    rw [extend_card Z a ((Finset.card_erase_of_mem i.property).trans
      (congrArg (· - 1) (Set.powersetCard.card_eq s)))]

/-- There is no incoming boundary in degree zero. -/
theorem dTo_zero : dTo D 0 = 0 := by
  apply LinearMap.ext
  intro a
  funext s
  rw [dTo_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := Finset.card_pos.mpr (show s.val.Nonempty from ⟨i.val,i.property⟩)
  rw [Set.powersetCard.card_eq] at h
  exact (lt_irrefl _ h).elim

private theorem dTo_restrict (j : ℕ) (a : Finset W → A) :
    dTo D j (restrict Z (j-1) a) = restrict Z j (d D a) := by
  funext s
  change d D (extend Z (j-1) (restrict Z (j-1) a)) s.val = d D a s.val
  rw [d_apply, d_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hs : (s.val.erase i).card = j-1 :=
    (Finset.card_erase_of_mem hi).trans (congrArg (· - 1) (Set.powersetCard.card_eq s))
  rw [extend_card Z _ hs]
  rfl

private theorem extend_dTo (j : ℕ) (a : Set.powersetCard W j → A) :
    extend Z (j+1) (dTo D (j+1) a) = d D (extend Z j a) := by
  funext s
  by_cases hs : s.card = j+1
  · rw [extend_card Z _ hs]
    rfl
  · have he (i : W) (hi : i ∈ s) : (s.erase i).card ≠ j := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    change (if h : s.card = j+1 then _ else (0 : A)) = _
    rw [dite_eq_right hs, d_apply]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have h0 : extend Z j a (s.erase i) = 0 := dite_eq_right (he i hi)
    rw [h0, map_zero, smul_zero]

/-- Closed forms in degree `j`. -/
def cycles (j : ℕ) : Submodule Z (Set.powersetCard W j → A) :=
  LinearMap.ker (dTo D (j+1))

theorem mem_cycles (j : ℕ) (a : Set.powersetCard W j → A) :
    a ∈ cycles D j ↔ dTo D (j+1) a = 0 := LinearMap.mem_ker

/-- The exact forms inside the closed forms. -/
def boundaries (j : ℕ) : Submodule Z (cycles D j) :=
  (LinearMap.range (dTo D j)).comap (cycles D j).subtype

theorem mem_boundaries (j : ℕ) (a : cycles D j) :
    a ∈ boundaries D j ↔ ∃ g, dTo D j g = a.val := LinearMap.mem_range

end Derivative

section FixedDegree

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" => fun i : W => Ideal.Quotient.mk (rootIdeal p y) (X i)

/-- The scalar Cartier coordinates in exterior degree `j`. -/
def residueAt (j : ℕ) :
    (Set.powersetCard W j → U) →ₗ[Z] (Set.powersetCard W j → Z) :=
  (restrict Z j).comp ((residue p y).comp (extend Z j))

/-- The canonical representatives in exterior degree `j`. -/
def representativeAt (j : ℕ) :
    (Set.powersetCard W j → Z) →ₗ[Z] (Set.powersetCard W j → U) :=
  (restrict Z j).comp ((representative p y).comp (extend Z j))

theorem residueAt_apply (j : ℕ) (a : Set.powersetCard W j → U) (s : Set.powersetCard W j) :
    residueAt p y j a s = (rootBasis p y).repr (a s) (cartierIndex p s.val) := by
  change residue p y (extend Z j a) s.val = _
  rw [residue_apply, extend_apply]

theorem representativeAt_apply (j : ℕ) (z : Set.powersetCard W j → Z)
    (s : Set.powersetCard W j) :
    representativeAt p y j z s = algebraMap Z U (z s) * ∏ i ∈ s.val, (x) i ^ (p-1) := by
  change representative p y (extend Z j z) s.val = _
  rw [representative_apply, extend_apply]

private theorem residueAt_restrict (j : ℕ) (a : Finset W → U) :
    residueAt p y j (restrict Z j a) = restrict Z j (residue p y a) := by
  funext s
  rw [residueAt_apply]
  rfl

private theorem representativeAt_restrict (j : ℕ) (a : Finset W → Z) :
    representativeAt p y j (restrict Z j a) = restrict Z j (representative p y a) := by
  funext s
  rw [representativeAt_apply]
  exact (representative_apply p y a s.val).symm

theorem residueAt_representativeAt (j : ℕ) (z : Set.powersetCard W j → Z) :
    residueAt p y j (representativeAt p y j z) = z := by
  change residueAt p y j (restrict Z j (representative p y (extend Z j z))) = _
  rw [residueAt_restrict, residue_representative, restrict_extend]

variable [LinearOrder W] (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y)
  (MvPolynomial W Z ⧸ rootIdeal p y))

/-- In the root algebra every boundary in degree `j` is closed. -/
theorem root_dTo_dTo (hx : ∀ i k, D i ((x) k) = if k = i then 1 else 0)
    (j : ℕ) (g : Set.powersetCard W (j-1) → U) : dTo D (j+1) (dTo D j g) = 0 := by
  change dTo D (j+1) (restrict Z (j+1-1) (d D (extend Z (j-1) g))) = _
  rw [dTo_restrict, root_d_d p y D hx, map_zero]

/-- Every scalar family gives a cocycle. -/
theorem representativeAt_closed (hx : ∀ i k, D i ((x) k) = if k = i then 1 else 0)
    (j : ℕ) (z : Set.powersetCard W j → Z) : dTo D (j+1) (representativeAt p y j z) = 0 := by
  change dTo D (j+1) (restrict Z (j+1-1) (representative p y (extend Z j z))) = _
  rw [dTo_restrict, d_representative p y D hx, map_zero]

variable [Fintype W]

/-- The degree-`j` coefficient detector vanishes on every boundary. -/
theorem residueAt_dTo (hz : (p : Z) = 0) (hx : ∀ i k, D i ((x) k) = if k = i then 1 else 0)
    (j : ℕ) (g : Set.powersetCard W (j-1) → U) :
    residueAt p y j (dTo D j g) = 0 := by
  change residueAt p y j (restrict Z j (d D (extend Z (j-1) g))) = _
  rw [residueAt_restrict, residue_d p y D hz hx, map_zero]

/-- The projection to Cartier representatives is homotopic to the identity
by a single family of degree-lowering linear maps. -/
theorem root_homotopy_degree (hz : (p : Z) = 0)
    (hx : ∀ i k, D i ((x) k) = if k = i then 1 else 0) :
    ∃ h : ∀ j : ℕ, (Set.powersetCard W j → U) →ₗ[Z] (Set.powersetCard W (j-1) → U),
      h 0 = 0 ∧ ∀ (j : ℕ) (a : Set.powersetCard W j → U),
        a - dTo D j (h j a) - representativeAt p y j (residueAt p y j a) =
          h (j+1) (dTo D (j+1) a) := by
  obtain ⟨H,hH⟩ := root_homotopy p y D hz hx
  let h (j : ℕ) := (restrict Z (j-1)).comp (H.comp (extend Z j))
  refine ⟨fun j => if j = 0 then 0 else h j, ite_eq_left rfl, fun j a => ?_⟩
  have he := congrArg (restrict Z j) (hH (extend Z j a))
  rw [map_sub, map_add, ← dTo_restrict, ← extend_dTo, ← representativeAt_restrict,
    ← residueAt_restrict, restrict_extend, ← sub_sub, sub_eq_iff_eq_add, add_comm,
    ← sub_eq_iff_eq_add] at he
  dsimp only
  rw [ite_eq_right (show j + 1 ≠ 0 from Nat.succ_ne_zero j)]
  split
  · subst j
    rw [dTo_zero, LinearMap.zero_apply] at he ⊢
    exact he
  · exact he

/-- Integration in fixed degree, with a primitive of the preceding degree. -/
theorem root_integrate_degree (hz : (p : Z) = 0)
    (hx : ∀ i k, D i ((x) k) = if k = i then 1 else 0)
    (j : ℕ) (a : Set.powersetCard W j → U) (ha : dTo D (j+1) a = 0) :
    ∃ g : Set.powersetCard W (j-1) → U,
      a = dTo D j g + representativeAt p y j (residueAt p y j a) := by
  obtain ⟨h,_,hh⟩ := root_homotopy_degree p y D hz hx
  have he := hh j a
  rw [ha, map_zero] at he
  exact ⟨h j a, (sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)).trans (add_comm _ _)⟩

/-- The degree-`j` wedge coefficients are uniquely determined by the class. -/
theorem root_independent_degree (hz : (p : Z) = 0)
    (hx : ∀ i k, D i ((x) k) = if k = i then 1 else 0)
    (j : ℕ) (z z' : Set.powersetCard W j → Z)
    (g : Set.powersetCard W (j-1) → U)
    (he : representativeAt p y j z = dTo D j g + representativeAt p y j z') :
    z = z' := by
  have h := congrArg (residueAt p y j) he
  rw [map_add, residueAt_dTo p y D hz hx, zero_add, residueAt_representativeAt,
    residueAt_representativeAt] at h
  exact h

end FixedDegree

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
