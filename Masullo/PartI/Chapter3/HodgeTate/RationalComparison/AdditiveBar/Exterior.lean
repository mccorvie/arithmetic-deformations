module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Products
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3054–3058).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5744–5750).

The finite-rank calculation in a frame. The exterior basis of the dual
corresponds to the products of the selected coordinate functions taken
in increasing order. Cohomology here is the quotient of normalized
polynomial cocycles by normalized polynomial boundaries.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar.Vector

variable {K : Type*} [CommRing K] {d : ℕ}
local notation "V[" m "]" => (Fin (m) → K)
local notation "L[" m "]" => List V[m]

local notation "I[" r "," k "]" => {s : Fin (r) → Bool // weight s = (k)}

variable (K d) in
/-- The submodule of normalized polynomial cocycles on the vector group. -/
def cycles (n : ℤ) : Submodule K (L[d] → K) where
  carrier := {f | Cycle n f}
  zero_mem' := ⟨cochain_zero, diff_zero⟩
  add_mem' hf hg := Cycle.add hf hg
  smul_mem' c _ hf := Cycle.smul hf c

theorem mem_cycles {n : ℤ} (f : L[d] → K) : f ∈ cycles K d n ↔ Cycle n f := by rfl

variable (K d) in
/-- Boundaries inside the space of normalized polynomial cocycles. -/
def boundaries (n : ℤ) : Submodule K (cycles K d n) where
  carrier := {f | Boundary n f.val}
  zero_mem' := boundary_zero
  add_mem' hf hg := Boundary.add hf hg
  smul_mem' c _ hf := Boundary.smul hf c

theorem mem_boundaries {n : ℤ} (f : cycles K d n) :
    f ∈ boundaries K d n ↔ Boundary n f.val := by rfl

variable (K d) in
/-- The ordered products as a linear map to the cycles. -/
def representatives (n : ℤ) : (I[d,n] → K) →ₗ[K] cycles K d n where
  toFun c := ⟨products d n c, (mem_cycles _).mpr (products_cycle c)⟩
  map_add' a b := by
    apply Subtype.ext
    change products d n (a + b) = products d n a + products d n b
    rw [← sub_neg_eq_add, ← zero_sub b, products_sub, products_sub, products_zero, zero_sub,
      sub_neg_eq_add]
  map_smul' t c := Subtype.ext (products_smul c t)

theorem representatives_apply {n : ℤ} (c : I[d,n] → K) :
    (representatives K d n c).val = products d n c := by rfl

variable [Algebra ℚ K]

variable (K d) in
/-- Cohomology with coordinates given by the subsets of size `n`. -/
def productsEquiv (n : ℤ) :
    (I[d,n] → K) ≃ₗ[K] (cycles K d n ⧸ boundaries K d n) :=
  LinearEquiv.ofBijective ((boundaries K d n).mkQ.comp (representatives K d n)) (by
    constructor
    · intro a b hab
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq, ← map_sub, mem_boundaries, representatives_apply,
        products_boundary_iff] at hab
      exact sub_eq_zero.mp hab
    · intro x
      obtain ⟨f, rfl⟩ := (boundaries K d n).mkQ_surjective x
      obtain ⟨c, hc, _⟩ := unique_products ((mem_cycles f.val).mp f.property)
      refine ⟨c, Eq.symm ?_⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        mem_boundaries, Submodule.coe_sub, representatives_apply]
      exact hc)

theorem productsEquiv_apply {n : ℤ} (c : I[d,n] → K) :
    productsEquiv K d n c = (boundaries K d n).mkQ (representatives K d n c) := by rfl

/-- Identify the characteristic functions of weight `n` with the usual
indexing set for an exterior power basis. -/
def subsets (d n : ℕ) : I[d,(n : ℤ)] ≃ Set.powersetCard (Fin d) n where
  toFun s := ⟨Finset.univ.filter (fun i => s.val i = true), by
    have hs := s.property
    rw [weight, Finset.sum_boole] at hs
    exact_mod_cast hs⟩
  invFun s := ⟨fun i => decide (i ∈ s.val), by
    have hc : s.val.card = n := s.property
    simp [weight, hc]⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    simp
  right_inv s := by
    apply Subtype.ext
    ext i
    simp

theorem subsets_symm_apply (n : ℕ) (s : Set.powersetCard (Fin d) n) (i : Fin d) :
    ((subsets d n).symm s).val i = decide (i ∈ s.val) := by rfl

variable (K d) in
/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. In a frame, the
degree-`n` exterior power of the dual identifies linearly with the actual
normalized polynomial bar cohomology of the additive vector group. -/
def exteriorEquiv (n : ℕ) :
    (⋀[K]^n (Module.Dual K V[d])) ≃ₗ[K] (cycles K d n ⧸ boundaries K d n) :=
  (((Pi.basisFun K (Fin d)).dualBasis.exteriorPower n).equivFun.trans
    (LinearEquiv.funCongrLeft K K (subsets d n))).trans (productsEquiv K d n)

/-- An increasing exterior basis element goes to the class of its
corresponding ordered product with coefficient one. -/
theorem exteriorEquiv_basis (n : ℕ) (s : Set.powersetCard (Fin d) n) :
    exteriorEquiv K d n (((Pi.basisFun K (Fin d)).dualBasis.exteriorPower n) s) =
      (boundaries K d n).mkQ (representatives K d n
        (fun t => if s = subsets d n t then 1 else 0)) := by
  rw [← productsEquiv_apply]
  apply congrArg (productsEquiv K d n)
  funext t
  exact Module.Basis.equivFun_self _ s (subsets d n t)

/-- The class of the ordered coordinate product, as a literal product of
linear functions on successive increments. -/
theorem exteriorEquiv_ordered (n : ℕ) (s : Set.powersetCard (Fin d) n) :
    exteriorEquiv K d n (((Pi.basisFun K (Fin d)).dualBasis.exteriorPower n) s) =
      (boundaries K d n).mkQ
        ⟨ordered ((subsets d n).symm s).val, (mem_cycles _).mpr (ordered_cycle _)⟩ := by
  rw [exteriorEquiv_basis]
  apply congrArg (boundaries K d n).mkQ
  apply Subtype.ext
  rw [representatives_apply]
  simp only [← Equiv.symm_apply_eq]
  exact products_single _

end Masullo.ADII.Hab.AdditiveBar.Vector
