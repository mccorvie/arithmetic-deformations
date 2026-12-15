module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Differential
public import Masullo.PartII.Chapter3.PrimewiseComparison.RootBasis
public import Mathlib.Data.Finsupp.Indicator
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots
import Mathlib.Algebra.CharP.Lemmas

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. On the closed-fibre root algebra
the Euler operator of each coordinate acts diagonally, with weight equal
to its exponent plus its occurrence in the wedge. We contract every
nonzero weight and retain the simultaneous weight-zero representative. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial

universe u

section Representatives

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" => fun i : W => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "B" => rootBasis p y

/-- Exponent of the distinguished monomial in the coefficient of `dx_s`. -/
@[expose] def cartierIndex (p : ℕ) (s : Finset W) : W →₀ ZMod p :=
  Finsupp.indicator s (fun _ _ => ↑(p-1))

theorem cartierIndex_val (s : Finset W) (i : W) [DecidableEq W] :
    (cartierIndex p s i).val = if i ∈ s then p-1 else 0 := by
  rw [cartierIndex]
  split
  next h => rw [Finsupp.indicator_of_mem h, ZMod.val_natCast_of_lt
    (Nat.sub_lt hp.out.pos Nat.one_pos)]
  next h => rw [Finsupp.indicator_of_notMem h, ZMod.val_zero]

theorem rootBasis_cartierIndex (s : Finset W) :
    B (cartierIndex p s) = ∏ i ∈ s, (x) i ^ (p-1) := by
  classical
  have hs : (cartierIndex p s).support ⊆ s := Finsupp.support_indicator_subset _ _
  rw [rootBasis_apply_prod, Finsupp.prod_of_support_subset _ hs _ (by
    intro i _
    rw [ZMod.val_zero, pow_zero])]
  exact Finset.prod_congr rfl fun i hi => by rw [cartierIndex_val, ite_eq_left hi]

/-- Coefficientwise extraction of the Cartier monomial, over the original ring. -/
@[expose] def residue : (Finset W → U) →ₗ[Z] (Finset W → Z) where
  toFun a s := (B).repr (a s) (cartierIndex p s)
  map_add' a b := by
    funext s
    rw [Pi.add_apply, map_add, Finsupp.add_apply, Pi.add_apply]
  map_smul' z a := by
    funext s
    rw [Pi.smul_apply, map_smul, Finsupp.smul_apply, RingHom.id_apply, Pi.smul_apply]

/-- The wedge of the classes `xᵢ^(p−1) dxᵢ` with the specified scalar
coefficient on each increasing set of indices. -/
@[expose] def representative : (Finset W → Z) →ₗ[Z] (Finset W → U) where
  toFun z s := z s • B (cartierIndex p s)
  map_add' a b := by
    funext s
    rw [Pi.add_apply, add_smul, Pi.add_apply]
  map_smul' z a := by
    funext s
    rw [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Pi.smul_apply]

theorem residue_apply (a : Finset W → U) (s : Finset W) :
    residue p y a s = (B).repr (a s) (cartierIndex p s) := rfl

theorem representative_apply (z : Finset W → Z) (s : Finset W) :
    representative p y z s = algebraMap Z U (z s) * ∏ i ∈ s, (x) i ^ (p-1) := by
  rw [← rootBasis_cartierIndex, ← Algebra.smul_def]
  rfl

theorem repr_representative (z : Finset W → Z) (s : Finset W) :
    (B).repr (representative p y z s) = Finsupp.single (cartierIndex p s) (z s) := by
  rw [representative_apply, ← rootBasis_cartierIndex, ← Algebra.smul_def,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem residue_representative (z : Finset W → Z) :
    residue p y (representative p y z) = z := by
  funext s
  rw [residue_apply, repr_representative, Finsupp.single_eq_same]

end Representatives

section Weights

variable {Z W : Type u} [CommRing Z] [LinearOrder W] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" => fun i : W => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "B" => rootBasis p y

variable (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y)
  (MvPolynomial W Z ⧸ rootIdeal p y))

private theorem partial_prod (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (n : W → ℕ) (i : W) (s : Finset W) (hi : i ∉ s) :
    D i (∏ j ∈ s, (x) j ^ n j) = 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Derivation.map_one_eq_zero]
  | @insert j s hj ih =>
    have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, Derivation.leibniz, ih (fun h => hi (Finset.mem_insert_of_mem h)),
      Derivation.leibniz_pow, hx, ite_eq_right hji, smul_zero, smul_zero, smul_zero,
      smul_zero, add_zero]

/-- All the distinguished wedges are closed, including for a nonreduced base. -/
theorem d_representative (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (z : Finset W → Z) : d D (representative p y z) = 0 := by
  funext s
  rw [d_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [representative_apply, Derivation.leibniz, Derivation.map_algebraMap,
    partial_prod p y D hx (fun _ => p-1) i _ (Finset.notMem_erase i s), smul_zero,
    smul_zero, add_zero, smul_zero]

private theorem euler_pow (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (i : W) (n : ℕ) : (x) i * D i ((x) i ^ n) = (n : Z) • (x) i ^ n := by
  rw [Nat.cast_smul_eq_nsmul, Derivation.leibniz_pow, hx, ite_eq_left rfl]
  cases n with
  | zero => rw [zero_smul, zero_smul, mul_zero]
  | succ n =>
    rw [Nat.succ_sub_one, smul_eq_mul, mul_one, nsmul_eq_mul, nsmul_eq_mul,
      mul_left_comm, ← pow_succ']

private theorem euler_basis (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (i : W) (t : W →₀ ZMod p) :
    (x) i * D i (B t) = ((t i).val : Z) • B t := by
  rw [rootBasis_apply_prod, Finsupp.prod]
  by_cases hi : i ∈ t.support
  · rw [← Finset.mul_prod_erase _ _ hi, Derivation.leibniz,
      partial_prod p y D hx (fun j => (t j).val) i _ (Finset.notMem_erase i t.support),
      smul_zero, zero_add, smul_eq_mul, mul_left_comm, euler_pow p y D hx, mul_smul_comm,
      mul_comm]
  · rw [partial_prod p y D hx (fun j => (t j).val) i _ hi, Finsupp.notMem_support_iff.mp hi,
      ZMod.val_zero, Nat.cast_zero, zero_smul, mul_zero]

private theorem euler_repr (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (i : W) (t : W →₀ ZMod p) (a : U) :
    (B).repr ((x) i * D i a) t = (t i).val * (B).repr a t := by
  obtain ⟨w,rfl⟩ := (B).repr.symm.surjective a
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero, mul_zero, Finsupp.zero_apply]
  | add v w hv hw =>
    simp only [map_add, mul_add, Finsupp.add_apply, hv, hw]
  | single k z =>
    rw [Module.Basis.repr_symm_single, Derivation.map_smul_of_tower, mul_smul_comm,
      euler_basis p y D hx, smul_comm z, map_smul, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases ht : t = k
    · rw [ht]
    · rw [Finsupp.single_eq_of_ne ht, mul_zero, mul_zero, mul_zero]

private def weight (s : Finset W) (t : W →₀ ZMod p) (i : W) : ℕ :=
  (t i).val + if i ∈ s then 1 else 0

private theorem cartan_repr (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (i : W) (a : Finset W → U) (s : Finset W) (t : W →₀ ZMod p) :
    (B).repr ((d D (contract (x) Z i a) + contract (x) Z i (d D a)) s) t =
      (weight p s t i : Z) * (B).repr (a s) t := by
  rw [cartan D (x) hx, map_add, Finsupp.add_apply, euler_repr p y D hx, weight]
  split
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  · rw [add_zero, map_zero, Finsupp.zero_apply, add_zero]

private theorem weight_cartierIndex (hz : (p : Z) = 0) (s : Finset W) (i : W) :
    (weight p s (cartierIndex p s) i : Z) = 0 := by
  rw [weight, cartierIndex_val]
  split
  · rw [Nat.sub_add_cancel hp.out.pos, hz]
  · rw [add_zero, Nat.cast_zero]

private theorem weight_nonzero (s : Finset W) (t : W →₀ ZMod p) (ht : t ≠ cartierIndex p s) :
    ∃ i, 0 < weight p s t i ∧ weight p s t i < p := by
  by_contra! h
  apply ht
  ext i
  apply ZMod.val_injective p
  rw [cartierIndex_val]
  have hlt := ZMod.val_lt (t i)
  specialize h i
  rw [weight] at h
  split <;> split at h <;> first | contradiction | omega

private theorem weight_unit (hz : (p : Z) = 0) {n : ℕ} (hn : 0 < n) (hn' : n < p) :
    IsUnit (n : Z) := by
  have hc := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hn')
  have he : IsCoprime (p : Z) (n : Z) := by
    simpa only [Int.cast_natCast, eq_intCast] using hc.isCoprime.map (Int.castRingHom Z)
  rw [hz] at he
  exact isCoprime_zero_left.mp he

end Weights

section Homotopies

variable {Z M : Type u} [CommRing Z] [AddCommGroup M] [Module Z M]
  (δ h : Module.End Z M)

-- Each partial projection is recorded by its homotopy with the identity.
private def project : Module.End Z M := LinearMap.id - (δ.comp h + h.comp δ)

private theorem project_apply (a : M) :
    project δ h a = a - (δ (h a) + h (δ a)) := rfl

private theorem project_commute (hδ : ∀ a, δ (δ a) = 0) (a : M) :
    δ (project δ h a) = project δ h (δ a) := by
  rw [project_apply, project_apply, map_sub, map_add, hδ, hδ, map_zero, zero_add, add_zero]

private theorem project_step (hδ : ∀ a, δ (δ a) = 0) (k : Module.End Z M) (v : Z) (a : M) :
    project δ (h + v • k.comp (project δ h)) a =
      project δ h a - v • (δ (k (project δ h a)) + k (δ (project δ h a))) := by
  rw [project_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_add, map_smul,
    project_commute δ h hδ, smul_add]
  simp only [project_apply]
  abel

end Homotopies

section Projection

variable {Z W : Type u} [CommRing Z] [LinearOrder W] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" => fun i : W => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "B" => rootBasis p y

variable (D : W → Derivation Z (MvPolynomial W Z ⧸ rootIdeal p y)
  (MvPolynomial W Z ⧸ rootIdeal p y))

/-- The differential squares to zero for the coordinate derivations of the root quotient. -/
theorem root_d_d (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0) (a : Finset W → U) :
    d D (d D a) = 0 :=
  d_d D (HodgeTateForms.root_commute p y D hx) a

private theorem step_repr (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (h : Module.End Z (Finset W → U)) (i : W) (v : Z) (a : Finset W → U)
    (s : Finset W) (t : W →₀ ZMod p) :
    (B).repr (project (d D) (h + v • (contract (x) Z i).comp (project (d D) h)) a s) t =
      (1 - v * (weight p s t i : Z)) * (B).repr (project (d D) h a s) t := by
  rw [project_step _ _ (root_d_d p y D hx), Pi.sub_apply, Pi.smul_apply, map_sub, map_smul,
    Finsupp.sub_apply, Finsupp.smul_apply, cartan_repr p y D hx, smul_eq_mul, sub_mul,
    one_mul, mul_assoc]

private theorem project_weights (hz : (p : Z) = 0)
    (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (r : Finset (W × ℕ)) (hr : ∀ e ∈ r, 0 < e.2 ∧ e.2 < p) :
    ∃ h : Module.End Z (Finset W → U), ∀ (a : Finset W → U) (s : Finset W),
      (B).repr (project (d D) h a s) (cartierIndex p s) = (B).repr (a s) (cartierIndex p s) ∧
      ∀ (t : W →₀ ZMod p) (i : W), (i, weight p s t i) ∈ r →
        (B).repr (project (d D) h a s) t = 0 := by
  induction r using Finset.induction_on with
  | empty =>
    refine ⟨0, fun a s => ⟨?_,fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩⟩
    rw [project_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero, sub_zero]
  | @insert e r _ ih =>
    obtain ⟨i,n⟩ := e
    obtain ⟨hn,hn'⟩ := hr (i,n) (Finset.mem_insert_self _ _)
    obtain ⟨v,hv⟩ := (weight_unit p hz hn hn').exists_left_inv
    obtain ⟨h,hh⟩ := ih (fun e he => hr e (Finset.mem_insert_of_mem he))
    refine ⟨h + v • (contract (x) Z i).comp (project (d D) h), fun a s => ⟨?_,?_⟩⟩
    · rw [step_repr p y D hx, weight_cartierIndex p hz, mul_zero, sub_zero, one_mul,
        (hh a s).1]
    · intro t j hj
      rw [step_repr p y D hx]
      rcases Finset.mem_insert.mp hj with he|he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [hv, sub_self, zero_mul]
      · rw [(hh a s).2 t j he, mul_zero]

variable [Fintype W]

/-- A simultaneous linear homotopy in all degrees. Subtracting the Cartan
commutator leaves exactly the distinguished monomials with their original
coefficients. Only the integers from 1 through p−1 are inverted. -/
theorem root_homotopy (hz : (p : Z) = 0) (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0) :
    ∃ h : Module.End Z (Finset W → U), ∀ a,
      a - (d D (h a) + h (d D a)) = representative p y (residue p y a) := by
  obtain ⟨h,hh⟩ := project_weights p y D hz hx (Finset.univ ×ˢ (Finset.range p).erase 0)
    (fun e he => by
      obtain ⟨hn,hn'⟩ := Finset.mem_erase.mp (Finset.mem_product.mp he).2
      exact ⟨Nat.pos_of_ne_zero hn, Finset.mem_range.mp hn'⟩)
  refine ⟨h, fun a => ?_⟩
  rw [← project_apply]
  funext s
  apply (B).ext_elem
  intro t
  rw [repr_representative]
  by_cases ht : t = cartierIndex p s
  · rw [ht, Finsupp.single_eq_same, residue_apply, (hh a s).1]
  obtain ⟨i,hi,hi'⟩ := weight_nonzero p s t ht
  rw [Finsupp.single_eq_of_ne ht]
  exact (hh a s).2 t i (Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_range.mpr hi'⟩⟩)

/-- The Cartier coefficients of an exact form vanish. -/
theorem residue_d (hz : (p : Z) = 0) (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (a : Finset W → U) : residue p y (d D a) = 0 := by
  obtain ⟨h,hh⟩ := root_homotopy p y D hz hx
  have he := congrArg (d D) (hh a)
  rw [map_sub, map_add, root_d_d p y D hx, zero_add, d_representative p y D hx] at he
  have hf := hh (d D a)
  rw [root_d_d p y D hx, map_zero, add_zero, he] at hf
  rw [← residue_representative p y (residue p y (d D a)), ← hf, map_zero]

/-- Integration of a closed form in all degrees at once. The coefficient
of the wedge at `s` is the `cartierIndex p s` monomial coefficient in `a s`. -/
theorem root_integrate (hz : (p : Z) = 0) (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (a : Finset W → U) (ha : d D a = 0) :
    ∃ g : Finset W → U, a = d D g + representative p y (residue p y a) := by
  obtain ⟨h,hh⟩ := root_homotopy p y D hz hx
  have he := hh a
  rw [ha, map_zero, add_zero] at he
  exact ⟨h a, (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)⟩

/-- Exactness in the closed-fibre root complex is detected by the residue. -/
theorem root_exact_iff (hz : (p : Z) = 0) (hx : ∀ i j, D i ((x) j) = if j = i then 1 else 0)
    (a : Finset W → U) (ha : d D a = 0) :
    (∃ g, d D g = a) ↔ residue p y a = 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact residue_d p y D hz hx g
  · intro he
    obtain ⟨g,hg⟩ := root_integrate p y D hz hx a ha
    rw [he, map_zero, add_zero] at hg
    exact ⟨g,hg.symm⟩

end Projection

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
