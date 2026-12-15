module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.Degrees
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning.Roots

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. The ordered coefficient model
uses the basis of relative Kähler differentials of the root quotient.
In these coordinates the distinguished representatives are actual
exterior products, including in characteristic two. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial

universe u

section Kaehler

variable {Z W : Type u} [CommRing Z] (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "dx" => fun i : W => KaehlerDifferential.D Z U (x i)

/-- Coordinate partials on the actual quotient when `p` vanishes in the base. -/
def partials [DecidableEq W] (hz : (p : Z) = 0) : W → Derivation Z U U :=
  (HodgeTateForms.root_partials p y hz).choose

theorem partials_apply [DecidableEq W] (hz : (p : Z) = 0) (i k : W) :
    partials p y hz i (x k) = if k = i then 1 else 0 :=
  (HodgeTateForms.root_partials p y hz).choose_spec i k

private theorem dx_independent (hz : (p : Z) = 0) : LinearIndependent U (dx) := by
  classical
  refine LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i => (partials p y hz i).liftKaehlerDifferential) ?_ ?_
  · intro i k hik
    rw [Derivation.liftKaehlerDifferential_comp_D, partials_apply, ite_eq_right hik.symm]
  · intro i
    rw [Derivation.liftKaehlerDifferential_comp_D, partials_apply, ite_eq_left rfl]

private theorem dx_span : ⊤ ≤ Submodule.span U (Set.range (dx)) := by
  rw [← KaehlerDifferential.span_range_derivation Z U, Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective a
  let S := Submodule.span U (Set.range (dx))
  induction w using MvPolynomial.induction_on with
  | C z =>
    change KaehlerDifferential.D Z U (algebraMap Z U z) ∈ S
    rw [Derivation.map_algebraMap]
    exact S.zero_mem
  | add a b ha hb =>
    rw [map_add, map_add]
    exact S.add_mem ha hb
  | mul_X a i ha =>
    rw [map_mul, Derivation.leibniz]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)) (S.smul_mem _ ha)

/-- The root differentials form a basis over the quotient itself. -/
def rootKaehlerBasis (hz : (p : Z) = 0) : Module.Basis W U (KaehlerDifferential Z U) :=
  Module.Basis.mk (dx_independent p y hz) (dx_span p y)

theorem rootKaehlerBasis_apply (hz : (p : Z) = 0) (i : W) :
    rootKaehlerBasis p y hz i = KaehlerDifferential.D Z U (x i) :=
  Module.Basis.mk_apply _ _ i

/-- Coefficients of the universal derivation are exactly the given partials. -/
theorem rootKaehlerBasis_repr_D [DecidableEq W] (hz : (p : Z) = 0)
    (D : W → Derivation Z U U) (hx : ∀ i k, D i (x k) = if k = i then 1 else 0)
    (a : U) (i : W) :
    (rootKaehlerBasis p y hz).repr (KaehlerDifferential.D Z U a) i = D i a := by
  let b := rootKaehlerBasis p y hz
  have he : b.coord i = (D i).liftKaehlerDifferential := by
    apply b.ext
    intro k
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [show b k = KaehlerDifferential.D Z U (x k) from rootKaehlerBasis_apply p y hz k,
      Derivation.liftKaehlerDifferential_comp_D, hx]
  rw [← Module.Basis.coord_apply]
  exact (DFunLike.congr_fun he _).trans (Derivation.liftKaehlerDifferential_comp_D _ _)

end Kaehler

section Products

variable {R M W : Type u} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder W]

private theorem prod_wedge (j : ℕ) (s : Set.powersetCard W j) (c : W → R) :
    ∏ i, c (Set.powersetCard.ofFinEmbEquiv.symm s i) = ∏ i ∈ s.val, c i := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  have he : Finset.univ.map e.toEmbedding = s.val :=
    congrArg Subtype.val (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply s)
  exact (Finset.prod_map _ e.toEmbedding c).symm.trans (by rw [he])

private theorem wedge_smul (j : ℕ) (s : Set.powersetCard W j) (c : W → R) (v : W → M) :
    exteriorPower.ιMulti_family R j (fun i => c i • v i) s =
      (∏ i ∈ s.val, c i) • exteriorPower.ιMulti_family R j v s := by
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, ← prod_wedge j s c]
  exact (exteriorPower.ιMulti R j).map_smul_univ _ _

end Products

section Wedges

variable {Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
  (p : ℕ) [hp : Fact p.Prime] (y : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "dx" => fun i : W => KaehlerDifferential.D Z U (x i)

/-- Identify relative differential forms with the coefficient module
used by `dTo`, using Mathlib's ordered exterior power basis. -/
def wedgeCoefficients (hz : (p : Z) = 0) (j : ℕ) :
    (⋀[U]^j (KaehlerDifferential Z U)) ≃ₗ[U] (Set.powersetCard W j → U) :=
  ((rootKaehlerBasis p y hz).exteriorPower j).equivFun

theorem wedgeCoefficients_apply (hz : (p : Z) = 0) (j : ℕ)
    (ω : ⋀[U]^j (KaehlerDifferential Z U)) (s : Set.powersetCard W j) :
    wedgeCoefficients p y hz j ω s =
      ((rootKaehlerBasis p y hz).exteriorPower j).repr ω s := by
  rw [wedgeCoefficients, Module.Basis.equivFun_apply]

theorem wedgeCoefficients_dx (hz : (p : Z) = 0) (j : ℕ) (s : Set.powersetCard W j) :
    wedgeCoefficients p y hz j (exteriorPower.ιMulti_family U j (dx) s) = Pi.single s 1 := by
  have hb : (dx) = ⇑(rootKaehlerBasis p y hz) :=
    funext fun i => (rootKaehlerBasis_apply p y hz i).symm
  rw [hb, ← exteriorPower.basis_apply]
  funext t
  rw [wedgeCoefficients, Module.Basis.equivFun_self, Pi.single_apply]
  by_cases h : s = t
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The coefficient representative of the generator indexed by `s` is
the ordered exterior product of the one-forms `xᵢ^(p−1) dxᵢ` for `i ∈ s`. -/
theorem wedgeCoefficients_cartier (hz : (p : Z) = 0) (j : ℕ) (s : Set.powersetCard W j) :
    wedgeCoefficients p y hz j (exteriorPower.ιMulti_family U j
      (fun i : W => (x i) ^ (p-1) • KaehlerDifferential.D Z U (x i)) s) =
      representativeAt p y j (Pi.single s 1) := by
  rw [wedge_smul j s (fun i => (x i) ^ (p-1)) (dx), map_smul, wedgeCoefficients_dx]
  funext t
  rw [Pi.smul_apply, smul_eq_mul, representativeAt_apply]
  by_cases h : t = s
  · rw [h, Pi.single_eq_same, Pi.single_eq_same, map_one, one_mul, mul_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, zero_mul, mul_zero]

/-- The degree-one Cartier representative of a scalar family. -/
@[expose] def cartierOne (z : W → Z) : KaehlerDifferential Z U :=
  ∑ i, (algebraMap Z U (z i) * (x i) ^ (p-1)) • KaehlerDifferential.D Z U (x i)

theorem cartierOne_repr (hz : (p : Z) = 0) (z : W → Z) (i : W) :
    (rootKaehlerBasis p y hz).repr (cartierOne p y z) i =
      algebraMap Z U (z i) * (x i) ^ (p-1) := by
  rw [← Module.Basis.coord_apply, cartierOne, map_sum, Finset.sum_eq_single_of_mem i
    (Finset.mem_univ _)]
  · rw [map_smul, ← rootKaehlerBasis_apply p y hz, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro k _ hk
    rw [map_smul, ← rootKaehlerBasis_apply p y hz, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_of_ne hk.symm, smul_zero]

/-- For arbitrary scalar families the wedge of the Cartier one-forms
is the representative of the wedge of the original families. -/
theorem wedgeCoefficients_cartierOne (hz : (p : Z) = 0) {j : ℕ} (z : Fin j → W → Z) :
    wedgeCoefficients p y hz j
      (exteriorPower.ιMulti U j (fun i => cartierOne p y (z i))) =
    representativeAt p y j
      (((Pi.basisFun Z W).exteriorPower j).equivFun (exteriorPower.ιMulti Z j z)) := by
  funext s
  rw [wedgeCoefficients_apply, representativeAt_apply, Module.Basis.equivFun_apply,
    exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
    RingHom.map_det, ← prod_wedge j s (fun i => (x i) ^ (p-1)), mul_comm, ← Matrix.det_mul_row]
  apply congrArg Matrix.det
  ext i k
  rw [Matrix.of_apply, Module.Basis.coord_apply, cartierOne_repr, Matrix.of_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Module.Basis.coord_apply,
    Pi.basisFun_repr, mul_comm]

end Wedges

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
