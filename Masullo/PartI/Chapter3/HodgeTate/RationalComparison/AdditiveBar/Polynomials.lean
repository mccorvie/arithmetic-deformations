module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3040–3051).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5732–5743).

The inhomogeneous bar differential for the additive line with trivial action.
A cochain of degree `n` is a polynomial in `n` increments. Normalization is
imposed by actual substitutions of zero. Splitting off the first variable
gives induction on positive parts, with the binomial coefficients absorbed
by the factorials.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar

open MvPolynomial Finset
open scoped Nat

variable {R : Type*} [CommRing R] {n : ℕ}
local notation "P[" m "]" => MvPolynomial (Fin (m)) R

/-- The coface at vertex `i` omits the first or last increment at the two
ends. At an interior vertex it adds the two adjacent increments. -/
@[expose] def coface (i : Fin (n + 2)) : P[n] →ₐ[R] P[n+1] :=
  aeval fun j => if i.val ≤ j.val then X j.succ
    else if i.val = j.val + 1 then X j.castSucc + X j.succ else X j.castSucc

variable (R n) in
/-- The alternating sum on all polynomial cochains, with positive first sign. -/
def delta : P[n] →ₗ[R] P[n+1] :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (coface i).toLinearMap

theorem delta_apply (p : P[n]) :
    delta R n p = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • coface i p := by
  simp only [delta, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply]

/-- The zeroth coface drops the first increment. -/
theorem coface_zero : (coface (0 : Fin (n + 2)) : P[n] →ₐ[R] P[n+1]) = rename Fin.succ := by
  ext j
  simp [coface]

/-- The last coface drops the last increment. -/
theorem coface_last : (coface (Fin.last (n + 1)) : P[n] →ₐ[R] P[n+1]) =
    rename Fin.castSucc := by
  ext j
  simp only [coface, aeval_X, Fin.val_last, rename_X]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The interior coface merges the two increments at its vertex. -/
theorem coface_inner (j : Fin n) :
    coface j.succ.castSucc (X j : P[n]) = X j.castSucc + X j.succ := by
  simp [coface]

/-- Inserting a zero increment, retaining the unused variable in the codomain. -/
@[expose] def zeroAt (i : Fin n) : P[n] →ₐ[R] P[n] :=
  aeval fun j => if j = i then 0 else X j

variable (R n) in
/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Normalized polynomial
bar cochains of the additive line are killed by every insertion of zero. -/
def normalized : Submodule R P[n] :=
  ⨅ i : Fin n, LinearMap.ker (zeroAt i).toLinearMap

theorem mem_normalized (p : P[n]) : p ∈ normalized R n ↔ ∀ i, zeroAt i p = 0 := by
  simp only [normalized, Submodule.mem_iInf, LinearMap.mem_ker, AlgHom.toLinearMap_apply]

theorem mem_zero (p : P[0]) : p ∈ normalized R 0 :=
  (mem_normalized p).2 fun i => Fin.elim0 i

/-- Read the coefficient of the first variable to power `k`, shifting
all subsequent arguments down one place. -/
@[expose] def firstCoeff (k : ℕ) : P[n+1] →ₗ[R] P[n] :=
  ((Polynomial.lcoeff P[n] k).restrictScalars R).comp (MvPolynomial.finSuccEquiv R n).toLinearMap

theorem firstCoeff_apply (k : ℕ) (p : P[n+1]) :
    firstCoeff k p = (MvPolynomial.finSuccEquiv R n p).coeff k := rfl

section

private theorem zeroAt_zero (p : P[n+1]) :
    zeroAt 0 p = rename Fin.succ (firstCoeff 0 p) := by
  let ev : Polynomial P[n] →ₐ[R] P[n] :=
    (Polynomial.aeval (0 : P[n])).restrictScalars R
  have h : zeroAt (0 : Fin (n + 1)) =
      (rename Fin.succ).comp (ev.comp (MvPolynomial.finSuccEquiv R n).toAlgHom) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [zeroAt, ev, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  rw [h, AlgHom.comp_apply, AlgHom.comp_apply, firstCoeff_apply, Polynomial.coeff_zero_eq_eval_zero]
  rfl

private theorem zeroAt_succ (i : Fin n) (p : P[n+1]) :
    MvPolynomial.finSuccEquiv R n (zeroAt i.succ p) =
      Polynomial.mapAlgHom (zeroAt i) (MvPolynomial.finSuccEquiv R n p) := by
  have h : (MvPolynomial.finSuccEquiv R n).toAlgHom.comp (zeroAt i.succ) =
      (Polynomial.mapAlgHom (zeroAt i)).comp (MvPolynomial.finSuccEquiv R n).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [zeroAt, finSuccEquiv_X_zero, (Fin.succ_ne_zero i).symm]
    · by_cases hk : k = i <;> simp [zeroAt, hk, finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h p

end

/-- In the first variable the constant term vanishes, and each remaining
coefficient is itself normalized in the other variables. -/
theorem mem_succ (p : P[n+1]) : p ∈ normalized R (n + 1) ↔
    firstCoeff 0 p = 0 ∧ ∀ k, firstCoeff k p ∈ normalized R n := by
  simp only [mem_normalized]
  constructor
  · intro h
    refine ⟨(rename_injective Fin.succ (Fin.succ_injective n)) ?_, ?_⟩
    · rw [← zeroAt_zero, h, map_zero]
    · intro k i
      rw [firstCoeff_apply, ← Polynomial.coeff_mapAlgHom_apply, ← zeroAt_succ, h, map_zero,
        Polynomial.coeff_zero]
  · rintro ⟨h0, h⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [zeroAt_zero, h0, map_zero]
    · apply (MvPolynomial.finSuccEquiv R n).injective
      rw [zeroAt_succ, map_zero]
      ext k : 2
      rw [Polynomial.coeff_mapAlgHom_apply, Polynomial.coeff_zero]
      exact h k j

variable [Algebra ℚ R]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Prepend
`v₁^k/k!` to a polynomial in the remaining increments. -/
def prepend (k : ℕ) : P[n] →ₗ[R] P[n+1] :=
  (algebraMap ℚ R (k ! : ℚ)⁻¹) •
    ((LinearMap.mulRight R (X (0 : Fin (n + 1)) ^ k)).comp (rename Fin.succ).toLinearMap)

theorem prepend_apply (k : ℕ) (p : P[n]) :
    prepend k p = algebraMap ℚ R (k ! : ℚ)⁻¹ • (rename Fin.succ p * X 0 ^ k) := by
  simp only [prepend, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply]

theorem prepend_zero (p : P[n]) : prepend 0 p = rename Fin.succ p := by
  simp [prepend_apply]

theorem prepend_one (p : P[n]) : prepend 1 p = rename Fin.succ p * X 0 := by
  simp [prepend_apply]

section

private theorem finSucc_rename (p : P[n]) :
    MvPolynomial.finSuccEquiv R n (rename Fin.succ p) = Polynomial.C p := by
  have h : (MvPolynomial.finSuccEquiv R n).toAlgHom.comp (rename Fin.succ) =
      (Polynomial.CAlgHom : P[n] →ₐ[R] Polynomial P[n]) := by
    ext i : 1
    simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h p

private theorem finSucc_prepend (k : ℕ) (p : P[n]) :
    MvPolynomial.finSuccEquiv R n (prepend k p) =
      Polynomial.monomial k (algebraMap ℚ R (k ! : ℚ)⁻¹ • p) := by
  rw [prepend_apply, ← smul_mul_assoc, ← map_smul, map_mul, finSucc_rename, map_pow,
    finSuccEquiv_X_zero, Polynomial.C_mul_X_pow_eq_monomial]

private theorem factorial_cancel (k : ℕ) :
    algebraMap ℚ R (k ! : ℚ)⁻¹ * (k ! : R) = 1 := by
  have hk : (k ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hk, map_one]

end

/-- Coordinates in the first variable of a divided monomial. -/
theorem firstCoeff_prepend (k j : ℕ) (p : P[n]) :
    firstCoeff j (prepend k p) = if k = j then algebraMap ℚ R (k ! : ℚ)⁻¹ • p else 0 := by
  rw [firstCoeff_apply, finSucc_prepend, Polynomial.coeff_monomial_apply]

theorem prepend_mem (k : ℕ) {p : P[n]} (hp : p ∈ normalized R n) :
    prepend (k + 1) p ∈ normalized R (n + 1) := by
  rw [mem_succ]
  constructor
  · simp [firstCoeff_prepend]
  · intro j
    rw [firstCoeff_prepend]
    split
    · exact Submodule.smul_mem _ _ hp
    · exact Submodule.zero_mem _

/-- Expansion in divided powers of the first variable with polynomial
coefficients. The constant term is absent on normalized cochains. -/
theorem sum_prepend (p : P[n+1]) :
    ∑ k ∈ (MvPolynomial.finSuccEquiv R n p).support,
      prepend k ((k ! : R) • firstCoeff k p) = p := by
  apply (MvPolynomial.finSuccEquiv R n).injective
  rw [map_sum]
  simp only [finSucc_prepend, smul_smul, factorial_cancel, one_smul, firstCoeff_apply]
  exact Polynomial.sum_monomial_eq _

/-- Induction on positive first parts. The tail is a normalized polynomial. -/
theorem normalized_induction {M : P[n+1] → Prop} {p : P[n+1]} (hp : p ∈ normalized R (n + 1))
    (hz : M 0) (ha : ∀ x y, M x → M y → M (x + y))
    (hpart : ∀ k q, q ∈ normalized R n → M (prepend (k + 1) q)) : M p := by
  obtain ⟨h0, h⟩ := (mem_succ p).mp hp
  rw [← sum_prepend p]
  refine Finset.sum_induction _ M ha hz ?_
  intro k _
  cases k with
  | zero => simpa only [h0, smul_zero, map_zero] using hz
  | succ k => exact hpart k _ (Submodule.smul_mem _ _ (h _))

section

private theorem coface_shift (i : Fin (n + 2)) (p : P[n]) :
    coface i.succ (rename Fin.succ p) = rename Fin.succ (coface i p) := by
  have h : (coface i.succ).comp (rename Fin.succ) =
      (rename Fin.succ).comp (coface (R := R) i) := by
    ext j : 1
    simp only [AlgHom.comp_apply, rename_X, coface, aeval_X, Fin.val_succ, Nat.succ_le_succ_iff,
      Nat.succ_inj]
    split
    · rw [rename_X]
    · split <;> simp only [map_add, rename_X] <;> rfl
  exact DFunLike.congr_fun h p

private theorem coface_late (i : Fin (n + 1)) (k : ℕ) (p : P[n]) :
    coface i.succ.succ (prepend k p) = prepend k (coface i.succ p) := by
  have h : coface i.succ.succ (X 0 : P[n+1]) = X 0 := by
    simp [coface]
  rw [prepend_apply, prepend_apply, map_smul, map_mul, map_pow, h, coface_shift]

private theorem choose_factor {k j : ℕ} (hj : j ≤ k) :
    algebraMap ℚ R (k ! : ℚ)⁻¹ * (k.choose j : R) =
      algebraMap ℚ R (j ! : ℚ)⁻¹ * algebraMap ℚ R ((k - j)! : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
  apply congrArg (algebraMap ℚ R)
  have hk : (k ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have ha : (j ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hb : ((k - j)! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  rw [inv_mul_eq_iff_eq_mul₀ hk, ← mul_inv, ← div_eq_mul_inv, eq_div_iff (mul_ne_zero ha hb)]
  simpa only [Nat.cast_mul, mul_assoc] using
    congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial hj)

private theorem coface_first (k : ℕ) (p : P[n]) :
    coface (0 : Fin (n + 2)).succ (prepend k p) =
      ∑ j ∈ range (k + 1), prepend j (prepend (k - j) p) := by
  have h : coface (0 : Fin (n + 2)).succ (X 0 : P[n+1]) = X 0 + X (Fin.succ 0) :=
    coface_inner (0 : Fin (n + 1))
  rw [prepend_apply, map_smul, map_mul, map_pow, h, coface_shift, coface_zero,
    add_pow, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [prepend_apply, prepend_apply, map_smul, map_mul, map_pow, rename_X, smul_mul_assoc,
    smul_smul, ← choose_factor (Nat.le_of_lt_succ (mem_range.mp hj)), mul_smul,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  congr 1
  ac_rfl

private theorem delta_tail (p : P[n]) :
    delta R n p = rename Fin.succ p -
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val • coface i.succ p := by
  rw [delta_apply, Fin.sum_univ_succ]
  simp only [coface_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

end

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The normalized
differential splits the first positive part with sign minus, then takes
the negative of the differential on the remaining parts. The two endpoint
terms of the binomial expansion cancel. -/
theorem delta_prepend (k : ℕ) (p : P[n]) :
    delta R (n + 1) (prepend (k + 1) p) =
      -(∑ j ∈ range k, prepend (j + 1) (prepend (k - j) p)) -
      prepend (k + 1) (delta R n p) := by
  rw [delta_tail, Fin.sum_univ_succ, coface_first, Finset.sum_range_succ,
    Finset.sum_range_succ', delta_tail p, map_sub, map_sum]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, prepend_zero,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    coface_late, Finset.sum_neg_distrib, map_zsmul]
  abel

theorem delta_prepend_one (p : P[n]) :
    delta R (n + 1) (prepend 1 p) = -prepend 1 (delta R n p) := by
  simpa using delta_prepend 0 p

/-- In degree zero both cofaces agree. -/
theorem delta_zero (p : P[0]) : delta R 0 p = 0 := by
  have h : (rename Fin.succ : P[0] →ₐ[R] P[1]) = rename Fin.castSucc := by
    ext i : 1
    exact Fin.elim0 i
  have ht : (0 : Fin 1).succ = Fin.last 1 := rfl
  rw [delta_tail, Fin.sum_univ_one, ht, coface_last, h]
  simp

/-- The alternating sum preserves the intersection of the zero-insertion kernels. -/
theorem delta_mem {p : P[n]} (hp : p ∈ normalized R n) :
    delta R n p ∈ normalized R (n + 1) := by
  induction n with
  | zero => rw [delta_zero]; exact Submodule.zero_mem _
  | succ n ih =>
    refine normalized_induction (M := fun p => delta R (n + 1) p ∈ normalized R (n + 2))
      hp ?_ ?_ ?_
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro k q hq
      rw [delta_prepend]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.sum_mem _ ?_))
        (prepend_mem k (ih hq))
      intro j hj
      apply prepend_mem
      obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt (mem_range.mp hj)).ne'
      rw [ha]
      exact prepend_mem a hq


/-- Formal integration from zero in the first variable. On the divided
powers this increments the first part. -/
def integrate : P[n+1] →ₗ[R] P[n+1] :=
  (Polynomial.lsum fun k => (k ! : R) • prepend (n := n) (k + 1)).comp
    (MvPolynomial.finSuccEquiv R n).toLinearMap

theorem integrate_prepend (k : ℕ) (p : P[n]) :
    integrate (prepend k p) = prepend (k + 1) p := by
  simp only [integrate, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    finSucc_prepend, Polynomial.lsum_apply, LinearMap.smul_apply]
  rw [Polynomial.sum_monomial_index _ _ (by rw [map_zero, smul_zero]), map_smul,
    smul_smul, mul_comm, factorial_cancel, one_smul]

theorem integrate_mem {p : P[n+1]} (hp : p ∈ normalized R (n + 1)) :
    integrate p ∈ normalized R (n + 1) := by
  refine normalized_induction (M := fun p => integrate p ∈ normalized R (n + 1))
    hp ?_ ?_ ?_
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro k q hq
    rw [integrate_prepend]
    exact prepend_mem _ hq

/-- Integrating first introduces just one additional split, at the first cut. -/
theorem delta_integrate {p : P[n+1]} (hp : p ∈ normalized R (n + 1)) :
    delta R (n + 1) (integrate p) = integrate (delta R (n + 1) p) - prepend 1 p := by
  refine normalized_induction (M := fun p => delta R (n + 1) (integrate p) =
    integrate (delta R (n + 1) p) - prepend 1 p) hp ?_ ?_ ?_
  · simp only [map_zero, sub_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
    abel
  · intro k q _
    rw [integrate_prepend, delta_prepend, Finset.sum_range_succ', delta_prepend]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, map_sub, map_neg, map_sum,
      integrate_prepend]
    abel

/-- The alternating sum squares to zero on the actual normalized polynomials.
The integration formula lets us induct on the first part without indexing
the two orders of a three-way split. -/
theorem delta_delta {p : P[n]} (hp : p ∈ normalized R n) :
    delta R (n + 1) (delta R n p) = 0 := by
  induction n with
  | zero => rw [delta_zero, map_zero]
  | succ n ih =>
    refine normalized_induction (M := fun p => delta R (n + 2) (delta R (n + 1) p) = 0)
      hp ?_ ?_ ?_
    · rw [map_zero, map_zero]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy, zero_add]
    · intro k q hq
      induction k with
      | zero => rw [delta_prepend_one, map_neg, delta_prepend_one, ih hq, map_zero, neg_zero, neg_zero]
      | succ k hk =>
        have ht := prepend_mem k hq
        rw [← integrate_prepend, delta_integrate ht, map_sub, delta_integrate (delta_mem ht),
          hk, map_zero, zero_sub, delta_prepend_one, sub_self]


/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Delete the cut at
position one with its orientation sign. Extract the coefficient of the first
increment and integrate it in the next increment. -/
def contract : P[n+2] →ₗ[R] P[n+1] :=
  -(integrate.comp (firstCoeff 1))

theorem contract_apply (p : P[n+2]) :
    contract p = -integrate (firstCoeff 1 p) := by
  simp only [contract, LinearMap.neg_apply, LinearMap.comp_apply]

theorem contract_mem {p : P[n+2]} (hp : p ∈ normalized R (n + 2)) :
    contract p ∈ normalized R (n + 1) := by
  rw [contract_apply]
  exact Submodule.neg_mem _ (integrate_mem (((mem_succ p).mp hp).2 1))

theorem contract_one (p : P[n+1]) : contract (prepend 1 p) = -integrate p := by
  simp [contract_apply, firstCoeff_prepend]

theorem contract_succ (k : ℕ) (p : P[n+1]) : contract (prepend (k + 2) p) = 0 := by
  simp [contract_apply, firstCoeff_prepend]

section

private theorem contract_delta_succ (k : ℕ) (p : P[n]) :
    contract (delta R (n + 1) (prepend (k + 2) p)) = prepend (k + 2) p := by
  rw [delta_prepend, Finset.sum_range_succ']
  simp only [map_sub, map_neg, map_add, map_sum, contract_succ, sum_const_zero,
    Nat.sub_zero, contract_one, integrate_prepend, zero_add, neg_neg, sub_zero]

end

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The homotopy identity
in degree one has just the linear term left over. -/
theorem contract_delta_one {p : P[1]} (hp : p ∈ normalized R 1) :
    contract (delta R 1 p) + prepend 1 (firstCoeff 1 p) = p := by
  refine normalized_induction (M := fun p =>
    contract (delta R 1 p) + prepend 1 (firstCoeff 1 p) = p) hp ?_ ?_ ?_
  · simp only [map_zero, add_zero]
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  · intro k q _
    cases k with
    | zero => simp [delta_prepend_one, delta_zero, firstCoeff_prepend]
    | succ k => simp [contract_delta_succ, firstCoeff_prepend]

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The homotopy identity
in every degree at least two. -/
theorem contraction {p : P[n+2]} (hp : p ∈ normalized R (n + 2)) :
    contract (delta R (n + 2) p) + delta R (n + 1) (contract p) = p := by
  refine normalized_induction (M := fun p =>
    contract (delta R (n + 2) p) + delta R (n + 1) (contract p) = p) hp ?_ ?_ ?_
  · simp only [map_zero, add_zero]
  · intro x y hx hy
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
  · intro k q hq
    cases k with
    | zero =>
      rw [delta_prepend_one, map_neg, contract_one, contract_one, map_neg, delta_integrate hq]
      abel
    | succ k => rw [contract_delta_succ, contract_succ, map_zero, add_zero]

/-- Every normalized higher cocycle is the differential of its explicit
normalized primitive. -/
theorem higher_boundary {p : P[n+2]} (hp : p ∈ normalized R (n + 2))
    (hc : delta R (n + 2) p = 0) :
    ∃ q ∈ normalized R (n + 1), delta R (n + 1) q = p :=
  ⟨contract p, contract_mem hp, by simpa only [hc, map_zero, zero_add] using contraction hp⟩


/-- A polynomial in zero increments is its scalar coefficient. -/
theorem scalar_eq (p : P[0]) : C (constantCoeff p) = p := by
  obtain ⟨a, rfl⟩ := (isEmptyRingEquiv R (Fin 0)).symm.surjective p
  rw [isEmptyRingEquiv_symm_apply, constantCoeff_C]

/-- The degree-one representative of a scalar is the corresponding linear function. -/
theorem linear_eq (a : R) :
    prepend 1 (C a : P[0]) = (C a * X 0 : P[1]) := by
  rw [prepend_one, rename_C]

theorem linear_coeff (a : R) :
    firstCoeff 1 (C a * X 0 : P[1]) = C a := by
  rw [← linear_eq]
  simp [firstCoeff_prepend]

theorem linear_mem (a : R) : (C a * X 0 : P[1]) ∈ normalized R 1 := by
  rw [← linear_eq]
  exact prepend_mem 0 (mem_zero _)

theorem delta_linear (a : R) : delta R 1 (C a * X 0) = 0 := by
  rw [← linear_eq, delta_prepend_one, delta_zero, map_zero, neg_zero]

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Every normalized
degree-one cocycle has a unique expression as a linear function.
The group of incoming boundaries is zero by `delta_zero`. -/
theorem cocycle_one_iff {p : P[1]} (hp : p ∈ normalized R 1) :
    delta R 1 p = 0 ↔ ∃! a : R, C a * X 0 = p := by
  constructor
  · intro hc
    refine ⟨constantCoeff (firstCoeff 1 p), ?_, ?_⟩
    · dsimp only
      rw [← linear_eq, scalar_eq]
      simpa only [hc, map_zero, zero_add] using contract_delta_one hp
    · rintro b rfl
      rw [linear_coeff, constantCoeff_C]
  · rintro ⟨a, rfl, _⟩
    exact delta_linear a

end Masullo.ADII.Hab.AdditiveBar
