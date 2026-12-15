module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PowerDescent.Orbit
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.BaseChange

/-!
ADII v1, Theorem 10.5.1, p. 37, lines 2925–2967.
Complete, Theorem I.3.1.3.1, pp. 76–77, lines 5625–5675.

Realize the localized enlargement as an actual subalgebra of a polynomial
ring over the fraction field. We use the localization of ℤ[q] away from
the kernel of evaluation at the primitive root. It inverts all nonzero
integers and the cyclotomic polynomials at all other orders.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.PowerDescent

open MvPolynomial
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "K" => FractionRing (Polynomial ℤ)
local notation "V[" m "]" => Localization.AtPrime (RingHom.ker (evalZeta m))
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "T[" r "]" => MvPolynomial (Fin r) K
local notation "Q[" r "]" => Localization (commonDenominators r)

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] {m : ℕ} [NeZero m]

private theorem unit_cycl (j : ℕ) : IsUnit (algebraMap S K (cycl j)) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective S K)).mpr
    (Polynomial.cyclotomic_ne_zero j ℤ))

private theorem denominators (r : ℕ) (x : commonDenominators r) :
    IsUnit (MvPolynomial.map (algebraMap S K) x.val) := by
  have h : commonDenominators r ≤ (IsUnit.submonoid T[r]).comap
      (MvPolynomial.map (algebraMap S K)).toMonoidHom := by
    rw [commonDenominators, Submonoid.closure_le]
    rintro _ (⟨j, _, rfl⟩ | ⟨k, hk, rfl⟩)
    · change IsUnit (MvPolynomial.map (algebraMap S K) (algebraMap S P[r] (cycl j)))
      rw [MvPolynomial.algebraMap_eq, map_C]
      exact (unit_cycl j).map C
    · change IsUnit (MvPolynomial.map (algebraMap S K) (k : P[r]))
      rw [map_intCast, ← map_intCast (C : K →+* T[r])]
      exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hk)).map C
  exact h x.property

/-- The common scalar localization of §10.4 in the polynomial ring over `ℚ(q)`. -/
def realize (r : ℕ) : Q[r] →+* T[r] :=
  IsLocalization.lift (denominators r)

/-- The map on polynomials is extension of coefficients. -/
theorem realize_poly (f : P[r]) :
    realize r (algebraMap P[r] Q[r] f) = MvPolynomial.map (algebraMap S K) f :=
  IsLocalization.lift_eq _ _

/-- No polynomial information is lost upon passage to the ambient field. -/
theorem realize_injective (r : ℕ) : Function.Injective (realize r) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (commonDenominators r)]
  intro x y
  refine ⟨congrArg _, fun h => ?_⟩
  rw [realize_poly, realize_poly] at h
  exact congrArg _ (MvPolynomial.map_injective _ (IsFractionRing.injective S K) h)

/-- Realization of one of the actual fractions in `Sec10e`. -/
theorem realize_frac (x : P[r]) {j : ℕ} (hj : 1 < j) :
    realize r (frac x hj) =
      C (algebraMap S K (cycl j))⁻¹ * MvPolynomial.map (algebraMap S K) x := by
  have h : algebraMap P[r] Q[r] (algebraMap S P[r] (cycl j)) * frac x hj =
      algebraMap P[r] Q[r] x := by
    rw [frac, Localization.mk_eq_mk'_apply]
    exact IsLocalization.mk'_spec' _ x ⟨_, cycl_mem_commonDenominators r hj⟩
  apply ((unit_cycl j).map (C : K →+* T[r])).mul_left_cancel
  have he := congrArg (realize r) h
  rw [map_mul, realize_poly, realize_poly, MvPolynomial.algebraMap_eq, map_C] at he
  rw [he, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (unit_cycl j).ne_zero, map_one, one_mul]

private def realizeAlg (r : ℕ) : Q[r] →ₐ[S] T[r] where
  toRingHom := realize r
  commutes' s := by
    change realize r (algebraMap S Q[r] s) = algebraMap S T[r] s
    rw [IsScalarTower.algebraMap_apply S P[r] Q[r], realize_poly, MvPolynomial.algebraMap_eq,
      map_C, IsScalarTower.algebraMap_apply S K T[r], MvPolynomial.algebraMap_eq]

/-- The localization prime for the cyclotomic divisor. -/
theorem rootPrime (m : ℕ) [NeZero m] : (RingHom.ker (evalZeta m)).IsPrime :=
  RingHom.ker_isPrime _

attribute [local instance] rootPrime

variable (U : ToricPresentation r R) (ν : Enlargement)

/-- The actual scalar extension of the uncompleted enlargement maps into the
ambient polynomial ring. -/
def localMap (m : ℕ) [NeZero m] : V[m] ⊗[S] U.enlarged ν →ₐ[V[m]] T[r] :=
  AlgHom.liftEquiv S V[m] _ _ ((realizeAlg r).comp (U.enlarged ν).val)

/-- Formula on pure tensors. -/
theorem localMap_tmul (v : V[m]) (x : U.enlarged ν) :
    localMap U ν m (v ⊗ₜ[S] x) = v • realize r x := by rfl

/-- Localization, including at a prime power, embeds into the same ambient ring. -/
theorem localMap_injective (m : ℕ) [NeZero m] : Function.Injective (localMap U ν m) := by
  let _ : Algebra (U.enlarged ν) (V[m] ⊗[S] U.enlarged ν) :=
    Algebra.TensorProduct.rightAlgebra
  let M := (RingHom.ker (evalZeta m)).primeCompl
  have : IsLocalization (Algebra.algebraMapSubmonoid (U.enlarged ν) M)
      (V[m] ⊗[S] U.enlarged ν) := IsLocalization.tensorRight _ _
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Algebra.algebraMapSubmonoid (U.enlarged ν) M) (localMap U ν m).toRingHom).mpr
  intro x y
  refine ⟨congrArg _, fun h => ?_⟩
  change localMap U ν m (1 ⊗ₜ[S] x) = localMap U ν m (1 ⊗ₜ[S] y) at h
  rw [localMap_tmul, localMap_tmul, one_smul, one_smul] at h
  exact congrArg _ (Subtype.ext (realize_injective r h))

/-- The variable map on the enlargement sends each block variable to itself. -/
theorem localMap_X (m : ℕ) [NeZero m] (i : Fin r) :
    localMap U ν m (1 ⊗ₜ[S] U.toEnlarged ν
      (algebraMap P[r] (U.toAmbient.Bf U.J) (X i))) = X i := by
  rw [localMap_tmul, one_smul]
  change realize r (U.toCommon (algebraMap P[r] _ _)) = _
  rw [U.toCommon.commutes, realize_poly, map_X]

private theorem eval_cycl {j : ℕ} (hj : 0 < j) : evalZeta m (cycl j) = 0 ↔ j = m := by
  rw [evalZeta, cycl, Polynomial.coe_eval₂RingHom, ← Polynomial.eval_map,
    Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff_charZero hj]
  exact ⟨fun h => h.unique (zeta_isPrimitiveRoot m), fun h => h.symm ▸ zeta_isPrimitiveRoot m⟩

private theorem local_unit {x : S} (hx : evalZeta m x ≠ 0) :
    IsUnit (algebraMap S V[m] x) :=
  IsLocalization.map_units V[m] (⟨x, hx⟩ : (RingHom.ker (evalZeta m)).primeCompl)

private theorem cancel_unit (B : Subalgebra V[m] T[r]) {x : S} (hx : evalZeta m x ≠ 0)
    (z : T[r]) (hz : C (algebraMap S K x) * z ∈ B) : z ∈ B := by
  obtain ⟨y, hy⟩ := (isUnit_iff_exists_inv'.mp (local_unit hx))
  have h : C (algebraMap S K x) = algebraMap V[m] T[r] (algebraMap S V[m] x) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S K T[r],
      MvPolynomial.algebraMap_eq]
  have he := B.mul_mem (B.algebraMap_mem y) hz
  rwa [h, ← mul_assoc, ← map_mul, hy, map_one, one_mul] at he

private theorem polynomial_mem (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B) (x : P[r]) :
    MvPolynomial.map (algebraMap S K) x ∈ B := by
  induction x using MvPolynomial.induction_on with
  | C c =>
    rw [map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S V[m] T[r]]
    exact B.algebraMap_mem _
  | add x y hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul_X x i hx => rw [map_mul, map_X]; exact B.mul_mem hx (hX i)

private theorem other_frac (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B)
    (x : P[r]) {j : ℕ} (hj : 1 < j) (hne : j ≠ m) : realize r (frac x hj) ∈ B := by
  apply cancel_unit B ((eval_cycl (Nat.zero_lt_of_lt hj)).not.mpr hne)
  rw [realize_frac, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (unit_cycl j).ne_zero, map_one,
    one_mul]
  exact polynomial_mem B hX x

local notation "Branch[" ν "," m "," e "]" =>
  ((e = m ∧ (IsPrimePow m ∨ ν = Enlargement.ad)) ∨
    (e = 1 ∧ ¬ IsPrimePow m ∧ ν = Enlargement.ord))

private theorem mem_primewise (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B)
    (hJ : ∀ x ∈ U.J, ∀ j, ∀ hj : IsPrimePow j,
      realize r (frac (U.toAmbient.lambda.adams j x) hj.one_lt) ∈ B)
    (b : U.toAmbient.Bf U.J) : realize r (U.toCommon b) ∈ B := by
  apply primewise_mem U (B.toSubring.comap (realize r)) _ _ _ b
  · intro x
    change realize r (algebraMap P[r] Q[r] x) ∈ B
    rw [realize_poly]
    exact polynomial_mem B hX x
  · intro p z hz
    refine cancel_unit B (x := (p.val : S)) ?_ (realize r z) ?_
    · rw [map_natCast]
      exact Nat.cast_ne_zero.mpr p.property.ne_zero
    · change realize r (_ * z) ∈ B at hz
      rw [map_mul, map_natCast] at hz
      rw [map_natCast, map_natCast]
      exact hz
  · exact hJ

private theorem range_le (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B)
    (hJ : ∀ x ∈ U.J, ∀ j, ∀ hj : IsPrimePow j,
      realize r (frac (U.toAmbient.lambda.adams j x) hj.one_lt) ∈ B)
    (hg : ∀ z ∈ U.generators ν, realize r z ∈ B) :
    (localMap U ν m).range ≤ B := by
  have h : U.enlarged ν ≤ (B.restrictScalars S).comap (realizeAlg r) := by
    apply Algebra.adjoin_le
    rintro z (⟨b, rfl⟩ | hz)
    · exact mem_primewise U B hX hJ b
    · exact hg _ hz
  rintro _ ⟨w, rfl⟩
  change localMap U ν m w ∈ B
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add (localMap U ν m)]; exact B.add_mem hx hy
  | tmul v x =>
    rw [localMap_tmul]
    exact B.smul_mem (h x.property) v

private theorem mem_generator (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e])
    (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B)
    (hJ : ∀ x ∈ U.J, realize r (frac (U.toAmbient.lambda.adams e x) hm) ∈ B)
    {z : Q[r]} (hz : z ∈ U.generators ν) : realize r z ∈ B := by
  cases ν with
  | ord =>
    obtain ⟨x, hx, j, hj, rfl⟩ := hz
    by_cases hjm : j = m
    · subst j
      rcases he with ⟨_, h|h⟩ | ⟨rfl, _, _⟩
      · exact (hj.not_isPrimePow h).elim
      · cases h
      · simpa only [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply] using hJ x hx
    exact other_frac B hX x _ hjm
  | ad =>
    obtain ⟨x, hx, j, hj, rfl⟩ := hz
    by_cases hjm : j = m
    · subst j
      rcases he with ⟨rfl, _⟩ | ⟨_, _, h⟩
      · exact hJ x hx
      · cases h
    exact other_frac B hX _ _ hjm

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. To contain the localized
enlargement it suffices to contain the polynomial variables and the single
family of fractions selected by the exponent branch. -/
theorem localMap_le (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e])
    (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B)
    (hJ : ∀ x ∈ U.J, realize r (frac (U.toAmbient.lambda.adams e x) hm) ∈ B) :
    (localMap U ν m).range ≤ B := by
  refine range_le U ν B hX ?_ (fun _ => mem_generator U ν hm he B hX hJ)
  intro x hx j hj
  by_cases hjm : j = m
  · subst j
    rcases he with ⟨rfl, _⟩ | ⟨_, hn, _⟩
    · exact hJ x hx
    · exact (hn hj).elim
  exact other_frac B hX _ hj.one_lt hjm

private theorem twoPrimes (hm : 1 < m) (hn : ¬ IsPrimePow m) : TwoPrimes m := by
  rw [TwoPrimes]
  have h₁ : m.primeFactors.card ≠ 1 := fun h =>
    hn (isPrimePow_iff_card_primeFactors_eq_one.mpr h)
  have h₀ : m.primeFactors.card ≠ 0 := by
    rw [Finset.card_ne_zero, Nat.nonempty_primeFactors]
    omega
  omega

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. Conversely all the selected
fractions already belong to the actual enlargement before localization. -/
theorem selected_frac_mem (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e])
    (x : P[r]) (hx : x ∈ U.J) :
    frac (U.toAmbient.lambda.adams e x) hm ∈ U.enlarged ν := by
  apply Algebra.subset_adjoin
  rcases he with ⟨rfl, h⟩ | ⟨rfl, hn, rfl⟩
  · by_cases hp : IsPrimePow e
    · exact Or.inl (U.adams_frac_mem_range hx hp)
    obtain rfl := h.resolve_left hp
    exact Or.inr ⟨x, hx, e, twoPrimes hm hp, rfl⟩
  · rw [U.toAmbient.lambda.adams_one, AddMonoidHom.id_apply]
    exact Or.inr ⟨x, hx, m, twoPrimes hm hn, rfl⟩

/-- Test containment on a set of generators of the presentation ideal. -/
theorem localMap_span_le (hm : 1 < m) {e : ℕ} (he : Branch[ν,m,e])
    (B : Subalgebra V[m] T[r]) (hX : ∀ i, X i ∈ B)
    (s : Set P[r]) (hs : U.J = Ideal.span s)
    (hJ : ∀ x ∈ s, realize r (frac (U.toAmbient.lambda.adams e x) hm) ∈ B) :
    (localMap U ν m).range ≤ B := by
  have he₀ : e ≠ 0 := by rcases he with ⟨h, _⟩|⟨h, _⟩ <;> omega
  apply localMap_le U ν hm he B hX
  intro x hx
  rw [hs] at hx
  let F := (MvPolynomial.map (algebraMap S K)).comp (U.toAmbient.special.adamsRingHom he₀)
  have hf (y : P[r]) :
      realize r (frac (U.toAmbient.lambda.adams e y) hm) =
        C (algebraMap S K (cycl m))⁻¹ * F y := by
    rw [realize_frac, RingHom.comp_apply, U.toAmbient.special.coe_adamsRingHom]
  rw [hf]
  induction hx using Submodule.span_induction with
  | mem y hy => rw [← hf]; exact hJ y hy
  | zero => rw [map_zero, mul_zero]; exact B.zero_mem
  | add a b _ _ ha hb => rw [map_add, mul_add]; exact B.add_mem ha hb
  | smul c y _ hy =>
    rw [smul_eq_mul, map_mul, mul_left_comm]
    exact B.mul_mem (polynomial_mem B hX _) hy

/-- Order one has no surviving cyclotomic fraction. On the uncompleted
localized stage the two enlargements both give the ordinary polynomial
algebra in the original variables. -/
theorem localMap_range_one :
    (localMap U ν 1).range = Algebra.adjoin V[1] (Set.range X) := by
  let B := Algebra.adjoin V[1] (Set.range (X : Fin r → T[r]))
  have hX (i : Fin r) : X i ∈ B := Algebra.subset_adjoin ⟨i, rfl⟩
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · refine range_le U ν B hX ?_ ?_
    · intro x _ j hj
      exact other_frac B hX _ hj.one_lt hj.one_lt.ne'
    · intro z hz
      cases ν <;> obtain ⟨x, _, j, hj, rfl⟩ := hz <;>
        exact other_frac B hX _ hj.one_lt hj.one_lt.ne'
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, localMap_X U ν 1 i⟩

end Masullo.ADII.Hab.PowerDescent
