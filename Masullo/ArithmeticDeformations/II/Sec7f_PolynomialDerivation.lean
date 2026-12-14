module

public import Masullo.ArithmeticDeformations.II.Sec7f_DerivationLimit
public import Masullo.GeneralBases.Sec4_Contraction

/-!
# The relative differential on the joint PD polynomial ring

ADII v1, Proposition 7.2.2, pp. 15–16 (`prop:classfun`, TeX lines 898–920).
Write an element of the joint ideal as its positive-degree part plus its
constant term in the old PD ideal. In the divided-power sum formula the
relative differential kills every divided power of the constant term.
The remaining terms give the chain rule without division by factorials.

For tensor products over the polynomial algebra, use the local instance
`jointCompletionAlgebra D d` induced by the canonical map.
-/

public section
noncomputable section
namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline PDPoly
open scoped TensorProduct

section

/-- The divided-power chain rule survives addition of a constant whose
divided powers are all constant. -/
private theorem dpow_add_const {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} (δ : DividedPowers I) (f : Derivation ℤ R M) {x a : R}
    (hx : x ∈ I) (ha : a ∈ I)
    (dx : ∀ k, f (δ.dpow (k + 1) x) = δ.dpow k x • f x)
    (da : ∀ k, f (δ.dpow k a) = 0) (n : ℕ) :
    f (δ.dpow (n + 1) (x + a)) = δ.dpow n (x + a) • f (x + a) := by
  have ha' : f a = 0 := (δ.dpow_one ha) ▸ da 1
  rw [δ.dpow_add' hx ha, map_sum, Finset.sum_range_succ', δ.dpow_zero hx,
    one_mul, da, add_zero, δ.dpow_add' hx ha, map_add, ha', add_zero, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [f.leibniz, da, smul_zero, zero_add, dx, Nat.succ_sub_succ_eq_sub,
    smul_smul, mul_comm]

end

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (Mixed.jointPowers D d)
local notation "J" => DividedPowerRing.ideal W
local notation "δ" => DividedPowerRing.dividedPowers W
local notation "ι" => algebraMap D B
local notation "Ω¹" => dividedPowerDifferentials (A := D) (gamma D d)
local notation "drel" => dividedPowerDifferential (A := D) (gamma D d)

/-- The old ring maps to the joint PD ring by the coefficient inclusion. -/
@[expose] def jointPolynomialCoeff : D ⟶ W :=
  DividedPowers.DPMorphism.mk' (f := ι)
    (DividedPowers.dividedPowerPolynomialCoefficient_isDPMorphism D (Fin d))

/-- The underlying ring map is the structure map of the polynomial algebra. -/
theorem jointPolynomialCoeff_apply (a : D) : jointPolynomialCoeff D d a = ι a := by rfl

/-- Each coordinate belongs to the joint PD ideal. -/
theorem X_mem_jointIdeal (i : Fin d) : X D d i ∈ J := by
  rw [← (gamma D d).dpow_one (X_mem_augIdeal D d i), dpow_X]
  exact DividedPowers.variable_mem_polynomialIdeal D i

/-- On a variable the joint powers are the augmentation divided powers. -/
theorem jointPowers_X (i : Fin d) (n : ℕ) :
    (δ).dpow n (X D d i) = (gamma D d).dpow n (X D d i) := by
  have hX : X D d i = DividedPowers.dividedPowerPolynomialVariable D i :=
    ((gamma D d).dpow_one (X_mem_augIdeal D d i)).symm.trans (dpow_X D d 1 i)
  exact (congrArg ((δ).dpow n) hX).trans
    ((DividedPowers.dividedPowerPolynomialDividedPowers_dpow_variable D (Fin d) i n).trans
      (dpow_X D d n i).symm)

/-- The joint powers extend the augmentation powers on all positive-degree
polynomials, by the composition formula on the generators of the ideal. -/
theorem jointPowers_augmentation :
    (gamma D d).IsDPMorphism δ (RingHom.id B) := by
  apply DividedPowers.IsDPMorphism.on_span _ _ (augIdeal_eq_span D d)
  · rintro _ ⟨i, n, hn, rfl⟩
    rw [RingHom.id_apply, ← jointPowers_X]
    exact (δ).dpow_mem hn.ne' (X_mem_jointIdeal D d i)
  · rintro m _ ⟨i, n, hn, rfl⟩
    rw [RingHom.id_apply, RingHom.id_apply, (gamma D d).dpow_comp hn.ne' (X_mem_augIdeal D d i),
      ← jointPowers_X D d i n, (δ).dpow_comp hn.ne' (X_mem_jointIdeal D d i), jointPowers_X]

section

private theorem split_joint {x : B} (hx : x ∈ J) :
    ∃ y ∈ augIdeal D d, ∃ a ∈ D.ideal, x = y + ι a := by
  let ε : B →ₐ[D] D := DividedPowerAlgebra.augmentation D (Fin d →₀ D)
  have hgen : augIdeal D d = Ideal.span (DividedPowerAlgebra.dpVariableGenerators D (Fin d)) := by
    rw [augIdeal_eq_span]
    congr 1
    ext z
    constructor
    · rintro ⟨i, n, hn, rfl⟩
      exact ⟨n, i, hn.ne', dpow_X D d n i⟩
    · rintro ⟨n, i, hn, rfl⟩
      exact ⟨i, n, Nat.pos_of_ne_zero hn, (dpow_X D d n i).symm⟩
  have hker (z : B) : z ∈ augIdeal D d ↔ ε z = 0 := by
    rw [hgen, DividedPowerAlgebra.span_dpVariableGenerators_eq_augIdeal]
    exact DividedPowerAlgebra.mem_augIdeal_iff
  have he (a : D) : ε (ι a) = a := ε.commutes a
  have hle : DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin d) ≤
      D.ideal.comap ε.toRingHom := by
    rw [span_union_eq_dividedPowerPolynomialIdeal, Ideal.span_union, ← hgen]
    refine sup_le (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact Ideal.mem_comap.mpr ((he a).symm ▸ ha)
    · intro z hz
      exact Ideal.mem_comap.mpr (((hker z).mp hz).symm ▸ D.ideal.zero_mem)
  refine ⟨x - ι (ε x), (hker _).mpr ?_, ε x, hle hx, (sub_add_cancel _ _).symm⟩
  rw [map_sub, he, sub_self]

private def relativeDerivation : Derivation ℤ B Ω¹ :=
  Derivation.mk' (AddMonoidHom.mk' drel (by
    intro x y
    simp only [dividedPowerDifferential, map_add])).toIntLinearMap (by
      intro x y
      change drel (x * y) = x • drel y + y • drel x
      simp only [dividedPowerDifferential, Derivation.leibniz, map_add, map_smul])

end

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The relative universal PD
differential for the augmentation ideal obeys the chain rule for the full
joint ideal, including polynomials with nonzero constant term. -/
theorem dividedPowerDifferential_joint_dpow (n : ℕ) (x : B) (hx : x ∈ J) :
    drel ((δ).dpow (n + 1) x) = (δ).dpow n x • drel x := by
  obtain ⟨y, hy, a, ha, rfl⟩ := split_joint D d hx
  have h := jointPowers_augmentation D d
  have hc : D.dividedPowers.IsDPMorphism δ ι := (jointPolynomialCoeff D d).isDPMorphism
  refine dpow_add_const (R := B) δ (relativeDerivation D d)
    (h.ideal_comp (Ideal.mem_map_of_mem _ hy)) (hc.ideal_comp (Ideal.mem_map_of_mem _ ha)) ?_ ?_ n
  · intro k
    have he (j : ℕ) : (δ).dpow j y = (gamma D d).dpow j y := (h.map_dpow hy).symm
    rw [RingHom.id_apply, he, he]
    exact dividedPowerDifferential_dpow (A := D) (gamma D d) ⟨y, hy⟩ k
  · intro k
    rw [hc.dpow_comp a ha]
    change drel (ι _) = 0
    rw [dividedPowerDifferential, Derivation.map_algebraMap, map_zero]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The polynomial differential
relative to the old ring, bundled for the joint divided powers. -/
def jointPolynomialDerivation : DividedPowerDerivation ℤ W (algebraMap ℤ W) Ω¹ where
  toDerivation := relativeDerivation D d
  map_ringHom' := (relativeDerivation D d).map_algebraMap
  map_dpow' n hn x hx := by
    obtain _ | n := n
    · exact (lt_irrefl _ hn).elim
    exact dividedPowerDifferential_joint_dpow D d n x hx

/-- The underlying map is the universal differential for the augmentation powers. -/
theorem jointPolynomialDerivation_apply (x : B) :
    jointPolynomialDerivation D d x = drel x := by rfl

/-- The bundled polynomial derivation obeys the joint divided-power rule. -/
theorem jointPolynomialDerivation_dpow (n : ℕ) (x : B) (hx : x ∈ J) :
    jointPolynomialDerivation D d ((δ).dpow (n + 1) x) =
      (δ).dpow n x • jointPolynomialDerivation D d x :=
  dividedPowerDifferential_joint_dpow D d n x hx

/-- Old coefficients are constant for the relative differential. -/
@[simp] theorem jointPolynomialDerivation_coeff (a : D) :
    jointPolynomialDerivation D d (ι a) = 0 := by
  rw [jointPolynomialDerivation_apply, dividedPowerDifferential,
    Derivation.map_algebraMap, map_zero]

/-- The coordinate basis of relative PD one-forms. -/
def polynomialDifferentialBasis : Module.Basis (Fin d) B Ω¹ :=
  (DeRham.exists_coordinateBasis D d).choose

/-- The variable indexed by `i` differentiates to the corresponding basis vector. -/
theorem jointPolynomialDerivation_X (i : Fin d) :
    jointPolynomialDerivation D d (X D d i) = polynomialDifferentialBasis D d i :=
  ((DeRham.exists_coordinateBasis D d).choose_spec i).symm

/-- On a divided monomial in a single variable, differentiation lowers
the exponent by one and supplies the corresponding coordinate vector. -/
theorem jointPolynomialDerivation_dpow_X (i : Fin d) (n : ℕ) :
    jointPolynomialDerivation D d ((gamma D d).dpow (n + 1) (X D d i)) =
      (gamma D d).dpow n (X D d i) • polynomialDifferentialBasis D d i := by
  rw [← jointPolynomialDerivation_X, jointPolynomialDerivation_apply,
    jointPolynomialDerivation_apply]
  exact dividedPowerDifferential_dpow (A := D) (gamma D d) ⟨_, X_mem_augIdeal D d i⟩ n

section

/-- Postcompose a PD derivation with scalar extension along the coefficient map. -/
private def tensorPDDerivation (R : DividedPowerRing.{0}) {M : Type} [AddCommGroup M] [Module R M]
    (f : DividedPowerDerivation ℤ R (algebraMap ℤ R) M) :
    letI := (toPDCompletion R).toRingHom.toAlgebra
    letI := Module.compHom (pdCompletion R ⊗[R] M) (toPDCompletion R).toRingHom
    DividedPowerDerivation ℤ R (algebraMap ℤ R) (pdCompletion R ⊗[R] M) := by
  letI := (toPDCompletion R).toRingHom.toAlgebra
  letI := Module.compHom (pdCompletion R ⊗[R] M) (toPDCompletion R).toRingHom
  let i : M →ₗ[R] (pdCompletion R ⊗[R] M) :=
    { toFun := fun m ↦ (1 : pdCompletion R) ⊗ₜ[R] m
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun r m ↦ by
        change (1 : pdCompletion R) ⊗ₜ[R] (r • m) =
          toPDCompletion R r • ((1 : pdCompletion R) ⊗ₜ[R] m)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
        rfl }
  exact
    { toDerivation := i.compDer f.toDerivation
      map_ringHom' := (i.compDer f.toDerivation).map_algebraMap
      map_dpow' := fun n hn x hx ↦ by
        change i (f _) = _ • i (f x)
        rw [f.map_dpow n hn x hx, map_smul]
        rfl }

end

local notation "C" => pdCompletion W

/-- The polynomial algebra acts on the factorial completion by the canonical PD map. -/
@[expose, instance_reducible] def jointCompletionAlgebra : Algebra B C :=
  (toPDCompletion W).toRingHom.toAlgebra

attribute [local instance] jointCompletionAlgebra

local notation "ΩC" => (C ⊗[B] Ω¹)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The polynomial derivation
with values in one-forms after extension of scalars to the completion. -/
def tensorPolynomialDerivation :
    letI := Module.compHom ΩC (toPDCompletion W).toRingHom
    DividedPowerDerivation ℤ W (algebraMap ℤ W) ΩC :=
  tensorPDDerivation W (jointPolynomialDerivation D d)

/-- On a polynomial the change of coefficients sends `dx` to `1 ⊗ dx`. -/
theorem tensorPolynomialDerivation_apply (x : B) :
    tensorPolynomialDerivation D d x = (1 : C) ⊗ₜ[B] drel x := by rfl

/-- The coordinate basis extends to a basis over the factorial completion. -/
def completedPolynomialDifferentialBasis : Module.Basis (Fin d) C ΩC :=
  (polynomialDifferentialBasis D d).baseChange C

/-- The extended coordinate vectors are the pure tensors `1 ⊗ dXᵢ`. -/
theorem completedPolynomialDifferentialBasis_apply (i : Fin d) :
    completedPolynomialDifferentialBasis D d i = (1 : C) ⊗ₜ[B] drel (X D d i) := by
  rw [completedPolynomialDifferentialBasis, Module.Basis.baseChange_apply,
    ← jointPolynomialDerivation_X, jointPolynomialDerivation_apply]

/-- Old coefficients have zero derivative after extending scalars. -/
@[simp] theorem tensorPolynomialDerivation_coeff (a : D) :
    tensorPolynomialDerivation D d (ι a) = 0 := by
  rw [tensorPolynomialDerivation_apply, ← jointPolynomialDerivation_apply,
    jointPolynomialDerivation_coeff, TensorProduct.tmul_zero]

/-- The scalar-extended derivative of a variable is its extended basis vector. -/
theorem tensorPolynomialDerivation_X (i : Fin d) :
    tensorPolynomialDerivation D d (X D d i) = completedPolynomialDifferentialBasis D d i :=
  (tensorPolynomialDerivation_apply D d _).trans
    (completedPolynomialDifferentialBasis_apply D d i).symm

/-- The joint chain rule after scalar extension, with the action written
in terms of the canonical map into the completion. -/
theorem tensorPolynomialDerivation_dpow (n : ℕ) (x : B) (hx : x ∈ J) :
    tensorPolynomialDerivation D d ((δ).dpow (n + 1) x) =
      toPDCompletion W ((δ).dpow n x) • tensorPolynomialDerivation D d x :=
  (tensorPolynomialDerivation D d).map_dpow (n + 1) (Nat.succ_pos n) x hx

section Completion

private local instance completedPolynomialFinite : Module.Finite C ΩC :=
  Module.Finite.of_basis (completedPolynomialDifferentialBasis D d)

private local instance completedPolynomialFree : Module.Free C ΩC :=
  Module.Free.of_basis (completedPolynomialDifferentialBasis D d)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The continuous PD derivation
on the joint factorial completion with values in completed relative one-forms. -/
def completedPolynomialDerivation :
    DividedPowerDerivation ℤ C (algebraMap ℤ C) ΩC :=
  PDVertical.limitPDDerivation W (tensorPolynomialDerivation D d)

/-- Restriction along the canonical map recovers the tensor-valued PD derivation. -/
theorem completedPolynomialDerivation_toPDCompletion (x : B) :
    completedPolynomialDerivation D d (toPDCompletion W x) = tensorPolynomialDerivation D d x :=
  PDVertical.limitDerivation_of W (tensorPolynomialDerivation D d) x

/-- On the canonical image of a polynomial the completed derivation is scalar extension
of the universal relative differential. -/
theorem completedPolynomialDerivation_of (x : B) :
    completedPolynomialDerivation D d (toPDCompletion W x) = (1 : C) ⊗ₜ[B] drel x :=
  (completedPolynomialDerivation_toPDCompletion D d x).trans
    (tensorPolynomialDerivation_apply D d x)

/-- The relative differential still kills old coefficients after completion. -/
@[simp] theorem completedPolynomialDerivation_coeff (a : D) :
    completedPolynomialDerivation D d (toPDCompletion W (ι a)) = 0 := by
  rw [completedPolynomialDerivation_toPDCompletion, tensorPolynomialDerivation_coeff]

/-- The completed differential of the variable indexed by `i` is the `i`-th
coordinate vector over the completion. -/
theorem completedPolynomialDerivation_X (i : Fin d) :
    completedPolynomialDerivation D d (toPDCompletion W (X D d i)) =
      completedPolynomialDifferentialBasis D d i :=
  (completedPolynomialDerivation_toPDCompletion D d _).trans (tensorPolynomialDerivation_X D d i)

/-- In polynomial coordinates the completed differential lowers a positive
divided exponent by one. -/
theorem completedPolynomialDerivation_dpow_X (i : Fin d) (n : ℕ) :
    completedPolynomialDerivation D d (toPDCompletion W ((gamma D d).dpow (n + 1) (X D d i))) =
      toPDCompletion W ((gamma D d).dpow n (X D d i)) •
        completedPolynomialDifferentialBasis D d i := by
  rw [completedPolynomialDerivation_toPDCompletion, ← jointPowers_X,
    tensorPolynomialDerivation_dpow D d n _ (X_mem_jointIdeal D d i),
    jointPowers_X, tensorPolynomialDerivation_X]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The chain rule holds on the
entire completed joint ideal. -/
theorem completedPolynomialDerivation_dpow (n : ℕ) (x : C) (hx : x ∈ (C).ideal) :
    completedPolynomialDerivation D d ((C).dividedPowers.dpow (n + 1) x) =
      (C).dividedPowers.dpow n x • completedPolynomialDerivation D d x :=
  (completedPolynomialDerivation D d).map_dpow (n + 1) (Nat.succ_pos n) x hx

/-- Paper: ADII v1, Proposition 7.2.2, p. 16. Differentiation loses at most
one level of factorial precision. -/
theorem completedPolynomialDerivation_congr (n : ℕ) {x y : C}
    (h : pdProjection W (n + 1) x = pdProjection W (n + 1) y) :
    completedPolynomialDerivation D d x ≡ completedPolynomialDerivation D d y
      [SMOD PDVertical.moduleLevel W ΩC n] :=
  PDVertical.limitDerivation_congr W (tensorPolynomialDerivation D d) n h

/-- Continuity in the factorial projection filtrations. -/
theorem completedPolynomialDerivation_continuous :
    PDVertical.ModuleContinuous W W (completedPolynomialDerivation D d) :=
  PDVertical.limitDerivation_continuous W (tensorPolynomialDerivation D d)

/-- The image of the entire completed coefficient ring consists of constants. -/
theorem completedPolynomialDerivation_completedCoeff (a : pdCompletion D) :
    completedPolynomialDerivation D d
      (pdCompletionFunctor.map (jointPolynomialCoeff D d) a) = 0 := by
  apply PDVertical.moduleLevel_ext (D := W)
  intro n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (a.val (n + 1))
  have he : pdProjection W (n + 1) (pdCompletionFunctor.map (jointPolynomialCoeff D d) a) =
      pdProjection W (n + 1) (toPDCompletion W (ι b)) := by
    refine (pdProjection_apply W _ _).trans (Eq.trans ?_ (pdProjection_apply W _ _).symm)
    exact liftPD_val (jointPolynomialCoeff D d ≫ toPDCompletion W) a (n + 1) b hb
  exact (completedPolynomialDerivation_coeff D d b) ▸ completedPolynomialDerivation_congr D d n he

end Completion

end Masullo.ADII.Affine.ClassicalCech.Column
