module

public import Masullo.ArithmeticDeformations.II.Sec7b_PDCompletion
public import Masullo.GeneralBases.Sec4_Contraction
public import Mathlib.LinearAlgebra.Projection

/-!
# Completed constants in the local column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
The variable differences vanish on the section. Evaluation there keeps the
coefficient at exponent zero. The completion uses the joint divided powers,
including those of the base, while the relative forms use the augmentation
divided powers. All continuity bounds refer to the original quotient towers.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Column

open CategoryTheory Crystalline DividedPowers

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (PDPoly.Mixed.jointPowers D d)
local notation "F" => pdSystem (R := B) (PDPoly.Mixed.jointPowers D d)
local notation "Ω¹" => dividedPowerDifferentials (A := D) (PDPoly.gamma D d)
local notation "Ω⁰" => dividedPowerDifferentialForms (A := D) (PDPoly.gamma D d) 0
local notation "L" => System.moduleLimit F Ω⁰
local notation "e₀" => exteriorPower.zeroEquiv B Ω¹
local notation "K" n:arg => (PDPoly.Mixed.jointLevel D d n • (⊤ : Submodule B Ω⁰))

section Polynomial

/-- Paper: ADII Proposition 7.2.2, p. 15. On the section where every variable
difference vanishes, evaluation reads the coefficient at the zero exponent. -/
theorem joint_augmentation_eq_repr (f : B) :
    dividedPowerPolynomialAugmentation D (Fin d) f = (PDPoly.basis D d).repr f 0 := by
  let ε : B →ₐ[D] D := dividedPowerPolynomialAugmentation D (Fin d)
  have h : ε.toLinearMap = (PDPoly.basis D d).coord 0 := by
    apply (PDPoly.basis D d).ext
    intro a
    show ε (PDPoly.basis D d a) = (PDPoly.basis D d).repr (PDPoly.basis D d a) 0
    rw [Module.Basis.repr_self_apply]
    have ha : PDPoly.basis D d a = dividedPowerPolynomialMonomial D a := by
      simp only [PDPoly.basis_apply, PDPoly.dpow_X]
      exact (a.prod_fintype (fun i j ↦ DividedPowerAlgebra.dp D j (Finsupp.single i 1))
        (fun _ ↦ DividedPowerAlgebra.dp_zero)).symm
    exact (congrArg ε ha).trans (augmentation_monomial D a)
  exact DFunLike.congr_fun h f

/-- Evaluation at zero preserves the joint powers, including those of the
coefficient ideal. Check the generators from the two summands separately. -/
theorem joint_augmentation_isDPMorphism :
    (PDPoly.Mixed.jointPowers D d).IsDPMorphism D.dividedPowers
      (dividedPowerPolynomialAugmentation D (Fin d)).toRingHom := by
  let δ := dividedPowerPolynomialDividedPowers D (Fin d)
  let ε := (dividedPowerPolynomialAugmentation D (Fin d)).toRingHom
  have hc (a : D) : ε (algebraMap D (DividedPowerAlgebra D (Fin d →₀ D)) a) = a :=
    (dividedPowerPolynomialAugmentation D (Fin d)).commutes a
  have hv (i : Fin d) (j : ℕ) (hj : j ≠ 0) :
      ε (DividedPowerAlgebra.dp D j (Finsupp.single i 1)) = 0 :=
    variableMonomial_mem_positiveIdeal D i hj
  apply IsDPMorphism.on_span δ D.dividedPowers
    (span_union_eq_dividedPowerPolynomialIdeal D.ideal (Fin d))
  · rintro _ (⟨a, ha, rfl⟩ | ⟨j, i, hj, rfl⟩)
    · rwa [hc]
    · rw [hv i j hj]
      exact D.ideal.zero_mem
  · intro n x hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨j, i, hj, rfl⟩
    · rw [(dividedPowerPolynomialCoefficient_isDPMorphism D (Fin d)).dpow_comp a ha, hc, hc]
    · rw [hv i j hj]
      by_cases hn : n = 0
      · subst n
        rw [δ.dpow_zero (augIdeal_le_dividedPowerPolynomialIdeal D.ideal (Fin d)
          (DividedPowerAlgebra.dp_mem_augIdeal hj (Finsupp.single i 1))),
          map_one, D.dividedPowers.dpow_zero D.ideal.zero_mem]
      · rw [dpow_dp_single_of_dpow_variable D (Fin d) δ
          (dividedPowerPolynomialDividedPowers_dpow_variable D (Fin d)) n j i hj,
          map_mul, hv i _ (mul_ne_zero hn hj), mul_zero, D.dividedPowers.dpow_eval_zero hn]

/-- The coefficient morphism into the polynomial algebra with joint divided powers. -/
def jointInclusion : D ⟶ W :=
  dividedPowerPolynomialCoefficientDPMorphism D (Fin d)

/-- Evaluation of all variables at zero as a morphism of PD rings. -/
def jointConstant : W ⟶ D :=
  DPMorphism.mk' (joint_augmentation_isDPMorphism D d)

/-- The coefficient inclusion has underlying ring map the structure map. -/
theorem jointInclusion_toRingHom :
    (jointInclusion D d).toRingHom = algebraMap D B := by rfl

/-- The joint PD evaluation has underlying ring map the canonical augmentation. -/
theorem jointConstant_toRingHom :
    (jointConstant D d).toRingHom = (dividedPowerPolynomialAugmentation D (Fin d)).toRingHom := by
  rfl

theorem jointInclusion_apply (a : D) :
    jointInclusion D d a = algebraMap D B a :=
  dividedPowerPolynomialCoefficientDPMorphism_apply D (Fin d) a

theorem jointConstant_apply (f : B) :
    jointConstant D d f = (PDPoly.basis D d).repr f 0 :=
  joint_augmentation_eq_repr D d f

theorem jointConstant_X (i : Fin d) :
    jointConstant D d (PDPoly.X D d i) = 0 := by
  rw [jointConstant_apply]
  exact (PDPoly.mem_augIdeal_iff D d _).mp (PDPoly.X_mem_augIdeal D d i)

theorem jointConstant_inclusion (a : D) :
    jointConstant D d (jointInclusion D d a) = a :=
  (dividedPowerPolynomialAugmentation D (Fin d)).commutes a

end Polynomial

section Completion

/-- Paper: ADII Proposition 7.2.2, p. 15. Include the factorial completion of
the old envelope in the completion for the joint ideal. -/
def completedJointInclusion : pdCompletion D ⟶ pdCompletion W :=
  pdCompletionFunctor.map (jointInclusion D d)

/-- Paper: ADII Proposition 7.2.2, p. 15. The section evaluates a completed
polynomial in the completed base, even for nonzero base divided powers. -/
def completedJointConstant : pdCompletion W ⟶ pdCompletion D :=
  pdCompletionFunctor.map (jointConstant D d)

theorem completedJointInclusion_continuous :
    FactorialContinuous (completedJointInclusion D d) :=
  liftPD_continuous (jointInclusion D d ≫ toPDCompletion W)

theorem completedJointConstant_continuous :
    FactorialContinuous (completedJointConstant D d) :=
  liftPD_continuous (jointConstant D d ≫ toPDCompletion D)

/-- A representative of the coefficient at order `n` suffices at that same order. -/
theorem completedJointInclusion_val (x : pdCompletion D) (n : ℕ) (a : D)
    (ha : x.val n = Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) a) :
    (completedJointInclusion D d x).val n =
      Ideal.Quotient.mk (PDPoly.Mixed.jointLevel D d n) (algebraMap D B a) := by
  have h := liftPD_val (jointInclusion D d ≫ toPDCompletion W) x n a ha.symm
  rw [ConcreteCategory.comp_apply, jointInclusion_apply] at h
  exact h

/-- The constant coefficient can be read from any representative at the
requested precision. -/
theorem completedJointConstant_val (x : pdCompletion W) (n : ℕ) (f : B)
    (hf : x.val n = Ideal.Quotient.mk (PDPoly.Mixed.jointLevel D d n) f) :
    (completedJointConstant D d x).val n =
      Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) ((PDPoly.basis D d).repr f 0) := by
  have h := liftPD_val (jointConstant D d ≫ toPDCompletion D) x n f hf.symm
  rw [ConcreteCategory.comp_apply, jointConstant_apply] at h
  exact h

theorem completedJointInclusion_of (a : D) :
    completedJointInclusion D d (toPDCompletion D a) =
      toPDCompletion W (algebraMap D B a) :=
  Subtype.ext (funext fun n ↦ completedJointInclusion_val D d _ n a rfl)

theorem completedJointConstant_of (f : B) :
    completedJointConstant D d (toPDCompletion W f) =
      toPDCompletion D ((PDPoly.basis D d).repr f 0) :=
  Subtype.ext (funext fun n ↦ completedJointConstant_val D d _ n f rfl)

/-- The completed section retracts the completed coefficient inclusion. -/
theorem completedJointInclusion_constant :
    completedJointInclusion D d ≫ completedJointConstant D d = 𝟙 (pdCompletion D) := by
  have h : jointInclusion D d ≫ jointConstant D d = 𝟙 D :=
    ConcreteCategory.hom_ext _ _ (jointConstant_inclusion D d)
  exact (pdCompletionFunctor.map_comp _ _).symm.trans
    ((congrArg pdCompletionFunctor.map h).trans (pdCompletionFunctor.map_id D))

theorem completedJointConstant_inclusion (x : pdCompletion D) :
    completedJointConstant D d (completedJointInclusion D d x) = x :=
  congrArg (fun f : pdCompletion D ⟶ pdCompletion D ↦ f x)
    (completedJointInclusion_constant D d)

end Completion

section ScalarLimits

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (G : System R) (e : M ≃ₗ[R] R)

local notation "N" n:arg => (G.level n • (⊤ : Submodule R M))

/-- An identification with the regular module carries the module filtration
to the original ideals. -/
private def scalarResidueEquiv (n : ℕ) : (M ⧸ N n) ≃ₗ[R] R ⧸ G.level n :=
  Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    exact congrFun G.regular_levels n)

private theorem scalarResidueEquiv_step (n : ℕ) (z : M ⧸ N (n+1)) :
    G.step n (scalarResidueEquiv G e (n+1) z) = scalarResidueEquiv G e n
      (Submodule.factor (Submodule.smul_mono (G.anti (Nat.le_succ n)) le_rfl) z) := by
  obtain ⟨y, rfl⟩ := (N (n+1)).mkQ_surjective z
  rfl

private theorem scalarResidueEquiv_smul (n : ℕ) (a : R ⧸ G.level n) (z : M ⧸ N n) :
    scalarResidueEquiv G e n (a • z) = a * scalarResidueEquiv G e n z := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Module.Quotient.mk_smul_mk]
  change Ideal.Quotient.mk (G.level n) (e (r • y)) =
    Ideal.Quotient.mk (G.level n) r * Ideal.Quotient.mk (G.level n) (e y)
  rw [map_smul, smul_eq_mul, map_mul]

/-- Complete a trivialization of a free module of rank one, using the
coordinatewise action of the completed ring. -/
private def scalarLimitEquiv : G.moduleLimit M ≃ₗ[G.limit] G.limit where
  toFun x := ⟨fun n ↦ scalarResidueEquiv G e n (x.val n), by
    apply (G.regular_sections _).mp
    intro n
    exact (scalarResidueEquiv_step G e n (x.val (n+1))).trans
      (congrArg (scalarResidueEquiv G e n) (x.property n))⟩
  invFun a := ⟨fun n ↦ (scalarResidueEquiv G e n).symm (a.val n), by
    intro n
    apply (scalarResidueEquiv G e n).injective
    simp only [← scalarResidueEquiv_step, LinearEquiv.apply_symm_apply]
    exact G.compat a (Nat.le_succ n)⟩
  left_inv x := Subtype.ext (funext fun n ↦ (scalarResidueEquiv G e n).symm_apply_apply (x.val n))
  right_inv a := Subtype.ext (funext fun n ↦ (scalarResidueEquiv G e n).apply_symm_apply (a.val n))
  map_add' x y := Subtype.ext (funext fun n ↦ (scalarResidueEquiv G e n).map_add (x.val n) (y.val n))
  map_smul' a x := Subtype.ext (funext fun n ↦ scalarResidueEquiv_smul G e n (a.val n) (x.val n))

private theorem scalarLimitEquiv_val_iff (x : G.moduleLimit M) (n : ℕ) (y : M) :
    (scalarLimitEquiv G e x).val n = Ideal.Quotient.mk (G.level n) (e y) ↔
      x.val n = (N n).mkQ y := by
  change scalarResidueEquiv G e n (x.val n) = scalarResidueEquiv G e n ((N n).mkQ y) ↔ _
  exact (scalarResidueEquiv G e n).injective.eq_iff

private theorem scalarLimitEquiv_smul (r : R) (x : G.moduleLimit M) :
    scalarLimitEquiv G e (r • x) = G.of r * scalarLimitEquiv G e x := by
  apply Subtype.ext
  funext n
  change scalarResidueEquiv G e n (r • x.val n) =
    Ideal.Quotient.mk (G.level n) r * scalarResidueEquiv G e n (x.val n)
  rw [map_smul, Algebra.smul_def]
  rfl

end ScalarLimits

section ZeroForms

/-- Paper: ADII Proposition 7.2.2, p. 15. Degree-zero relative forms completed
for the joint filtration identify with the joint ring completion. -/
def jointZeroEquiv : ↥L ≃+ pdCompletion W :=
  (scalarLimitEquiv F e₀).toAddEquiv

/-- The equivalence respects the action of the completed polynomial ring. -/
theorem jointZeroEquiv_smul_limit (a : pdCompletion W) (x : L) :
    letI : Module (pdCompletion W) ↥L := System.instModuleLimitModule F Ω⁰
    jointZeroEquiv D d (a • x) = a * jointZeroEquiv D d x :=
  (scalarLimitEquiv F e₀).map_smul a x

/-- At each order this is exactly the usual trivialization of the zeroth
exterior power. -/
theorem jointZeroEquiv_val_iff (x : L) (n : ℕ) (ω : Ω⁰) :
    (jointZeroEquiv D d x).val n =
      Ideal.Quotient.mk (PDPoly.Mixed.jointLevel D d n) (e₀ ω) ↔
        x.val n = (K n).mkQ ω :=
  scalarLimitEquiv_val_iff F e₀ x n ω

/-- Send an uncompleted relative zero-form to its residue family. -/
def jointZeroOf : Ω⁰ →ₗ[B] ↥L where
  toFun ω := ⟨fun n ↦ (K n).mkQ ω, fun _ ↦ Submodule.factor_mk _ ω⟩
  map_add' ω η := Subtype.ext (funext fun n ↦ (K n).mkQ.map_add ω η)
  map_smul' f ω := Subtype.ext (funext fun n ↦ (K n).mkQ.map_smul f ω)

theorem jointZeroOf_val (ω : Ω⁰) (n : ℕ) :
    (jointZeroOf D d ω).val n = (K n).mkQ ω := by rfl

theorem jointZeroEquiv_of (ω : Ω⁰) :
    jointZeroEquiv D d (jointZeroOf D d ω) = toPDCompletion W (e₀ ω) :=
  Subtype.ext (funext fun n ↦ (jointZeroEquiv_val_iff D d _ n ω).mpr
    (jointZeroOf_val D d ω n))

/-- The original scalar action agrees with the action through the completed
coefficient inclusion. -/
theorem jointZeroEquiv_smul (a : D) (x : L) :
    jointZeroEquiv D d (a • x) =
      completedJointInclusion D d (toPDCompletion D a) * jointZeroEquiv D d x := by
  rw [completedJointInclusion_of, ← IsScalarTower.algebraMap_smul B a x]
  exact scalarLimitEquiv_smul F e₀ (algebraMap D B a) x

/-- Include a completed coefficient as a constant zero-form. -/
def jointZeroInclusion :
    letI := Module.compHom (pdCompletion D) (toPDCompletion D).toRingHom
    pdCompletion D →ₗ[D] ↥L :=
  letI := Module.compHom (pdCompletion D) (toPDCompletion D).toRingHom
  { toFun := fun a ↦ (jointZeroEquiv D d).symm ((completedJointInclusion D d).toRingHom a)
    map_add' := fun a b ↦ by rw [map_add, map_add]
    map_smul' := fun a b ↦ by
      apply (jointZeroEquiv D d).injective
      rw [RingHom.id_apply, jointZeroEquiv_smul, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply]
      exact (completedJointInclusion D d).toRingHom.map_mul (toPDCompletion D a) b }

/-- Read the completed coefficient of a zero-form. -/
def jointZeroConstant :
    letI := Module.compHom (pdCompletion D) (toPDCompletion D).toRingHom
    ↥L →ₗ[D] pdCompletion D :=
  letI := Module.compHom (pdCompletion D) (toPDCompletion D).toRingHom
  { toFun := fun x ↦ (completedJointConstant D d).toRingHom (jointZeroEquiv D d x)
    map_add' := fun x y ↦ by rw [map_add, map_add]
    map_smul' := fun a x ↦ by
      rw [jointZeroEquiv_smul, map_mul]
      exact congrArg (· * completedJointConstant D d (jointZeroEquiv D d x))
        (completedJointConstant_inclusion D d (toPDCompletion D a)) }

theorem jointZeroEquiv_inclusion (a : pdCompletion D) :
    jointZeroEquiv D d (jointZeroInclusion D d a) = completedJointInclusion D d a :=
  (jointZeroEquiv D d).apply_symm_apply _

theorem jointZeroConstant_apply (x : L) :
    jointZeroConstant D d x = completedJointConstant D d (jointZeroEquiv D d x) := by rfl

theorem jointZeroConstant_inclusion (a : pdCompletion D) :
    jointZeroConstant D d (jointZeroInclusion D d a) = a := by
  rw [jointZeroConstant_apply, jointZeroEquiv_inclusion, completedJointConstant_inclusion]

theorem jointZeroInclusion_of (a : D) :
    jointZeroInclusion D d (toPDCompletion D a) =
      jointZeroOf D d ((e₀).symm (algebraMap D B a)) := by
  apply (jointZeroEquiv D d).injective
  rw [jointZeroEquiv_inclusion, completedJointInclusion_of, jointZeroEquiv_of,
    LinearEquiv.apply_symm_apply]

theorem jointZeroConstant_of (ω : Ω⁰) :
    jointZeroConstant D d (jointZeroOf D d ω) =
      toPDCompletion D ((PDPoly.basis D d).repr (e₀ ω) 0) := by
  rw [jointZeroConstant_apply, jointZeroEquiv_of, completedJointConstant_of]

/-- A completed coefficient placed in degree zero is represented at order
`n` by the constant form on any representative at that order. -/
theorem jointZeroInclusion_val (x : pdCompletion D) (n : ℕ) (a : D)
    (ha : x.val n = Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) a) :
    (jointZeroInclusion D d x).val n = (K n).mkQ ((e₀).symm (algebraMap D B a)) := by
  rw [← jointZeroEquiv_val_iff, jointZeroEquiv_inclusion, LinearEquiv.apply_symm_apply]
  exact completedJointInclusion_val D d x n a ha

/-- The completed coefficient of a zero-form is computed without any loss of
precision. -/
theorem jointZeroConstant_val (x : L) (n : ℕ) (ω : Ω⁰) (hω : x.val n = (K n).mkQ ω) :
    (jointZeroConstant D d x).val n =
      Ideal.Quotient.mk ((pdSystem D.dividedPowers).level n) ((PDPoly.basis D d).repr (e₀ ω) 0) := by
  rw [jointZeroConstant_apply]
  exact completedJointConstant_val D d _ n _ ((jointZeroEquiv_val_iff D d x n ω).mpr hω)

end ZeroForms

section Projector

/-- Paper: ADII Proposition 7.2.2, p. 15. The degree-zero projector onto the
completed old envelope in the local relative column. -/
def jointZeroProjector : ↥L →ₗ[D] ↥L :=
  (jointZeroInclusion D d).comp (jointZeroConstant D d)

theorem jointZeroProjector_apply (x : L) :
    jointZeroProjector D d x = jointZeroInclusion D d (jointZeroConstant D d x) := by rfl

/-- Under the completed zeroth exterior power equivalence the projector is
evaluation followed by inclusion. -/
theorem jointZeroEquiv_projector (x : L) :
    jointZeroEquiv D d (jointZeroProjector D d x) =
      completedJointInclusion D d (completedJointConstant D d (jointZeroEquiv D d x)) := by
  rw [jointZeroProjector_apply, jointZeroEquiv_inclusion, jointZeroConstant_apply]

/-- The projector also commutes with multiplication by completed constants. -/
theorem jointZeroProjector_smul (a : pdCompletion D) (x : L) :
    letI : Module (pdCompletion W) ↥L := System.instModuleLimitModule F Ω⁰
    jointZeroProjector D d (completedJointInclusion D d a • x) =
      completedJointInclusion D d a • jointZeroProjector D d x := by
  apply (jointZeroEquiv D d).injective
  rw [jointZeroEquiv_smul_limit, jointZeroEquiv_projector, jointZeroEquiv_projector,
    jointZeroEquiv_smul_limit]
  have h (z : pdCompletion W) :
      completedJointConstant D d (completedJointInclusion D d a * z) =
        a * completedJointConstant D d z :=
    ((completedJointConstant D d).toRingHom.map_mul _ _).trans
      (congrArg (· * completedJointConstant D d z) (completedJointConstant_inclusion D d a))
  rw [h]
  exact (completedJointInclusion D d).toRingHom.map_mul _ _

/-- The degree-zero projection on polynomial inputs, expressed in the same
coordinates as `PDPoly.DeRham.homotopy_differential_zero`. -/
theorem jointZeroProjector_of (f : B) :
    jointZeroProjector D d (jointZeroOf D d ((e₀).symm f)) =
      jointZeroOf D d ((e₀).symm (algebraMap D B ((PDPoly.basis D d).repr f 0))) := by
  rw [jointZeroProjector_apply, jointZeroConstant_of, LinearEquiv.apply_symm_apply,
    jointZeroInclusion_of]

/-- Each residue of the projector is computed from a representative of
the same order. -/
theorem jointZeroProjector_val (x : L) (n : ℕ) (ω : Ω⁰) (hω : x.val n = (K n).mkQ ω) :
    (jointZeroProjector D d x).val n =
      (K n).mkQ ((e₀).symm (algebraMap D B ((PDPoly.basis D d).repr (e₀ ω) 0))) := by
  rw [jointZeroProjector_apply]
  exact jointZeroInclusion_val D d _ n _ (jointZeroConstant_val D d x n ω hω)

/-- Continuity in the joint filtration with the same input and output order. -/
theorem jointZeroProjector_preserves_order (n : ℕ) (x y : L) (h : x.val n = y.val n) :
    (jointZeroProjector D d x).val n = (jointZeroProjector D d y).val n := by
  obtain ⟨ω, hω⟩ := (K n).mkQ_surjective (y.val n)
  exact (jointZeroProjector_val D d x n ω (h.trans hω.symm)).trans
    (jointZeroProjector_val D d y n ω hω.symm).symm

theorem jointZeroProjector_inclusion (a : pdCompletion D) :
    jointZeroProjector D d (jointZeroInclusion D d a) = jointZeroInclusion D d a := by
  rw [jointZeroProjector_apply, jointZeroConstant_inclusion]

/-- Paper: ADII Proposition 7.2.2, p. 15. The local degree-zero projector
has image exactly the completed base included as constant forms. -/
theorem jointZeroProjector_isProj :
    letI := Module.compHom (pdCompletion D) (toPDCompletion D).toRingHom
    LinearMap.IsProj (jointZeroInclusion D d).range (jointZeroProjector D d) := by
  refine ⟨fun x ↦ ⟨jointZeroConstant D d x, (jointZeroProjector_apply D d x).symm⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact jointZeroProjector_inclusion D d a

theorem jointZeroProjector_idempotent : IsIdempotentElem (jointZeroProjector D d) :=
  (jointZeroProjector_isProj D d).isIdempotentElem

theorem jointZeroProjector_range :
    letI := Module.compHom (pdCompletion D) (toPDCompletion D).toRingHom
    (jointZeroProjector D d).range = (jointZeroInclusion D d).range :=
  (jointZeroProjector_isProj D d).range

/-- Fixed points are uniquely parametrized by completed coefficients. -/
theorem jointZeroProjector_eq_self_iff (x : L) :
    jointZeroProjector D d x = x ↔ ∃! a : pdCompletion D, jointZeroInclusion D d a = x := by
  constructor
  · intro h
    refine ⟨jointZeroConstant D d x, (jointZeroProjector_apply D d x).symm.trans h, ?_⟩
    intro a ha
    rw [← ha, jointZeroConstant_inclusion]
  · rintro ⟨a, rfl, _⟩
    exact jointZeroProjector_inclusion D d a

/-- A form belongs to the image exactly when each of its residues is a
constant. No compatibility of the chosen representatives is required. -/
theorem mem_jointZeroProjector_range_iff (x : L) :
    x ∈ (jointZeroProjector D d).range ↔
      ∀ n, ∃ a : D, x.val n = (K n).mkQ ((e₀).symm (algebraMap D B a)) := by
  rw [jointZeroProjector_range, (jointZeroProjector_isProj D d).mem_iff_map_id]
  constructor
  · intro h n
    obtain ⟨ω, hω⟩ := (K n).mkQ_surjective (x.val n)
    have hx := jointZeroProjector_val D d x n ω hω.symm
    rw [h] at hx
    exact ⟨_, hx⟩
  · intro h
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := h n
    let y := jointZeroInclusion D d (toPDCompletion D a)
    have hy : x.val n = y.val n := ha.trans (jointZeroInclusion_val D d _ n a rfl).symm
    rw [jointZeroProjector_preserves_order D d n x y hy, jointZeroProjector_inclusion]
    exact hy.symm

end Projector

end Masullo.ADII.Affine.ClassicalCech.Column
