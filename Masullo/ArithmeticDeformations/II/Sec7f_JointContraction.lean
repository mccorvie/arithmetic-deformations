module

public import Masullo.GeneralBases.Sec4_Contraction

/-!
# Relative PD polynomial forms in the joint factorial completion

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
In the column calculation the variables are differences from the old copy.
The relative differential and homotopy are those for the augmentation powers
`PDPoly.gamma`. The completion, however, uses `PDPoly.Mixed.jointPowers` on the
sum of the extended coefficient ideal and the augmentation ideal.

We first pass from the variable estimates to estimates for this sum. We then
extend the operators by taking residues, keeping track of the input precision.
All continuity assertions use the kernels of the joint quotient projections.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Column

open Crystalline PDPoly
open scoped Pointwise

section

variable {R S M N : Type} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- Linearity over the base suffices to preserve multiples of an extended ideal. -/
private theorem map_coefficients (I : Ideal R)
    (f : RestrictScalars R S M →ₗ[R] RestrictScalars R S N)
    (x : M) (hx : x ∈ I.map (algebraMap R S) • (⊤ : Submodule S M)) :
    RestrictScalars.addEquiv R S N (f ((RestrictScalars.addEquiv R S M).symm x)) ∈
      I.map (algebraMap R S) • (⊤ : Submodule S N) := by
  let := Module.restrictScalars R S M
  let := Module.restrictScalars R S N
  let := IsScalarTower.restrictScalars R S M
  let := IsScalarTower.restrictScalars R S N
  rw [← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars,
    Submodule.restrictScalars_top] at hx ⊢
  exact Submodule.smul_top_le_comap_smul_top I f hx

end

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "B" => PDPoly D d
local notation:max "Ω" q:arg => dividedPowerDifferentialForms (A := D) (gamma D d) q
local notation:max "ΩD" q:arg => RestrictScalars D B (Ω q)
local notation:max "ofD" q:arg => RestrictScalars.addEquiv D B (Ω q)
local notation:max "toD" q:arg => AddEquiv.symm (ofD q)
local notation:max "level" q:arg n:arg => (Mixed.jointLevel D d n • (⊤ : Submodule B (Ω q)))
local notation:max "limitForms" q:arg =>
  System.moduleLimit (pdSystem (R := B) (Mixed.jointPowers D d)) (Ω q)
local notation:max "Ωhat" q:arg => RestrictScalars D B ↥(limitForms q)
local notation:max "family" q:arg => RestrictScalars.addEquiv D B ↥(limitForms q)

section Bounds

local notation:max "varLevel" q:arg n:arg =>
  (System.level (pdSystem (gamma D d)) n • (⊤ : Submodule B (Ω q)))

/-- Pass through the separated filtration, treating the coefficient summand by
`D`-linearity and the variable summand by the given estimate. -/
private theorem map_jointLevel {p q m n : ℕ} (hnm : n ≤ m) (f : ΩD p →ₗ[D] ΩD q)
    (hf : ∀ y : Ω p, y ∈ varLevel p m → ofD q (f (toD p y)) ∈ varLevel q n)
    (x : Ω p) (hx : x ∈ level p (2 * m)) :
    ofD q (f (toD p x)) ∈ level q n := by
  have hs : x ∈ Mixed.separateLevel D d m • (⊤ : Submodule B (Ω p)) :=
    Submodule.smul_mono (Mixed.jointLevel_double_le_separateLevel D d m) le_rfl hx
  apply Submodule.smul_mono (Mixed.separateLevel_le_jointLevel D d n) le_rfl
  rw [Mixed.separateLevel, Ideal.add_eq_sup, Submodule.sup_smul] at hs ⊢
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hs
  rw [map_add, map_add, map_add]
  refine Submodule.add_mem_sup ?_ (hf z hz)
  apply map_coefficients _ f y
  exact Submodule.smul_mono (Ideal.map_mono ((pdSystem D.dividedPowers).anti hnm)) le_rfl hy

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. An input at joint factorial
level `2 * (n + 1)` differentiates into joint level `n`. -/
theorem differential_mem_jointLevel (n q : ℕ) (x : Ω q) (hx : x ∈ level q (2 * (n + 1))) :
    ofD (q + 1) ((DeRham.complex D d).differential q (toD q x)) ∈ level (q + 1) n :=
  map_jointLevel D d (Nat.le_succ n) _ (DeRham.differential_mem_level D d n q) x hx

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The relative polynomial homotopy
sends joint factorial level `2 * n` into joint level `n`. -/
theorem homotopy_mem_jointLevel (n q : ℕ) (x : Ω (q + 1)) (hx : x ∈ level (q + 1) (2 * n)) :
    ofD q (DeRham.homotopy D d q (toD (q + 1) x)) ∈ level q n :=
  map_jointLevel D d le_rfl _ (DeRham.homotopy_mem_level D d n q) x hx

end Bounds

section Projections

/-- Residue of a completed relative form at joint factorial level `n`. -/
def jointProjection (q n : ℕ) : Ωhat q →+ (Ω q ⧸ level q n) where
  toFun x := (family q x).val n
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

theorem jointProjection_apply (q n : ℕ) (x : Ωhat q) :
    jointProjection D d q n x = (family q x).val n := by rfl

theorem jointProjection_smul (q n : ℕ) (r : D) (x : Ωhat q) :
    jointProjection D d q n (r • x) = algebraMap D B r • jointProjection D d q n x := by
  rw [jointProjection_apply, RestrictScalars.addEquiv_map_smul]
  rfl

/-- Joint residues separate completed relative forms. -/
theorem jointProjection_ext {q : ℕ} {x y : Ωhat q}
    (h : ∀ n, jointProjection D d q n x = jointProjection D d q n y) : x = y :=
  (family q).injective (Subtype.ext (funext h))

/-- A representative of a completed form at one precision serves at every lower precision. -/
theorem jointProjection_eq_of_le {q n m : ℕ} {x y : Ωhat q} (hnm : n ≤ m)
    (h : jointProjection D d q m x = jointProjection D d q m y) :
    jointProjection D d q n x = jointProjection D d q n y := by
  induction hnm with
  | refl => exact h
  | @step m _ ih =>
    apply ih
    rw [jointProjection_apply, jointProjection_apply, ← (family q x).property m,
      ← (family q y).property m]
    rw [jointProjection_apply, jointProjection_apply] at h
    rw [h]

/-- The polynomial form viewed as a compatible family of joint factorial residues. -/
def toJointCompletion (q : ℕ) : ΩD q →ₗ[D] Ωhat q where
  toFun x := (family q).symm ⟨fun n ↦ (level q n).mkQ (ofD q x),
    fun _ ↦ Submodule.factor_mk _ _⟩
  map_add' x y := by
    apply jointProjection_ext D d
    intro n
    simp only [map_add, jointProjection_apply, AddEquiv.apply_symm_apply]
  map_smul' r x := by
    apply jointProjection_ext D d
    intro n
    rw [RingHom.id_apply, jointProjection_smul]
    simp only [jointProjection_apply, AddEquiv.apply_symm_apply,
      RestrictScalars.addEquiv_map_smul, map_smul]

@[simp] theorem jointProjection_toJointCompletion (q n : ℕ) (x : ΩD q) :
    jointProjection D d q n (toJointCompletion D d q x) = (level q n).mkQ (ofD q x) := by
  rfl

/-- Polynomial forms are dense for the joint factorial filtration. -/
theorem exists_jointRepresentative (q n : ℕ) (x : Ωhat q) :
    ∃ y : ΩD q, jointProjection D d q n x =
      jointProjection D d q n (toJointCompletion D d q y) := by
  obtain ⟨y, hy⟩ := (level q n).mkQ_surjective (jointProjection D d q n x)
  exact ⟨toD q y, by rw [jointProjection_toJointCompletion, AddEquiv.apply_symm_apply, hy]⟩

end Projections

/-- Uniform continuity for the original joint projections. For additive maps
this is continuity at zero expressed on differences. -/
@[expose] def JointContinuous {p q : ℕ} (f : Ωhat p → Ωhat q) : Prop :=
  ∀ n, ∃ m, ∀ x y, jointProjection D d p m x = jointProjection D d p m y →
    jointProjection D d q n (f x) = jointProjection D d q n (f y)

section Continuity

variable {D d} {p q r : ℕ}

theorem JointContinuous.comp {g : Ωhat q → Ωhat r} {f : Ωhat p → Ωhat q}
    (hg : JointContinuous D d g) (hf : JointContinuous D d f) :
    JointContinuous D d (fun x ↦ g (f x)) := by
  intro n
  obtain ⟨m, hm⟩ := hg n
  obtain ⟨l, hl⟩ := hf m
  exact ⟨l, fun x y h ↦ hm _ _ (hl x y h)⟩

theorem JointContinuous.add {f g : Ωhat p → Ωhat q}
    (hf : JointContinuous D d f) (hg : JointContinuous D d g) :
    JointContinuous D d (fun x ↦ f x + g x) := by
  intro n
  obtain ⟨m, hm⟩ := hf n
  obtain ⟨l, hl⟩ := hg n
  refine ⟨max m l, fun x y h ↦ ?_⟩
  rw [map_add, map_add, hm _ _ (jointProjection_eq_of_le D d (le_max_left _ _) h),
    hl _ _ (jointProjection_eq_of_le D d (le_max_right _ _) h)]

/-- Two continuous maps agreeing on polynomial forms agree on their joint completion. -/
theorem JointContinuous.ext {f g : Ωhat p → Ωhat q}
    (hf : JointContinuous D d f) (hg : JointContinuous D d g)
    (h : ∀ x, f (toJointCompletion D d p x) = g (toJointCompletion D d p x)) :
    f = g := by
  funext x
  apply jointProjection_ext D d
  intro n
  obtain ⟨m, hm⟩ := hf n
  obtain ⟨l, hl⟩ := hg n
  obtain ⟨y, hy⟩ := exists_jointRepresentative D d p (max m l) x
  rw [hm _ _ (jointProjection_eq_of_le D d (le_max_left _ _) hy),
    hl _ _ (jointProjection_eq_of_le D d (le_max_right _ _) hy), h]

end Continuity

section Extension

variable {p q : ℕ} (u : ℕ → ℕ)

local notation:max "π" i:arg n:arg => jointProjection D d i n
local notation:max "ι" i:arg => toJointCompletion D d i

/-- Compute a residue of the image on any polynomial representative at the
prescribed input precision. Compatibility follows by lowering a representative. -/
private theorem exists_jointFamily (f : ΩD p →ₗ[D] ΩD q) (hu : Monotone u)
    (hf : ∀ n (x : Ω p), x ∈ level p (u n) → ofD q (f (toD p x)) ∈ level q n) :
    ∃ g : Ωhat p → Ωhat q, ∀ n x y, π p (u n) x = π p (u n) (ι p y) →
      π q n (g x) = π q n (ι q (f y)) := by
  choose a ha using fun (x : Ωhat p) n ↦ exists_jointRepresentative D d p (u n) x
  let v (x : Ωhat p) (n : ℕ) := π q n (ι q (f (a x n)))
  have hv (n : ℕ) (x : Ωhat p) (y : ΩD p) (hy : π p (u n) x = π p (u n) (ι p y)) :
      v x n = π q n (ι q (f y)) := by
    have he := (ha x n).symm.trans hy
    rw [jointProjection_toJointCompletion, jointProjection_toJointCompletion] at he
    dsimp only [v]
    rw [jointProjection_toJointCompletion, jointProjection_toJointCompletion]
    apply (Submodule.Quotient.eq (level q n)).mpr
    have h := hf n _ ((Submodule.Quotient.eq (level p (u n))).mp he)
    simpa only [map_sub, AddEquiv.symm_apply_apply] using h
  have hc (x : Ωhat p) : v x ∈ limitForms q := by
    intro n
    rw [hv n x _ (jointProjection_eq_of_le D d (hu (Nat.le_succ n)) (ha x (n + 1)))]
    exact (family q (ι q (f (a x (n + 1))))).property n
  exact ⟨fun x ↦ (family q).symm ⟨v x, hc x⟩, hv⟩

/-- Extend a bounded `D`-linear operator and retain its precision estimate. -/
private theorem exists_jointExtension (f : ΩD p →ₗ[D] ΩD q) (hu : Monotone u)
    (hf : ∀ n (x : Ω p), x ∈ level p (u n) → ofD q (f (toD p x)) ∈ level q n) :
    ∃ g : Ωhat p →ₗ[D] Ωhat q,
      (∀ n x y, π p (u n) x = π p (u n) y → π q n (g x) = π q n (g y)) ∧
      ∀ y, g (ι p y) = ι q (f y) := by
  obtain ⟨g, hg⟩ := exists_jointFamily D d u f hu hf
  have hadd (x y : Ωhat p) : g (x + y) = g x + g y := by
    apply jointProjection_ext D d
    intro n
    obtain ⟨a, ha⟩ := exists_jointRepresentative D d p (u n) x
    obtain ⟨b, hb⟩ := exists_jointRepresentative D d p (u n) y
    have h : π p (u n) (x + y) = π p (u n) (ι p (a + b)) := by
      rw [map_add, ha, hb, map_add (ι p), map_add]
    rw [hg n _ _ h, map_add f, map_add (ι q), map_add, map_add, hg n _ _ ha, hg n _ _ hb]
  have hsmul (r : D) (x : Ωhat p) : g (r • x) = r • g x := by
    apply jointProjection_ext D d
    intro n
    obtain ⟨a, ha⟩ := exists_jointRepresentative D d p (u n) x
    have h : π p (u n) (r • x) = π p (u n) (ι p (r • a)) := by
      rw [map_smul (ι p), jointProjection_smul, jointProjection_smul, ha]
    rw [hg n _ _ h, map_smul f, map_smul (ι q), jointProjection_smul, jointProjection_smul,
      hg n _ _ ha]
  refine ⟨⟨⟨g, hadd⟩, hsmul⟩, ?_, fun y ↦ jointProjection_ext D d fun n ↦ hg n _ y rfl⟩
  intro n x y h
  obtain ⟨a, ha⟩ := exists_jointRepresentative D d p (u n) y
  exact (hg n x a (h.trans ha)).trans (hg n y a ha).symm

end Extension

section Operators

local notation:max "diffExtension" q:arg =>
  exists_jointExtension D d (fun n ↦ 2 * (n + 1))
    (DividedPowerDeRhamComplex.differential (DeRham.complex D d) q)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 (Nat.succ_le_succ h))
    (fun n ↦ differential_mem_jointLevel D d n q)
local notation:max "homotopyExtension" q:arg =>
  exists_jointExtension D d (fun n ↦ 2 * n) (DeRham.homotopy D d q)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) (fun n ↦ homotopy_mem_jointLevel D d n q)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The relative de Rham differential
on compatible families for the joint factorial filtration. -/
def jointDifferential (q : ℕ) : Ωhat q →ₗ[D] Ωhat (q + 1) :=
  (diffExtension q).choose

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Relative integration in the
variable differences, extended to the joint factorial completion. -/
def jointHomotopy (q : ℕ) : Ωhat (q + 1) →ₗ[D] Ωhat q :=
  (homotopyExtension q).choose

theorem jointDifferential_congr (q n : ℕ) (x y : Ωhat q)
    (h : jointProjection D d q (2 * (n + 1)) x = jointProjection D d q (2 * (n + 1)) y) :
    jointProjection D d (q + 1) n (jointDifferential D d q x) =
      jointProjection D d (q + 1) n (jointDifferential D d q y) :=
  (diffExtension q).choose_spec.1 n x y h

theorem jointHomotopy_congr (q n : ℕ) (x y : Ωhat (q + 1))
    (h : jointProjection D d (q + 1) (2 * n) x = jointProjection D d (q + 1) (2 * n) y) :
    jointProjection D d q n (jointHomotopy D d q x) =
      jointProjection D d q n (jointHomotopy D d q y) :=
  (homotopyExtension q).choose_spec.1 n x y h

theorem jointDifferential_continuous (q : ℕ) : JointContinuous D d (jointDifferential D d q) :=
  fun n ↦ ⟨2 * (n + 1), jointDifferential_congr D d q n⟩

theorem jointHomotopy_continuous (q : ℕ) : JointContinuous D d (jointHomotopy D d q) :=
  fun n ↦ ⟨2 * n, jointHomotopy_congr D d q n⟩

/-- On polynomial forms the completed operator is the relative PD differential. -/
@[simp] theorem jointDifferential_toJointCompletion (q : ℕ) (x : ΩD q) :
    jointDifferential D d q (toJointCompletion D d q x) =
      toJointCompletion D d (q + 1) ((DeRham.complex D d).differential q x) :=
  (diffExtension q).choose_spec.2 x

/-- On polynomial forms the completed operator is the monomial homotopy. -/
@[simp] theorem jointHomotopy_toJointCompletion (q : ℕ) (x : ΩD (q + 1)) :
    jointHomotopy D d q (toJointCompletion D d (q + 1) x) =
      toJointCompletion D d q (DeRham.homotopy D d q x) :=
  (homotopyExtension q).choose_spec.2 x

end Operators

section Identities

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Consecutive relative
differentials compose to zero on the joint factorial completions. -/
theorem jointDifferential_squared (q : ℕ) :
    (jointDifferential D d (q + 1)).comp (jointDifferential D d q) = 0 := by
  have hc := (jointDifferential_continuous D d (q + 1)).comp
    (jointDifferential_continuous D d q)
  have hz : JointContinuous D d (fun _ : Ωhat q ↦ (0 : Ωhat (q + 2))) :=
    fun n ↦ ⟨n, fun _ _ _ ↦ rfl⟩
  refine LinearMap.ext fun x ↦ congrFun (hc.ext hz ?_) x
  intro y
  have h : (DeRham.complex D d).differential (q + 1)
      ((DeRham.complex D d).differential q y) = 0 :=
    DFunLike.congr_fun ((DeRham.complex D d).differential_squared q) y
  rw [jointDifferential_toJointCompletion, jointDifferential_toJointCompletion, h, map_zero]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. In every positive degree the
two composites of differentiation and integration sum to the identity on
the joint factorial completion of relative PD polynomial forms. -/
theorem joint_contraction (q : ℕ) (x : Ωhat (q + 1)) :
    jointDifferential D d q (jointHomotopy D d q x) +
      jointHomotopy D d (q + 1) (jointDifferential D d (q + 1) x) = x := by
  have hdh := (jointDifferential_continuous D d q).comp (jointHomotopy_continuous D d q)
  have hhd := (jointHomotopy_continuous D d (q + 1)).comp
    (jointDifferential_continuous D d (q + 1))
  have hi : JointContinuous D d (fun y : Ωhat (q + 1) ↦ y) := fun n ↦ ⟨n, fun _ _ h ↦ h⟩
  refine congrFun ((hdh.add hhd).ext hi ?_) x
  intro y
  rw [jointHomotopy_toJointCompletion, jointDifferential_toJointCompletion,
    jointDifferential_toJointCompletion, jointHomotopy_toJointCompletion, ← map_add,
    DeRham.differential_homotopy_add_homotopy_differential]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Integration gives an explicit
primitive of each positive-degree cycle in the completed relative column. -/
theorem joint_cycle_boundary (q : ℕ) (x : Ωhat (q + 1))
    (hx : jointDifferential D d (q + 1) x = 0) :
    jointDifferential D d q (jointHomotopy D d q x) = x := by
  simpa only [hx, map_zero, add_zero] using joint_contraction D d q x

/-- Exactness of the jointly completed relative column in positive degrees. -/
theorem joint_exact (q : ℕ) :
    LinearMap.range (jointDifferential D d q) =
      LinearMap.ker (jointDifferential D d (q + 1)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun (jointDifferential_squared D d q) y
  · intro x hx
    exact ⟨jointHomotopy D d q x, joint_cycle_boundary D d q x (LinearMap.mem_ker.mp hx)⟩

end Identities

section DegreeZero

local notation "e₀" => exteriorPower.zeroEquiv B (dividedPowerDifferentials (A := D) (gamma D d))

/-- In degree zero take the coefficient at exponent zero and include it as a
constant polynomial, using the canonical identification of the zeroth exterior power. -/
private def constantForm : ΩD 0 →ₗ[D] ΩD 0 :=
  let E : ΩD 0 ≃ₗ[D] B :=
    { toFun := fun x ↦ e₀ (ofD 0 x)
      invFun := fun x ↦ toD 0 ((e₀).symm x)
      left_inv := fun x ↦ by simp only [LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      right_inv := fun x ↦ by simp only [AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        rw [RestrictScalars.addEquiv_map_smul, map_smul, smul_eq_mul, ← Algebra.smul_def,
          RingHom.id_apply] }
  E.symm.toLinearMap.comp
    ((Algebra.linearMap D B).comp (((basis D d).coord 0).comp E.toLinearMap))

private theorem constantForm_apply (x : ΩD 0) :
    constantForm D d x =
      toD 0 ((e₀).symm (algebraMap D B ((basis D d).repr (e₀ (ofD 0 x)) 0))) := by
  rfl

/-- Positive variable levels have zero constant term. The extended coefficient
part of a separated level is preserved by linearity. -/
private theorem constantForm_mem_jointLevel (n : ℕ) (x : Ω 0) (hx : x ∈ level 0 (2 * n)) :
    ofD 0 (constantForm D d (toD 0 x)) ∈ level 0 n := by
  refine map_jointLevel D d le_rfl (constantForm D d) ?_ x hx
  intro y hy
  cases n with
  | zero =>
    have hz : (pdSystem (gamma D d)).level 0 = ⊤ := by
      change ((Nat.factorial 0 : ℕ) : B) • (gamma D d).pdFiltration 0 = _
      rw [Nat.factorial_zero, Nat.cast_one, one_smul, DividedPowers.pdFiltration_zero]
    rw [hz, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n =>
    have ho : (pdSystem (gamma D d)).level 1 = augIdeal D d := by
      change ((Nat.factorial 1 : ℕ) : B) • (gamma D d).pdFiltration 1 = _
      rw [Nat.factorial_one, Nat.cast_one, one_smul, DividedPowers.pdFiltration_one]
    have hm : e₀ y ∈ (pdSystem (gamma D d)).level (n + 1) • (⊤ : Ideal B) :=
      Submodule.smul_top_le_comap_smul_top _ (e₀).toLinearMap hy
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hm
    have h₀ : e₀ y ∈ augIdeal D d :=
      ((pdSystem (gamma D d)).anti (Nat.succ_pos n)).trans ho.le hm
    rw [constantForm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      (mem_augIdeal_iff D d _).mp h₀, map_zero, map_zero]
    exact Submodule.zero_mem _

local notation "constantExtension" =>
  exists_jointExtension D d (fun n ↦ 2 * n) (constantForm D d)
    (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) (constantForm_mem_jointLevel D d)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Evaluation at zero followed by
inclusion of constants, extended as an endomorphism of jointly completed zero-forms. -/
def jointConstantTerm : Ωhat 0 →ₗ[D] Ωhat 0 :=
  (constantExtension).choose

theorem jointConstantTerm_congr (n : ℕ) (x y : Ωhat 0)
    (h : jointProjection D d 0 (2 * n) x = jointProjection D d 0 (2 * n) y) :
    jointProjection D d 0 n (jointConstantTerm D d x) =
      jointProjection D d 0 n (jointConstantTerm D d y) :=
  (constantExtension).choose_spec.1 n x y h

theorem jointConstantTerm_continuous : JointContinuous D d (jointConstantTerm D d) :=
  fun n ↦ ⟨2 * n, jointConstantTerm_congr D d n⟩

/-- The projection on polynomial zero-forms reads the divided monomial coefficient
at exponent zero and includes it back into the polynomial ring. -/
@[simp] theorem jointConstantTerm_toJointCompletion (x : ΩD 0) :
    jointConstantTerm D d (toJointCompletion D d 0 x) =
      toJointCompletion D d 0
        (toD 0 ((e₀).symm (algebraMap D B ((basis D d).repr (e₀ (ofD 0 x)) 0)))) := by
  rw [← constantForm_apply]
  exact (constantExtension).choose_spec.2 x

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. In degree zero, integrating
the differential subtracts the constant term on the joint factorial completion. -/
theorem jointHomotopy_differential_zero (x : Ωhat 0) :
    jointHomotopy D d 0 (jointDifferential D d 0 x) = x - jointConstantTerm D d x := by
  have hhd := (jointHomotopy_continuous D d 0).comp (jointDifferential_continuous D d 0)
  have hi : JointContinuous D d (fun y : Ωhat 0 ↦ y) := fun n ↦ ⟨n, fun _ _ h ↦ h⟩
  apply eq_sub_iff_add_eq.mpr
  refine congrFun ((hhd.add (jointConstantTerm_continuous D d)).ext hi ?_) x
  intro y
  rw [jointDifferential_toJointCompletion, jointHomotopy_toJointCompletion,
    jointConstantTerm_toJointCompletion, ← map_add]
  apply congrArg (toJointCompletion D d 0)
  apply (ofD 0).injective
  apply (e₀).injective
  rw [map_add, map_add, AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have h := DeRham.homotopy_differential_zero D d (e₀ (ofD 0 y))
  simp only [LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply] at h
  exact eq_sub_iff_add_eq.mp h

/-- The completed constant term is a cycle, since the differential of any
zero-form is a positive-degree cycle and hence recovered by integration. -/
@[simp] theorem jointDifferential_constantTerm (x : Ωhat 0) :
    jointDifferential D d 0 (jointConstantTerm D d x) = 0 := by
  have h := joint_cycle_boundary D d 0 (jointDifferential D d 0 x)
    (DFunLike.congr_fun (jointDifferential_squared D d 0) x)
  rw [jointHomotopy_differential_zero, map_sub] at h
  exact sub_eq_self.mp h

/-- Degree-zero cycles form the image of the continuous projection to constants. -/
theorem joint_ker_zero :
    LinearMap.ker (jointDifferential D d 0) = LinearMap.range (jointConstantTerm D d) := by
  apply le_antisymm
  · intro x hx
    have h := jointHomotopy_differential_zero D d x
    rw [LinearMap.mem_ker.mp hx, map_zero] at h
    exact ⟨x, (sub_eq_zero.mp h.symm).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (jointDifferential_constantTerm D d x)

end DegreeZero

end Masullo.ADII.Affine.ClassicalCech.Column
