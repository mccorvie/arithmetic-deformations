module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Polynomials
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.AdditiveBar.Exterior
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso

/-!
ADII v1, Theorem 10.5.1, p. 38 (`thm:hab-rat`, lines 3040–3051).
Complete, Theorem I.3.1.3.1, p. 77 (`1:thm:hab-rat`, lines 5732–5743).

Over a commutative ℚ-algebra, constants and linear functions include into
the normalized polynomial bar complex of the additive line by a homotopy
equivalence. The inverse reads the constant and linear coefficients.

The imported finite-rank calculation over a commutative ℚ-algebra is in
`Vector.exteriorEquiv`. Its cochains are normalized polynomial functions on
lists of increments. `Vector.poly_iff` identifies the polynomiality condition
with the existence of an ordinary multivariate polynomial in each arity.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.AdditiveBar

open CategoryTheory Limits MvPolynomial
open scoped ZeroObject

universe u
variable (R : Type u) [CommRing R] [Algebra ℚ R]

/-- Restrict the alternating coface sum to normalized cochains. -/
def step (n : ℕ) : normalized R n →ₗ[R] normalized R (n + 1) :=
  ((delta R n).comp (normalized R n).subtype).codRestrict _
    (fun p => delta_mem p.property)

theorem step_apply (n : ℕ) (p : normalized R n) :
    (step R n p).val = delta R n p.val := by
  simp only [step, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply]

theorem step_sq (n : ℕ) : (step R (n + 1)).comp (step R n) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [LinearMap.comp_apply, step_apply, step_apply, delta_delta p.property]
  rfl

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. The rank-one
normalized polynomial bar complex of the additive tangent group. -/
@[expose] def complex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (normalized R n))
    (fun n => ModuleCat.ofHom (step R n))
    (fun n => congrArg ModuleCat.ofHom (step_sq R n))

theorem complex_d (n : ℕ) :
    (complex R).d n (n + 1) = ModuleCat.ofHom (step R n) :=
  by simp only [complex, CochainComplex.of, CochainComplex.of_d]

/-- The module of scalars in each of degrees zero and one, zero thereafter. -/
@[expose] def classes : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R R
  | _ + 2 => 0

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The two surviving
modules with zero differential. -/
@[expose] def model : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (classes R) (fun _ => 0) (fun _ => CategoryTheory.Limits.zero_comp)

theorem model_d (n : ℕ) : (model R).d n (n + 1) = 0 :=
  by
    simp only [model, CochainComplex.of, CochainComplex.of_d]
    rfl

section

private def scalarIn : R →ₗ[R] normalized R 0 where
  toFun a := ⟨C a, mem_zero _⟩
  map_add' a b := Subtype.ext (map_add C a b)
  map_smul' a b := Subtype.ext (by simp [smul_eq_C_mul])

private def scalarOut : normalized R 0 →ₗ[R] R where
  toFun p := constantCoeff p.val
  map_add' p q := map_add constantCoeff p.val q.val
  map_smul' a p := constantCoeff_smul a p.val

private def linearIn : R →ₗ[R] normalized R 1 where
  toFun a := ⟨C a * X 0, linear_mem a⟩
  map_add' a b := Subtype.ext (by simp [add_mul])
  map_smul' a b := Subtype.ext (by simp [smul_eq_C_mul, mul_assoc])

private def linearOut : normalized R 1 →ₗ[R] R where
  toFun p := constantCoeff (firstCoeff 1 p.val)
  map_add' p q := by simp
  map_smul' a p := by simp [constantCoeff_smul]

private def includeAt : ∀ n, (model R).X n ⟶ (complex R).X n
  | 0 => ModuleCat.ofHom (scalarIn R)
  | 1 => ModuleCat.ofHom (linearIn R)
  | _ + 2 => 0

private def projectAt : ∀ n, (complex R).X n ⟶ (model R).X n
  | 0 => ModuleCat.ofHom (scalarOut R)
  | 1 => ModuleCat.ofHom (linearOut R)
  | _ + 2 => 0

private theorem step_zero : step R 0 = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [step_apply, delta_zero]
  rfl

private theorem complex_d_zero : (complex R).d 0 1 = 0 := by
  rw [complex_d, step_zero, ModuleCat.ofHom_zero]
  rfl

private theorem include_comm (n : ℕ) :
    includeAt R n ≫ (complex R).d n (n + 1) =
      (model R).d n (n + 1) ≫ includeAt R (n + 1) := by
  rw [model_d, zero_comp]
  match n with
  | 0 => rw [complex_d_zero, comp_zero]
  | 1 =>
    rw [complex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    change (step R 1 (linearIn R a)).val = 0
    rw [step_apply]
    exact delta_linear (R := R) a
  | n + 2 => rw [includeAt, zero_comp]

private theorem project_comm (n : ℕ) :
    projectAt R n ≫ (model R).d n (n + 1) =
      (complex R).d n (n + 1) ≫ projectAt R (n + 1) := by
  rw [model_d, comp_zero]
  cases n with
  | zero => rw [complex_d_zero, zero_comp]
  | succ n => rw [projectAt, comp_zero]

end

/-- Inclusion of the constant and linear representatives. -/
def inclusion : model R ⟶ complex R :=
  CochainComplex.ofHom (includeAt R) (fun n => (include_comm R n).symm)

/-- Take the constant coefficient in degree zero and the coefficient of
the increment in degree one. -/
def projection : complex R ⟶ model R :=
  CochainComplex.ofHom (projectAt R) (fun n => (project_comm R n).symm)

theorem inclusion_zero (a : R) :
    ((inclusion R).f 0 a : normalized R 0).val = C a := by rfl

theorem inclusion_one (a : R) :
    ((inclusion R).f 1 a : normalized R 1).val = C a * X 0 := by rfl

theorem projection_zero (p : normalized R 0) :
    ((projection R).f 0 p : R) = constantCoeff p.val := by rfl

theorem projection_one (p : normalized R 1) :
    ((projection R).f 1 p : R) = constantCoeff (firstCoeff 1 p.val) := by rfl

section

private theorem scalar_split : (scalarOut R).comp (scalarIn R) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  exact constantCoeff_C (Fin 0) a

private theorem linear_split : (linearOut R).comp (linearIn R) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  change constantCoeff (firstCoeff 1 (C a * X 0 : MvPolynomial (Fin 1) R)) = a
  rw [linear_coeff, constantCoeff_C]

end

theorem inclusion_projection : inclusion R ≫ projection R = 𝟙 (model R) := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  match n with
  | 0 => exact congrArg ModuleCat.ofHom (scalar_split R)
  | 1 => exact congrArg ModuleCat.ofHom (linear_split R)
  | _ + 2 =>
    change (_ : (0 : ModuleCat.{u} R) ⟶ 0) = _
    exact Subsingleton.elim _ _

section

private def primitive (n : ℕ) : normalized R (n + 2) →ₗ[R] normalized R (n + 1) :=
  (contract.comp (normalized R (n + 2)).subtype).codRestrict _ (fun p => contract_mem p.property)

private theorem primitive_apply (n : ℕ) (p : normalized R (n + 2)) :
    (primitive R n p).val = contract p.val := rfl

private theorem hom_zero :
    LinearMap.id = (scalarIn R).comp (scalarOut R) := by
  apply LinearMap.ext
  intro p
  exact Subtype.ext (scalar_eq p.val).symm

private theorem hom_one :
    LinearMap.id = (primitive R 0).comp (step R 1) + (linearIn R).comp (linearOut R) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [LinearMap.id_apply, LinearMap.add_apply, Submodule.coe_add, LinearMap.comp_apply,
    primitive_apply, step_apply]
  change p.val = _ + C (constantCoeff (firstCoeff 1 p.val)) * X 0
  rw [← linear_eq, scalar_eq]
  exact (contract_delta_one p.property).symm

private theorem hom_higher (n : ℕ) :
    LinearMap.id = (primitive R (n + 1)).comp (step R (n + 2)) +
      (step R (n + 1)).comp (primitive R n) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  simp only [LinearMap.id_apply, LinearMap.add_apply, Submodule.coe_add, LinearMap.comp_apply,
    primitive_apply, step_apply]
  exact (contraction p.property).symm

private def lower : ∀ n, (complex R).X (n + 1) ⟶ (complex R).X n
  | 0 => 0
  | n + 1 => ModuleCat.ofHom (primitive R n)

private theorem hom_succ (n : ℕ) :
    𝟙 ((complex R).X (n + 1)) =
      (complex R).d (n + 1) (n + 2) ≫ lower R (n + 1) +
      lower R n ≫ (complex R).d n (n + 1) +
      (projection R).f (n + 1) ≫ (inclusion R).f (n + 1) := by
  cases n with
  | zero =>
    rw [complex_d_zero, comp_zero, add_zero, complex_d]
    exact congrArg ModuleCat.ofHom (hom_one R)
  | succ n =>
    have h : (projection R).f (n + 2) = 0 := rfl
    rw [h, zero_comp, add_zero, complex_d, complex_d]
    exact congrArg ModuleCat.ofHom (hom_higher R n)

end

/-- The explicit deformation of the identity onto constants and linear functions. -/
def retract : Homotopy (𝟙 (complex R)) (projection R ≫ inclusion R) where
  hom i := match i with
    | 0 => fun _ => 0
    | n + 1 => Pi.single (M := fun j => (complex R).X (n + 1) ⟶ (complex R).X j) n (lower R n)
  zero i j hij := by
    cases i with
    | zero => rfl
    | succ n => exact Pi.single_eq_of_ne (fun h : j = n => hij (by subst j; rfl)) _
  comm i := by
    rw [HomologicalComplex.id_f, HomologicalComplex.comp_f, Homotopy.dNext_cochainComplex]
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, complex_d_zero, zero_comp, add_zero, zero_add]
      exact congrArg ModuleCat.ofHom (hom_zero R)
    | succ n =>
      simpa only [Homotopy.prevD_succ_cochainComplex, Pi.single_eq_same] using hom_succ R n

/-- Paper: Complete, Theorem I.3.1.3.1 (proof), p. 77. Constants and linear
functions give a homotopy equivalence with the normalized rank-one bar complex. -/
def equivalence : HomotopyEquiv (model R) (complex R) :=
  ⟨inclusion R, projection R, Homotopy.ofEq (inclusion_projection R), (retract R).symm⟩

/-- Paper: Complete Theorem I.3.1.3.1 (proof), p. 76. The cohomology is
the scalars in degree zero, the linear functions in degree one and zero
in all higher degrees. -/
theorem inclusion_quasiIso : QuasiIso (inclusion R) :=
  (equivalence R).quasiIso_hom

section

private theorem model_d_all (i j : ℕ) : (model R).d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    exact model_d R i
  · exact (model R).shape _ _ h

end

/-- The degreewise cohomology isomorphism induced by reading the coefficients. -/
def cohomologyIso (n : ℕ) : (complex R).homology n ≅ classes R n :=
  ((equivalence R).toHomologyIso n).symm ≪≫
    (ShortComplex.LeftHomologyData.ofZeros ((model R).sc n)
      (model_d_all R _ _) (model_d_all R _ _)).homologyIso

/-- In degree zero cohomology consists of the scalars. -/
def cohomologyZero : (complex R).homology 0 ≅ ModuleCat.of R R :=
  cohomologyIso R 0

/-- In degree one cohomology is freely generated by the increment. -/
def cohomologyOne : (complex R).homology 1 ≅ ModuleCat.of R R :=
  cohomologyIso R 1

/-- Cohomology vanishes in degrees two and above. -/
theorem cohomologyHigher (n : ℕ) : IsZero ((complex R).homology (n + 2)) :=
  (isZero_zero _).of_iso (cohomologyIso R (n + 2))

end Masullo.ADII.Hab.AdditiveBar
