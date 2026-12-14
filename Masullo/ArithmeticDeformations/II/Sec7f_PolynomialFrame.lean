module

public import Masullo.ArithmeticDeformations.II.Sec7b_PDCompletion
public import Masullo.GeneralBases.Sec4_Contraction
public import Mathlib.RingTheory.Kaehler.Polynomial
import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialFrame_Imports

/-!
# Polynomial coordinates for the classical Čech column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
In the polynomial case, base change both frames of one-forms to the joint
factorial completion. The distinguished polynomial variables may map to the
difference variables plus old coefficients. The frame comparison only uses
the chosen bases, so it works for every algebra structure on the completion
over the ordinary polynomial ring.

The relative forms use the augmentation powers `PDPoly.gamma`. The completion
uses `PDPoly.Mixed.jointPowers`, including the coefficient ideal. The comparison
here is degreewise and does not assert compatibility with the differential.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Column

open Crystalline
open scoped TensorProduct Pointwise

section Exterior

variable {R S C M N : Type*} [CommRing R] [CommRing S] [CommRing C]
  [Algebra R C] [Algebra S C] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]

private def wedgeEquiv {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module C U] [Module C V] (e : U ≃ₗ[C] V) (q : ℕ) :
    (⋀[C]^q U) ≃ₗ[C] (⋀[C]^q V) :=
  LinearEquiv.ofLinearMap (exteriorPower.map q e.toLinearMap)
    (exteriorPower.map q e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

/-- Take exterior powers over the common coefficient ring after both base changes. -/
private def exteriorFrame (e : C ⊗[R] M ≃ₗ[C] C ⊗[S] N) (q : ℕ) :
    C ⊗[R] (⋀[R]^q M) ≃ₗ[C] C ⊗[S] (⋀[S]^q N) :=
  (exteriorPower.baseChangeEquiv R M C q).trans
    ((wedgeEquiv e q).trans (exteriorPower.baseChangeEquiv S N C q).symm)

private theorem exteriorFrame_tmul (e : C ⊗[R] M ≃ₗ[C] C ⊗[S] N)
    {q : ℕ} (t : C) (x : Fin q → M) (y : Fin q → N)
    (h : ∀ j, e (1 ⊗ₜ[R] x j) = 1 ⊗ₜ[S] y j) :
    exteriorFrame e q (t ⊗ₜ[R] exteriorPower.ιMulti R q x) =
      t ⊗ₜ[S] exteriorPower.ιMulti S q y := by
  rw [exteriorFrame, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq, exteriorPower.baseChangeEquiv_tmul_ιMulti,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul]
  change t • exteriorPower.map q e.toLinearMap _ = _
  rw [exteriorPower.map_apply_ιMulti]
  exact congrArg (fun v ↦ t • exteriorPower.ιMulti C q v) (funext h)

private theorem basisEquiv_tmul {ι : Type*} (b : Module.Basis ι R M)
    (c : Module.Basis ι S N) (t : C) (i : ι) :
    ((b.baseChange C).equiv (c.baseChange C) (Equiv.refl ι)) (t ⊗ₜ[R] b i) =
      t ⊗ₜ[S] c i := by
  have h := Module.Basis.equiv_apply (b.baseChange C) i (c.baseChange C) (Equiv.refl ι)
  simpa only [← map_smul, Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, Equiv.refl_apply] using congrArg (t • ·) h

end Exterior

section Completion

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
  (b : Module.Basis ι R M)

/-- At any level the same finite basis gives coordinates over the quotient ring. -/
private def residueCoordinates (I : Ideal R) :
    (M ⧸ I • (⊤ : Submodule R M)) ≃ₗ[R ⧸ I] (ι → R ⧸ I) :=
  ((TensorProduct.quotTensorEquivQuotSMul M I).symm.extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective).trans (b.baseChange (R ⧸ I)).equivFun

private theorem residueCoordinates_mk (I : Ideal R) (m : M) (i : ι) :
    residueCoordinates b I (Submodule.Quotient.mk m) i =
      Ideal.Quotient.mk I (b.repr m i) := by
  rw [residueCoordinates, LinearEquiv.trans_apply, LinearEquiv.extendScalarsOfSurjective_apply,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

private theorem residueCoordinates_factor {I J : Ideal R} (h : I ≤ J)
    (x : M ⧸ I • (⊤ : Submodule R M)) (i : ι) :
    residueCoordinates b J (Submodule.factor (Submodule.smul_mono h le_rfl) x) i =
      Ideal.Quotient.factor h (residueCoordinates b I x i) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueCoordinates_mk, Ideal.Quotient.factor_mk]
  exact residueCoordinates_mk b J m i

variable (G : System R)

/-- The compatibility equations in the module limit are precisely the scalar
compatibility equations in each basis coordinate. -/
private def limitCoordinates : G.moduleLimit M ≃ₗ[G.limit] (ι → G.limit) where
  toFun x i := ⟨fun n ↦ residueCoordinates b (G.level n) (x.val n) i, by
    rw [System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [System.step, ← residueCoordinates_factor, x.property n]⟩
  invFun y := ⟨fun n ↦ (residueCoordinates b (G.level n)).symm (fun i ↦ (y i).val n), by
    intro n
    apply (residueCoordinates b (G.level n)).injective
    funext i
    rw [residueCoordinates_factor, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact G.compat (y i) (Nat.le_succ n)⟩
  left_inv x := Subtype.ext (funext fun n ↦
    (residueCoordinates b (G.level n)).symm_apply_apply (x.val n))
  right_inv y := funext fun i ↦ Subtype.ext (funext fun n ↦ congrFun
    ((residueCoordinates b (G.level n)).apply_symm_apply (fun j ↦ (y j).val n)) i)
  map_add' x y := funext fun i ↦ Subtype.ext (funext fun n ↦ congrFun
    (map_add (residueCoordinates b (G.level n)) (x.val n) (y.val n)) i)
  map_smul' t x := funext fun i ↦ Subtype.ext (funext fun n ↦ congrFun
    (map_smul (residueCoordinates b (G.level n)) (t.val n) (x.val n)) i)

private local instance limitAlgebra : Algebra R G.limit := G.of.toAlgebra

/-- For finite free modules, base change to the ring limit computes the module
limit, for any decreasing system of ideals. -/
private def finiteFreeCompletion : G.limit ⊗[R] M ≃ₗ[G.limit] G.moduleLimit M :=
  (b.baseChange G.limit).equivFun.trans (limitCoordinates b G).symm

private theorem finiteFreeCompletion_tmul (t : G.limit) (m : M) (n : ℕ) :
    (finiteFreeCompletion b G (t ⊗ₜ[R] m)).val n = t.val n • Submodule.Quotient.mk m := by
  change (residueCoordinates b (G.level n)).symm
      (fun i ↦ ((b.baseChange G.limit).equivFun (t ⊗ₜ[R] m) i).val n) = _
  rw [LinearEquiv.symm_apply_eq, map_smul]
  funext i
  rw [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, Pi.smul_apply,
    residueCoordinates_mk, Algebra.smul_def, smul_eq_mul, mul_comm]
  rfl

end Completion

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "P" => MvPolynomial (Fin d) ℤ
local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (PDPoly.Mixed.jointPowers D d)
local notation "T" => pdCompletion W
local notation "F" => pdSystem (R := B) (PDPoly.Mixed.jointPowers D d)
local notation "Ω¹" => dividedPowerDifferentials (A := D) (PDPoly.gamma D d)
local notation:max "ΩB" q:arg => dividedPowerDifferentialForms (A := D) (PDPoly.gamma D d) q

local notation:max "dX" i:arg => KaehlerDifferential.D ℤ P (MvPolynomial.X i)
local notation:max "dV" i:arg =>
  dividedPowerDifferential (A := D) (PDPoly.gamma D d) (PDPoly.X D d i)

/-- Use the canonical map from the joint PD polynomial ring to its completion. -/
scoped instance polynomialCompletionAlgebra : Algebra B T :=
  (toPDCompletion W).toRingHom.toAlgebra

/-- The coordinatewise action of the joint completion on compatible module residues. -/
scoped instance polynomialCompletionModule (M : Type) [AddCommGroup M] [Module B M] :
    Module T ((F).moduleLimit M) :=
  (F).instModuleLimitModule M

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Tensoring relative PD one-forms
with the joint completion gives their module completion. -/
def pdOneFormLimitEquiv : T ⊗[B] Ω¹ ≃ₗ[T] (F).moduleLimit Ω¹ :=
  finiteFreeCompletion (PDPoly.DeRham.exists_coordinateBasis D d).choose F

/-- At each level, multiply the class of the one-form by the scalar residue. -/
theorem pdOneFormLimitEquiv_tmul_val (t : T) (ω : Ω¹) (n : ℕ) :
    (pdOneFormLimitEquiv D d (t ⊗ₜ[B] ω)).val n = t.val n • Submodule.Quotient.mk ω :=
  finiteFreeCompletion_tmul (PDPoly.DeRham.exists_coordinateBasis D d).choose F t ω n

/-- The image of a polynomial multiple of a one-form has the expected residues. -/
theorem pdOneFormLimitEquiv_toPDCompletion_tmul_val (b : B) (ω : Ω¹) (n : ℕ) :
    (pdOneFormLimitEquiv D d (toPDCompletion W b ⊗ₜ[B] ω)).val n =
      Submodule.Quotient.mk (b • ω) := by
  rw [pdOneFormLimitEquiv_tmul_val]
  exact Module.Quotient.mk_smul_mk Ω¹ ((F).level n) b ω

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The relative PD forms are
finite free in every degree, so they can be tensored before or after the
factorial completion for the joint PD ideal. -/
def pdFormsLimitEquiv (q : ℕ) : T ⊗[B] (ΩB q) ≃ₗ[T] (F).moduleLimit (ΩB q) :=
  finiteFreeCompletion (PDPoly.DeRham.wedgeBasis D d q) F

/-- At each level, multiply the class of the form by the scalar residue. -/
theorem pdFormsLimitEquiv_tmul_val (q : ℕ) (t : T) (ω : ΩB q) (n : ℕ) :
    (pdFormsLimitEquiv D d q (t ⊗ₜ[B] ω)).val n = t.val n • Submodule.Quotient.mk ω :=
  finiteFreeCompletion_tmul (PDPoly.DeRham.wedgeBasis D d q) F t ω n

/-- Polynomial coefficients give the canonical compatible family of residues. -/
theorem pdFormsLimitEquiv_toPDCompletion_tmul_val (q : ℕ) (b : B) (ω : ΩB q) (n : ℕ) :
    (pdFormsLimitEquiv D d q (toPDCompletion W b ⊗ₜ[B] ω)).val n =
      Submodule.Quotient.mk (b • ω) := by
  rw [pdFormsLimitEquiv_tmul_val]
  exact Module.Quotient.mk_smul_mk (ΩB q) ((F).level n) b ω

section Frame

variable [Algebra (MvPolynomial (Fin d) ℤ)
  (pdCompletion (DividedPowerRing.of (PDPoly D d) _ (PDPoly.Mixed.jointPowers D d)))]

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Match the ordinary coordinate
differentials with the relative PD variable differentials after base change. -/
def polynomialOneFormEquiv : T ⊗[P] Ω[P⁄ℤ] ≃ₗ[T] T ⊗[B] Ω¹ :=
  ((KaehlerDifferential.mvPolynomialBasis ℤ (Fin d)).baseChange T).equiv
    ((PDPoly.DeRham.exists_coordinateBasis D d).choose.baseChange T) (Equiv.refl _)

/-- The identification carries each `dXᵢ` with coefficient `t` to `t dvᵢ`. -/
theorem polynomialOneFormEquiv_tmul (t : T) (i : Fin d) :
    polynomialOneFormEquiv D d (t ⊗ₜ[P] dX i) = t ⊗ₜ[B] dV i := by
  simpa only [polynomialOneFormEquiv, KaehlerDifferential.mvPolynomialBasis_apply,
    (PDPoly.DeRham.exists_coordinateBasis D d).choose_spec] using
    basisEquiv_tmul (KaehlerDifferential.mvPolynomialBasis ℤ (Fin d))
      (PDPoly.DeRham.exists_coordinateBasis D d).choose t i

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. In each exterior degree, identify
forms in the distinguished polynomial copy with relative PD forms in the differences. -/
def polynomialFrame (q : ℕ) : T ⊗[P] (⋀[P]^q Ω[P⁄ℤ]) ≃ₗ[T] T ⊗[B] (ΩB q) :=
  exteriorFrame (polynomialOneFormEquiv D d) q

/-- The coordinate formula holds for an arbitrary ordered list of variables,
including the empty list and lists with repetitions. -/
theorem polynomialFrame_tmul_ιMulti (q : ℕ) (t : T) (v : Fin q → Fin d) :
    polynomialFrame D d q (t ⊗ₜ[P] exteriorPower.ιMulti P q (fun j ↦ dX (v j))) =
      t ⊗ₜ[B] exteriorPower.ιMulti B q (fun j ↦ dV (v j)) :=
  exteriorFrame_tmul (polynomialOneFormEquiv D d) t _ _
    (fun j ↦ polynomialOneFormEquiv_tmul D d 1 (v j))

/-- In particular the increasing exterior bases correspond with the same index. -/
theorem polynomialFrame_tmul_wedgeBasis (q : ℕ) (t : T) (s : Set.powersetCard (Fin d) q) :
    polynomialFrame D d q
      (t ⊗ₜ[P] (KaehlerDifferential.mvPolynomialBasis ℤ (Fin d)).exteriorPower q s) =
        t ⊗ₜ[B] PDPoly.DeRham.wedgeBasis D d q s := by
  simp only [PDPoly.DeRham.wedgeBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    Function.comp_def, KaehlerDifferential.mvPolynomialBasis_apply,
    (PDPoly.DeRham.exists_coordinateBasis D d).choose_spec]
  exact polynomialFrame_tmul_ιMulti D d q t (Set.powersetCard.ofFinEmbEquiv.symm s)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Identify the polynomial column in
degree `q` directly with the joint module limit of relative PD forms. -/
@[expose] def polynomialFrameLimit (q : ℕ) : T ⊗[P] (⋀[P]^q Ω[P⁄ℤ]) ≃ₗ[T] (F).moduleLimit (ΩB q) :=
  (polynomialFrame D d q).trans (pdFormsLimitEquiv D d q)

/-- The scalar and the wedge of PD differentials are reduced at the same level. -/
theorem polynomialFrameLimit_tmul_ιMulti_val (q : ℕ) (t : T) (v : Fin q → Fin d) (n : ℕ) :
    (polynomialFrameLimit D d q
      (t ⊗ₜ[P] exteriorPower.ιMulti P q (fun j ↦ dX (v j)))).val n =
        t.val n • Submodule.Quotient.mk (exteriorPower.ιMulti B q (fun j ↦ dV (v j))) := by
  rw [polynomialFrameLimit, LinearEquiv.trans_apply, polynomialFrame_tmul_ιMulti,
    pdFormsLimitEquiv_tmul_val]

/-- The divided monomials used in the PD contraction give precisely the
residues of `PDPoly.DeRham.monomialForm` in the joint filtration. -/
theorem polynomialFrameLimit_monomialForm_val (q : ℕ) (a : Fin d →₀ ℕ)
    (v : Fin q → Fin d) (n : ℕ) :
    (polynomialFrameLimit D d q (toPDCompletion W (PDPoly.basis D d a) ⊗ₜ[P]
      exteriorPower.ιMulti P q (fun j ↦ dX (v j)))).val n =
        Submodule.Quotient.mk (PDPoly.DeRham.monomialForm D d a v) := by
  rw [polynomialFrameLimit, LinearEquiv.trans_apply, polynomialFrame_tmul_ιMulti,
    pdFormsLimitEquiv_toPDCompletion_tmul_val]
  rfl

end Frame

end Masullo.ADII.Affine.ClassicalCech.Column
