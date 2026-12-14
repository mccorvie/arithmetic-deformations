module

public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialDerivation
public import Masullo.ArithmeticDeformations.II.Sec7f_PolynomialFrame
public import Masullo.ArithmeticDeformations.II.Sec7f_JointContraction
public import Masullo.ArithmeticDeformations.II.Sec7f_Connection

/-!
# The differential in the polynomial frame of the classical Čech column

ADII v1, Proposition 7.2.2, p. 15 (`prop:classfun`, TeX lines 898–916).
For a fixed coordinate wedge, differentiation acts on its coefficient and
inserts the resulting one-form on the left. We verify this in the relative PD
column on polynomial coefficients and pass to the joint factorial completion
by comparing residues. The polynomial frame then identifies the differential
of any connection with the prescribed coefficient derivative. Flatness follows
from the square of the relative differential.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Column

open Crystalline
open exteriorPower (ιMulti)
open scoped TensorProduct Pointwise

section

private theorem leftWedge_coordinates {R M I : Type} [CommRing R] [AddCommGroup M]
    [Module R M] (e : I → M) (i : I) {q : ℕ} (v : Fin q → I) :
    leftWedge q (e i) (ιMulti R q (fun j ↦ e (v j))) =
      ιMulti R (q + 1) (fun j ↦ e ((Fin.cons i v : Fin (q + 1) → I) j)) := by
  rw [leftWedge_ιMulti]
  exact congrArg (ιMulti R (q + 1)) (Fin.comp_cons e i v).symm

/-- The residue in a module limit depends only on the scalar precision
of the input to a linear map into that limit. -/
private theorem moduleLimit_linear {R M N : Type} [CommRing R] (G : System R)
    [AddCommGroup M] [Module G.limit M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[G.limit] G.moduleLimit N) (n : ℕ) (I : Ideal G.limit)
    (hI : ∀ t ∈ I, t.val n = 0) {x y : M} (h : x ≡ y [SMOD I • (⊤ : Submodule G.limit M)]) :
    (f x).val n = (f y).val n := by
  apply sub_eq_zero.mp
  change (f x - f y).val n = 0
  rw [← map_sub]
  refine Submodule.smul_induction_on (SModEq.sub_mem.mp h)
    (fun t ht z _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [map_smul, System.moduleLimit_smul_apply, hI t ht, zero_smul]
  · rw [map_add, Submodule.coe_add, Pi.add_apply, ha, hb, add_zero]

/-- Expand in a base-changed basis, with all scalars on the tensor's
first factor. This also works for maps that are only additive. -/
private theorem tensor_basis_sum {R S M I : Type} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Fintype I]
    (b : Module.Basis I R M) (z : S ⊗[R] M) :
    (∑ i, (b.baseChange S).repr z i ⊗ₜ[R] b i) = z := by
  simpa only [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one] using (b.baseChange S).sum_repr z

private theorem tensor_basis_ext {R S M I N : Type} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Fintype I] [AddCommGroup N]
    (b : Module.Basis I R M) (f g : S ⊗[R] M →+ N)
    (h : ∀ t i, f (t ⊗ₜ[R] b i) = g (t ⊗ₜ[R] b i)) (z : S ⊗[R] M) : f z = g z := by
  rw [← tensor_basis_sum b z, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h _ i

end

variable (D : DividedPowerRing.{0}) (d : ℕ)

local notation "B" => PDPoly D d
local notation "W" => DividedPowerRing.of B _ (PDPoly.Mixed.jointPowers D d)
local notation "T" => pdCompletion W
local notation "F" => pdSystem (R := B) (PDPoly.Mixed.jointPowers D d)
local notation:max "ΩB" q:arg => dividedPowerDifferentialForms (A := D) (PDPoly.gamma D d) q
local notation "drel" => dividedPowerDifferential (A := D) (PDPoly.gamma D d)
local notation:max "wedgeB" q:arg v:arg =>
  ιMulti B q (fun j ↦ drel (PDPoly.X D d (v j)))
local notation:max "toD" q:arg => AddEquiv.symm (RestrictScalars.addEquiv D B (ΩB q))
local notation:max "family" q:arg => RestrictScalars.addEquiv D B (System.moduleLimit F (ΩB q))

section Relative

/-- A polynomial coefficient times a fixed form represents its ordinary
product in each joint quotient. -/
private theorem pdFormsLimitEquiv_of (q : ℕ) (b : B) (ω : ΩB q) :
    (family q).symm (pdFormsLimitEquiv D d q (toPDCompletion W b ⊗ₜ[B] ω)) =
      toJointCompletion D d q (toD q (b • ω)) := by
  apply jointProjection_ext D d
  intro n
  rw [jointProjection_apply, AddEquiv.apply_symm_apply,
    pdFormsLimitEquiv_toPDCompletion_tmul_val, jointProjection_toJointCompletion,
    AddEquiv.apply_symm_apply]
  rfl

/-- The generator formula in the uncompleted relative PD complex. -/
private theorem differential_coordinates (q : ℕ) (b : B) (v : Fin q → Fin d) :
    (PDPoly.DeRham.complex D d).differential q (toD q (b • wedgeB q v)) =
      toD (q + 1) (leftWedge q (drel b) (wedgeB q v)) := by
  rw [leftWedge_coordinates drel b (fun j ↦ PDPoly.X D d (v j))]
  have h := (PDPoly.DeRham.complex D d).differential_generator q
    (Fin.cons b (fun j ↦ PDPoly.X D d (v j)))
  simp only [Fin.cons_zero, Fin.cons_succ] at h
  exact h

/-- On polynomial coefficients the completed derivation is the ordinary
relative differential tensored with one. -/
private theorem jointDifferential_polynomial (q : ℕ) (b : B) (v : Fin q → Fin d) :
    jointDifferential D d q
        ((family q).symm (pdFormsLimitEquiv D d q (toPDCompletion W b ⊗ₜ[B] wedgeB q v))) =
      (family (q + 1)).symm (pdFormsLimitEquiv D d (q + 1)
        (((leftWedge q).flip (wedgeB q v)).baseChange T
          (completedPolynomialDerivation D d (toPDCompletion W b)))) := by
  have h1 : toPDCompletion W (1 : B) = 1 := map_one (toPDCompletion W).toRingHom
  rw [pdFormsLimitEquiv_of, jointDifferential_toJointCompletion, differential_coordinates,
    completedPolynomialDerivation_of, LinearMap.baseChange_tmul, LinearMap.flip_apply,
    ← h1, pdFormsLimitEquiv_of, one_smul]

/-- A linear map into completed forms respects the original residue
filtration, since the scalar action on the limit is coordinatewise. -/
private theorem jointProjection_linear {M : Type} [AddCommGroup M] [Module T M]
    {q n : ℕ} (f : M →ₗ[T] (F).moduleLimit (ΩB q)) {x y : M}
    (h : x ≡ y [SMOD PDVertical.moduleLevel W M n]) :
    jointProjection D d q n ((family q).symm (f x)) =
      jointProjection D d q n ((family q).symm (f y)) := by
  simp only [jointProjection_apply, AddEquiv.apply_symm_apply]
  let : Module (F).limit M := ‹Module T M›
  exact moduleLimit_linear F f n (RingHom.ker (pdProjection W n))
    (fun t ht ↦ (pdProjection_apply W n t).symm.trans (RingHom.mem_ker.mp ht)) h

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Differentiate a coordinate
wedge with an arbitrary completed coefficient. At precision `n` a single
polynomial representative at precision `2 * (n + 1)` computes both sides. -/
theorem jointDifferential_pdFormsLimitEquiv (q : ℕ) (t : T) (v : Fin q → Fin d) :
    jointDifferential D d q
        ((family q).symm (pdFormsLimitEquiv D d q (t ⊗ₜ[B] wedgeB q v))) =
      (family (q + 1)).symm (pdFormsLimitEquiv D d (q + 1)
        (((leftWedge q).flip (wedgeB q v)).baseChange T
          (completedPolynomialDerivation D d t))) := by
  apply jointProjection_ext D d
  intro n
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (t.val (2 * (n + 1)))
  have ht : pdProjection W (n + 1) (toPDCompletion W b) = pdProjection W (n + 1) t := by
    rw [PDVertical.pdProjection_of, pdProjection_apply]
    have h := (F).compat t (show n + 1 ≤ 2 * (n + 1) by omega)
    rwa [← hb, Ideal.Quotient.factor_mk] at h
  have hw : jointProjection D d q (2 * (n + 1))
        ((family q).symm (pdFormsLimitEquiv D d q (t ⊗ₜ[B] wedgeB q v))) =
      jointProjection D d q (2 * (n + 1))
        ((family q).symm (pdFormsLimitEquiv D d q (toPDCompletion W b ⊗ₜ[B] wedgeB q v))) := by
    simp only [jointProjection_apply, AddEquiv.apply_symm_apply, pdFormsLimitEquiv_tmul_val]
    congr 1
    exact hb.symm
  rw [jointDifferential_congr D d q n _ _ hw, jointDifferential_polynomial]
  exact jointProjection_linear D d
    ((pdFormsLimitEquiv D d (q + 1)).toLinearMap.comp
      (((leftWedge q).flip (wedgeB q v)).baseChange T))
    (completedPolynomialDerivation_congr D d n ht)

end Relative

section Frame

local notation "P" => MvPolynomial (Fin d) ℤ
local notation:max "dX" i:arg => KaehlerDifferential.D ℤ P (MvPolynomial.X i)
local notation:max "wedgeP" q:arg v:arg => ιMulti P q (fun j ↦ dX (v j))

variable [Algebra (MvPolynomial (Fin d) ℤ)
  (pdCompletion (DividedPowerRing.of (PDPoly D d) _ (PDPoly.Mixed.jointPowers D d)))]

/-- Inserting a one-form on the left commutes with the frame comparison.
Each summand in the coordinate expansion prepends one index to the wedge. -/
private theorem polynomialFrame_leftWedge (q : ℕ) (v : Fin q → Fin d) (z : T ⊗[P] Ω[P⁄ℤ]) :
    polynomialFrame D d (q + 1)
        (TensorProduct.map LinearMap.id ((leftWedge q).flip (wedgeP q v)) z) =
      ((leftWedge q).flip (wedgeB q v)).baseChange T (polynomialOneFormEquiv D d z) := by
  rw [← tensor_basis_sum (KaehlerDifferential.mvPolynomialBasis ℤ (Fin d)) z,
    map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [KaehlerDifferential.mvPolynomialBasis_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.flip_apply, polynomialOneFormEquiv_tmul,
    LinearMap.baseChange_tmul, LinearMap.flip_apply,
    leftWedge_coordinates (fun j ↦ dX j) i v,
    leftWedge_coordinates (fun j ↦ drel (PDPoly.X D d j)) i v]
  exact polynomialFrame_tmul_ιMulti D d (q + 1) _ (Fin.cons i v)

variable (c : Connection (MvPolynomial (Fin d) ℤ)
  (pdCompletion (DividedPowerRing.of (PDPoly D d) _ (PDPoly.Mixed.jointPowers D d))))

/-- The connection differential on a coordinate wedge corresponds to
differentiating the coefficient in the completed relative column. -/
private theorem polynomialFrameLimit_d_coordinates
    (hc : ∀ x, polynomialOneFormEquiv D d (c.toLinearMap x) = completedPolynomialDerivation D d x)
    (q : ℕ) (t : T) (v : Fin q → Fin d) :
    (family (q + 1)).symm (polynomialFrameLimit D d (q + 1) (c.d q (t ⊗ₜ[P] wedgeP q v))) =
      jointDifferential D d q ((family q).symm (polynomialFrameLimit D d q
        (t ⊗ₜ[P] wedgeP q v))) := by
  have hw := polynomialFrame_leftWedge D d q v (c.toLinearMap t)
  rw [hc t] at hw
  have hd := c.d_tmul_ιMulti_D q t (fun j ↦ MvPolynomial.X (v j))
  have h := (congrArg (polynomialFrame D d (q + 1)) hd).trans hw
  refine (congrArg (fun z ↦ (family (q + 1)).symm (pdFormsLimitEquiv D d (q + 1) z)) h).trans ?_
  refine (jointDifferential_pdFormsLimitEquiv D d q t v).symm.trans ?_
  exact congrArg (fun z ↦ jointDifferential D d q ((family q).symm (pdFormsLimitEquiv D d q z)))
    (polynomialFrame_tmul_ιMulti D d q t v).symm

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The polynomial frame carries
the connection differential to the relative PD differential in every degree.
The condition on the coefficient derivative suffices for any action of the
distinguished polynomial ring on the completion. -/
theorem polynomialFrameLimit_d
    (hc : ∀ x, polynomialOneFormEquiv D d (c.toLinearMap x) = completedPolynomialDerivation D d x)
    (q : ℕ) (z : T ⊗[P] (⋀[P]^q Ω[P⁄ℤ])) :
    (family (q + 1)).symm (polynomialFrameLimit D d (q + 1) (c.d q z)) =
      jointDifferential D d q ((family q).symm (polynomialFrameLimit D d q z)) := by
  let e (k : ℕ) :=
    ((polynomialFrameLimit D d k).toAddEquiv.trans (family k).symm).toAddMonoidHom
  refine tensor_basis_ext ((KaehlerDifferential.mvPolynomialBasis ℤ (Fin d)).exteriorPower q)
    ((e (q + 1)).comp (c.d q).toAddMonoidHom)
    ((jointDifferential D d q).toAddMonoidHom.comp (e q)) ?_ z
  intro t s
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def,
    KaehlerDifferential.mvPolynomialBasis_apply]
  exact polynomialFrameLimit_d_coordinates D d c hc q t (Set.powersetCard.ofFinEmbEquiv.symm s)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. The prescribed coefficient
derivative forces flatness by comparison in degrees zero through two. -/
theorem isFlat_of_polynomialOneFormEquiv
    (hc : ∀ x, polynomialOneFormEquiv D d (c.toLinearMap x) = completedPolynomialDerivation D d x) :
    c.IsFlat := by
  apply c.isFlat_iff.mpr
  refine LinearMap.ext fun z ↦ ?_
  apply (polynomialFrameLimit D d 2).injective
  refine Eq.trans ?_ (map_zero (polynomialFrameLimit D d 2)).symm
  apply (family 2).symm.injective
  refine (polynomialFrameLimit_d D d c hc 1 (c.d 0 z)).trans ?_
  refine (congrArg (jointDifferential D d 1) (polynomialFrameLimit_d D d c hc 0 z)).trans ?_
  exact DFunLike.congr_fun (jointDifferential_squared D d 0)
    ((family 0).symm (polynomialFrameLimit D d 0 z))

end Frame

end Masullo.ADII.Affine.ClassicalCech.Column
