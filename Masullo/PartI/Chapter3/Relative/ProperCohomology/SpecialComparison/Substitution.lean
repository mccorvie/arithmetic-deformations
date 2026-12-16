module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Connection
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

/-! The exterior algebra calculation of ADII §7, Sec7f_RelativeForms,
Sec7f_FormSubstitution and Sec7f_SubstitutionChain, with independently
varying differential bases. The polynomial side uses absolute differentials
and the smooth side uses relative differentials. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Connection

section Wedges
open scoped TensorProduct
open KaehlerDifferential
open exteriorPower (ιMulti)
open Crystalline (leftWedge)

variable {L A C : Type} [CommRing L] [CommRing A] [Algebra L A] [CommRing C] [Algebra A C]

local notation "V" q:arg => (C ⊗[A] (⋀[A]^q Ω[A⁄L]))

variable (L A C) in
/-- Paper: ADII Proposition 7.2.2, p. 15. Identify the degree-`q` column term
with the exterior power over `C` of the extended module of one-forms. -/
@[expose] def formsBaseChange (q : ℕ) : V q ≃ₗ[C] ⋀[C]^q (C ⊗[A] Ω[A⁄L]) :=
  exteriorPower.baseChangeEquiv A Ω[A⁄L] C q

/-- Each factor in a decomposable form acquires coefficient one. -/
@[simp] theorem formsBaseChange_tmul_ιMulti (q : ℕ) (r : C) (η : Fin q → Ω[A⁄L]) :
    formsBaseChange L A C q (r ⊗ₜ[A] ιMulti A q η) =
      r • ιMulti C q (fun i => 1 ⊗ₜ[A] η i) :=
  exteriorPower.baseChangeEquiv_tmul_ιMulti r η

/-- The inverse collects all coefficients into a single product in `C`. -/
@[simp] theorem formsBaseChange_symm_ιMulti_tmul (q : ℕ) (r : Fin q → C) (η : Fin q → Ω[A⁄L]) :
    (formsBaseChange L A C q).symm (ιMulti C q fun i => r i ⊗ₜ[A] η i) =
      (∏ i, r i) ⊗ₜ[A] ιMulti A q η :=
  exteriorPower.baseChangeEquiv_symm_ιMulti_tmul r η

/-- Left multiplication by a relative one-form. For fixed `ω`, first extend
`η ↦ η ∧ ω` to `C`, then extend in `ω` and restore the argument order. -/
def relativeLeftWedge (q : ℕ) :
    C ⊗[A] Ω[A⁄L] →ₗ[C] V q →ₗ[C] V (q+1) :=
  (((LinearMap.baseChangeHom A C _ _).comp (leftWedge q).flip).liftBaseChange C).flip

/-- With a simple tensor on the right, apply the base change of right
multiplication by its form factor to the relative one-form. -/
theorem relativeLeftWedge_tmul (q : ℕ) (ξ : C ⊗[A] Ω[A⁄L]) (s : C) (ω : ⋀[A]^q Ω[A⁄L]) :
    relativeLeftWedge q ξ (s ⊗ₜ[A] ω) = s • ((leftWedge q).flip ω).baseChange C ξ := by
  rfl

/-- On simple tensors the coefficients multiply and the one-form goes first. -/
@[simp] theorem relativeLeftWedge_tmul_tmul (q : ℕ) (r s : C) (η : Ω[A⁄L]) (ω : ⋀[A]^q Ω[A⁄L]) :
    relativeLeftWedge q (r ⊗ₜ[A] η) (s ⊗ₜ[A] ω) = (r * s) ⊗ₜ[A] leftWedge q η ω := by
  rw [relativeLeftWedge_tmul, LinearMap.baseChange_tmul, LinearMap.flip_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_comm]

/-- Under exterior base change, the relative wedge is ordinary left exterior
multiplication over `C`. -/
theorem formsBaseChange_relativeLeftWedge (q : ℕ) (ξ : C ⊗[A] Ω[A⁄L]) (z : V q) :
    formsBaseChange L A C (q+1) (relativeLeftWedge q ξ z) =
      leftWedge q ξ (formsBaseChange L A C q z) := by
  suffices h : (relativeLeftWedge q).compr₂ (formsBaseChange L A C (q+1)).toLinearMap =
      (leftWedge q).compl₂ (formsBaseChange L A C q).toLinearMap from
    LinearMap.congr_fun₂ h ξ z
  -- In each variable it suffices to evaluate on tensors with coefficient one.
  apply (LinearMap.liftBaseChangeEquiv C).symm.injective
  refine LinearMap.ext fun η => ?_
  apply (LinearMap.liftBaseChangeEquiv C).symm.injective
  refine LinearMap.ext_on (exteriorPower.ιMulti_span A q Ω[A⁄L]) ?_
  rintro _ ⟨v, rfl⟩
  simp only [LinearMap.liftBaseChangeEquiv_symm_apply, LinearMap.compr₂_apply,
    LinearMap.compl₂_apply, LinearEquiv.coe_toLinearMap, relativeLeftWedge_tmul_tmul,
    Crystalline.leftWedge_ιMulti, formsBaseChange_tmul_ιMulti, one_smul, mul_one]
  apply congrArg (ιMulti C (q+1))
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

/-- Express the coefficient term of the column differential as a relative wedge. -/
theorem d_tmul_relative (c : Connection L A C) (q : ℕ) (s : C) (ω : ⋀[A]^q Ω[A⁄L]) :
    c.d q (s ⊗ₜ[A] ω) = relativeLeftWedge q (c.toLinearMap s) (1 ⊗ₜ[A] ω) +
      s ⊗ₜ[A] deRhamDifferential (A := L) q ω := by
  rw [d_tmul, relativeLeftWedge_tmul, one_smul]
  rfl

/-- Paper: ADII Proposition 7.2.2, p. 15. If the partial derivative satisfies Leibniz
on the coefficient ring, the differential in every degree satisfies the product
rule for scalars from that ring. -/
theorem d_smul_coeff (c : Connection L A C)
    (h : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r)
    (q : ℕ) (r : C) (z : V q) :
    c.d q (r • z) = r • c.d q z + relativeLeftWedge q (c.toLinearMap r) z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    rw [smul_add, map_add, hu, hv, map_add, map_add, smul_add, add_add_add_comm]
  | tmul s ω =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, d_tmul_relative, h, d_tmul_relative]
    simp only [relativeLeftWedge_tmul, one_smul]
    rw [map_add, map_smul, map_smul, smul_add, TensorProduct.smul_tmul', smul_eq_mul,
      add_right_comm]

/-- Paper: ADII Proposition 7.2.2, p. 15. For a flat connection whose coefficient
derivative satisfies Leibniz, left multiplication by an exact relative one-form
anticommutes with the column differential. Apply the product rule twice to
`d²(r • z) = 0`. -/
theorem d_relativeLeftWedge_exact (c : Connection L A C)
    (h : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r)
    (hc : c.IsFlat) (q : ℕ) (r : C) (z : V q) :
    c.d (q+1) (relativeLeftWedge q (c.toLinearMap r) z) =
      -relativeLeftWedge (q+1) (c.toLinearMap r) (c.d q z) := by
  have hdd (x : V q) : c.d (q+1) (c.d q x) = 0 := LinearMap.congr_fun (c.d_comp_d hc q) x
  have hz := hdd (r • z)
  rw [c.d_smul_coeff h, map_add, c.d_smul_coeff h, hdd, smul_zero, zero_add] at hz
  exact eq_neg_of_add_eq_zero_right hz

end Wedges

section Substitution
open scoped TensorProduct
open KaehlerDifferential
open exteriorPower (baseChangeEquiv ιMulti oneEquiv unitDegZero)
open ExteriorAlgebra (powMapₛₗ powMapₛₗ_ιMulti powMapₛₗ_eq_comp powMapₛₗ_eq_self)


variable {L N : Type} [CommRing L] [CommRing N]
variable {A C B E : Type} [CommRing A] [CommRing C] [CommRing B] [CommRing E]
  [Algebra L A] [Algebra N B] [Algebra A C] [Algebra B E] {f : C →+* E}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Extend a semilinear substitution
of one-forms to the degree-`q` term of the column over the coefficient ring. -/
def formSubstitution (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]) (q : ℕ) :
    C ⊗[A] (⋀[A]^q Ω[A⁄L]) →ₛₗ[f] E ⊗[B] (⋀[B]^q Ω[B⁄N]) :=
  (baseChangeEquiv B Ω[B⁄N] E q).symm.toLinearMap ∘ₛₗ
    powMapₛₗ q f u ∘ₛₗ (baseChangeEquiv A Ω[A⁄L] C q).toLinearMap

section Coordinates

variable (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N])

/-- In exterior coordinates the substitution is the exterior power of `u`. -/
theorem baseChangeEquiv_formSubstitution (q : ℕ) (z : C ⊗[A] (⋀[A]^q Ω[A⁄L])) :
    baseChangeEquiv B Ω[B⁄N] E q (formSubstitution u q z) =
      powMapₛₗ q f u (baseChangeEquiv A Ω[A⁄L] C q z) :=
  (baseChangeEquiv B Ω[B⁄N] E q).apply_symm_apply _

/-- On a pure wedge of arbitrary coefficient-valued one-forms, substitute
in each slot independently. Both sides are in the original tensor products. -/
theorem formSubstitution_symm_ιMulti (q : ℕ) (η : Fin q → C ⊗[A] Ω[A⁄L]) :
    formSubstitution u q ((baseChangeEquiv A Ω[A⁄L] C q).symm (ιMulti C q η)) =
      (baseChangeEquiv B Ω[B⁄N] E q).symm (ιMulti E q fun i => u (η i)) := by
  apply (baseChangeEquiv B Ω[B⁄N] E q).injective
  rw [baseChangeEquiv_formSubstitution, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, powMapₛₗ_ιMulti]

/-- The coordinate formula on spanning tensors. Only the leading coefficient
is acted on by `f`, and each ordinary form enters `u` with coefficient one. -/
theorem baseChangeEquiv_formSubstitution_tmul_ιMulti (q : ℕ) (c : C) (η : Fin q → Ω[A⁄L]) :
    baseChangeEquiv B Ω[B⁄N] E q (formSubstitution u q (c ⊗ₜ[A] ιMulti A q η)) =
      f c • ιMulti E q (fun i => u (1 ⊗ₜ[A] η i)) := by
  rw [baseChangeEquiv_formSubstitution, exteriorPower.baseChangeEquiv_tmul_ιMulti,
    map_smulₛₗ, powMapₛₗ_ιMulti]

/-- The spanning tensor formula with the output in the target column. -/
theorem formSubstitution_tmul_ιMulti (q : ℕ) (c : C) (η : Fin q → Ω[A⁄L]) :
    formSubstitution u q (c ⊗ₜ[A] ιMulti A q η) =
      f c • (baseChangeEquiv B Ω[B⁄N] E q).symm (ιMulti E q fun i => u (1 ⊗ₜ[A] η i)) := by
  apply (baseChangeEquiv B Ω[B⁄N] E q).injective
  rw [baseChangeEquiv_formSubstitution_tmul_ιMulti, map_smul, LinearEquiv.apply_symm_apply]

/-- In degree zero the empty wedge is preserved and coefficients map by `f`. -/
@[simp] theorem formSubstitution_tmul_unitDegZero (c : C) :
    formSubstitution u 0 (c ⊗ₜ[A] unitDegZero A Ω[A⁄L]) =
      f c ⊗ₜ[B] unitDegZero B Ω[B⁄N] := by
  apply (baseChangeEquiv B Ω[B⁄N] E 0).injective
  rw [unitDegZero, unitDegZero, baseChangeEquiv_formSubstitution_tmul_ιMulti,
    exteriorPower.baseChangeEquiv_tmul_ιMulti]
  exact congrArg (fun v => f c • ιMulti E 0 v) (Subsingleton.elim _ _)

end Coordinates

section DegreeOne

private theorem baseChangeEquiv_one (z : C ⊗[A] Ω[A⁄L]) :
    baseChangeEquiv A Ω[A⁄L] C 1
        (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄L]).symm.toLinearMap z) =
      (oneEquiv C (C ⊗[A] Ω[A⁄L])).symm z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul c η =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower.oneEquiv_symm_apply, exteriorPower.baseChangeEquiv_tmul_ιMulti,
      ← exteriorPower.oneEquiv_symm_apply, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]

/-- In degree one the substitution recovers `u` under the identifications
used for `Connection.d_zero_tmul`. -/
theorem formSubstitution_one (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]) (z : C ⊗[A] Ω[A⁄L]) :
    formSubstitution u 1
        (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄L]).symm.toLinearMap z) =
      TensorProduct.map LinearMap.id (oneEquiv B Ω[B⁄N]).symm.toLinearMap (u z) := by
  apply (baseChangeEquiv B Ω[B⁄N] E 1).injective
  rw [baseChangeEquiv_formSubstitution, baseChangeEquiv_one, baseChangeEquiv_one,
    exteriorPower.oneEquiv_symm_apply, powMapₛₗ_ιMulti, exteriorPower.oneEquiv_symm_apply]

end DegreeOne

section Generators

variable {P : Type} [AddCommGroup P] [Module E P]

private theorem ext_one_tmul_of_span {I M : Type} [AddCommGroup M] [Module A M]
    {s : I → M} (hs : Submodule.span A (Set.range s) = ⊤)
    {u v : C ⊗[A] M →ₛₗ[f] P} (h : ∀ i, u (1 ⊗ₜ[A] s i) = v (1 ⊗ₜ[A] s i)) :
    u = v := by
  have hC := congrArg (Submodule.baseChange C) hs
  rw [Submodule.baseChange_span, Submodule.baseChange_top] at hC
  refine LinearMap.ext_on hC ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact h i

/-- A semilinear map on coefficient-valued one-forms is determined by the
images of the distinguished differentials with coefficient one. -/
theorem oneForm_ext {u v : C ⊗[A] Ω[A⁄L] →ₛₗ[f] P}
    (h : ∀ a, u (1 ⊗ₜ[A] D L A a) = v (1 ⊗ₜ[A] D L A a)) : u = v :=
  ext_one_tmul_of_span (span_range_derivation L A) h

/-- For semilinear maps in any degree the exact wedges with coefficient one
already suffice, including the empty wedge in degree zero. -/
theorem ext_one_tmul_ιMulti_D {q : ℕ} {u v : C ⊗[A] (⋀[A]^q Ω[A⁄L]) →ₛₗ[f] P}
    (h : ∀ a : Fin q → A,
      u (1 ⊗ₜ[A] ιMulti A q (fun i => D L A (a i))) =
      v (1 ⊗ₜ[A] ιMulti A q (fun i => D L A (a i)))) : u = v :=
  ext_one_tmul_of_span (Crystalline.span_range_ιMulti_eq_top (D L A)
    (span_range_derivation L A) q) h

end Generators

section Functoriality

/-- Identity substitution fixes all degrees, including the empty wedge. -/
@[simp] theorem formSubstitution_id (q : ℕ) :
    formSubstitution (LinearMap.id (R := C) (M := C ⊗[A] Ω[A⁄L])) q = LinearMap.id := by
  refine LinearMap.ext fun z => (baseChangeEquiv A Ω[A⁄L] C q).injective ?_
  rw [baseChangeEquiv_formSubstitution, LinearMap.id_apply]
  exact powMapₛₗ_eq_self q LinearMap.id (fun _ => rfl) (fun _ => rfl) _

variable {H R S : Type} [CommRing H] [CommRing R] [Algebra H R] [CommRing S] [Algebra R S]
  {g : E →+* S} {h : C →+* S}

/-- Pointwise composition also applies when the composite coefficient map
and the composite one-form map are given separately. -/
theorem formSubstitution_comp_apply
    (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]) (v : E ⊗[B] Ω[B⁄N] →ₛₗ[g] S ⊗[R] Ω[R⁄H])
    (w : C ⊗[A] Ω[A⁄L] →ₛₗ[h] S ⊗[R] Ω[R⁄H])
    (hh : ∀ c, h c = g (f c)) (hw : ∀ η, w η = v (u η)) (q : ℕ) (z : C ⊗[A] (⋀[A]^q Ω[A⁄L])) :
    formSubstitution w q z = formSubstitution v q (formSubstitution u q z) := by
  apply (baseChangeEquiv R Ω[R⁄H] S q).injective
  simp only [baseChangeEquiv_formSubstitution]
  exact powMapₛₗ_eq_comp q u v w hh hw _

/-- Substitution commutes with composition of semilinear maps. -/
theorem formSubstitution_comp [RingHomCompTriple f g h]
    (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]) (v : E ⊗[B] Ω[B⁄N] →ₛₗ[g] S ⊗[R] Ω[R⁄H])
    (q : ℕ) :
    formSubstitution (v ∘ₛₗ u) q = formSubstitution v q ∘ₛₗ formSubstitution u q :=
  LinearMap.ext (formSubstitution_comp_apply u v (v ∘ₛₗ u)
    (fun _ => RingHomCompTriple.comp_apply.symm) (fun _ => rfl) q)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A retraction on coefficients
and on coefficient-valued one-forms induces a retraction in every degree. -/
theorem formSubstitution_leftInverse {r : E →+* C}
    {u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]} {v : E ⊗[B] Ω[B⁄N] →ₛₗ[r] C ⊗[A] Ω[A⁄L]}
    (hf : Function.LeftInverse r f) (hu : Function.LeftInverse v u) (q : ℕ) :
    Function.LeftInverse (formSubstitution v q) (formSubstitution u q) := by
  intro z
  rw [← formSubstitution_comp_apply u v LinearMap.id (fun c => (hf c).symm)
    (fun η => (hu η).symm), formSubstitution_id, LinearMap.id_apply]

/-- It suffices to check the one-form retraction on the distinguished
differentials. The left inverse on coefficients gives linearity of the composite. -/
theorem formSubstitution_leftInverse_of_one_tmul_D {r : E →+* C}
    {u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]} {v : E ⊗[B] Ω[B⁄N] →ₛₗ[r] C ⊗[A] Ω[A⁄L]}
    (hf : Function.LeftInverse r f)
    (hu : ∀ a, v (u (1 ⊗ₜ[A] D L A a)) = 1 ⊗ₜ[A] D L A a) (q : ℕ) :
    Function.LeftInverse (formSubstitution v q) (formSubstitution u q) := by
  let : RingHomCompTriple f r (RingHom.id C) := ⟨RingHom.ext hf⟩
  have h : v ∘ₛₗ u = LinearMap.id := oneForm_ext hu
  exact formSubstitution_leftInverse hf (fun z => LinearMap.congr_fun h z) q

end Functoriality
end Substitution

open scoped TensorProduct
open KaehlerDifferential
open exteriorPower (ιMulti unitDegZero)
open ExteriorAlgebra (powMapₛₗ powMapₛₗ_coe)


variable {L N : Type} [CommRing L] [CommRing N]
variable {A C B E : Type} [CommRing A] [CommRing C] [CommRing B] [CommRing E]
  [Algebra L A] [Algebra N B] [Algebra A C] [Algebra B E] {f : C →+* E}

/-- Substitution carries a relative left wedge to the wedge of the images.
In exterior coordinates this is multiplicativity of the exterior algebra map. -/
theorem formSubstitution_relativeLeftWedge (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N])
    (q : ℕ) (ξ : C ⊗[A] Ω[A⁄L]) (z : C ⊗[A] (⋀[A]^q Ω[A⁄L])) :
    formSubstitution u (q+1) (relativeLeftWedge q ξ z) =
      relativeLeftWedge q (u ξ) (formSubstitution u q z) := by
  have hs (n : ℕ) (x : C ⊗[A] (⋀[A]^n Ω[A⁄L])) :
      formsBaseChange N B E n (formSubstitution u n x) =
        powMapₛₗ n f u (formsBaseChange L A C n x) :=
    baseChangeEquiv_formSubstitution u n x
  apply (formsBaseChange N B E (q+1)).injective
  rw [hs, formsBaseChange_relativeLeftWedge, formsBaseChange_relativeLeftWedge, hs]
  apply Subtype.ext
  rw [powMapₛₗ_coe, Crystalline.leftWedge_coe, Crystalline.leftWedge_coe, powMapₛₗ_coe,
    map_mul, ExteriorAlgebra.mapₛₗ_ι]

section Generators

private theorem coeff_one_eq_zero (c : Connection L A C)
    (h : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r) :
    c.toLinearMap 1 = 0 := by
  have h₁ := h 1 1
  rw [mul_one, one_smul] at h₁
  exact add_left_cancel (h₁.symm.trans (add_zero _).symm)

private theorem one_tmul_ιMulti_D_succ (q : ℕ) (a : Fin (q+1) → A) :
    (1 : C) ⊗ₜ[A] ιMulti A (q+1) (fun i => D L A (a i)) =
      relativeLeftWedge q (1 ⊗ₜ[A] D L A (a 0))
        (1 ⊗ₜ[A] ιMulti A q (fun i => D L A (a i.succ))) := by
  rw [relativeLeftWedge_tmul_tmul, one_mul, Crystalline.leftWedge_ιMulti]
  exact congrArg (fun v => (1 : C) ⊗ₜ[A] ιMulti A (q+1) v)
    (Fin.cons_self_tail (fun i => D L A (a i))).symm

/-- The substituted empty wedge is closed. Each further exact factor
anticommutes with the target differential by flatness. -/
private theorem d_formSubstitution_one_tmul_ιMulti_D
    (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N]) (c' : Connection N B E)
    (hc' : ∀ r s : E, c'.toLinearMap (r * s) = r • c'.toLinearMap s + s • c'.toLinearMap r)
    (hflat : c'.IsFlat)
    (hu : ∀ a : A, u (1 ⊗ₜ[A] D L A a) = c'.toLinearMap (f (algebraMap A C a)))
    (q : ℕ) (a : Fin q → A) :
    c'.d q (formSubstitution u q (1 ⊗ₜ[A] ιMulti A q (fun i => D L A (a i)))) = 0 := by
  induction q with
  | zero =>
    have he : ιMulti A 0 (fun i => D L A (a i)) = unitDegZero A Ω[A⁄L] :=
      congrArg (ιMulti A 0) (Subsingleton.elim _ _)
    rw [he, formSubstitution_tmul_unitDegZero, map_one, d_zero_tmul,
      coeff_one_eq_zero c' hc', map_zero]
  | succ q ih =>
    rw [one_tmul_ιMulti_D_succ, formSubstitution_relativeLeftWedge, hu,
      c'.d_relativeLeftWedge_exact hc' hflat, ih (fun i => a i.succ), map_zero, neg_zero]

end Generators

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A semilinear substitution
preserving the coefficient derivatives commutes with the column differential
in every degree. Only the target connection needs to be flat. -/
theorem formSubstitution_d (u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] E ⊗[B] Ω[B⁄N])
    (c : Connection L A C) (c' : Connection N B E)
    (hc : ∀ r s : C, c.toLinearMap (r * s) = r • c.toLinearMap s + s • c.toLinearMap r)
    (hc' : ∀ r s : E, c'.toLinearMap (r * s) = r • c'.toLinearMap s + s • c'.toLinearMap r)
    (hflat : c'.IsFlat) (hu : ∀ x, u (c.toLinearMap x) = c'.toLinearMap (f x))
    (q : ℕ) (z : C ⊗[A] (⋀[A]^q Ω[A⁄L])) :
    formSubstitution u (q+1) (c.d q z) = c'.d q (formSubstitution u q z) := by
  have hD (a : A) : u (1 ⊗ₜ[A] D L A a) = c'.toLinearMap (f (algebraMap A C a)) := by
    rw [← hu, Algebra.algebraMap_eq_smul_one, c.leibniz, coeff_one_eq_zero c hc,
      smul_zero, zero_add]
  suffices h : (formSubstitution u (q+1)).toAddMonoidHom.toIntLinearMap ∘ₗ c.d q =
      c'.d q ∘ₗ (formSubstitution u q).toAddMonoidHom.toIntLinearMap from
    LinearMap.congr_fun h z
  refine ext_ιMulti_D fun x a => ?_
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    LinearMap.toAddMonoidHom_coe]
  -- Separate the coefficient. The exact wedge is closed on both sides.
  have hx (ω : (⋀[A]^q Ω[A⁄L])) : x ⊗ₜ[A] ω = x • ((1 : C) ⊗ₜ[A] ω) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hx, c.d_smul_coeff hc, d_tmul_ιMulti_D, coeff_one_eq_zero c hc, map_zero,
    smul_zero, zero_add, formSubstitution_relativeLeftWedge, hu, map_smulₛₗ,
    c'.d_smul_coeff hc', d_formSubstitution_one_tmul_ιMulti_D u c' hc' hflat hD,
    smul_zero, zero_add]

end Masullo.ADII.Scholze.SpecialComparison.Connection
