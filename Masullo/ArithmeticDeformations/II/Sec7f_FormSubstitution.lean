module

public import Masullo.ArithmeticDeformations.II.Sec7f_Connection
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

/-!
# ADII v1, Proposition 7.2.2, p. 15. Substitution of forms with coefficients

In the column calculation of `prop:classfun` (TeX lines 898–916), a map of
coefficient rings can send a distinguished variable to an arbitrary element
of the target coefficient ring. In particular we have no map `A →+* B` in
general. Move the coefficients inside the exterior power, substitute the
given coefficient-valued one-forms, then move the coefficients back out.
-/

public section
noncomputable section

namespace Masullo.ADII.Affine.ClassicalCech.Connection

open scoped TensorProduct
open KaehlerDifferential
open exteriorPower (baseChangeEquiv ιMulti oneEquiv unitDegZero)
open ExteriorAlgebra (powMapₛₗ powMapₛₗ_ιMulti powMapₛₗ_eq_comp powMapₛₗ_eq_self)

local notation "Ω^[" R "," q "]" => (⋀[R]^q (Ω[R⁄ℤ]))

variable {A C B E : Type} [CommRing A] [CommRing C] [CommRing B] [CommRing E]
  [Algebra A C] [Algebra B E] {f : C →+* E}

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Extend a semilinear substitution
of one-forms to the degree-`q` term of the column over the coefficient ring. -/
def formSubstitution (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]) (q : ℕ) :
    C ⊗[A] Ω^[A,q] →ₛₗ[f] E ⊗[B] Ω^[B,q] :=
  (baseChangeEquiv B Ω[B⁄ℤ] E q).symm.toLinearMap ∘ₛₗ
    powMapₛₗ q f u ∘ₛₗ (baseChangeEquiv A Ω[A⁄ℤ] C q).toLinearMap

section Coordinates

variable (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ])

/-- In exterior coordinates the substitution is the exterior power of `u`. -/
theorem baseChangeEquiv_formSubstitution (q : ℕ) (z : C ⊗[A] Ω^[A,q]) :
    baseChangeEquiv B Ω[B⁄ℤ] E q (formSubstitution u q z) =
      powMapₛₗ q f u (baseChangeEquiv A Ω[A⁄ℤ] C q z) :=
  (baseChangeEquiv B Ω[B⁄ℤ] E q).apply_symm_apply _

/-- On a pure wedge of arbitrary coefficient-valued one-forms, substitute
in each slot independently. Both sides are in the original tensor products. -/
theorem formSubstitution_symm_ιMulti (q : ℕ) (η : Fin q → C ⊗[A] Ω[A⁄ℤ]) :
    formSubstitution u q ((baseChangeEquiv A Ω[A⁄ℤ] C q).symm (ιMulti C q η)) =
      (baseChangeEquiv B Ω[B⁄ℤ] E q).symm (ιMulti E q fun i => u (η i)) := by
  apply (baseChangeEquiv B Ω[B⁄ℤ] E q).injective
  rw [baseChangeEquiv_formSubstitution, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, powMapₛₗ_ιMulti]

/-- The coordinate formula on spanning tensors. Only the leading coefficient
is acted on by `f`, and each ordinary form enters `u` with coefficient one. -/
theorem baseChangeEquiv_formSubstitution_tmul_ιMulti (q : ℕ) (c : C) (η : Fin q → Ω[A⁄ℤ]) :
    baseChangeEquiv B Ω[B⁄ℤ] E q (formSubstitution u q (c ⊗ₜ[A] ιMulti A q η)) =
      f c • ιMulti E q (fun i => u (1 ⊗ₜ[A] η i)) := by
  rw [baseChangeEquiv_formSubstitution, exteriorPower.baseChangeEquiv_tmul_ιMulti,
    map_smulₛₗ, powMapₛₗ_ιMulti]

/-- The spanning tensor formula with the output in the target column. -/
theorem formSubstitution_tmul_ιMulti (q : ℕ) (c : C) (η : Fin q → Ω[A⁄ℤ]) :
    formSubstitution u q (c ⊗ₜ[A] ιMulti A q η) =
      f c • (baseChangeEquiv B Ω[B⁄ℤ] E q).symm (ιMulti E q fun i => u (1 ⊗ₜ[A] η i)) := by
  apply (baseChangeEquiv B Ω[B⁄ℤ] E q).injective
  rw [baseChangeEquiv_formSubstitution_tmul_ιMulti, map_smul, LinearEquiv.apply_symm_apply]

/-- In degree zero the empty wedge is preserved and coefficients map by `f`. -/
@[simp] theorem formSubstitution_tmul_unitDegZero (c : C) :
    formSubstitution u 0 (c ⊗ₜ[A] unitDegZero A Ω[A⁄ℤ]) =
      f c ⊗ₜ[B] unitDegZero B Ω[B⁄ℤ] := by
  apply (baseChangeEquiv B Ω[B⁄ℤ] E 0).injective
  rw [unitDegZero, unitDegZero, baseChangeEquiv_formSubstitution_tmul_ιMulti,
    exteriorPower.baseChangeEquiv_tmul_ιMulti]
  exact congrArg (fun v => f c • ιMulti E 0 v) (Subsingleton.elim _ _)

end Coordinates

section DegreeOne

private theorem baseChangeEquiv_one (z : C ⊗[A] Ω[A⁄ℤ]) :
    baseChangeEquiv A Ω[A⁄ℤ] C 1
        (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap z) =
      (oneEquiv C (C ⊗[A] Ω[A⁄ℤ])).symm z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul c η =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      exteriorPower.oneEquiv_symm_apply, exteriorPower.baseChangeEquiv_tmul_ιMulti,
      ← exteriorPower.oneEquiv_symm_apply, ← map_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]

/-- In degree one the substitution recovers `u` under the identifications
used for `Connection.d_zero_tmul`. -/
theorem formSubstitution_one (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]) (z : C ⊗[A] Ω[A⁄ℤ]) :
    formSubstitution u 1
        (TensorProduct.map LinearMap.id (oneEquiv A Ω[A⁄ℤ]).symm.toLinearMap z) =
      TensorProduct.map LinearMap.id (oneEquiv B Ω[B⁄ℤ]).symm.toLinearMap (u z) := by
  apply (baseChangeEquiv B Ω[B⁄ℤ] E 1).injective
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
theorem oneForm_ext {u v : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] P}
    (h : ∀ a, u (1 ⊗ₜ[A] D ℤ A a) = v (1 ⊗ₜ[A] D ℤ A a)) : u = v :=
  ext_one_tmul_of_span (span_range_derivation ℤ A) h

/-- For semilinear maps in any degree the exact wedges with coefficient one
already suffice, including the empty wedge in degree zero. -/
theorem ext_one_tmul_ιMulti_D {q : ℕ} {u v : C ⊗[A] Ω^[A,q] →ₛₗ[f] P}
    (h : ∀ a : Fin q → A,
      u (1 ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i))) =
      v (1 ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i)))) : u = v :=
  ext_one_tmul_of_span (Crystalline.span_range_ιMulti_eq_top (D ℤ A)
    (span_range_derivation ℤ A) q) h

end Generators

section Functoriality

/-- Identity substitution fixes all degrees, including the empty wedge. -/
@[simp] theorem formSubstitution_id (q : ℕ) :
    formSubstitution (LinearMap.id (R := C) (M := C ⊗[A] Ω[A⁄ℤ])) q = LinearMap.id := by
  refine LinearMap.ext fun z => (baseChangeEquiv A Ω[A⁄ℤ] C q).injective ?_
  rw [baseChangeEquiv_formSubstitution, LinearMap.id_apply]
  exact powMapₛₗ_eq_self q LinearMap.id (fun _ => rfl) (fun _ => rfl) _

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {g : E →+* S} {h : C →+* S}

/-- Pointwise composition also applies when the composite coefficient map
and the composite one-form map are given separately. -/
theorem formSubstitution_comp_apply
    (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]) (v : E ⊗[B] Ω[B⁄ℤ] →ₛₗ[g] S ⊗[R] Ω[R⁄ℤ])
    (w : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[h] S ⊗[R] Ω[R⁄ℤ])
    (hh : ∀ c, h c = g (f c)) (hw : ∀ η, w η = v (u η)) (q : ℕ) (z : C ⊗[A] Ω^[A,q]) :
    formSubstitution w q z = formSubstitution v q (formSubstitution u q z) := by
  apply (baseChangeEquiv R Ω[R⁄ℤ] S q).injective
  simp only [baseChangeEquiv_formSubstitution]
  exact powMapₛₗ_eq_comp q u v w hh hw _

/-- Substitution commutes with composition of semilinear maps. -/
theorem formSubstitution_comp [RingHomCompTriple f g h]
    (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]) (v : E ⊗[B] Ω[B⁄ℤ] →ₛₗ[g] S ⊗[R] Ω[R⁄ℤ])
    (q : ℕ) :
    formSubstitution (v ∘ₛₗ u) q = formSubstitution v q ∘ₛₗ formSubstitution u q :=
  LinearMap.ext (formSubstitution_comp_apply u v (v ∘ₛₗ u)
    (fun _ => RingHomCompTriple.comp_apply.symm) (fun _ => rfl) q)

/-- Paper: ADII v1, Proposition 7.2.2, p. 15. A retraction on coefficients
and on coefficient-valued one-forms induces a retraction in every degree. -/
theorem formSubstitution_leftInverse {r : E →+* C}
    {u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]} {v : E ⊗[B] Ω[B⁄ℤ] →ₛₗ[r] C ⊗[A] Ω[A⁄ℤ]}
    (hf : Function.LeftInverse r f) (hu : Function.LeftInverse v u) (q : ℕ) :
    Function.LeftInverse (formSubstitution v q) (formSubstitution u q) := by
  intro z
  rw [← formSubstitution_comp_apply u v LinearMap.id (fun c => (hf c).symm)
    (fun η => (hu η).symm), formSubstitution_id, LinearMap.id_apply]

/-- It suffices to check the one-form retraction on the distinguished
differentials. The left inverse on coefficients gives linearity of the composite. -/
theorem formSubstitution_leftInverse_of_one_tmul_D {r : E →+* C}
    {u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]} {v : E ⊗[B] Ω[B⁄ℤ] →ₛₗ[r] C ⊗[A] Ω[A⁄ℤ]}
    (hf : Function.LeftInverse r f)
    (hu : ∀ a, v (u (1 ⊗ₜ[A] D ℤ A a)) = 1 ⊗ₜ[A] D ℤ A a) (q : ℕ) :
    Function.LeftInverse (formSubstitution v q) (formSubstitution u q) := by
  let : RingHomCompTriple f r (RingHom.id C) := ⟨RingHom.ext hf⟩
  have h : v ∘ₛₗ u = LinearMap.id := oneForm_ext hu
  exact formSubstitution_leftInverse hf (fun z => LinearMap.congr_fun h z) q

/-- When a base map `σ` is available, substitution agrees with the ordinary
column map provided the two prescriptions agree on coefficients and on the
distinguished differentials. -/
theorem formSubstitution_eq_map {σ : A →+* B}
    (u : C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ]) (φ : C →ₛₗ[σ] E)
    (hφ : ∀ c, f c = φ c) (hu : ∀ a, u (1 ⊗ₜ[A] D ℤ A a) = 1 ⊗ₜ[B] D ℤ B (σ a)) (q : ℕ) :
    (formSubstitution u q).toAddMonoidHom.toIntLinearMap = map φ q := by
  refine ext_ιMulti_D fun c a => ?_
  rw [AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_tmul, mapForms_ιMulti_D]
  apply (baseChangeEquiv B Ω[B⁄ℤ] E q).injective
  simp only [baseChangeEquiv_formSubstitution_tmul_ιMulti, hφ, hu,
    exteriorPower.baseChangeEquiv_tmul_ιMulti]

end Functoriality

section Derivation

variable (A) in
/-- Paper: ADII v1, Proposition 7.2.2, p. 15. Differentiate the images of
the distinguished variables using a derivation on the target coefficients.
The universal maps factor through the absolute differentials of `C` and `E`. -/
def oneFormOfDerivation (f : C →+* E) (δ : Derivation ℤ E (E ⊗[B] Ω[B⁄ℤ])) :
    C ⊗[A] Ω[A⁄ℤ] →ₛₗ[f] E ⊗[B] Ω[B⁄ℤ] :=
  δ.liftKaehlerDifferential ∘ₛₗ mapKaehler f ∘ₛₗ mapBaseChange ℤ A C

variable (f) (δ : Derivation ℤ E (E ⊗[B] Ω[B⁄ℤ]))

/-- The formula on exact one-forms with an arbitrary coefficient. -/
theorem oneFormOfDerivation_tmul_D (c : C) (a : A) :
    oneFormOfDerivation A f δ (c ⊗ₜ[A] D ℤ A a) = f c • δ (f (algebraMap A C a)) := by
  rw [oneFormOfDerivation, LinearMap.comp_apply, LinearMap.comp_apply,
    mapBaseChange_tmul, map_D, map_smulₛₗ, mapKaehler_D, map_smul,
    Derivation.liftKaehlerDifferential_comp_D]

/-- The image of a distinguished differential includes the full derivative
of the substituted element in `E`. -/
@[simp] theorem oneFormOfDerivation_one_tmul_D (a : A) :
    oneFormOfDerivation A f δ (1 ⊗ₜ[A] D ℤ A a) = δ (f (algebraMap A C a)) := by
  rw [oneFormOfDerivation_tmul_D, map_one, one_smul]

/-- Exterior coordinates of the substitution on a wedge of exact forms. -/
theorem baseChangeEquiv_formSubstitution_ofDerivation (q : ℕ) (c : C) (a : Fin q → A) :
    baseChangeEquiv B Ω[B⁄ℤ] E q (formSubstitution (oneFormOfDerivation A f δ) q
        (c ⊗ₜ[A] ιMulti A q (fun i => D ℤ A (a i)))) =
      f c • ιMulti E q (fun i => δ (f (algebraMap A C (a i)))) := by
  simp only [baseChangeEquiv_formSubstitution_tmul_ιMulti, oneFormOfDerivation_one_tmul_D]

end Derivation

end Masullo.ADII.Affine.ClassicalCech.Connection
