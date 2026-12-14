module

public import Mathlib.RingTheory.RingHom.Etale
public import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy

/-!
# Étale pullback of ordinary differential forms

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–955, especially 951).
The base change is degreewise. The generator formula used in `Sec7f` for
Proposition 7.2.2 (`prop:classfun`, pp. 15–16) identifies a given ℤ-linear map
with pullback on that term of the de Rham complex. This argument needs no
smoothness hypothesis on the base ring.
-/

public section
noncomputable section
namespace Masullo.ADII.Descent

open KaehlerDifferential TensorProduct
open exteriorPower (ιMulti)

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {q : ℕ}

local notation "Forms" R:arg n:arg => (⋀[R]^(n) (Ω[R⁄ℤ]))

section

private theorem mapForms_generator [Algebra A B] (a : A) (x : Fin q → A) :
    mapExteriorPower ℤ A B q (a • ιMulti A q (fun i => D ℤ A (x i))) =
      algebraMap A B a • ιMulti B q (fun i => D ℤ B (algebraMap A B (x i))) := by
  rw [map_smul, mapExteriorPower_ιMulti, algebraMap_smul]
  simp only [map_D]

end

/-- Paper: Proposition 7.2.2, p. 15. A ℤ-linear map satisfying the generator
formula is the restriction of the exterior power of the Kähler map. -/
theorem formsMap_eq_mapExteriorPower (f : A →+* B) (φ : Forms A q →ₗ[ℤ] Forms B q)
    (hφ : ∀ (a : A) (x : Fin q → A), φ (a • ιMulti A q (fun i => D ℤ A (x i))) =
      f a • ιMulti B q (fun i => D ℤ B (f (x i)))) :
    letI := f.toAlgebra
    φ = (mapExteriorPower ℤ A B q).restrictScalars ℤ := by
  let := f.toAlgebra
  refine LinearMap.ext_on (Crystalline.span_range_smul_ιMulti_eq_top (R := ℤ) (D ℤ A)
    (span_range_derivation ℤ A) q) ?_
  rintro _ ⟨b, rfl⟩
  exact (hφ (b 0) (fun i => b i.succ)).trans
    (mapForms_generator (B := B) (b 0) (fun i => b i.succ)).symm

/-- Paper: Theorem 7.3.1, p. 16. Bundle the given pullback as an `A`-linear map,
using the `A`-action through `f` on the target. Its underlying function is `φ`. -/
@[expose] def formsMapLinear (f : A →+* B) (φ : Forms A q →ₗ[ℤ] Forms B q)
    (hφ : ∀ (a : A) (x : Fin q → A), φ (a • ιMulti A q (fun i => D ℤ A (x i))) =
      f a • ιMulti B q (fun i => D ℤ B (f (x i)))) :
    letI := f.toAlgebra
    Forms A q →ₗ[A] Forms B q :=
  letI := f.toAlgebra
  (mapExteriorPower ℤ A B q).copy φ
    (funext (LinearMap.congr_fun (formsMap_eq_mapExteriorPower f φ hφ)))

/-- Applying the bundled pullback evaluates the original map. -/
@[simp] theorem formsMapLinear_apply (f : A →+* B) (φ : Forms A q →ₗ[ℤ] Forms B q)
    (hφ : ∀ (a : A) (x : Fin q → A), φ (a • ιMulti A q (fun i => D ℤ A (x i))) =
      f a • ιMulti B q (fun i => D ℤ B (f (x i)))) (ω : Forms A q) :
    formsMapLinear f φ hφ ω = φ ω := rfl

/-- Paper: Proposition 7.2.2, p. 15. Pullbacks satisfying the generator formula
compose to the pullback for the composite ring map. -/
theorem formsMap_comp (f : A →+* B) (g : B →+* C) (φ : Forms A q →ₗ[ℤ] Forms B q)
    (ψ : Forms B q →ₗ[ℤ] Forms C q)
    (hφ : ∀ (a : A) (x : Fin q → A), φ (a • ιMulti A q (fun i => D ℤ A (x i))) =
      f a • ιMulti B q (fun i => D ℤ B (f (x i))))
    (hψ : ∀ (b : B) (y : Fin q → B), ψ (b • ιMulti B q (fun i => D ℤ B (y i))) =
      g b • ιMulti C q (fun i => D ℤ C (g (y i)))) :
    letI := (g.comp f).toAlgebra
    ψ ∘ₗ φ = (mapExteriorPower ℤ A C q).restrictScalars ℤ := by
  refine formsMap_eq_mapExteriorPower (g.comp f) _ fun a x => ?_
  rw [LinearMap.comp_apply, hφ]
  exact hψ (f a) (fun i => f (x i))

variable {f : A →+* B} {g : B →+* C}

/-- Paper: Theorem 7.3.1, p. 16. Along an étale map, base change for Kähler
differentials induces base change for their exterior powers in every degree. -/
theorem isBaseChange_mapExteriorPower (hf : f.Etale) (q : ℕ) :
    letI := f.toAlgebra
    IsBaseChange B (mapExteriorPower ℤ A B q) := by
  let := f.toAlgebra
  let := hf.toAlgebra
  exact DeRhamBaseChange.isBaseChange_exteriorPower (isBaseChange_of_formallyEtale ℤ A B)
    _ (mapExteriorPower_ιMulti ℤ A B q)

/-- Paper: Theorem 7.3.1, p. 16. The generator formula alone suffices to exhibit
the given pullback on ordinary `q`-forms as base change along the étale map `f`. -/
theorem isBaseChange_formsMap (hf : f.Etale) (φ : Forms A q →ₗ[ℤ] Forms B q)
    (hφ : ∀ (a : A) (x : Fin q → A), φ (a • ιMulti A q (fun i => D ℤ A (x i))) =
      f a • ιMulti B q (fun i => D ℤ B (f (x i)))) :
    letI := f.toAlgebra
    IsBaseChange B (formsMapLinear f φ hφ) := by
  let := f.toAlgebra
  simpa only [formsMapLinear, LinearMap.copy_eq] using isBaseChange_mapExteriorPower hf q

/-- Paper: Theorem 7.3.1, p. 16. The canonical `B`-linear identification of the
base change of integral `q`-forms on `A` with integral `q`-forms on `B`. -/
def etaleFormsEquiv (hf : f.Etale) (q : ℕ) :
    letI := f.toAlgebra
    B ⊗[A] Forms A q ≃ₗ[B] Forms B q :=
  letI := f.toAlgebra
  (isBaseChange_mapExteriorPower hf q).equiv

/-- On an elementary tensor the comparison multiplies the canonical pullback
by the coefficient in the target ring. -/
theorem etaleFormsEquiv_tmul (hf : f.Etale) (b : B) (ω : Forms A q) :
    letI := f.toAlgebra
    etaleFormsEquiv hf q (b ⊗ₜ[A] ω) = b • mapExteriorPower ℤ A B q ω := by
  let := f.toAlgebra
  exact (isBaseChange_mapExteriorPower hf q).equiv_tmul b ω

/-- Paper: Theorem 7.3.1, p. 16. Compute the comparison using any pullback
given by the generator formula in `Sec7f`. -/
theorem etaleFormsEquiv_tmul_of_spec (hf : f.Etale) (φ : Forms A q →ₗ[ℤ] Forms B q)
    (hφ : ∀ (a : A) (x : Fin q → A), φ (a • ιMulti A q (fun i => D ℤ A (x i))) =
      f a • ιMulti B q (fun i => D ℤ B (f (x i)))) (b : B) (ω : Forms A q) :
    letI := f.toAlgebra
    etaleFormsEquiv hf q (b ⊗ₜ[A] ω) = b • φ ω := by
  let := f.toAlgebra
  rw [formsMap_eq_mapExteriorPower f φ hφ]
  exact etaleFormsEquiv_tmul hf b ω

/-- The elementary-tensor formula on a coefficient times a wedge of exact forms. -/
theorem etaleFormsEquiv_tmul_smul_ιMulti_D (hf : f.Etale) (b : B) (a : A) (x : Fin q → A) :
    letI := f.toAlgebra
    etaleFormsEquiv hf q (b ⊗ₜ[A] (a • ιMulti A q (fun i => D ℤ A (x i)))) =
      (b * f a) • ιMulti B q (fun i => D ℤ B (f (x i))) := by
  let := f.toAlgebra
  rw [etaleFormsEquiv_tmul, mapForms_generator, mul_smul]
  rfl

/-- Paper: Theorem 7.3.1, p. 16. In an étale tower `A → B → C` the direct
comparison agrees with the two successive comparisons after identifying
`C ⊗[A] M` with `C ⊗[B] (B ⊗[A] M)`. -/
theorem etaleFormsEquiv_comp (hf : f.Etale) (hg : g.Etale) (q : ℕ) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    letI := (g.comp f).toAlgebra
    letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
    etaleFormsEquiv (RingHom.Etale.stableUnderComposition f g hf hg) q =
      (AlgebraTensorModule.cancelBaseChange A B C C (Forms A q)).symm ≪≫ₗ
        (etaleFormsEquiv hf q).baseChange B C _ _ ≪≫ₗ etaleFormsEquiv hg q := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have h := formsMap_comp f g ((mapExteriorPower ℤ A B q).restrictScalars ℤ)
    ((mapExteriorPower ℤ B C q).restrictScalars ℤ) (mapForms_generator (B := B))
    (mapForms_generator (B := C))
  apply LinearEquiv.toLinearMap_injective
  refine AlgebraTensorModule.ext fun c ω => ?_
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul,
    etaleFormsEquiv_tmul, one_smul]
  exact congrArg (c • ·) (LinearMap.congr_fun h ω).symm

end Masullo.ADII.Descent
