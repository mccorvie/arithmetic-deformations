module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Graph

/-! Testing compatibility of continuous PD derivatives on the vertices.
Restriction and extension of coefficients follow ADII Sec7f_Curvature
and Sec7f_PDUniversal. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.Presentation

open CategoryTheory Crystalline
open Affine.ClassicalCech (pdCompletion toPDCompletion)
open Affine.ClassicalCech.PDVertical

/-- Restrict a PD derivation along a PD map, with scalars acting through that map. -/
private def restrictPD {B C : DividedPowerRing.{0}} {M : Type} [AddCommGroup M] [Module C M]
    (f : B ⟶ C) (δ : DividedPowerDerivation ℤ C (algebraMap ℤ C) M) :
    letI := Module.compHom M f.toRingHom
    DividedPowerDerivation ℤ B (algebraMap ℤ B) M :=
  letI := f.toRingHom.toAlgebra
  letI := Module.compHom M f.toRingHom
  letI : IsScalarTower B C M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d := Derivation.compAlgebraMap B δ.toDerivation
  { toDerivation := d
    map_ringHom' := d.map_algebraMap
    map_dpow' k hk x hx := by
      have hf : f.toRingHom x ∈ C.ideal := f.ideal_comp (Ideal.mem_map_of_mem _ hx)
      change δ (f.toRingHom (B.dividedPowers.dpow k x)) =
        f.toRingHom (B.dividedPowers.dpow (k - 1) x) • δ (f.toRingHom x)
      rw [f.isDPMorphism.map_dpow hx, f.isDPMorphism.map_dpow hx, δ.map_dpow k hk _ hf] }


private def postcompose {B : DividedPowerRing.{0}} {M : Type} {N : Type}
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (D : DividedPowerDerivation ℤ B (algebraMap ℤ B) M) (i : M →ₗ[B] N) :
    DividedPowerDerivation ℤ B (algebraMap ℤ B) N where
  toDerivation := i.compDer D.toDerivation
  map_ringHom' := (i.compDer D.toDerivation).map_algebraMap
  map_dpow' n hn x hx := by
    change i (D _) = _ • i (D x)
    rw [D.map_dpow n hn x hx, map_smul]


variable {K : Type} [CommRing K] (U : Presentation K) {n : ℕ}
local notation "A" => CompatibleTarget.object (envelope U n)

theorem derivation_zero {M : Type} [AddCommGroup M] [Module (U.envelope n).object M]
    (δ : DividedPowerDerivation ℤ A (algebraMap ℤ A) M)
    (h : ∀ i x, δ (U.vertex i x) = 0) : δ = 0 := by
  have hv := U.vertex_derivation (n := n) (M := M) (fun _ => 0) (fun _ _ => rfl)
    (by intro i x y; simp only [AddMonoidHom.zero_apply, smul_zero, add_zero])
  exact hv.unique h (fun _ _ => rfl)

theorem zero_on_completion {M : Type} [AddCommGroup M] [Module (pdCompletion (U.envelope n).object) M]
    (δ : DividedPowerDerivation ℤ (pdCompletion A) (algebraMap ℤ (pdCompletion A)) M)
    (h : ∀ i x, δ (toPDCompletion A (U.vertex i x)) = 0) (x : A) :
    δ (toPDCompletion A x) = 0 := by
  let _ := Module.compHom M (toPDCompletion A).toRingHom
  have h0 := U.derivation_zero (restrictPD (toPDCompletion A) δ) h
  exact congrArg (fun a : DividedPowerDerivation ℤ A (algebraMap ℤ A) M => a x) h0

theorem transport {B : DividedPowerRing.{0}} (φ : A ⟶ B)
    {M N : Type} [AddCommGroup M] [Module (pdCompletion (U.envelope n).object) M]
    [Module.Finite (pdCompletion (U.envelope n).object) M]
    [Module.Projective (pdCompletion (U.envelope n).object) M]
    [AddCommGroup N] [Module (pdCompletion B) N]
    [Module.Finite (pdCompletion B) N] [Module.Projective (pdCompletion B) N]
    (F : M →ₛₗ[completionRingHom φ] N)
    (d : letI := Module.compHom M (toPDCompletion A).toRingHom
         DividedPowerDerivation ℤ A (algebraMap ℤ A) M)
    (d' : letI := Module.compHom N (toPDCompletion B).toRingHom
          DividedPowerDerivation ℤ B (algebraMap ℤ B) N)
    (h : ∀ i x, F (d (U.vertex i x)) = d' (φ (U.vertex i x))) (x : pdCompletion A) :
    F (limitDerivation A d x) = limitDerivation B d' (completionRingHom φ x) := by
  refine limitDerivation_natural φ F d d' ?_ x
  let _ := Module.compHom M (toPDCompletion A).toRingHom
  let _ := Module.compHom N (toPDCompletion B).toRingHom
  let _ := Module.compHom N φ.toRingHom
  let i : M →ₗ[A] N :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun a y => by
        change F (toPDCompletion A a • y) = toPDCompletion B (φ.toRingHom a) • F y
        rw [map_smulₛₗ, completionRingHom_of] }
  have he : postcompose d i = restrictPD φ d' := by
    apply sub_eq_zero.mp
    exact U.derivation_zero _ fun j a => sub_eq_zero.mpr (h j a)
  exact fun a => congrArg (fun D : DividedPowerDerivation ℤ A (algebraMap ℤ A) N => D a) he

end Masullo.ADII.Scholze.SpecialComparison.Presentation
