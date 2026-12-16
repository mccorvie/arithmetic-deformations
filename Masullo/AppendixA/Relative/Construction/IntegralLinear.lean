module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.PrecisionModel.Transition
public import Mathlib.RingTheory.Flat.Basic

/-! Descent of linear maps to a flat lattice of coefficients. -/

public section
noncomputable section
namespace Masullo.ADI.Scholze.Construction.IntegralOrbit
open Masullo.ADII.Scholze CategoryTheory RelativeTotal.Precision
open scoped TensorProduct
open RelFrame.Precision (gen gen_induction)

variable {P R B D : Type} [CommRing P] [CommRing R] [CommRing B] [CommRing D]
    (a : R →+* B) (b : B →+* D) (a' : R →+* D) (he : b.comp a = a')

/-- Extension of a flat module along an injective change of coefficient
rings gives an injection with the actual transition used on generators. -/
theorem lower_injective (hb : Function.Injective b) (M : ModuleCat.{0} R)
    (h : Module.Flat R M) : Function.Injective (lower a b a' he M) := by
  let := a.toAlgebra
  let := a'.toAlgebra
  let β : B →ₐ[R] D := { b with commutes' := RingHom.congr_fun he }
  let t := β.toLinearMap.rTensor M
  have ht : Function.Injective t :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M) β.toLinearMap hb
  have eq (x : (ModuleCat.extendScalars a).obj M) : lower a b a' he M x = t x := by
    refine gen_induction a M (fun z => lower a b a' he M z = t z) ?_ ?_ x
    · intro r z
      rw [down_smul, down_gen]
      change b r • ((1 : D) ⊗ₜ[R] z) = t (r • ((1 : B) ⊗ₜ[R] z))
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, LinearMap.rTensor_tmul]
      rfl
    · intro x y hx hy
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add t x y).symm)
  intro x y hxy
  exact ht ((eq x).symm.trans (hxy.trans (eq y)))

/-- The transition on coefficient modules is natural. -/
theorem lower_map {M N : ModuleCat.{0} R} (u : M ⟶ N)
    (x : (ModuleCat.extendScalars a).obj M) :
    lower a b a' he N ((ModuleCat.extendScalars a).map u x) =
      (ModuleCat.extendScalars a').map u (lower a b a' he M x) :=
  ConcreteCategory.congr_hom ((down a b a' he).naturality u) x

/-- Lift a map defined after extension by prescribing the integral
images of generators and proving linearity in the larger module. -/
theorem descend (f : P →+* B) (M : ModuleCat.{0} P) (N : ModuleCat.{0} R)
    (hb : Function.Injective b) (h : Module.Flat R N)
    (v : M →+ (ModuleCat.extendScalars a').obj N)
    (hs : ∀ r x, v (r • x) = b (f r) • v x)
    (hi : ∀ x, ∃ y, lower a b a' he N y = v x) :
    ∃ u : (ModuleCat.extendScalars f).obj M ⟶ (ModuleCat.extendScalars a).obj N,
      ∀ x, lower a b a' he N (u (gen f M x)) = v x := by
  choose w hw using hi
  let T := (ModuleCat.extendScalars a).obj N
  have inj := lower_injective a b a' he hb N h
  let l : M ⟶ (ModuleCat.restrictScalars f).obj T :=
    ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars f).obj T)
      ({ toFun := w
         map_add' := fun x y => inj ((hw _).trans ((map_add v x y).trans
           ((congrArg₂ (· + ·) (hw x).symm (hw y).symm).trans (map_add (lower a b a' he N) _ _).symm)))
         map_smul' := fun r x => inj (show lower a b a' he N (w (r • x)) =
           lower a b a' he N (f r • w x) by rw [down_smul, hw, hw, hs]) } :
        M →ₗ[P] (ModuleCat.restrictScalars f).obj T)
  let e := (ModuleCat.extendRestrictScalarsAdj f).homEquiv M T
  refine ⟨e.symm l, fun x => ?_⟩
  have hgen : e.symm l (gen f M x) = w x := ConcreteCategory.congr_hom (e.apply_symm_apply l) x
  rw [hgen, hw]

end Masullo.ADI.Scholze.Construction.IntegralOrbit
