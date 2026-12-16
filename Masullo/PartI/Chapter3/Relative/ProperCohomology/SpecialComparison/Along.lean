module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Transport
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Polynomial
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.DerivationRestriction

/-! Relative Kähler substitution and testing the two chain rules. This uses
the derivations along a PD morphism of ADII Sec7f_DerivationRestriction
and the divided monomial argument of Sec7f_ColumnProjectionD. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open Crystalline CategoryTheory
open Affine.ClassicalCech (pdCompletion toPDCompletion pdProjection pdProjection_apply
  FactorialContinuous)
open Affine.ClassicalCech.PDVertical
open scoped TensorProduct

section Along
open KaehlerDifferential

variable {L A C T M : Type} [CommRing L] [CommRing A] [Algebra L A] [CommRing C]
  [Algebra A C] [CommRing T] [AddCommGroup M] [Module T M]

/-- Substitute coefficients even when the differential bases differ.
It suffices that the target derivation kills images of base scalars. -/
theorem oneFormAlong (f : C →+* T) (δ : Derivation ℤ T M)
    (h : ∀ l : L, δ (f (algebraMap A C (algebraMap L A l))) = 0) :
    ∃ u : C ⊗[A] Ω[A⁄L] →ₛₗ[f] M,
      ∀ a, u (1 ⊗ₜ[A] D L A a) = δ (f (algebraMap A C a)) := by
  let := Module.compHom M f
  let := Module.compHom M (algebraMap A C)
  let := Module.compHom M (algebraMap L A)
  let : IsScalarTower A C M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower L A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d : A →ₗ[L] M :=
    { toFun := fun a => δ (f (algebraMap A C a))
      map_add' := by intro a b; rw [map_add, map_add, map_add]
      map_smul' := fun l a => by
        rw [Algebra.smul_def, map_mul, map_mul, δ.leibniz, h, smul_zero, add_zero]
        rfl }
  let e : Derivation L A M := Derivation.mk' d fun a b => by
    change δ (f (algebraMap A C (a*b))) = _
    rw [map_mul, map_mul, δ.leibniz]
    rfl
  let w := e.liftKaehlerDifferential.liftBaseChange C
  refine ⟨{ toFun := w, map_add' := w.map_add, map_smul' := w.map_smul }, fun a => ?_⟩
  change w (1 ⊗ₜ[A] D L A a) = _
  dsimp only [w]
  rw [LinearMap.liftBaseChange_tmul, one_smul, e.liftKaehlerDifferential_comp_D]
  rfl

end Along

section Continuity

/-- Write continuity of a PD morphism in terms of the projection kernels. -/
theorem projection_zero_of_continuous {P Q : DividedPowerRing.{0}}
    {φ : pdCompletion P ⟶ pdCompletion Q} (h : FactorialContinuous φ) (n : ℕ) :
    ∃ m, ∀ z, pdProjection P m z = 0 → pdProjection Q n (φ.toRingHom z) = 0 := by
  obtain ⟨m, hm⟩ := h n
  refine ⟨m, fun z hz ↦ ?_⟩
  rw [← map_zero (pdProjection Q n), ← map_zero φ.toRingHom,
    pdProjection_apply, pdProjection_apply]
  apply hm
  rw [← pdProjection_apply, ← pdProjection_apply, hz, map_zero]

end Continuity


namespace Presentation
section
variable {B T : DividedPowerRing.{0}} {M : Type} [AddCommGroup M] [Module T M]
  {f : B ⟶ T} {d : B →+ M}

private def bundle (hd : IsPDDerivationAlong f d) :
    letI := Module.compHom M f.toRingHom
    DividedPowerDerivation ℤ B (algebraMap ℤ B) M :=
  letI := Module.compHom M f.toRingHom
  let δ := Derivation.mk' d.toIntLinearMap hd.leibniz
  { toDerivation := δ
    map_ringHom' := δ.map_algebraMap
    map_dpow' := hd.map_dpow }
end

section
variable {K : Type} [CommRing K] (U : Presentation K) {n : ℕ}
local notation "B" => CompatibleTarget.object (envelope U n)
local notation "P" => pdCompletion B

/-- Test compatibility along a continuous PD morphism on the vertices. -/
theorem along {T : DividedPowerRing.{0}} {L M : Type}
    [AddCommGroup L] [Module (pdCompletion (U.envelope n).object) L]
    [AddCommGroup M] [Module (pdCompletion T) M]
    [Module.Finite (pdCompletion T) M] [Module.Projective (pdCompletion T) M]
    (f : P ⟶ pdCompletion T) (u : L →ₛₗ[f.toRingHom] M)
    (d : DividedPowerDerivation ℤ P (algebraMap ℤ P) L)
    (e : DividedPowerDerivation ℤ (pdCompletion T) (algebraMap ℤ _) M)
    (cf : FactorialContinuous f) (cd : ModuleContinuous B B d) (ce : ModuleContinuous T T e)
    (h : ∀ i x, u (d (toPDCompletion B (U.vertex i x))) =
      e (f (toPDCompletion B (U.vertex i x))))
    (z : P) : u (d z) = e (f z) := by
  refine continuous_semilinear_compare (projection_zero_of_continuous cf) u cd ce ?_ z
  let := Module.compHom M f.toRingHom
  let a := bundle (IsPDDerivationAlong.map f u d)
  let b := bundle (IsPDDerivationAlong.pull f e)
  intro x
  exact sub_eq_zero.mp (U.zero_on_completion (a-b) (fun i y => sub_eq_zero.mpr (h i y)) x)

end

open PDPoly Affine.ClassicalCech.Column

section Polynomials
variable (D : DividedPowerRing.{0}) (d : ℕ)
local notation "B" => PDPoly D d
local notation "P" => polynomialPD D d

/-- Two derivations related on coefficients and coordinates by a semilinear
map are related on the entire image of the joint PD polynomial ring. -/
theorem compare_on_polynomials {S U : DividedPowerRing.{0}}
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module U N]
    (ι : P ⟶ S) (r : S ⟶ U) (u : M →ₛₗ[r.toRingHom] N)
    (f : DividedPowerDerivation ℤ S (algebraMap ℤ S) M)
    (g : DividedPowerDerivation ℤ U (algebraMap ℤ U) N)
    (hc : ∀ a : D, u (f (ι.toRingHom (algebraMap D B a))) =
      g (r.toRingHom (ι.toRingHom (algebraMap D B a))))
    (hX : ∀ i, u (f (ι.toRingHom (X D d i))) = g (r.toRingHom (ι.toRingHom (X D d i))))
    (x : B) : u (f (ι.toRingHom x)) = g (r.toRingHom (ι.toRingHom x)) := by
  refine joint_induction D d
    (fun y ↦ u (f (ι.toRingHom y)) = g (r.toRingHom (ι.toRingHom y))) hc ?_ ?_ ?_ x
  · intro a b ha hb
    erw [ι.toRingHom.map_add a b, f.map_add, u.map_add, ha, hb, map_add, g.map_add]
  · intro a b ha hb
    erw [ι.toRingHom.map_mul a b, f.leibniz, u.map_add, map_smulₛₗ, map_smulₛₗ, ha, hb,
      map_mul, g.leibniz]
  · intro i k
    have hi := polynomial_X_mem D d i
    have hs := ι.ideal_comp (Ideal.mem_map_of_mem _ hi)
    have hu := r.ideal_comp (Ideal.mem_map_of_mem _ hs)
    rw [ι.isDPMorphism.map_dpow hi, f.map_dpow _ (Nat.succ_pos k) _ hs,
      map_smulₛₗ, hX, r.isDPMorphism.map_dpow hs, r.isDPMorphism.map_dpow hs,
      g.map_dpow _ (Nat.succ_pos k) _ hu]

end Polynomials


end Presentation
end Masullo.ADII.Scholze.SpecialComparison
