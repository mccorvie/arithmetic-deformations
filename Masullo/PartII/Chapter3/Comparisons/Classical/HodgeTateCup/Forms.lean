module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Symbols
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Map from the completed base change of the exterior power. We first
map into the base change over the completed coordinate ring, which is
complete by projectivity. No completeness is needed in higher cohomology. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Completion

variable {k R S T M : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra R T] [Algebra S T]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [Module.Finite R M] [Module.Projective R M]

/-- Map into the base change over the complete coefficient ring by
completing the ordinary extension of scalars. -/
private theorem base_change (I : Ideal S) [IsAdicComplete (I.map (algebraMap S T)) T]
    (h : ∀ c, algebraMap R T (algebraMap k R c) = algebraMap S T (algebraMap k S c)) :
    ∃ z : AdicCompletion I (S ⊗[k] M) →ₗ[S] (T ⊗[R] M),
      ∀ x : M, z (AdicCompletion.of I _ (1 ⊗ₜ[k] x)) = 1 ⊗ₜ[R] x := by
  let V := T ⊗[R] M
  have : IsAdicComplete I V :=
    (IsAdicComplete.map_algebraMap_iff (S := T) I V).mp
      (IsAdicComplete.of_finite_projective _ (T ⊗[R] M))
  let := Module.compHom V (algebraMap k S)
  let : IsScalarTower k S V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let i : M →ₗ[k] V := {
    toFun := fun x => 1 ⊗ₜ[R] x
    map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
    map_smul' := fun c x => by
      change (1 : T) ⊗ₜ[R] (c • x) = algebraMap k S c • ((1 : T) ⊗ₜ[R] x)
      rw [← IsScalarTower.algebraMap_smul R, TensorProduct.tmul_smul,
        ← IsScalarTower.algebraMap_smul T, h, IsScalarTower.algebraMap_smul] }
  let f := i.liftBaseChange S
  refine ⟨(AdicCompletion.ofLinearEquiv I V).symm.toLinearMap.comp
    ((AdicCompletion.map I f).restrictScalars S), fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply,
    AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of, LinearMap.liftBaseChange_one_tmul]
  rfl

end Completion

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "H" m:arg => ModuleCat.carrier (homology (K) m)
local notation "r" => pullbackCoordinate G R p
local notation "Ω" => KaehlerDifferential A₀ R
local notation "P" => Ideal.span {(p.val : C)}
local notation "act" n:arg => RingHom.comp (AlgHom.toRingHom (markedAction D n)) r

section Algebraic

private theorem differentials :
    let := Module.compHom (H 1) (act 1)
    ∃ f : Ω →ₗ[R] (H 1), ∀ x : R, f (KaehlerDifferential.D A₀ R x) = beta D (r x) := by
  let := (completedResidue G p).toAlgebra
  let := Module.compHom (H 1) (algebraMap A₀ C)
  let := Module.compHom (H 1) (act 1)
  let : IsScalarTower A₀ R (H 1) := IsScalarTower.of_algebraMap_smul fun c a => by
    change markedAction D 1 (r (algebraMap A₀ R c)) a = (algebraMap A₀ C c) • a
    rw [HodgeTateZero.pullback_scalar, (markedAction D 1).commutes]
    rfl
  let l : R →ₗ[A₀] (H 1) := {
    toFun := fun x => beta D (r x)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun c x => by
      change beta D (r (c • x)) = (algebraMap A₀ C c) • beta D (r x)
      rw [Algebra.smul_def, map_mul r, HodgeTateZero.pullback_scalar, ← Algebra.smul_def]
      exact (beta D).map_smul _ _ }
  let d := Derivation.mk' l (by
    intro x y
    change beta D (r (x*y)) = markedAction D 1 (r x) (beta D (r y)) +
      markedAction D 1 (r y) (beta D (r x))
    rw [map_mul, beta_leibniz])
  exact ⟨d.liftKaehlerDifferential, fun x => Derivation.liftKaehlerDifferential_comp_D d x⟩

private theorem algebraic (hD : D.IsAdamsDiagonal) (n : ℕ) :
    let := Module.compHom (H n) (act n)
    ∃ f : (⋀[R]^n Ω) →ₗ[R] (H n), ∀ v : Fin n → R,
      f (exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i))) =
        symbol D n (r ∘ v) := by
  let := Module.compHom (H 1) (act 1)
  let := Module.compHom (H n) (act n)
  obtain ⟨f,hf⟩ := differentials D
  let w := alternatingProducts E (structureMap D 1) (fun k => act k)
    (fun k t => cup_action_left D (Nat.add_comm 1 k) (r t))
    (fun k t => cup_action_right D (Nat.add_comm 1 k) (r t))
    f.toAddMonoidHom f.map_smul (fun x => cup_square D hD (f x)) n
  refine ⟨exteriorPower.alternatingMapLinearEquiv w, fun v => ?_⟩
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, symbol_apply]
  exact congrArg (products E (structureMap D 1) n) (funext fun i => hf (v i))

end Algebraic

section Continuous

local notation "W" n:arg => AdicCompletion P (C ⊗[A₀] (⋀[R]^n Ω))

private theorem continuous_exists (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    letI : Algebra R Y := (r).toAlgebra
    let := Module.compHom (H n) (markedAction D n).toRingHom
    ∃ (σ : W n →ₗ[C] (H n)) (z : W n →ₗ[C] (Y ⊗[R] (⋀[R]^n Ω)))
      (g : Y ⊗[R] (⋀[R]^n Ω) →ₗ[Y] (H n)),
      (∀ x, z (AdicCompletion.of P _ (1 ⊗ₜ[A₀] x)) = 1 ⊗ₜ[R] x) ∧
      (∀ v : Fin n → R, g (1 ⊗ₜ[R]
        exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i))) =
          symbol D n (r ∘ v)) ∧
      ∀ x, σ x = g (z x) := by
  let := (completedResidue G p).toAlgebra
  let : Algebra.Smooth A₀ R := V.smooth
  let : Algebra R Y := (r).toAlgebra
  let : IsAdicComplete ((P).map (algebraMap C Y)) Y := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact HodgeTateZero.pullback_complete R p
  have : Module.Projective R Ω := Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective R (⋀[R]^n Ω) := exteriorPower.instProjective n
  obtain ⟨z,hz⟩ := base_change (k := A₀) (R := R) (T := Y) (M := ⋀[R]^n Ω) P
    (fun c => HodgeTateZero.pullback_scalar R p c)
  let := Module.compHom (H n) (act n)
  let := Module.compHom (H n) (markedAction D n).toRingHom
  let : IsScalarTower R Y (H n) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower C Y (H n) := IsScalarTower.of_algebraMap_smul fun c x => by
    change markedAction D n (algebraMap C Y c) x = c • x
    rw [(markedAction D n).commutes]
    rfl
  obtain ⟨f,hf⟩ := algebraic D hD n
  refine ⟨((f.liftBaseChange Y).restrictScalars C).comp z, z, f.liftBaseChange Y, hz,
    fun v => ?_, fun _ => rfl⟩
  rw [LinearMap.liftBaseChange_one_tmul, hf]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The oriented affine comparison map in
all degrees, on the completed base change of the exterior power. -/
def continuous (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    W n →ₗ[C] (H n) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  (continuous_exists D hD n).choose

/-- The map factors through finite projective forms over Y. In particular
the extension is specified even when Hⁿ is not known to be Hausdorff. -/
theorem continuous_factors (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    letI : Algebra R Y := (r).toAlgebra
    let := Module.compHom (H n) (markedAction D n).toRingHom
    ∃ (z : W n →ₗ[C] (Y ⊗[R] (⋀[R]^n Ω))) (g : Y ⊗[R] (⋀[R]^n Ω) →ₗ[Y] (H n)),
      (∀ x, z (AdicCompletion.of P _ (1 ⊗ₜ[A₀] x)) = 1 ⊗ₜ[R] x) ∧
      (∀ v : Fin n → R, g (1 ⊗ₜ[R]
        exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i))) =
          symbol D n (r ∘ v)) ∧
      ∀ x, continuous D hD n x = g (z x) :=
  letI : Algebra A₀ C := (completedResidue G p).toAlgebra
  (continuous_exists D hD n).choose_spec

theorem continuous_apply (hD : D.IsAdamsDiagonal) (n : ℕ) (t : R) (v : Fin n → R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    continuous D hD n (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
      (t • exteriorPower.ιMulti R n (fun i => KaehlerDifferential.D A₀ R (v i))))) =
        markedAction D n (r t) (symbol D n (r ∘ v)) := by
  let := (completedResidue G p).toAlgebra
  let : Algebra R Y := (r).toAlgebra
  let := Module.compHom (H n) (markedAction D n).toRingHom
  obtain ⟨z,g,hz,hg,he⟩ := continuous_factors D hD n
  rw [he, hz, TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul Y, map_smul, hg]
  rfl

/-- Agreement on the entire completed module in degree one. -/
theorem continuous_one (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    continuous D hD 1 = oriented D := by
  let := (completedResidue G p).toAlgebra
  have := homology_separated D hD
  apply forms_ext (p.val : C)
  intro t x
  exact (continuous_apply D hD 1 t (fun _ => x)).trans
    ((congrArg (markedAction D 1 (r t)) (symbol_single D _)).trans (oriented_apply D t x).symm)

end Continuous

end Masullo.ADIV.PrimeComparison.HodgeTateCup
