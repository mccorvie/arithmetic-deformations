module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Map
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Coefficients

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. Naturality of the completed
comparison along the restrictions of the marked diagrams of §5.1. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Restriction

variable {k S R T : Type u} [CommRing k] [CommRing S] [CommRing R] [CommRing T]
    [Algebra k S] [Algebra k R] [Algebra k T] (P : Ideal S) (ρ : R →ₐ[k] T)
local notation "E" X:arg => ⋀[X]^1 (KaehlerDifferential k X)
local notation "F" X:arg => AdicCompletion P (S ⊗[k] E X)

private def changeForms : E R →ₗ[k] E T :=
  letI := ρ.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  let e := (exteriorPower.oneEquiv R (KaehlerDifferential k R)).toLinearMap
  let f := (exteriorPower.oneEquiv T (KaehlerDifferential k T)).symm.toLinearMap
  (f.restrictScalars k).comp (((KaehlerDifferential.map k k R T).comp e).restrictScalars k)

private theorem changeForms_apply (t x : R) :
    changeForms ρ (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x)) =
      ρ t • exteriorPower.ιMulti T 1 (fun _ => KaehlerDifferential.D k T (ρ x)) := by
  let := ρ.toAlgebra
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  unfold changeForms
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
    LinearEquiv.coe_toLinearMap, exteriorPower.oneEquiv_ιMulti, KaehlerDifferential.map_D]
  apply (exteriorPower.oneEquiv T (KaehlerDifferential k T)).symm_apply_eq.mpr
  rw [map_smul, exteriorPower.oneEquiv_ιMulti]
  exact (algebraMap_smul T t _).symm

/-- Pullback on one-forms followed by base change and p-adic completion. -/
def restrictForms : F R →ₗ[S] F T :=
  (AdicCompletion.map P ((changeForms ρ).baseChange S)).restrictScalars S

theorem restrictForms_apply (t x : R) :
    restrictForms P ρ (AdicCompletion.of _ _ (1 ⊗ₜ[k]
      (t • exteriorPower.ιMulti R 1 (fun _ => KaehlerDifferential.D k R x)))) =
    AdicCompletion.of _ _ (1 ⊗ₜ[k]
      (ρ t • exteriorPower.ιMulti T 1 (fun _ => KaehlerDifferential.D k T (ρ x)))) := by
  rw [restrictForms, LinearMap.restrictScalars_apply, AdicCompletion.map_of,
    LinearMap.baseChange_tmul, changeForms_apply]

end Restriction

section Diagrams

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (GlobalPrism.J G p)
local notation "C" => B ⧸ J
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "dₚ" => algebraMap A B (N.d p)
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "K" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D ⋙ cartierFibre J)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion I (C ⊗[A₀] Ω)
local notation "L" => linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(1 : ℤ))

variable {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {V' : Chart G R'}
    (D' : MarkedDiagram N V' p)
    (ρ : R →ₐ[A ⧸ G.I] R')

local notation "K'" => Functor.obj (affineCochains C) (MarkedDiagram.algebras D' ⋙ cartierFibre J)
local notation "g" f:arg =>
  CategoryTheory.Functor.map (affineCochains C) (Functor.whiskerRight f (cartierFibre J))

/-- Marking compatibility gives naturality on H⁰ before taking the Bockstein. -/
theorem structureMap_natural (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (y : Y) :
    homologyMap (g f) 0 (structureMap D y) = structureMap D' (a y) := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((m 0) y)
  apply (ModuleCat.mono_iff_injective ((K').homologyι 0)).mp inferInstance
  rw [fibreHomologyMap_apply J D.algebras f 0 _ w (by
        rw [fibreProjection_apply, structureMap_apply, hw]),
    fibreProjection_apply, structureMap_apply, (hf ⦋0⦌).2.1 y w hw.symm]

/-- Bocksteins commute with restriction of marked resolutions. -/
theorem beta_natural (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (y : Y) :
    homologyMap (g f) 1 (beta D y) = beta D' (a y) := by
  rw [beta_eq, beta_eq]
  exact (fibreBockstein_naturality J D.algebras f dₚ (equation N p) (markedGenerator_regular D)
    (markedGenerator_regular D') 0 (structureMap D y)).trans (congrArg _
      (structureMap_natural D D' ρ f a hρ hf y))

private theorem action_natural (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (y : Y) (c : (K).homology 1) :
    homologyMap (g f) 1 (markedAction D 1 y c) =
      markedAction D' 1 (a y) (homologyMap (g f) 1 c) := by
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective ((m 1) y)
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective ((K).pOpcycles 1)).mp inferInstance
    ((K).homologyι 1 c)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective («I» := (J).map (algebraMap B (U 1))) v
  have hx : (K).homologyι 1 (markedAction D 1 y c) = fibreProjection J D.algebras 1 (w*z) := by
    rw [markedAction_apply D 1 y _ _ hv.symm, fibreProjection_apply, map_mul, hw]
  apply (ModuleCat.mono_iff_injective ((K').homologyι 1)).mp inferInstance
  have h := fibreHomologyMap_apply J D.algebras f 1 c z (by rw [fibreProjection_apply, hv])
  rw [fibreProjection_apply] at h
  rw [fibreHomologyMap_apply J D.algebras f 1 _ _ hx, fibreProjection_apply,
    markedAction_apply D' 1 _ _ _ h, (hf ⦋1⦌).2.1 y w hw.symm, map_mul, map_mul]

/-- The coordinate condition follows from compatibility of the markings
and of the labelled lifts. -/
theorem restriction_coordinate (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p) (hD' : D'.IsAdamsDiagonal)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f)
    (x : R) : a (r x) = pullbackCoordinate G R' p (ρ x) := by
  have hx : x ∈ Algebra.adjoin A₀ (V.generators : Set R) := V.generate.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    apply adams_mark_injective D' hD'
    let i : V.generators := ⟨x,hx⟩
    refine ((hf ⦋0⦌).2.1 _ _ (D.residue ⦋0⦌ (0,i)).symm).trans ?_
    rw [(hf ⦋0⦌).2.2]
    exact D'.residue ⦋0⦌ _
  | algebraMap v =>
    rw [HodgeTateZero.pullback_scalar, a.commutes, ρ.commutes, HodgeTateZero.pullback_scalar]
  | add x y _ _ x' y' => rw [map_add, map_add, x', y', map_add, map_add]
  | mul x y _ _ x' y' => rw [map_mul, map_mul, x', y', map_mul, map_mul]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The oriented comparison on all
continuous one-forms commutes with restriction to an Adams diagonal. -/
theorem oriented_natural (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p) (hD' : D'.IsAdamsDiagonal)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W, homologyMap (g f) 1 (oriented D x) =
      oriented D' (restrictForms (k := A₀) (S := C) (R := R) (T := R') I ρ x) := by
  let : Algebra A₀ C := (completedResidue G p).toAlgebra
  have ha := restriction_coordinate D D' ρ f a hD' hρ hf
  have := homology_separated D' hD'
  have he : (homologyMap (g f) 1).hom.comp (oriented D) =
      (oriented D').comp (restrictForms (k := A₀) (S := C) (R := R) (T := R') I ρ) := by
    apply forms_ext
    intro t x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictForms_apply, oriented_apply,
      oriented_apply]
    exact (action_natural D D' ρ f a hρ hf _ _).trans (by
      rw [beta_natural D D' ρ f a hρ hf, ha, ha])
  exact LinearMap.congr_fun he

/-- The comparison, including the dual conormal, commutes with restriction.
The target maps are expressed through the diagonal fibre identifications. -/
theorem comparison_natural (f : D.algebras ⟶ D'.algebras)
    (a : Y →ₐ[C] adamsPullback G R' p) (hD' : D'.IsAdamsDiagonal)
    (hρ : ∀ v ∈ V.generators, ρ v ∈ V'.generators) (hf : Restricts ρ hρ a D D' f) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W ⊗[C] L, homologyMap (g f) 1 ((diagonalFibreHomologyIso D 1).hom (comparison D x)) =
      (diagonalFibreHomologyIso D' 1).hom (comparison D'
        ((restrictForms (k := A₀) (S := C) (R := R) (T := R') I ρ).rTensor L x)) := by
  let := (completedResidue G p).toAlgebra
  intro x
  let s := (restrictForms (k := A₀) (S := C) (R := R) (T := R') I ρ).rTensor L
  let u := (homologyMap (g f) 1).hom.toAddMonoidHom.comp
    ((diagonalFibreHomologyIso D 1).hom.hom.toAddMonoidHom.comp (comparison D).toAddMonoidHom)
  let v := (diagonalFibreHomologyIso D' 1).hom.hom.toAddMonoidHom.comp
    ((comparison D').toAddMonoidHom.comp s.toAddMonoidHom)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (u.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (v.map_add x y).symm)
  | tmul w l =>
    rw [LinearMap.rTensor_tmul, comparison_tmul, comparison_tmul, map_smul,
      oriented_natural D D' ρ f a hD' hρ hf]

end Diagrams

end Masullo.ADIV.PrimeComparison.HodgeTateForms
