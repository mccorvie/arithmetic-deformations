module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Charts
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Adic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Completion
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Smooth.Flat

/-!
# Algebraic and continuous forms on the chart category

The algebraic row is the base change of exterior powers of differentials
along the completed residue map. Smoothness gives flatness of each
coefficient over the new base. Hence its derived sections followed by
derived completion give precisely the derived limit of continuous forms.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open AlgebraicGeometry CategoryTheory PrimeComparison HodgeTateCup
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Maps
variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (j : ℕ)
local notation "F" U:arg => ⋀[U]^j (KaehlerDifferential k U)

private theorem symbol_ext {M : Type u} [AddCommGroup M] [Module k M]
    (f g : (F R) →ₗ[k] M)
    (h : ∀ (t : R) (v : Fin j → R),
      f (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))) =
      g (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i)))) : f = g := by
  have aux (x : F R) : ∀ t : R, f (t • x) = g (t • x) := by
    have hx : x ∈ Submodule.span R (exteriorPower.ιMulti R j ''
        {a | Set.range a ⊆ Set.range (KaehlerDifferential.D k R)}) := by
      rw [exteriorPower.ιMulti_span_of_span _ _ _ (KaehlerDifferential.span_range_derivation _ _)]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      choose w hw using fun i => hv (Set.mem_range_self i)
      rw [show v = (fun i => KaehlerDifferential.D k R (w i)) from (funext hw).symm]
      exact fun t => h t w
    | zero => intro t; rw [smul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => intro t; rw [smul_add, map_add, map_add, hx, hy]
    | smul t x _ hx => intro a; rw [← mul_smul, hx]
  exact LinearMap.ext fun x => by simpa only [one_smul] using aux x 1

/-- Equality on pure tensors of differential symbols detects equality
of linear maps after any change of the base ring. -/
public theorem baseChange_ext {M : Type u} [AddCommGroup M] [Module S M]
    (a b : (S ⊗[k] F R) →ₗ[S] M)
    (h : ∀ (t : R) (v : Fin j → R),
      a (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i)))) =
      b (1 ⊗ₜ[k] (t • exteriorPower.ιMulti R j (fun i => KaehlerDifferential.D k R (v i))))) :
    a = b := by
  let := Module.compHom M (algebraMap k S)
  have : IsScalarTower k S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have e := symbol_ext j ((a.restrictScalars k).comp (TensorProduct.mk k S (F R) 1))
    ((b.restrictScalars k).comp (TensorProduct.mk k S (F R) 1)) h
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul t x =>
    have hx : a (1 ⊗ₜ[k] x) = b (1 ⊗ₜ[k] x) := LinearMap.congr_fun e x
    rw [show t ⊗ₜ[k] x = t • ((1 : S) ⊗ₜ[k] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, hx]

private theorem pull_id (ρ : R →ₐ[k] R) (h : ∀ x, ρ x = x) :
    pullForms ρ j = LinearMap.id := by
  apply symbol_ext
  intro t v
  simp only [pullForms_smul, pullForms_apply, h, LinearMap.id_apply]

private theorem pull_comp (ρ : R →ₐ[k] S) (τ : S →ₐ[k] T) (σ : R →ₐ[k] T)
    (h : ∀ x, σ x = τ (ρ x)) :
    pullForms σ j = (pullForms τ j).comp (pullForms ρ j) := by
  apply symbol_ext
  intro t v
  simp only [LinearMap.comp_apply, pullForms_smul, pullForms_apply, h]

private theorem completion_square (ρ : R →ₐ[k] T) (P : Ideal S) :
    (AdicCompletion.of P (S ⊗[k] F T)).comp ((pullForms ρ j).baseChange S) =
      (restrict ρ j P).comp (AdicCompletion.of P (S ⊗[k] F R)) := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul t x =>
    rw [show t ⊗ₜ[k] x = t • ((1 : S) ⊗ₜ[k] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, restrict_apply]

private theorem forms_flat [Algebra.Smooth k R] : Module.Flat S (S ⊗[k] F R) := by
  have : Module.Projective R (KaehlerDifferential k R) :=
    Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective R (F R) := exteriorPower.instProjective j
  have : Module.Flat R (F R) := Module.Flat.of_projective
  have : Module.Flat k (F R) := Module.Flat.trans k R _
  exact Module.Flat.baseChange k S _

end Maps

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) (p : Nat.Primes)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "P" => Ideal.span {(p.val : C)}
local notation "W" U:arg j:arg =>
  C ⊗[A₀] (⋀[chartRing f U]^j (KaehlerDifferential A₀ (chartRing f U)))

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Uncompleted affine
forms after base change along the Adams residue homomorphism. -/
@[expose] public def algebraicForms (j : ℕ) : DiagonalChart f ⥤ ModuleCat.{u} C :=
  letI := (completedResidue G p).toAlgebra
  { obj := fun U => ModuleCat.of C (W U j)
    map := fun i => ModuleCat.ofHom ((pullForms (chartMap f i) j).baseChange C)
    map_id := by
      intro U
      have h := pull_id j (chartMap f (𝟙 U)) (fun x => by
        change (X.presheaf.map (𝟙 (Opposite.op U.U))) x = x
        rw [X.presheaf.map_id]
        rfl)
      rw [h, LinearMap.baseChange_id]
      rfl
    map_comp := by
      intro U V Z i k
      have h := pull_comp j (chartMap f i) (chartMap f k) (chartMap f (i ≫ k)) (fun x => by
        let a := (show U.Refines V from leOfHom i).subset
        let b := (show V.Refines Z from leOfHom k).subset
        change (X.presheaf.map ((homOfLE a).op ≫ (homOfLE b).op)) x = _
        rw [X.presheaf.map_comp]
        rfl)
      rw [h, LinearMap.baseChange_comp]
      rfl }

variable [Smooth f]

/-- Completion on affine charts commutes with the specified pullbacks. -/
public def completeForms (j : ℕ) : algebraicForms f p j ⟶ chartForms f N p j where
  app U :=
    letI := (completedResidue G p).toAlgebra
    ModuleCat.ofHom (AdicCompletion.of P (W U j))
  naturality _ _ i := by
    let := (completedResidue G p).toAlgebra
    exact ModuleCat.hom_ext (completion_square j (chartMap f i) P)

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. Complete sections of
the algebraic forms in the derived category, or take derived sections
of the ordinary completions on charts. Both procedures give the same
row of the Hodge–Tate sequence. -/
public theorem forms_completion (j : ℕ) :
    Nonempty ((completionFunctor P (Submodule.fg_span_singleton _)).obj
      (derivedRow (algebraicForms f p j)) ≅ derivedRow (chartForms f N p j)) := by
  let := (completedResidue G p).toAlgebra
  have : IsNoetherianRing A := N.noetherian
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _
    (completedBaseEquiv G p).symm.toRingEquiv
  have flat (U : DiagonalChart f) : Module.Flat C (W U j) := by
    obtain ⟨V, _, _, _, _⟩ := resolutionDiagram_affine f N p U
    have := V.smooth
    exact forms_flat j
  apply complete_limit p.val (completeForms f N p j)
  · exact fun U => (adic_kernel_cokernel (p.val : C) (W U j)).1
  · exact fun U => (adic_kernel_cokernel (p.val : C) (W U j)).2
  · exact fun U => AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

end Masullo.ADIV.Interpolation.HodgeTateSpectral
