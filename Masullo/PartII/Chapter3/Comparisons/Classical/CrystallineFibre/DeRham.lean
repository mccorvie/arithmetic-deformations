module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Completion
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Envelope
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The ordinary smooth lift, its de Rham complex and its derived completion. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open CategoryTheory HomologicalComplex
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

private theorem smooth_forms_regular {T L : Type u} [CommRing T] [CommRing L]
    [Algebra T L] [Algebra.Smooth T L] {r : T} (hr : IsLeftRegular r) (n : ℕ) :
    IsSMulRegular ((KaehlerDifferential.deRhamComplex T L).X n) r := by
  have : Module.Projective L (⋀[L]^n (KaehlerDifferential T L)) :=
    exteriorPower.instProjective n
  have : Module.Flat L (⋀[L]^n (KaehlerDifferential T L)) := Module.Flat.of_projective
  have : Module.Flat T (⋀[L]^n (KaehlerDifferential T L)) := Module.Flat.trans T L _
  exact Module.Flat.isSMulRegular_of_isRegular (M := ⋀[L]^n (KaehlerDifferential T L))
    (isLeftRegular_iff_isRegular.mp hr)

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] (p : Nat.Primes)
local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "k" => S ⧸ pI S

variable (N : Normalization G) (V : Chart G R)

include N in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The lift in the affine comparison has
the specified ordinary fibre. Both its S-map and its R-map are fixed. -/
theorem crystallineLift_fibre (W : CrystallineFibre G R p) :
    letI := (ρ).toAlgebra
    ∃ e : (L ⧸ pI L) ≃+* (R ⧸ pI R),
      (∀ s : S, e (Ideal.Quotient.mk _ (algebraMap S L s)) = W.residue s) ∧
      ∀ x : R, e (Ideal.Quotient.mk _ (1 ⊗ₜ[A₀] x)) = Ideal.Quotient.mk _ x := by
  let := (ρ).toAlgebra
  obtain ⟨e, he, hw⟩ := crystallineBase_affineFibre p N R
  have h : pI L = (pI S).map (algebraMap S L) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let c := Algebra.TensorProduct.quotIdealMapEquivQuotTensor L (pI S)
  let d := Algebra.TensorProduct.cancelBaseChange A₀ S S k R
  let i := ((Ideal.quotEquivOfEq h).trans c.toRingEquiv).trans d.toRingEquiv
  have hi (s : S) (x : R) :
      i (Ideal.Quotient.mk _ (s ⊗ₜ[A₀] x)) = Ideal.Quotient.mk (pI S) s ⊗ₜ[A₀] x := by
    change d (c (Ideal.Quotient.mk _ (s ⊗ₜ[A₀] x))) = _
    dsimp only [d]
    rw [Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk,
      Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl
  refine ⟨i.trans e.symm, fun s => e.symm_apply_eq.mpr ?_, fun x => e.symm_apply_eq.mpr ?_⟩
  · exact (hi s 1).trans ((hw W).2 s).symm
  · exact (hi 1 x).trans (by rw [map_one, he]; rfl)

include V in
/-- Smoothness of the precise tensor product used in the comparison. -/
theorem crystallineLift_smooth :
    letI := (ρ).toAlgebra
    Algebra.Smooth S L := by
  let := (ρ).toAlgebra
  have := V.smooth
  infer_instance

local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "emb" => ComplexShape.embeddingUpNat
local notation "comp" => completionFunctor (pI S) (Submodule.fg_span_singleton _)
local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)

include V N in
/-- Regularity of p on every differential form of the smooth lift. -/
theorem crystallineLift_regular :
    letI := (ρ).toAlgebra
    ∀ n, IsSMulRegular ((ΩL).X n) (p.val : S) := by
  let := (ρ).toAlgebra
  have := crystallineLift_smooth p V
  exact smooth_forms_regular («L» := L) (crystallineBase_regular p N)

include V N in
/-- Paper: Complete Equation (II.3.8.2.3), p. 208. The precise derived completion on the
right is the complex of completed forms with the completed differential. -/
theorem crystallineLift_completion :
    letI := (ρ).toAlgebra
    ∃ e : (comp).obj (DerivedCategory.Q.obj ((ΩL).extend emb)) ≅
        DerivedCategory.Q.obj (((hat).obj ΩL).extend emb),
      (completionUnit (pI S) (Submodule.fg_span_singleton _)).app _ ≫ e.hom =
        DerivedCategory.Q.map (extendMap (principalCochainUnit (p.val : S) ΩL) emb) := by
  let := (ρ).toAlgebra
  exact derivedCompletion_termwise (p.val : S) ΩL (crystallineLift_regular p N V)

variable {p N V} (W : CrystallineFibre G R p) (D : MarkedDiagram N V p)
local notation "PD" => Functor.obj (affineCochains S) (CrystallineFibre.diagram N W V)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)
local notation "raw" => Functor.obj (scalarExtension (Ideal.Quotient.mk IB))
  (affineComplex (MarkedDiagram.algebras D))

/-- It suffices to resolve the two explicit complexes by a common complex of
p-regular modules and check both maps after ordinary reduction modulo p.
No completeness of the common resolution is needed. -/
theorem affine_crystalline_of_reduced_span (hD : D.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    ∀ (P : CochainComplex (ModuleCat.{u} S) ℕ) (_ : ∀ n, IsSMulRegular (P.X n) (p.val : S))
      (f : P ⟶ PD) (g : P ⟶ (hat).obj ΩL),
      QuasiIso ((red).map f) → QuasiIso ((red).map g) →
      Nonempty (raw ≅ (comp).obj (DerivedCategory.Q.obj ((ΩL).extend emb))) := by
  let := (ρ).toAlgebra
  intro P hp f g hf hg
  have hd (n : ℕ) :
      IsAdicComplete (pI S) ((PD).X n) ∧ IsSMulRegular ((PD).X n) (p.val : S) :=
    crystallineChart_terms W D hD ⦋n⦌
  obtain ⟨i, _⟩ := derivedCompletion_of_reduction (p.val : S) f hp
    (fun n => (hd n).2) (fun n => (hd n).1) hf
  obtain ⟨j, _⟩ := derivedCompletion_of_reduction (p.val : S) g hp
    (fun n => (crystallineLift_regular p N V n).adicCompletion)
    (fun _ => AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)) hg
  obtain ⟨e, _⟩ := crystallineLift_completion p N V
  exact ⟨crystallineEnvelopeIso W D hD ≪≫ i.symm ≪≫ j ≪≫ e.symm⟩

end Masullo.ADIV.PrimeComparison
