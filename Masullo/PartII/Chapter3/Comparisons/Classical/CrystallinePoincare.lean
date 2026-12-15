module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Presentation
import TauCeti.Algebra.Regular.NatCast

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.3.1, pp. 30–31 (Complete II.3.8.2.1, p. 208).
The ordinary PD Poincaré lemma for the given cochain map, and the
affine crystalline comparison for the Adams diagonal.

The auxiliary complex in column n uses n+1 vertices and differentiates
only the last. The cofaces other than the last preserve these derivatives.
Merging the last two vertices contracts each row. In columns n > 0,
PD integration identifies the vertical constants and kills higher cohomology.
The first column maps to the forms of the smooth lift by evaluation.

The connecting maps differentiate and then merge. On polynomial words
this produces the required ordered wedge. We identify the maps before
reduction so factorial regularity applies to the extension to divided powers. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison

open Crystalline CategoryTheory HomologicalComplex MvPolynomial
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {p : Nat.Primes}
    (N : Normalization G) (W : CrystallineFibre G R p) (V : Chart G R)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "I" => Ideal.span {(p.val : S)}
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation "L" => TensorProduct A₀ S R
local notation "ΩL" => KaehlerDifferential.deRhamComplex S L
local notation "𝓢" => CrystallineFibre.situation N W
local notation "ε" => CrystallineFibre.presentation N W V
local notation "x" => (fun t : V.generators => (1 ⊗ₜ[A₀] t.val : L))
local notation "PD" => Functor.obj (affineCochains S) (CrystallineFibre.diagram N W V)
local notation "hat" => Functor.mapHomologicalComplex
  (principalModuleCompletion (p.val : S)) (ComplexShape.up ℕ)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (p.val : S)) (ComplexShape.up ℕ)

/-- The ordered map on the ordinary PD diagonals is a quasi-isomorphism
after reduction modulo p. -/
public theorem crystallineOrdinaryForms_reduced_quasiIso :
    letI := (ρ).toAlgebra
    QuasiIso ((red).map (crystallineOrdinaryForms N W V)) := by
  let := (ρ).toAlgebra
  obtain ⟨w, hw, hw'⟩ := crystallineLift_fibre p N W
  let J := Ideal.span {(p.val : L)}
  let : Algebra (𝓢).A L := inferInstanceAs (Algebra S L)
  let e : L →ₐ[(𝓢).A] (𝓢).C :=
    { w.toRingHom.comp (Ideal.Quotient.mk J) with commutes' := hw }
  have hx : ε = e.comp (aeval x) := by
    ext t
    rw [AlgHom.comp_apply, aeval_X]
    exact (aeval_X (R := (𝓢).A) (S₁ := (𝓢).C)
      (fun y : V.generators => Ideal.Quotient.mk (Ideal.span {(p.val : R)}) y.val) t).trans
        (hw' t.val).symm
  have hgen : Algebra.adjoin S (Set.range x) = ⊤ := by
    have h : Set.range x = ((1 : S) ⊗ₜ[A₀] ·) '' (V.generators : Set R) := by
      ext z
      exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩⟩
    rw [h]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ V.generate
  have hv : Function.Surjective (aeval (R := S) x) := by
    rw [← AlgHom.range_eq_top, aeval_range, hgen]
  have hs : Algebra.Smooth (𝓢).A L := crystallineLift_smooth p V
  refine @Poincare.presentation 𝓢 _ _ ε L _ _ hs rfl ?_ x hv w ?_ (crystallineOrdinaryForms N W V)
    (crystallineOrdinaryForms_word N W V)
  · intro k
    exact (crystallineBase_regular p N).isSMulRegular.natCast_of_coprime_isUnit
      (crystallineBase_isUnit p N) (Nat.factorial_ne_zero k)
  · intro z
    exact (DFunLike.congr_fun hx z).symm

/-- The same test holds on the completed crystalline chart. -/
public theorem crystallineForms_reduced_quasiIso :
    letI := (ρ).toAlgebra
    QuasiIso ((red).map (crystallineForms N W V)) := by
  let := (ρ).toAlgebra
  exact (crystallineForms_reduction_iff N W V).mpr
    (crystallineOrdinaryForms_reduced_quasiIso N W V)

/-- Regularity on the Adams diagonal and completeness lift the
quasi-isomorphism to the completed forms for every chart. -/
public theorem crystallineForms_quasiIso :
    letI := (ρ).toAlgebra
    QuasiIso (crystallineForms N W V) := by
  let := (ρ).toAlgebra
  obtain ⟨_,Z,_,hZ⟩ := resolutions_exist N V p
  refine quasiIso_of_scalarReduction (p.val : S) _ ?_ ?_
    (crystallineForms_reduced_quasiIso N W V)
  · intro n
    have h : IsAdicComplete I ((PD).X n) ∧ IsSMulRegular ((PD).X n) (p.val : S) :=
      crystallineChart_terms W Z hZ ⦋n⦌
    have := h.1
    exact ⟨TauCeti.IsDerivedComplete.of_isAdicComplete, h.2⟩
  · intro n
    have : IsAdicComplete I (((hat).obj ΩL).X n) :=
      AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
    exact ⟨TauCeti.IsDerivedComplete.of_isAdicComplete,
      crystallineCompletedForms_regular N V n p.val p.property.ne_zero⟩

variable {N V} (Z : MarkedDiagram N V p)

/-- The specified map on the IB-fibre of the Adams diagram induces
an isomorphism on cohomology in every degree. -/
public theorem crystallineFibreForms_quasiIso (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    QuasiIso (crystallineFibreForms W Z hZ) := by
  let := (ρ).toAlgebra
  let i := (affineCochains S).mapIso (crystallineDiagramIso W Z hZ)
  have h : crystallineFibreForms W Z hZ = i.hom ≫ crystallineForms N W V := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (crystallineFibreForms_apply W Z hZ n z).trans
      (congrArg ((crystallineForms N W V).f n) (crystallineDiagramIso_apply W Z hZ ⦋n⦌ z).symm)
  rw [h]
  exact (quasiIso_iff_comp_left i.hom _).mpr (crystallineForms_quasiIso N W V)

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

local notation "emb" => ComplexShape.embeddingUpNat
local notation "comp" => completionFunctor I (Submodule.fg_span_singleton _)
local notation "raw" => Functor.obj (scalarExtension (Ideal.Quotient.mk IB))
  (affineComplex (MarkedDiagram.algebras Z))

/-- Paper: Complete Equation (II.3.8.2.3), p. 208. On the Adams diagonal the affine
crystalline specialization is the derived p-completion of the de Rham
complex of the ordinary smooth lift. -/
public theorem affine_crystalline_poincare (hZ : Z.IsAdamsDiagonal) :
    letI := (ρ).toAlgebra
    Nonempty (raw ≅ (comp).obj (DerivedCategory.Q.obj ((ΩL).extend emb))) := by
  let := (ρ).toAlgebra
  obtain ⟨W⟩ := crystallineFibre_exists (R := R) N p
  exact affine_crystalline_of_reduced_forms W Z hZ
    (crystallineOrdinaryForms_reduced_quasiIso N W V)

end Masullo.ADIV.PrimeComparison
