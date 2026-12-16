module

public import Masullo.AppendixB.CohomologyInterfaces
public import Masullo.AppendixA.SingularComparison.FreeDeRhamCriterion
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs
public import StacksFrontier.AlgebraicGeometry.Cohomology.DerivedSections
public import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms
import Masullo.AppendixB.CohomologyGeometry_Imports

/-! Complete (2026-12-13), §B.4, pp. 610–612. Geometric inputs for the conditional
cohomological deductions. The definition of an étale functor with rational `ℓ`-adic coefficients,
its comparison maps, and the construction of cycle class maps are separate obligations. -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NumberField
open Opposite Masullo.ADI.Scholze Masullo.ADIII Stacks.Chow
open scoped AlgebraicGeometry TensorProduct

variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Paper: Complete (B.4.1.1), p. 610. The complex fibre of `X` through the chosen embedding
of the algebraic closure, with its structure map to `Spec ℂ`. -/
@[expose] def complexGenericFiberMap (X : SmoothProjectiveFullLambdaScheme F) (ι : Ω →+* ℂ) :=
  pullback.snd (X.scheme ↘ specA F)
    (Spec.map (CommRingCat.ofHom ι) ≫ specOmegaToSpecA F Ω)

/-- Paper: Complete (B.4.1.1), p. 610. The base-field automorphism whose pullback gives the Galois
action on geometric generic cohomology. -/
@[expose] def geomGenericGaloisMap (X : SmoothProjectiveFullLambdaScheme F) (σ : Gal(Ω/F)) :
    geomGenericFiber F Ω X.scheme ⟶ geomGenericFiber F Ω X.scheme :=
  pullback.map (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
    (X.scheme ↘ specA F) (specOmegaToSpecA F Ω)
    (𝟙 _) (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by
      let a : specOmega Ω ⟶ specOmega Ω := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
      have hh : CommRingCat.ofHom (algebraMap F Ω) ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom =
          CommRingCat.ofHom (algebraMap F Ω) := by
        ext x
        exact σ.commutes x
      have h' : specOmegaToSpecF F Ω =
          Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫ specOmegaToSpecF F Ω :=
        (congrArg Spec.map hh).symm.trans (Spec.map_comp _ _)
      exact (Category.comp_id (specOmegaToSpecA F Ω)).trans
        ((congrArg (fun f : specOmega Ω ⟶ specF F ↦ f ≫ specFToSpecA F) h').trans
         (Category.assoc a (specOmegaToSpecF F Ω) (specFToSpecA F))))

/-- Paper: Complete Theorem B.4.2.1, p. 611. The cycle groups over an intermediate field use its
actual generic fibre and the zero dimension function on the spectrum of that field. -/
structure ChowFiber (X : SmoothProjectiveFullLambdaScheme F) (K : IntermediateField F Ω) where
  /-- The base for Stacks Chow groups. -/
  base : ChowSituation.{0}
  /-- The base scheme is the spectrum of the intermediate field. -/
  baseIso : specOmega K ≅ base.S
  /-- Over a field the dimension function is zero. -/
  dimensionFunction_eq_zero : ∀ z, base.dimensionFunction z = 0
  /-- This is the base change of the finite-type structure morphism of `X`. -/
  finiteType : LocallyOfFiniteType
    (pullback.snd (X.scheme ↘ specA F) (specOmegaToSpecA F K) ≫ baseIso.hom)

/-- Paper: Complete Theorem B.4.2.1, p. 611. The structure map of the fibre used for Chow groups. -/
@[expose] def ChowFiber.map {X : SmoothProjectiveFullLambdaScheme F}
    {K : IntermediateField F Ω} (B : ChowFiber F Ω X K) :=
  pullback.snd (X.scheme ↘ specA F) (specOmegaToSpecA F K) ≫ B.baseIso.hom

instance instLocallyOfFiniteTypeChowFiberMapAppendixB
    {X : SmoothProjectiveFullLambdaScheme F} {K : IntermediateField F Ω}
    (B : ChowFiber F Ω X K) : LocallyOfFiniteType B.map :=
  B.finiteType

/-- Paper: Complete Theorem B.4.2.1, pp. 611–612. Geometric cycle class maps supplied as inputs,
with domains the rationalized Chow groups of the actual intermediate-field fibres and targets
the rational singular cohomology of the complex fibre and the chosen `ℓ`-adic cohomology functor.
The étale maps take values in the underlying modules of the Tate twists. The comparison below
imposes the fixed-subspace condition at the narrow Hilbert class field. -/
structure GeometricCycleClasses (X : SmoothProjectiveFullLambdaScheme F) (ι : Ω →+* ℂ)
    (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]) where
  /-- Dimension of the geometric generic fibre. -/
  dimension : ℕ
  /-- This is the Krull dimension of the actual geometric fibre. -/
  dimension_eq : topologicalKrullDim (geomGenericFiber F Ω X.scheme) = dimension
  /-- Chow groups are taken over each of the indicated intermediate fields. -/
  fibre : ∀ K : IntermediateField F Ω, ChowFiber F Ω X K
  /-- Betti cycle class, after passing from the fibre over `K` to the complex fibre. -/
  betti : ∀ (K : IntermediateField F Ω) (r : ℕ),
    (ℚ ⊗[ℤ] chowGroup (fibre K).base (fibre K).map ((dimension : ℤ) - r)) →ₗ[ℚ]
      (ℚ ⊗[ℤ] ↥(singularCohomologyInt (complexPointSpace (complexGenericFiberMap F Ω X ι)) (2 * r)))
  /-- Étale cycle class on the geometric fibre in the Tate twist, with its underlying module
  identified using the chosen coefficients. -/
  etale : ∀ (K : IntermediateField F Ω) (r : ℕ),
    (ℚ_[ℓ] ⊗[ℚ] (ℚ ⊗[ℤ] chowGroup (fibre K).base (fibre K).map ((dimension : ℤ) - r))) →ₗ[ℚ_[ℓ]]
      (H (2 * r)).obj (op (geomGenericFiber F Ω X.scheme))
  /-- The fundamental cycle of the whole fibre has nonzero Betti and étale classes in degree zero. -/
  fundamentalClass_nonzero : ∀ K,
    let B := fibre K
    let z : ℚ ⊗[ℤ] chowGroup B.base B.map ((dimension : ℤ) - (0 : ℕ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] QuotientAddGroup.mk
        (cycleAssociatedToClosedSubscheme B.base B.map (𝟙 _) ((dimension : ℤ) - (0 : ℕ)))
    betti K 0 z ≠ 0 ∧ etale K 0 ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] z) ≠ 0
  /-- Base extension of cycles to a larger field preserves their Betti classes. -/
  betti_range_mono : ∀ K L, K ≤ L → ∀ r, LinearMap.range (betti K r) ≤ LinearMap.range (betti L r)

/-- Paper: Complete (B.4.1.1)–(B.4.1.2), p. 610, and Theorem B.4.2.1, pp. 611–612.
The comparison identifies the lift and Galois operators with pullback in the supplied functor `H`
and uses one Betti embedding to compute Hodge numbers by derived sections of differential forms.
The cycle class fields express compatibility with the supplied maps in `GeometricCycleClasses`.
The choice of `H` and normalization of the cycle maps in positive codimension are external inputs. -/
structure RealizesB4 {P : PadicHodgeTheory F Ω ℓ} {X : SmoothProjectiveFullLambdaScheme F}
    (c : CohomologyRealization F Ω ℓ P X) (ι : Ω →+* ℂ)
    (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ])
    (cycles : GeometricCycleClasses F Ω ℓ X ι H) where
  /-- Identification with the supplied functor on the geometric generic fibre. -/
  genericIso : ∀ i, (c.etaleCoh i).carrier ≃ₗ[ℚ_[ℓ]] (H i).obj (op (geomGenericFiber F Ω X.scheme))
  /-- The ideal action is induced by pullback along the geometric lift. -/
  lift_compat : ∀ i a x, genericIso i (c.psiPullback i a x) =
    ((H i).map (geomGenericFiberEndo F Ω (X.lambda.psi a)).op).hom (genericIso i x)
  /-- The Galois action is pullback along the base-field automorphism. -/
  galois_compat : ∀ i σ x, genericIso i ((c.etaleCoh i).action σ x) =
    ((H i).map (geomGenericGaloisMap F Ω X σ).op).hom (genericIso i x)
  /-- The lower arrow of (B.4.1.2) is pullback along the base extension of the residue lift,
  which is the residue-field power Frobenius by the full `Λ` condition. -/
  special : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) →
    letI : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let K := AlgebraicClosure (𝓞 F ⧸ v.asIdeal)
    let f := residueFiberEndo F (X.lambda.psi (primeIdeal v)) v
    let p := pullback.snd (X.scheme ↘ specA F) (specResidueToSpecA F v)
    ∃ hf : f ≫ p = p, ∀ i, ∃ e : c.specialCoh v i ≃ₗ[ℚ_[ℓ]]
      (H i).obj (op (geomResidueFiber F X.scheme v K)),
      ∀ x, e (c.specialFrob v i x) = ((H i).map (geomResidueFiberEndo F v K f hf).op).hom (e x)
  /-- Identification with rationalized singular cohomology of the complex points. -/
  bettiIso : ∀ i, c.bettiCoh i ≃ₗ[ℚ]
    (ℚ ⊗[ℤ] ↥(singularCohomologyInt (complexPointSpace (complexGenericFiberMap F Ω X ι)) i))
  /-- Hodge numbers are finite coherent cohomology dimensions on the same complex fibre. -/
  hodge : ∀ a b : ℕ,
    let p := complexGenericFiberMap F Ω X ι
    let M := (ModuleCat.restrictScalars.{0}
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop).hom).obj
      (((Stacks.Cohomology.sectionsFunctor _ ⊤).rightDerived b).obj
        (p.relativeDifferentialForms (a : ℤ)))
    Module.Finite ℂ M ∧ c.hodgeNumber a b = Module.finrank ℂ M
  /-- Comparison with the actual Chow group over each intermediate field. -/
  chowIso : ∀ K r, c.chowGroup K r ≃ₗ[ℚ]
    (ℚ ⊗[ℤ] chowGroup (cycles.fibre K).base (cycles.fibre K).map ((cycles.dimension : ℤ) - r))
  /-- Compatibility with geometric Betti cycle classes in each codimension and over each field. -/
  betti_cycle_compat : ∀ K r z,
    bettiIso (2 * r) (c.cycleMapBetti K r z) = cycles.betti K r (chowIso K r z)
  /-- Compatibility with the étale cycle map at the narrow Hilbert class field. -/
  etale_cycle_compat : ∀ r (z : c.chowGroup (narrowHilbertClassField F Ω) r),
    genericIso (2 * r) (c.cycleMapEtale r ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] z)).val =
      cycles.etale (narrowHilbertClassField F Ω) r
        ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] chowIso (narrowHilbertClassField F Ω) r z)
  /-- Étale cohomology vanishes above twice the dimension of the geometric generic fibre. -/
  degree_bound : ∀ i, 2 * cycles.dimension < i → Subsingleton (c.etaleCoh i).carrier

/-- Paper: Complete §B.4.1–§B.4.2, pp. 610–612. For the fixed étale functor and Betti embedding,
a single choice of local comparison theory is made before constructing compatible data on each
smooth projective full `Λ`-scheme. This is an input for the geometric application. -/
@[expose] def JointGeometricInputs (ι : Ω →+* ℂ)
    (H : ℕ → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ_[ℓ]) : Prop :=
  ∃ P : PadicHodgeTheory F Ω ℓ, ∀ X : SmoothProjectiveFullLambdaScheme F,
    ∃ (c : CohomologyRealization F Ω ℓ P X) (cycles : GeometricCycleClasses F Ω ℓ X ι H),
      Nonempty (RealizesB4 F Ω ℓ c ι H cycles)

end Masullo.AppendixB
