module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.ULift
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! Complete II.3.8.4.1. The cone projection detects integral constants
which survive reduction modulo p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Fields

open CategoryTheory Category Pretriangulated CochainComplex DerivedCategory
open PrimeComparison.FiniteFixed

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

private theorem divisible (p : ℕ) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : (derivedReduction p).map (Q.map f) = 0) :
    ∃ g : Q.obj K ⟶ Q.obj L, Q.map f = p • g := by
  have hz : Q.map ((reduction p).map f) = 0 := by
    have e := (derivedReductionIso p).hom.naturality f
    simp only [Functor.comp_map, h, Limits.zero_comp] at e
    rw [← cancel_epi ((derivedReductionIso p).hom.app K), Limits.comp_zero, e]
  have eq : mappingCone.inr (p • 𝟙 K) ≫ (reduction p).map f = f ≫ mappingCone.inr (p • 𝟙 L) :=
    (mappingCone.triangleMap _ _ f f (by simp)).comm₂
  have hz' : Q.map f ≫ Q.map (mappingCone.inr (p • 𝟙 L)) = 0 := by
    rw [← Functor.map_comp, ← eq, Functor.map_comp, hz, Limits.comp_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
    (mappingCone_triangle_distinguished (p • 𝟙 L)) (Q.map f) hz'
  change Q.obj K ⟶ Q.obj L at g
  change Q.map f = g ≫ Q.map (p • 𝟙 L) at hg
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, comp_id] at hg
  exact ⟨g, hg⟩

/-- A morphism of degree-zero objects which is not divisible by p
has nonzero derived reduction. -/
public theorem survives (p : ℕ) {M N : C} (a : M ⟶ N) (ha : ∀ b : M ⟶ N, a ≠ p • b) :
    (derivedReduction p).map ((DerivedCategory.singleFunctor C 0).map a) ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := divisible p ((CochainComplex.singleFunctor C 0).map a) h
  let S := DerivedCategory.singleFunctor C 0
  change S.map a = p • g at hg
  apply ha (S.preimage g)
  apply S.map_injective
  rw [Functor.map_nsmul, Functor.map_preimage, hg]

end Masullo.ADIV.Interpolation.NearbyCycles.Fields
