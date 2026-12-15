module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity.Criterion
public import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). Read the comparison at finite
precision as an isomorphism of towers in the derived category. Forgetting to
rational complexes suffices. A truncation is a split epimorphism there, hence
also after taking cohomology. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits DerivedCategory PrincipalTorsionTower
open StacksDraft.DerivedCategoryHomology
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_nat

section Rationalize

variable (A : Type) [CommRing A]

local notation "rat" => ModuleCat.restrictScalars (algebraMap ℤ A) ⋙
  ModuleCat.extendScalars (algebraMap ℤ ℚ)

/-- Tensoring over the integers with the rationals preserves finite limits. -/
theorem rat_exact :
    PreservesFiniteLimits (rat : ModuleCat.{0} A ⥤ ModuleCat.{0} ℚ) := by
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} (algebraMap ℤ ℚ)
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  infer_instance

attribute [local instance] rat_exact

/-- Rationalization over the integers on the derived category of `A`-modules. -/
@[expose] def rationalize :
    DerivedCategory (ModuleCat.{0} A) ⥤ DerivedCategory (ModuleCat.{0} ℚ) :=
  (rat : ModuleCat.{0} A ⥤ ModuleCat.{0} ℚ).mapDerivedCategory

private theorem rational_epi {U V : DerivedCategory (ModuleCat.{0} A)} (f : U ⟶ V)
    (hs : IsSplitEpi ((rationalize A).map f)) (i : ℤ) :
    Epi ((rat).map ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).map f)) := by
  let F : ModuleCat.{0} A ⥤ ModuleCat.{0} ℚ := rat
  have : IsSplitEpi (F.mapDerivedCategory.map f) := hs
  rw [map_homologyFunctor_map F i f]
  infer_instance

private theorem change_int_action {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (m : Module ℤ M) (n : Module ℤ N) (b : Module ℤ ℚ)
    (hs : letI := m
          letI := n
          letI := b
          ∃ f : M →ₗ[ℤ] N, (∀ x, f x = g x) ∧ Function.Surjective (f.lTensor ℚ)) :
    letI := AddCommGroup.toIntModule M
    letI := AddCommGroup.toIntModule N
    letI := AddCommGroup.toIntModule ℚ
    Function.Surjective (g.toIntLinearMap.lTensor ℚ) := by
  obtain rfl : AddCommGroup.toIntModule M = m := Subsingleton.elim _ _
  obtain rfl : AddCommGroup.toIntModule N = n := Subsingleton.elim _ _
  obtain rfl : AddCommGroup.toIntModule ℚ = b := Subsingleton.elim _ _
  obtain ⟨f, hf, hs⟩ := hs
  rwa [show g.toIntLinearMap = f from LinearMap.ext fun x => (hf x).symm]

private theorem rational_surj {M N : ModuleCat.{0} A} (g : M ⟶ N)
    (he : Epi ((rat).map g)) :
    Function.Surjective (g.hom.toAddMonoidHom.toIntLinearMap.lTensor ℚ) := by
  apply change_int_action _ (Module.compHom M (algebraMap ℤ A))
    (Module.compHom N (algebraMap ℤ A)) (Module.compHom ℚ (algebraMap ℤ ℚ))
  exact ⟨((ModuleCat.restrictScalars (algebraMap ℤ A)).map g).hom, fun _ => rfl,
    (ModuleCat.epi_iff_surjective _).mp he⟩

end Rationalize

section Polynomials

/-- Underlying rational complex of polynomials in `h` of degree at most `n`
with coefficients in `V`, adding the top coefficient as a summand. -/
@[expose] def polynomials (V : DerivedCategory (ModuleCat.{0} ℚ)) :
    ℕ → DerivedCategory (ModuleCat.{0} ℚ)
  | 0 => V
  | n+1 => polynomials V n ⊞ V

/-- Truncated polynomials with transition forgetting the highest coefficient. -/
@[expose] def polynomialTower (V : DerivedCategory (ModuleCat.{0} ℚ)) :
    ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} ℚ) :=
  Functor.ofOpSequence (X := polynomials V) (fun n => biprod.fst (X := polynomials V n) (Y := V))

private theorem polynomialTower_split (V : DerivedCategory (ModuleCat.{0} ℚ)) (n : ℕ) :
    IsSplitEpi ((polynomialTower V).map (homOfLE (Nat.le_succ n)).op) := by
  let f : ∀ m : ℕ, polynomials V (m+1) ⟶ polynomials V m :=
    fun m => biprod.fst (X := polynomials V m) (Y := V)
  change IsSplitEpi ((Functor.ofOpSequence f).map (homOfLE (Nat.le_succ n)).op)
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  change IsSplitEpi (biprod.fst (X := polynomials V n) (Y := V))
  exact IsSplitEpi.mk' ⟨biprod.inl, biprod.inl_fst⟩

private theorem split_of_iso {C : Type*} [Category* C] {T U : ℕᵒᵖ ⥤ C}
    (e : T ≅ U) {m n : ℕᵒᵖ} (f : m ⟶ n) (hs : IsSplitEpi (U.map f)) :
    IsSplitEpi (T.map f) := by
  rw [show T.map f = e.hom.app m ≫ U.map f ≫ e.inv.app n by
    rw [← Category.assoc, ← e.hom.naturality, Category.assoc, e.hom_inv_id_app, Category.comp_id]]
  infer_instance

end Polynomials

variable {A R : Type} [CommRing A] [CommRing R] (t : A)
  (K : DerivedCategory (ModuleCat.{0} A)) (L : DerivedCategory (ModuleCat.{0} R))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107, (I.3.5.5.2) after passage to global sections.
The derived rational comparisons commute with truncation. Only their additive
content over `ℚ` is required. -/
@[expose] def RationalComparison : Prop :=
  Nonempty (principalDerivedTensorSystem A t K ⋙ rationalize A ≅
    polynomialTower ((rationalize R).obj L))

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Compatibility in precision implies
surjectivity of the rationalized transitions on integral cohomology. -/
theorem RationalComparison.surjective (h : RationalComparison t K L) (i : ℤ) (n : ℕ) :
    Function.Surjective (rationalReduction t K i n) := by
  obtain ⟨e⟩ := h
  let f := (homOfLE (Nat.le_succ n)).op
  have hs := split_of_iso e f (polynomialTower_split _ n)
  have he := rational_epi A ((principalDerivedTensorSystem A t K).map f) hs i
  exact rational_surj A (reduction t K i n) he

/-- Derived reduction modulo the parameter is identified with `L`, viewed
over `A` via the augmentation. -/
@[expose] def FibreComparison (π : A →+* R) : Prop :=
  Nonempty ((principalDerivedTensorSystem A t K).obj ⟨0⟩ ≅
    (ModuleCat.restrictScalars π).mapDerivedCategory.obj L)

/-- The derived fibre isomorphism on cohomology, before removing torsion. -/
theorem FibreComparison.cohomology {π : A →+* R} (h : FibreComparison t K L π) (i : ℤ) :
    Nonempty (precision t K i 0 ≅ (ModuleCat.restrictScalars π).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj L)) := by
  obtain ⟨e⟩ := h
  exact ⟨(DerivedCategory.homologyFunctor (ModuleCat.{0} A) i).mapIso e ≪≫
    (mapDerivedCategoryHomologyIso (ModuleCat.restrictScalars π) i).app L⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Algebraic step from the derived
comparisons. No finiteness, boundedness or classical completeness is needed
on `K`. For the adjacent degree of `L` integer flatness suffices. -/
theorem finite_projective_of_comparisons (ι : R →+* A) (π : A →+* R)
    (hπ : π.comp ι = RingHom.id R) (hker : RingHom.ker π = Ideal.span {t})
    [IsAdicComplete (Ideal.span {t}) A] [Module.Flat ℤ R]
    (hc : IsDerivedComplete (Ideal.span {t}) K) (hf : FibreComparison t K L π)
    (hq : RationalComparison t K L) (i : ℤ)
    [Module.Finite R ((homologyFunctor (ModuleCat R) i).obj L)]
    [Module.Projective R ((homologyFunctor (ModuleCat R) i).obj L)]
    [Module.Flat ℤ ((homologyFunctor (ModuleCat R) (i+1)).obj L)] :
    Module.Finite A ((homologyFunctor (ModuleCat A) i).obj K) ∧
    Module.Projective A ((homologyFunctor (ModuleCat A) i).obj K) ∧
    Nonempty ((ModuleCat.extendScalars π).obj ((homologyFunctor (ModuleCat A) i).obj K) ≅
      (homologyFunctor (ModuleCat R) i).obj L) := by
  obtain ⟨e⟩ := FibreComparison.cohomology t K L hf i
  obtain ⟨e'⟩ := FibreComparison.cohomology t K L hf (i+1)
  have : Module.Flat ℤ (precision t K (i+1) 0) :=
    Module.Flat.of_linearEquiv (M := (homologyFunctor (ModuleCat R) (i+1)).obj L)
      e'.toLinearEquiv.toAddEquiv.toIntLinearEquiv
  exact finite_projective ι π t K i ((homologyFunctor (ModuleCat R) i).obj L) hπ hker (hc t (Ideal.subset_span rfl)) e
    (RationalComparison.surjective t K L hq (i-1)) (RationalComparison.surjective t K L hq i)

end Masullo.ADII.Scholze.Projectivity
