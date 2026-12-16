module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Passage
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Restriction
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Split
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The completed counit on arbitrary complexes

For the extension to a flat ring B whose additive quotient by A is uniquely
p-divisible, the extension-restriction counit is an equivalence after
derived p-completion. This holds on unbounded complexes.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CochainComplex.DerivedExtensionScalars PrimeComparison
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {A B : Type u} [CommRing A] [CommRing B] (p : Nat.Primes)
local notation "pc" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "ec" a:arg => mc (ModuleCat.extendScalars a)
local notation:max "rc" a:arg => mc (ModuleCat.restrictScalars a)

private theorem epi_kernel {K L : CochainComplex (ModuleCat.{u} B) ℤ} (u : K ⟶ L)
    (h : ∀ i, Function.Bijective (fun z : (u.f i).hom.ker => p.val • z)) :
    IsIso (p.val • 𝟙 (kernel u)) := by
  suffices ∀ n : ℤ, IsIso ((p.val • 𝟙 (kernel u)).f n) by
    exact HomologicalComplex.Hom.isIso_of_components _
  intro i
  let E := HomologicalComplex.eval (ModuleCat.{u} B) (.up ℤ) i
  change IsIso (E.map (p.val • 𝟙 (kernel u)))
  rw [Functor.map_nsmul, E.map_id]
  let e := PreservesKernel.iso E u ≪≫ ModuleCat.kernelIsoKer (u.f i)
  rw [← isIso_comp_right_iff _ e.hom, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id e.hom, ← Preadditive.comp_nsmul]
  have : IsIso (p.val • 𝟙 (ModuleCat.of B (u.f i).hom.ker)) := by
    rw [← Nat.cast_smul_eq_nsmul B]
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact
      (show Function.Bijective (fun z : (u.f i).hom.ker => (p.val : B) • z) by
        simpa only [Nat.cast_smul_eq_nsmul] using h i)
  infer_instance

private theorem epi_inverted {K L : CochainComplex (ModuleCat.{u} B) ℤ} (u : K ⟶ L)
    [Epi u] (h : ∀ i, Function.Bijective (fun z : (u.f i).hom.ker => p.val • z)) :
    IsIso ((pc B).map (Q.map u)) := by
  have hk := epi_kernel p u h
  have hs : (ShortComplex.mk _ _ (kernel.condition u)).ShortExact :=
    ⟨ShortComplex.exact_kernel u⟩
  have hz : IsIso ((p.val : B) • 𝟙 ((Q.obj (kernel u))⟦(1 : ℤ)⟧)) := by
    rw [Nat.cast_smul_eq_nsmul, ← (shiftFunctor _ (1 : ℤ)).map_id,
      ← Functor.map_nsmul, ← Q.map_id, ← Functor.map_nsmul]
    infer_instance
  apply (pCompletion_map_iff p.val _).mpr
  intro W hW
  exact precomp_triangle (rot_of_distTriang _ (triangleOfSES_distinguished hs))
    (hW _ (Ideal.mem_span_singleton_self _)) hz

variable (a : A →+* B)

private theorem flat_comparison (ha : a.Flat) :
    IsIso (totalDerivedExtensionScalars.{u,u,0} a).comparison := by
  have := (totalDerivedExtensionScalars.{u,u,0} a).isLeftDerived
  apply Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (W := HomologicalComplex.quasiIso (ModuleCat.{u} A) (.up ℤ)) _ _
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat ha
  intro K L g hg
  have : QuasiIso g := hg
  have := HomologicalComplex.quasiIso_map_of_preservesHomology g (ModuleCat.extendScalars a)
  change IsIso (Q.map ((ec a).map g))
  infer_instance

/-- For a flat extension with uniquely p-divisible additive cokernel, the
counit on a cochain complex becomes invertible after derived completion. -/
public theorem completed_counit (ha : a.Flat)
    (hb : letI := a.toAlgebra
      Function.Bijective (fun x : B ⧸ (Algebra.linearMap A B).range => p.val • x))
    (K : CochainComplex (ModuleCat.{u} B) ℤ) :
    Nonempty ((pc B).obj ((scalarExtension a).obj (Q.obj ((rc a).obj K))) ≅
      (pc B).obj (Q.obj K)) := by
  let c := ((ModuleCat.extendRestrictScalarsAdj a).mapHomologicalComplex (.up ℤ)).counit.app K
  have : Epi c := HomologicalComplex.epi_of_epi_f c (fun i => epi_counit a (K.X i))
  have e := epi_inverted p c (fun i => kernel_counit_bijective p a hb (K.X i))
  have := flat_comparison a ha
  let i := asIso ((totalDerivedExtensionScalars.{u,u,0} a).comparison.app ((rc a).obj K))
  exact ⟨(pc B).mapIso i ≪≫ @asIso _ _ _ _ _ e⟩

end Masullo.ADIV.Interpolation.HodgeTateSpectral
