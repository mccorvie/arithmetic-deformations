module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Passage
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The additive quotient of the completed coefficient ring

The derived p-completion of A is the ordinary (p,I)-completion in degree
zero. We compute H⁰ of the cone of its unit to identify the additive
cokernel, including when A has torsion.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory PrimeComparison
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] (p : Nat.Primes)
local notation "S" => DerivedCategory.singleFunctor (ModuleCat A) 0
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A) 0
local notation "pc" => completionFunctor (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)

private theorem coker_cone {M N : ModuleCat.{u} A} (g : M ⟶ N)
    {Z : DerivedCategory (ModuleCat.{u} A)}
    {b : (S).obj N ⟶ Z} {c : Z ⟶ ((S).obj M)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk ((S).map g) b c ∈ distTriang _) :
    Nonempty (cokernel g ≅ (H).obj Z) := by
  let T := Triangle.mk ((S).map g) b c
  have hz := DerivedCategory.isZero_of_isLE ((S).obj M) 0 1 (by decide)
  have hg : Epi ((H).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T ht 0 1 rfl).mpr (hz.eq_of_tgt _ _)
  let iso := singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0
  let i := cokernel.mapIso ((H).map T.mor₁) g (iso.app M) (iso.app N) (iso.hom.naturality g)
  exact ⟨i.symm ≪≫ IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (HomologySequence.exact₂ T ht 0).gIsCokernel⟩

/-- Multiplication by p on the cokernel of a homomorphism inverted by
derived p-completion is bijective. -/
public theorem coker_bijective {M N : ModuleCat.{u} A} (g : M ⟶ N)
    (hi : IsIso ((pc).map ((S).map g))) :
    Function.Bijective (fun x : N ⧸ g.hom.range => p.val • x) := by
  obtain ⟨Z, b, c, ht⟩ := distinguished_cocone_triangle ((S).map g)
  have hz : IsIso (p.val • 𝟙 Z) := cone_invertible p.val ht hi
  let e := (ModuleCat.cokernelIsoRangeQuotient g).symm ≪≫ (coker_cone g ht).some
  have he : IsIso (p.val • 𝟙 ((H).obj Z)) := by
    rw [← (H).map_id, ← Functor.map_nsmul]
    infer_instance
  have h : IsIso ((p.val : A) • 𝟙 (ModuleCat.of A (N ⧸ g.hom.range))) := by
    rw [Nat.cast_smul_eq_nsmul, ← isIso_comp_right_iff _ e.hom, Preadditive.nsmul_comp, Category.id_comp,
      ← Category.comp_id e.hom, ← Preadditive.comp_nsmul]
    infer_instance
  have h' : Function.Bijective (fun x : N ⧸ g.hom.range => (p.val : A) • x) :=
    (ConcreteCategory.isIso_iff_bijective _).mp h
  simpa only [Nat.cast_smul_eq_nsmul] using h'

/-- The cokernel of A → its ordinary (p,I)-completion is uniquely
p-divisible at a bounded prime. -/
public theorem base_coker (G : GlobalPrism A) (hb : G.BoundedAtPrime p) :
    let K := Ideal.span {(p.val : A)} ⊔ G.I
    Function.Bijective (fun x : AdicCompletion K A ⧸ (AdicCompletion.of K A).range => p.val • x) := by
  intro K
  apply coker_bijective p (ModuleCat.ofHom (AdicCompletion.of K A))
  obtain ⟨e, he⟩ := G.completion_ring_iso p
  obtain ⟨b, hb'⟩ := G.comparison_discrete p hb
  erw [← hb', ← he, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  let j := @asIso _ _ _ _ _ (complete_unit_iso p ((S).obj (ModuleCat.of A A)))
  exact ((j ≪≫ (pc).mapIso e) ≪≫ (pc).mapIso b).isIso_hom

end Masullo.ADIV.Interpolation.HodgeTateSpectral
