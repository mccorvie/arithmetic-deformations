module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Fields
public import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import StacksFrontier.Homology.KFlat.Bifunctor
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.RingTheory.Flat.Prod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Adjunction.Additive

/-! The field test for derived p-completed scalar extension. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory MonoidalCategory CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison.LaurentChart

universe u
variable {S : Type u} [CommRing S]
local notation "E(" f ")" => CochainComplex.extendScalars f
local notation "F(" M ")" => Functor.mapHomologicalComplex (tensorLeft M) (ComplexShape.up ℤ)

open PrimeComparison DerivedCategory CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable (r : S)
local notation "I" => Ideal.span (singleton r : Set S)
local notation "π" => Ideal.Quotient.mk I
local notation "pc" => completionFunctor I (Submodule.fg_span_singleton _)

private theorem cone_reduced [IsNoetherianRing (S ⧸ Ideal.span {r})]
    (hr : IsRegular r) {X Y : (CochainComplex (ModuleCat.{u} S) ℤ)} (f : X ⟶ Y) (hf : QuasiIso f)
    (hX : KFlat.{u,u} X) (hx : ∀ i, Module.Flat S (X.X i)) (hy : ∀ i, Module.Flat S (Y.X i))
    {n : ℤ} (hb : FieldBound ((E(π)).obj Y) n)
    (M : ModuleCat.{u} S) (hm : I ≤ Module.annihilator S M) :
    ((F(M)).obj (mappingCone f)).Acyclic := by
  let : (ModuleCat.extendScalars.{u,u,u} π).Additive :=
    (ModuleCat.extendRestrictScalarsAdj π).left_adjoint_additive
  have hx' (i) : IsSMulRegular (X.X i) r := by
    have := hx i
    exact Module.Flat.isSMulRegular_of_isRegular hr
  have hy' (i) : IsSMulRegular (Y.X i) r := by
    have := hy i
    exact Module.Flat.isSMulRegular_of_isRegular hr
  have hq := quasiIso_extendScalars_of_regular I r rfl f hx' hy'
  have hM : Module.IsTorsionBySet S M (I : Ideal S) :=
    fun x a => Module.mem_annihilator.mp (hm a.property) x
  let := hM.module
  let V := ModuleCat.of (S ⧸ I) M
  have H := cone_tensor ((E(π)).map f) hq (kFlat_baseChange π X hX)
    (fun i => scalar_flat π _ (hx i)) (fun i => scalar_flat π _ (hy i)) hb V
  let b := (F(V)).mapIso (mappingCone.mapHomologicalComplexIso f (ModuleCat.extendScalars π))
  exact fun i => (tensor_exact_scalar π (mappingCone f) V i).mp ((H i).of_iso b.symm)

private theorem scalar_test [IsNoetherianRing (S ⧸ Ideal.span {r})]
    (hr : IsRegular r) (φ : S →+* S) (hφ : φ r = r) (Y : (CochainComplex (ModuleCat.{u} S) ℤ))
    (hy : ∀ i, Module.Flat S (Y.X i)) {n : ℤ} (hb : FieldBound ((E(π)).obj Y) n) :
    KoszulAcyclic r r ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app Y) := by
  obtain ⟨X, f, hX, hx, hf, _⟩ := KFlat.exists_kFlat_resolution.{u,u} Y
  have hc (i) : Module.Flat S ((mappingCone f).X i) := by
    let a := homotopyCofiber.XIsoBiprod f i (i+1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
    have := hy i
    have := hx (i+1)
    have : Module.Flat S ((X.X (i+1)) × (Y.X i)) := Module.Flat.prod
    exact Module.Flat.of_linearEquiv a.toLinearEquiv
  have hi : (I) ^ 1 ≤ (Ideal.span {φ r, r}).comap φ := by
    rw [pow_one, Ideal.map_le_iff_le_comap.symm, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have ha := koszul_extendScalars_of_closed φ r r f hc I
    (cone_reduced r hr f hf hX hx hy hb) 1 hi hr
  rw [hφ] at ha
  let L := totalDerivedExtensionScalars.{u,u,0} φ
  have hi' : IsIso (L.comparison.app X) := L.comparison_isIso_of_kFlat X hX
  have ht := @KoszulAcyclic.precomp_iso _ _ _ _ _ _ _ _ ha _ hi'
  let b := (Q ⋙ L.functor).map f
  have : IsIso b := L.functor.map_isIso (Q.map f)
  have hn : b ≫ L.comparison.app Y = L.comparison.app X ≫
      (extensionOfScalarsComplexGeneral.{u,0,u} φ).map f := L.comparison.naturality f
  rw [← hn] at ht
  have ht' := ht.precomp_iso (inv b)
  rwa [IsIso.inv_hom_id_assoc] at ht'

private theorem completion_iso {X Y : DerivedCategory (ModuleCat.{u} S)}
    {f : X ⟶ Y} (hf : KoszulAcyclic r r f) : IsIso ((pc).map f) := by
  let hI : (I).FG := Submodule.fg_span_singleton _
  have H := DerivedCompletion.derivedCompletion_isReflection S (completionGenerators I hI).val
  rw [(completionGenerators I hI).property] at H
  let η := completionUnit I hI
  have hc (Z : DerivedCategory (ModuleCat.{u} S)) :
      IsDerivedComplete (Ideal.span {r, r}) ((pc).obj Z) := by
    rw [Set.insert_eq_of_mem (Set.mem_singleton r)]
    exact H.1 Z
  obtain ⟨g, hg : f ≫ _ = η.app X⟩ := (hf.bijective (hc X)).surjective (η.app X)
  obtain ⟨a, ha : η.app Y ≫ _ = g⟩ := (H.2 Y _ (H.1 X)).surjective g
  have he : η.app X ≫ (pc).map f = f ≫ η.app Y := (η.naturality f).symm
  refine ⟨a, ?_, ?_⟩
  · apply (H.2 X _ (H.1 X)).injective
    change η.app X ≫ (pc).map f ≫ a = η.app X ≫ 𝟙 _
    erw [← Category.assoc, he, Category.assoc, ha, hg, Category.comp_id]
  · apply (H.2 Y _ (H.1 Y)).injective
    apply (hf.bijective (hc Y)).injective
    change f ≫ η.app Y ≫ a ≫ (pc).map f = f ≫ η.app Y ≫ 𝟙 _
    erw [← Category.assoc (η.app Y), ha, ← Category.assoc, hg, he, Category.comp_id]

/-- For termwise flat cochains a uniform field bound after reduction
suffices for the canonical derived comparison after completion. -/
theorem completed_scalar [IsNoetherianRing (S ⧸ Ideal.span {r})]
    (hr : IsRegular r) (φ : S →+* S) (hφ : φ r = r) (Y : (CochainComplex (ModuleCat.{u} S) ℤ))
    (hy : ∀ i, Module.Flat S (Y.X i)) {n : ℤ} (hb : FieldBound ((E(π)).obj Y) n) :
    IsIso ((pc).map ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app Y)) :=
  completion_iso r (scalar_test r hr φ hφ Y hy hb)

end Masullo.ADIV.Interpolation.CrystallinePullback
