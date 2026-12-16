module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CartierLimit.Diagram
public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.AdamsDeRham
import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# Completing the derived limit of a strict diagram

Form a single triangle in the bounded below derived category of diagrams.
The comparison on vertices detects invertibility of p on its cone. The
derived limit preserves this property, so completion inverts the resulting map.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open PrimeComparison
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u
variable {A : Type u} [CommRing A] {I : Type u} [SmallCategory I] (p : Nat.Primes)
local notation "pc" T => completionFunctor (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)
local notation "η" T => completionUnit (Ideal.span {(p.val : T)}) (Submodule.fg_span_singleton _)

private theorem plusCone {X Y : I ⥤ ModuleCat.{u} A} (v : X ⟶ Y)
    (hv : ∀ i, IsIso ((pc A).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (v.app i))))
    {Z : Plus (I ⥤ ModuleCat.{u} A)}
    {g : (Plus.singleFunctor _ 0).obj Y ⟶ Z} {h : Z ⟶ ((Plus.singleFunctor _ 0).obj X)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk ((Plus.singleFunctor _ 0).map v) g h ∈ distTriang _) :
    IsIso (p.val • 𝟙 Z) := by
  have hz : IsIso (p.val • 𝟙 (Plus.ι.obj Z)) := by
    apply diagram_cone_invertible p.val (Plus.ι.map_distinguished _ ht)
    intro i
    let E := ((evaluation I (ModuleCat.{u} A)).obj i).mapDerivedCategory
    exact (NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (Plus.singleFunctorιIso _ 0) (E ⋙ pc A)) v).mpr
        (evaluate_single_completed p.val v hv i)
  have : IsIso (Plus.ι.map (p.val • 𝟙 Z)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact hz
  exact isIso_of_reflects_iso _ Plus.ι

private theorem viaLimit {X Y : I ⥤ ModuleCat.{u} A} (v : X ⟶ Y)
    (hv : ∀ i, IsIso ((pc A).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (v.app i))))
    (L : Plus (I ⥤ ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A))
    [L.CommShift ℤ] [L.IsTriangulated] [L.Additive] :
    IsIso ((pc A).map (L.map ((Plus.singleFunctor _ 0).map v))) := by
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle ((Plus.singleFunctor _ 0).map v)
  have hZ := plusCone p v hv ht
  have hz : IsIso ((p.val : A) • 𝟙 (L.obj Z)) := by
    rw [Nat.cast_smul_eq_nsmul, ← L.map_id, ← Functor.map_nsmul]
    infer_instance
  apply (pCompletion_map_iff p.val _).mpr
  intro W hW
  exact precomp_triangle (L.map_distinguished _ ht) (hW _ (Ideal.mem_span_singleton_self _)) hz

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. A strict map which
is a derived p-equivalence on every vertex identifies the completed limits. -/
public theorem completed_rows {X Y : I ⥤ ModuleCat.{u} A} (v : X ⟶ Y)
    (hv : ∀ i, IsIso ((pc A).map ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map (v.app i)))) :
    Nonempty ((pc A).obj (derivedRow X) ≅ (pc A).obj (derivedRow Y)) := by
  let L := (lim (J := I) (C := ModuleCat.{u} A)).rightDerivedFunctorPlus ⋙ Plus.ι
  have e := viaLimit p v hv L
  exact ⟨@asIso _ _ _ _ _ e⟩

/-- An identification of p-completions remains valid after completed
extension of scalars. -/
public theorem completed_extension {B : Type u} [CommRing B] (b : A →+* B)
    {X Y : DerivedCategory (ModuleCat.{u} A)} (e : (pc A).obj X ≅ (pc A).obj Y) :
    Nonempty ((pc B).obj ((scalarExtension b).obj X) ≅
      (pc B).obj ((scalarExtension b).obj Y)) :=
  ⟨@asIso _ _ _ _ _ (isIso_pCompletion_scalarExtension_unit p b X) ≪≫
    (pc B).mapIso ((scalarExtension b).mapIso e) ≪≫
    (@asIso _ _ _ _ _ (isIso_pCompletion_scalarExtension_unit p b Y)).symm⟩

/-- The completion unit becomes invertible after applying completion again. -/
public theorem complete_unit_iso (X : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((pc A).map ((η A).app X)) := by
  have H := DerivedCompletion.derivedCompletion_isReflection A
    (completionGenerators (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)).val
  rw [(completionGenerators (Ideal.span {(p.val : A)}) (Submodule.fg_span_singleton _)).property] at H
  exact (pCompletion_map_iff p.val _).mpr (H.2 X)

end Masullo.ADIV.Interpolation.HodgeTateSpectral
