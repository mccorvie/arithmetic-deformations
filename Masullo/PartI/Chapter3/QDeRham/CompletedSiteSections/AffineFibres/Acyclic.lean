module

public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.AlgebraicGeometry.Cohomology.Cech.AffineVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ComparisonAndDegreeZero
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Basic

/-!
# Injective resolutions of the additive structure sheaf with a scalar action

ADII v1, Theorem 8.2.1, Equation (8.2.2), p. 18, lines 1142–1144.
Flatness over ℤ allows us to use an actual injective resolution after forgetting
the scalar action. Affine vanishing then applies to that resolution.
-/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory Limits Opposite AlgebraicGeometry
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "upN" => ComplexShape.up ℕ

namespace AffineFibres

section
variable {C : Type} [SmallCategory C] (J : GrothendieckTopology C) (R : Type) [CommRing R]

/-- Flatness over the integers makes extension of scalars preserve monomorphisms. -/
theorem extend_mono [Module.Flat ℤ R] :
    (ModuleCat.extendScalars.{0,0,0} (Int.castRingHom R)).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    let N := (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R)
    let e : N ≃+ R := AddEquiv.refl R
    have : Module.Flat ℤ N := Module.Flat.of_linearEquiv e.toIntLinearEquiv
    exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := N) f.hom
        ((ModuleCat.mono_iff_injective _).mp hf))

/-- Over a flat base, the left adjoint to the forgetful functor preserves
monomorphisms pointwise. This applies both to presheaves and to diagrams. -/
theorem forget_leftAdjoint (D : Type) [SmallCategory D] [Module.Flat ℤ R] :
    ∃ L : Ab ⥤ ModuleCat.{0} R,
      Nonempty (L ⊣ forget₂ (ModuleCat.{0} R) Ab) ∧
      ((Functor.whiskeringRight D _ _).obj L).PreservesMonomorphisms := by
  let E := (forget₂ (ModuleCat.{0} ℤ) Ab).asEquivalence
  let L := E.symm.functor ⋙ ModuleCat.extendScalars.{0,0,0} (Int.castRingHom R)
  have := extend_mono R
  refine ⟨L, ⟨E.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R))⟩, ⟨fun {X Y} f hf => ?_⟩⟩
  have h' (i : D) : Mono ((Functor.whiskerRight f L).app i) := by
    have := (NatTrans.mono_iff_mono_app _).mp hf i
    exact L.map_mono _
  exact NatTrans.mono_of_mono_app (Functor.whiskerRight f L)

/-- Over a flat base, forgetting the module structure preserves injective sheaves. -/
theorem forget_injective [Module.Flat ℤ R] :
    (sheafCompose J (forget₂ (ModuleCat.{0} R) Ab)).PreservesInjectiveObjects := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := forget_leftAdjoint R Cᵒᵖ
  have : (Sheaf.composeAndSheafify J L).PreservesMonomorphisms := by
    have : (sheafToPresheaf J Ab).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf J (ModuleCat.{0} R)).PreservesMonomorphisms := inferInstance
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J adj)

/-- Forgetting scalars on sheaves preserves addition of morphisms. -/
theorem forget_additive :
    (sheafCompose J (forget₂ (ModuleCat.{0} R) Ab)).Additive := ⟨by intros; rfl⟩

attribute [local instance] forget_additive

/-- The forgetful functor on module sheaves is exact. -/
theorem forget_exact :
    (sheafCompose J (forget₂ (ModuleCat.{0} R) Ab)).PreservesHomology := by
  let U := forget₂ (ModuleCat.{0} R) Ab
  let adj := (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{0} ℤ) Ab))
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J Ab).counit)
  have hL : (sheafCompose J U).IsLeftAdjoint :=
    ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  have hR : (sheafCompose J U).IsRightAdjoint :=
    (Sheaf.adjunction J ((Adjunction.ofIsRightAdjoint (forget₂ (ModuleCat.{0} ℤ) Ab)).comp
      (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom R)))).isRightAdjoint
  exact Functor.preservesHomologyOfExact (sheafCompose J U)

end

/-- Serre vanishing on the top open for the underlying abelian sheaf of the
structure module of an affine scheme. -/
theorem affine_vanishing (X : Scheme.{0}) [IsAffine X] (n : ℕ) (hn : 0 < n) :
    IsZero (((sheafToPresheaf (Opens.grothendieckTopology X.carrier) Ab ⋙
      (evaluation _ _).obj (op ⊤)).rightDerived n).obj
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf))) := by
  let R := X.ringCatSheaf
  let M := SheafOfModules.unit R
  have hAb := Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X M ⊤ (isAffineOpen_top X) n hn
  have hMod := (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    R ⊤ n M).2 hAb
  exact ((forget₂ (ModuleCat.{0} (R.obj.obj (op ⊤))) Ab).map_isZero hMod).of_iso
    ((Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso R ⊤ n).app M).symm

open HomologicalComplex
section

/-- Left exactness identifies the degree-zero cycles with the image of the
resolved object. This computes the map on homology for the given augmentation. -/
theorem quasiIsoAt_zero_sections {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] {M : A} (I : InjectiveResolution M) (G : A ⥤ B)
    [G.Additive] [PreservesFiniteLimits G]
    (φ : (CochainComplex.single₀ B).obj (G.obj M) ⟶ (G.mapHomologicalComplex upN).obj I.cocomplex)
    (h : φ.f 0 = G.map (I.ι.f 0)) : QuasiIsoAt φ 0 := by
  let K := (CochainComplex.single₀ B).obj (G.obj M)
  have hK : IsIso (K.iCycles 0) :=
    K.isIso_iCycles 0 1 (by simp) (single_obj_d _ _ _ _ _)
  have he : cyclesMap φ 0 = K.iCycles 0 ≫ I.toRightDerivedZero' G := by
    rw [← cancel_mono (((G.mapHomologicalComplex upN).obj I.cocomplex).iCycles 0),
      cyclesMap_i, Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles, h]
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : IsIso (K.homologyπ 0 ≫ homologyMap φ 0) := by
    rw [homologyπ_naturality, he]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.homologyπ 0) _

/-- With vanishing in all positive degrees, the actual augmentation becomes
a quasi-isomorphism after application of a left exact additive functor. -/
theorem quasiIso_map_of_vanishing {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasInjectiveResolutions A]
    {M : A} (I : InjectiveResolution M) (G : A ⥤ B)
    [G.Additive] [PreservesFiniteLimits G]
    (hv : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj M)) :
    QuasiIso ((G.mapHomologicalComplex upN).map I.ι) := by
  let u := (singleMapHomologicalComplex G upN 0).inv.app M
  have h : QuasiIso (u ≫ (G.mapHomologicalComplex upN).map I.ι) := by
    rw [quasiIso_iff]
    rintro (_ | n)
    · refine quasiIsoAt_zero_sections I G _ ?_
      simp only [u, comp_f, singleMapHomologicalComplex_inv_app_self,
        CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Category.id_comp]
      change G.map (𝟙 _) ≫ G.map (I.ι.f 0) = _
      rw [G.map_id, Category.id_comp]
    · rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n),
        exactAt_iff_isZero_homology]
      exact (hv _ (Nat.succ_pos n)).of_iso (I.isoRightDerivedObj G (n+1)).symm
  exact quasiIso_of_comp_left u _

/-- The same test after an exact, injective-preserving change of category. -/
theorem quasiIso_map_of_mapInjectiveResolution {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    {M : A} (I : InjectiveResolution M) (F : A ⥤ B) (G : B ⥤ D)
    [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
    [G.PreservesZeroMorphisms]
    (h : QuasiIso ((G.mapHomologicalComplex upN).map (F.mapInjectiveResolution I).ι)) :
    QuasiIso ((G.mapHomologicalComplex upN).map ((F.mapHomologicalComplex upN).map I.ι)) := by
  let u := (singleMapHomologicalComplex F upN 0).inv.app M
  change QuasiIso ((G.mapHomologicalComplex upN).map
    (u ≫ (F.mapHomologicalComplex upN).map I.ι)) at h
  rw [Functor.map_comp] at h
  exact quasiIso_of_comp_left ((G.mapHomologicalComplex upN).map u) _

end

/-- Paper: ADII Equation (8.2.2), p. 18. Over an affine scheme, take an injective
resolution of a sheaf of modules over a flat ℤ-algebra whose underlying abelian
sheaf is the additive structure sheaf. The augmentation is a quasi-isomorphism
on sections, with its original module structure. -/
theorem quasiIso_affine_augmentation (R : Type) [CommRing R] [Module.Flat ℤ R]
    (X : Scheme.{0}) [IsAffine X]
    {E : Sheaf (Opens.grothendieckTopology X.carrier) (ModuleCat.{0} R)}
    (I : InjectiveResolution E)
    (e : E.obj ⋙ forget₂ (ModuleCat.{0} R) Ab ≅
      X.presheaf ⋙ forget₂ _ RingCat ⋙ forget₂ _ Ab) :
    QuasiIso (((sheafToPresheaf _ (ModuleCat.{0} R) ⋙
      (evaluation _ _).obj (op ⊤)).mapHomologicalComplex upN).map I.ι) := by
  let J := Opens.grothendieckTopology X.carrier
  let U := forget₂ (ModuleCat.{0} R) Ab
  let F := sheafCompose J U
  let G := sheafToPresheaf J Ab ⋙ (evaluation _ _).obj (op ⊤)
  have : F.Additive := forget_additive J R
  have : F.PreservesHomology := forget_exact J R
  have : F.PreservesInjectiveObjects := forget_injective J R
  let φ : F.obj E ≅ (SheafOfModules.toSheaf X.ringCatSheaf).obj
      (SheafOfModules.unit X.ringCatSheaf) := ObjectProperty.isoMk _ e
  apply (quasiIso_map_iff_of_preservesHomology _ U).mp
  refine quasiIso_map_of_mapInjectiveResolution I F G ?_
  exact quasiIso_map_of_vanishing _ G fun n hn =>
    (affine_vanishing X n hn).of_iso ((G.rightDerived n).mapIso φ)

end AffineFibres
end Masullo.ADII.Site
