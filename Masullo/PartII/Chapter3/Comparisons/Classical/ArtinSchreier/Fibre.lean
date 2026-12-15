module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.Homology.DerivedIndexing.Composite
import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.QuasiIsoToDerivedCechCohomology

/-!
# A short exact sequence as a derived fibre

Apply a left exact functor to the resolution of the kernel. When both other
terms are acyclic, the unit of the derived functor identifies the arrow of
the derived triangle with the ordinary arrow in degree zero.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ArtinSchreier

open CategoryTheory Limits Pretriangulated DerivedCategory
open Stacks.DerivedIndexing Stacks.Cohomology.HigherDirectImagePresheaf

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] [HasDerivedCategory A] [HasDerivedCategory B]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]

section

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem unit_isIso (X : A)
    (h : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj X)) :
    IsIso ((rightDerivedPlusUnitSingle G).app X) := by
  have hu : IsIso (G.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) := by
    apply G.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic
    intro i
    by_cases hi : i = 0
    · subst i
      exact G.rightAcyclic.prop_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X).symm
        ((rightAcyclic_iff_forall_nat G X).mpr h)
    · have hinj := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i hi).injective
      exact G.rightAcyclic_of_injective ((HomologicalComplex.single A _ (0 : ℤ)).obj X |>.X i)
  dsimp only [rightDerivedPlusUnitSingle, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

private def fibreIso (T : Triangle (DerivedCategory B)) (hT : T ∈ distTriang _)
    {K L : CochainComplex B ℤ} (g : K ⟶ L)
    (a : Q.obj K ≅ T.obj₂) (b : Q.obj L ≅ T.obj₃)
    (w : Q.map g ≫ b.hom = a.hom ≫ T.mor₂) :
    T.obj₁ ≅ Q.obj ((CochainComplex.mappingCone g)⟦(-1 : ℤ)⟧) :=
  let U := Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle g)
  let e : U.rotate ≅ T.rotate := isoTriangleOfIso₁₂ _ _
    (rot_of_distTriang _ (mappingCocone_triangle_distinguished g))
    (rot_of_distTriang _ hT) a b w
  (Triangle.π₁.mapIso ((rotate _).preimageIso (X := U) (Y := T) e)).symm

end

/-- An isomorphism intertwining two endomorphisms in the derived category
identifies their shifted cones of one minus the endomorphism. -/
def fixedPointsIso {K L : CochainComplex B ℤ} (φ : K ⟶ K) (ψ : L ⟶ L)
    (e : Q.obj K ≅ Q.obj L) (he : Q.map φ ≫ e.hom = e.hom ≫ Q.map ψ) :
    Q.obj ((CochainComplex.mappingCone (𝟙 _ - φ))⟦(-1 : ℤ)⟧) ≅
      Q.obj ((CochainComplex.mappingCone (𝟙 _ - ψ))⟦(-1 : ℤ)⟧) := by
  refine (fibreIso _ (mappingCocone_triangle_distinguished (𝟙 _ - ψ)) (𝟙 _ - φ) e e ?_).symm
  change Q.map (𝟙 _ - φ) ≫ e.hom = e.hom ≫ Q.map (𝟙 _ - ψ)
  rw [Functor.map_sub, Functor.map_sub, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, he]

/-- Compute the derived sections of the first term using any injective resolution.
The two isomorphisms of ordinary sections specify the arrow, including its sign. -/
def resolutionIsoFibre {S : ShortComplex A} (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁)
    (h₂ : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj S.X₂))
    (h₃ : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj S.X₃))
    {X : B} (f : X ⟶ X) (a : X ≅ G.obj S.X₂) (b : X ≅ G.obj S.X₃)
    (w : f ≫ b.hom = a.hom ≫ G.map S.g) :
    Q.obj (((G.mapHomologicalComplex _).obj I.cocomplex).extend ComplexShape.embeddingUpNat) ≅
      Q.obj ((CochainComplex.mappingCone
        ((CochainComplex.singleFunctor B 0).map f))⟦(-1 : ℤ)⟧) := by
  have := unit_isIso G _ h₂
  have := unit_isIso G _ h₃
  let u := rightDerivedPlusUnitSingle G
  let E := Plus.singleFunctor B 0
  let e := E.mapIso a ≪≫ asIso (u.app S.X₂)
  let d := E.mapIso b ≪≫ asIso (u.app S.X₃)
  have h : E.map f ≫ d.hom =
      e.hom ≫ (Plus.singleFunctor A 0 ⋙ G.rightDerivedFunctorPlus).map S.g := by
    change E.map f ≫ E.map b.hom ≫ u.app S.X₃ =
      (E.map a.hom ≫ u.app S.X₂) ≫ _
    rw [← E.map_comp_assoc, w, E.map_comp, Category.assoc, Category.assoc]
    exact congrArg (E.map a.hom ≫ ·) (u.naturality S.g)
  refine (Q.mapIso (derivedMapExtendIso G _ I.cocomplex)).symm ≪≫
    (resolutionDerivedComparison G I).symm ≪≫
    fibreIso _ (Plus.ι.map_distinguished _ ((derivedDeltaFunctorStructure G).distinguished hS))
      _ (Plus.ι.mapIso e) (Plus.ι.mapIso d) ?_
  exact (Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map h).trans (Plus.ι.map_comp _ _))

/-- A map of augmented resolutions induces the same identification with
the fibre. The comparison does not depend on choosing an injective lift. -/
theorem resolutionIsoFibre_naturality {S : ShortComplex A} (hS : S.ShortExact)
    {I J : InjectiveResolution S.X₁} (ψ : I.cocomplex ⟶ J.cocomplex) (hψ : I.ι ≫ ψ = J.ι)
    (h₂ : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj S.X₂))
    (h₃ : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj S.X₃))
    {X : B} (f : X ⟶ X) (a : X ≅ G.obj S.X₂) (b : X ≅ G.obj S.X₃)
    (w : f ≫ b.hom = a.hom ≫ G.map S.g) :
    Q.map (HomologicalComplex.extendMap ((G.mapHomologicalComplex _).map ψ)
        ComplexShape.embeddingUpNat) ≫ (resolutionIsoFibre G hS J h₂ h₃ f a b w).hom =
      (resolutionIsoFibre G hS I h₂ h₃ f a b w).hom := by
  have hn := Stacks.Cohomology.CechTotalComparison.resolutionDerivedComparison_naturality G
    (𝟙 S.X₁) I J ψ (by rw [CategoryTheory.Functor.map_id, Category.id_comp, hψ])
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hn
  let e (P : InjectiveResolution S.X₁) :=
    Q.mapIso (derivedMapExtendIso G ComplexShape.embeddingUpNat P.cocomplex)
  have he : (e I).hom ≫ Q.map (HomologicalComplex.extendMap
      ((G.mapHomologicalComplex _).map ψ) ComplexShape.embeddingUpNat) =
      Q.map ((G.mapHomologicalComplex _).map
        (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat)) ≫ (e J).hom := by
    dsimp only [e, Functor.mapIso_hom]
    rw [← Q.map_comp, ← Q.map_comp, derivedMapExtendIso_naturality]
  dsimp only [resolutionIsoFibre, Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_epi (e I).hom, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id_assoc, ← cancel_epi (resolutionDerivedComparison G I).hom,
    ← Category.assoc, hn, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

end Masullo.ADIV.PrimeComparison.ArtinSchreier
