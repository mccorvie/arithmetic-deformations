module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Devissage
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.Grp.Abelian
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Cone
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Primary.Localization
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Complete II.3.8.4.1. The fibre of localization has primary cohomology
and agrees with the original complex modulo p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Primary

open CategoryTheory Category Limits Pretriangulated DerivedCategory
open PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard
universe v

section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem zero_of_map (X : DerivedCategory C) (h : IsZero (F.mapDerivedCategory.obj X))
    (i : ℤ) : IsZero (F.obj ((homologyFunctor _ i).obj X)) := by
  let K := Q.objPreimage X
  let a := Q.objObjPreimageIso X
  let H := homologyFunctor C i
  let e : H.obj (F.mapDerivedCategory.obj X) ≅ F.obj (H.obj X) :=
    H.mapIso ((F.mapDerivedCategory.mapIso a).symm ≪≫ F.mapDerivedCategoryFactors.app K) ≪≫
    (homologyFunctorFactors _ i).app _ ≪≫ (K.sc i).mapHomologyIso F ≪≫
    F.mapIso ((homologyFunctorFactors _ i).symm.app K ≪≫ H.mapIso a)
  exact (H.map_isZero h).of_iso e.symm

private theorem invert_map {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (h : ∀ i, IsIso (F.map (f.f i))) : IsIso (F.mapDerivedCategory.map (Q.map f)) := by
  have : IsIso ((F.mapHomologicalComplex _).map f) :=
    by
      have hh : ∀ i, IsIso (((F.mapHomologicalComplex _).map f).f i) := h
      exact HomologicalComplex.Hom.isIso_of_components _
  rw [← isIso_comp_right_iff _ (F.mapDerivedCategoryFactors.hom.app L),
    F.mapDerivedCategoryFactors_hom_naturality]
  infer_instance

end

variable (p : ℕ)
local instance invertLimits : PreservesFiniteLimits (invert.{v} p) :=
  (invert p).preservesFiniteLimits_of_preservesHomology
local instance invertColimits : PreservesFiniteColimits (invert.{v} p) :=
  (invert p).preservesFiniteColimits_of_preservesHomology

private def toLocal (K : CochainComplex AddCommGrpCat.{v} ℤ) :
    K ⟶ ((invert p).mapHomologicalComplex _).obj K where
  f i := (unit p).app (K.X i)
  comm' i j _ := ((unit p).naturality (K.d i j)).symm

private theorem division (K : CochainComplex AddCommGrpCat.{v} ℤ) :
    IsIso (p • 𝟙 (Q.obj (((invert p).mapHomologicalComplex _).obj K))) := by
  let L := ((invert p).mapHomologicalComplex _).obj K
  have h (i : ℤ) : IsIso ((p • 𝟙 L).f i) := by
    change IsIso ((HomologicalComplex.eval _ _ i).map (p • 𝟙 L))
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact invert_scalar p (K.X i)
  have := HomologicalComplex.Hom.isIso_of_components (p • 𝟙 L)
  have e := Q.map_isIso (p • 𝟙 L)
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at e
  exact e

/-- The localization fibre maps to X by an isomorphism modulo p,
and every class in its cohomology is killed by some power of p. -/
public theorem exists_fibre (X : DerivedCategory AddCommGrpCat.{v}) :
    ∃ (P L : DerivedCategory AddCommGrpCat.{v}) (a : P ⟶ X) (b : X ⟶ L) (c : L ⟶ P⟦1⟧),
      Triangle.mk a b c ∈ distTriang _ ∧ IsIso (p • 𝟙 L) ∧
      IsIso ((derivedReduction p).map a) ∧
      ∀ (i : ℤ) (x : (homologyFunctor AddCommGrpCat.{v} i).obj P), ∃ n : ℕ, p ^ n • x = 0 := by
  let K := Q.objPreimage X
  let b := (Q.objObjPreimageIso X).inv ≫ Q.map (toLocal p K)
  have hb : IsIso ((invert p).mapDerivedCategory.map b) := by
    unfold b
    rw [Functor.map_comp, isIso_comp_left_iff]
    exact invert_map _ _ (fun i => invert_unit p (K.X i))
  obtain ⟨P, a, c, ht⟩ := distinguished_cocone_triangle₁ b
  have hL := division p K
  refine ⟨P, _, a, b, c, ht, hL, reduction_of_triangle p _ ht hL, ?_⟩
  have hP : IsZero ((invert p).mapDerivedCategory.obj P) :=
    Triangle.isZero₁_of_isIso₂ _ ((invert p).mapDerivedCategory.map_distinguished _ ht) hb
  exact fun i => primary_of_zero p _ (zero_of_map (invert p) P hP i)

end Masullo.ADIV.Interpolation.NearbyCycles.Primary
