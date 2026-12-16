module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tower
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Complete II.3.8.4.1. Derived sections of the extended injective resolutions. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory AlgebraicGeometry CochainComplex PrimeComparison FiniteFixed EtaleCoefficients
open CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

universe u

variable {Y : Scheme.{u}}
    {F F' : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u+1}}
    {O : Y.Etale} {f : F ⟶ F'}
    {I : InjectiveResolution F} {J : InjectiveResolution F'}

local notation "ext" => ComplexShape.embeddingUpNat
local notation "Γ" => sections Y O
local notation "glob" => Functor.mapHomologicalComplex (sections Y O) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The abelian sheaf complex is extended to ℤ before applying sections,
as in the displayed affine comparison. -/
public def extendedIso (hO : IsTerminal O) (I : InjectiveResolution F) :
    (glob).obj (I.cocomplex.extend ext) ≅ (derivedSections Y).obj F :=
  DerivedCategory.Q.mapIso (mapHomologicalComplexExtendIso (Γ) I.cocomplex ext).symm ≪≫
    modelIso I hO

private theorem paste {C : Type*} [Category* C] {A B C' D E F : C}
    {v : A ⟶ B} {x : C' ⟶ D} {w : E ⟶ F} {a : A ⟶ C'} {b : B ⟶ D}
    {d : C' ⟶ E} {e : D ⟶ F} (h : v ≫ b = a ≫ x) (k : x ≫ e = d ≫ w) :
    v ≫ b ≫ e = (a ≫ d) ≫ w := by
  rw [← assoc, h, assoc, k, assoc]

/-- The comparison is natural in any map of resolutions. -/
public theorem extendedIso_naturality (hO : IsTerminal O) (α : InjectiveResolution.Hom I J f) :
    (glob).map (extendMap α.hom ext) ≫ (extendedIso hO J).hom =
      (extendedIso hO I).hom ≫ (derivedSections Y).map f := by
  have h := modelIso_naturality hO hO α
  rw [modelMap_self] at h
  have ht := congrArg DerivedCategory.Q.map
    (mapHomologicalComplexExtendIso_inv_naturality (Γ) I.cocomplex α.hom ext)
  rw [Functor.map_comp, Functor.map_comp] at ht
  exact paste ht h

end Masullo.ADIV.Interpolation.NearbyCycles
