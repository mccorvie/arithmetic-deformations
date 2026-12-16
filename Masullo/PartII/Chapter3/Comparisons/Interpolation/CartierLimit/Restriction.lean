module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Restriction along a flat homomorphism and derived limits

The left adjoint on diagrams is exact. Restriction therefore preserves
injective resolutions and commutes with sections of that resolution.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
universe u
variable {A B : Type u} [CommRing A] [CommRing B] {I : Type u} [SmallCategory I]
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "post" F:arg => CategoryTheory.Functor.obj (CategoryTheory.Functor.whiskeringRight I _ _) F

private theorem restriction_model (F : ModuleCat.{u} B ⥤ ModuleCat.{u} A) [F.Additive]
    [PreservesLimitsOfShape I F] [(post F).PreservesInjectiveObjects]
    [PreservesFiniteLimits (post F)] [PreservesFiniteColimits (post F)]
    (D : I ⥤ ModuleCat.{u} B) (J : InjectiveResolution D) :
    Nonempty (derivedRow (D ⋙ F) ≅ Q.obj ((mc F).obj ((mc lim).obj J.cochainComplex))) := by
  let W := post F
  let L : CochainComplex (I ⥤ ModuleCat.{u} A) ℤ := (mc W).obj J.cochainComplex
  have : L.IsStrictlyGE 0 := by dsimp only [L]; infer_instance
  have hi (n : ℤ) : Injective (L.X n) :=
    W.injective_obj_of_injective (show Injective (J.cochainComplex.X n) by infer_instance)
  let K := (Plus.singleFunctor _ 0).obj (W.obj D)
  let e : Plus.ι.obj K ≅ Q.obj L :=
    (Plus.singleFunctorιIso _ 0).app (W.obj D) ≪≫
    (singleFunctorIsoCompQ _ 0).app (W.obj D) ≪≫
    Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).app D).symm ≪≫
    asIso (Q.map ((mc W).map J.ι'))
  let c := (Functor.mapHomologicalComplexCompIso (preservesLimitNatIso F) (.up ℤ)) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (W ⋙ lim)) (.up ℤ)).symm
  exact ⟨(sections_of_injective K L hi e).some ≪≫ Q.mapIso (c.app J.cochainComplex).symm⟩

/-- Paper: Complete Proposition II.3.8.3.2, p. 210. For flat base change,
a resolution of the diagram over the larger ring still computes the
sections over the original ring. -/
public theorem restrict_row_model (a : A →+* B) (ha : a.Flat)
    (D : I ⥤ ModuleCat.{u} B) (J : InjectiveResolution D) :
    Nonempty (derivedRow (D ⋙ ModuleCat.restrictScalars a) ≅
      Q.obj ((mc (ModuleCat.restrictScalars a)).obj ((mc lim).obj J.cochainComplex))) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat ha
  have : PreservesFiniteLimits (post (ModuleCat.extendScalars.{u,u,u} a)) := ⟨fun _ _ _ => by infer_instance⟩
  have : PreservesFiniteLimits (post (ModuleCat.restrictScalars.{u} a)) := ⟨fun _ _ _ => by infer_instance⟩
  have : PreservesFiniteColimits (post (ModuleCat.restrictScalars.{u} a)) := ⟨fun _ _ _ => by infer_instance⟩
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((ModuleCat.extendRestrictScalarsAdj a).whiskerRight I)
  exact restriction_model _ D J

end Masullo.ADIV.Interpolation.HodgeTateSpectral
