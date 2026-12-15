module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.GBComparison.Resolved
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Lifting small modules on the factorial charts -/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open CategoryTheory CategoryTheory.Limits HomologicalComplex ModuleCat
universe u
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts ModuleCat.hasLimitsOfSize openLimits_additive

attribute [local instance 2000] ModuleCat.forget₂PreservesColimitsOfSize
variable {I O : Type u} [SmallCategory I] [SmallCategory O] [Quiver.IsThin O]
  {D : Type (u+1)} [Category.{u} D] (R : I ⥤ D) (π : I ⥤ O) (r : D ⥤ O)
  {A B : Type u} [CommRing A] [CommRing B]

/-- Change scalars along an isomorphism, then enlarge the module universe. -/
@[expose] def liftScalars (σ : A ≃+* B) : ModuleCat.{u} B ⥤ ModuleCat.{u+1} A :=
  restrictScalars σ.toRingHom ⋙ uliftFunctor.{u+1,u} A

local notation "upZ" => ComplexShape.up ℤ
/-- The change of coefficients acts additively on diagrams. -/
theorem lift_additive (σ : A ≃+* B) (C : Type*) [Category* C] :
    ((Functor.whiskeringRight C _ _).obj (liftScalars σ)).Additive := by
  unfold liftScalars
  infer_instance

attribute [local instance] lift_additive

private theorem bigEnough (T : Type u) [CommRing T] :
    EnoughInjectives (ModuleCat.{u+1} T) := by
  let C := ModuleCat.{u+1} T
  have : AB5 C := ⟨fun J _ _ ↦
    HasExactColimitsOfShape.domain_of_functor J (forget₂ C AddCommGrpCat.{u+1})⟩
  have : IsGrothendieckAbelian.{u+1} C := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u+1} (C := C)

/-- Change the ring and module universe in the resolved comparison,
with the specified small openwise limits as target. -/
theorem moduleRan (σ : A ≃+* B) (e : R ⋙ r ≅ π)
    (h : ∀ W t, (W ⟶ r.obj t) → ∃ o : CostructuredArrow (StructuredArrow.proj W π ⋙ R) t,
      Zigzag (𝟭 _) ((Functor.const _).obj o))
    {X : I ⥤ ModuleCat.{u} B} {Y : D ⥤ ModuleCat.{u+1} A} (v : X ⋙ liftScalars σ ≅ R ⋙ Y)
    (K : InjectiveResolution X) (H : InjectiveResolution Y) :
    ∃ g : (r.ran.mapHomologicalComplex upZ).obj H.cochainComplex ⟶
        ((openLimits π B ⋙ (Functor.whiskeringRight O _ _).obj
          (liftScalars σ)).mapHomologicalComplex upZ).obj K.cochainComplex, QuasiIso g := by
  have : EnoughInjectives (ModuleCat.{u+1} A) := bigEnough A
  have : EnoughInjectives (ModuleCat.{u} B) := IsGrothendieckAbelian.enoughInjectives.{u}
  have : AB4Star (ModuleCat.{u+1} A) := ⟨fun J ↦
    HasExactLimitsOfShape.domain_of_functor (Discrete J) (forget₂ (ModuleCat.{u+1} A) AddCommGrpCat.{u+1})⟩
  have : AB4StarOfSize.{u} (ModuleCat.{u+1} A) := AB4StarOfSize_shrink.{u,u+1} (ModuleCat.{u+1} A)
  let U := restrictScalars.{u} σ.toRingHom ⋙ uliftFunctor.{u+1,u} A
  obtain ⟨g,hg⟩ := resolvedRan R π r U e h v K H
  let a := (NatIso.mapHomologicalComplex
    (Functor.isoWhiskerRight (ranIsoOpenLimits π B) ((Functor.whiskeringRight O _ _).obj U))
      upZ).app K.cochainComplex
  exact ⟨g ≫ a.hom, quasiIso_comp g a.hom⟩

end Masullo.ADIV.CoefficientReduction
