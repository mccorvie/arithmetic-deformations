module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.TaylorTensor.Category

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.1.4, pp. 20–21 (`thm:crystal-fibre`, lines 1149–1181).
Complete II.3.4.1.3, pp. 182–184 (`2:thm:crystal-fibre`, lines 15099–15202).

Use the chosen tensor connection, structure sheaf and comparison isomorphisms
over the identity. Full faithfulness lifts the structural arrows. Induction
along the faithful functor proves the coherence laws for precisely those
arrows, including the pentagon, the triangle and the symmetric hexagons.
-/

public section
noncomputable section
namespace Masullo.ADIV
open CategoryTheory
open scoped MonoidalCategory
universe u

variable {B : CrystalSpace.{u}} {D : AdicCharts B}
local notation "Strat" => ObjectProperty.FullSubcategory
  (FiniteCartesian (Functor.op (Functor.op (adicFirst B)) ⋙ D.rings))

namespace TaylorModel
attribute [local instance] finiteCartesian_isMonoidal
variable (F : TaylorModel D)

/-- The comparison of tensor transport in the finite cartesian subcategory. -/
@[expose] def multiplication (X Y : TaylorBundle B) :
    F.functor.obj X ⊗ F.functor.obj Y ≅ F.functor.obj (F.tensor X Y) :=
  ObjectProperty.isoMk _ (F.tensorIso X Y)

/-- The comparison of the two units in the finite cartesian subcategory. -/
@[expose] def unitComparison : 𝟙_ (Strat) ≅ F.functor.obj (unit D) :=
  ObjectProperty.isoMk _ F.unitIso

/-- Tensor the horizontal maps by lifting the pointwise tensor conjugated
by the two canonical comparisons. Lift the associator and unitors in the
same way, retaining the actual glued tensor on objects. -/
@[expose, instance_reducible] def operations : MonoidalCategoryStruct (TaylorBundle B) where
  tensorObj := F.tensor
  tensorUnit := unit D
  whiskerLeft X _ _ f := F.fullyFaithful.preimage
    ((F.multiplication _ _).inv ≫ (F.functor.obj X ◁ F.functor.map f) ≫ (F.multiplication _ _).hom)
  whiskerRight f Y := F.fullyFaithful.preimage
    ((F.multiplication _ _).inv ≫ (F.functor.map f ▷ F.functor.obj Y) ≫ (F.multiplication _ _).hom)
  tensorHom f g := F.fullyFaithful.preimage
    ((F.multiplication _ _).inv ≫ (F.functor.map f ⊗ₘ F.functor.map g) ≫ (F.multiplication _ _).hom)
  associator X Y Z := F.fullyFaithful.preimageIso
    (((F.multiplication _ _).symm ≪≫ ((F.multiplication _ _).symm ⊗ᵢ .refl _))
      ≪≫ α_ (F.functor.obj X) (F.functor.obj Y) (F.functor.obj Z)
      ≪≫ ((.refl _ ⊗ᵢ F.multiplication _ _) ≪≫ F.multiplication _ _))
  leftUnitor X := F.fullyFaithful.preimageIso
    (((F.multiplication _ _).symm ≪≫ (F.unitComparison.symm ⊗ᵢ .refl _)) ≪≫ λ_ (F.functor.obj X))
  rightUnitor X := F.fullyFaithful.preimageIso
    (((F.multiplication _ _).symm ≪≫ (.refl _ ⊗ᵢ F.unitComparison.symm)) ≪≫ ρ_ (F.functor.obj X))

/-- The functor preserves the specified operations with the given comparisons. -/
@[expose] def inducingData :
    letI := F.operations
    Monoidal.InducingFunctorData F.functor :=
  letI := F.operations
  { μIso := F.multiplication
    εIso := F.unitComparison
    whiskerLeft_eq := fun _ {_ _} _ => F.fullyFaithful.map_preimage _
    whiskerRight_eq := fun {_ _} _ _ => F.fullyFaithful.map_preimage _
    tensorHom_eq := fun {_ _ _ _} _ _ => F.fullyFaithful.map_preimage _
    associator_eq := fun _ _ _ => F.fullyFaithful.map_preimage _
    leftUnitor_eq := fun _ => F.fullyFaithful.map_preimage _
    rightUnitor_eq := fun _ => F.fullyFaithful.map_preimage _ }

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The tensor connection and ordinary
differential satisfy the monoidal category laws. -/
@[expose, instance_reducible] def monoidal : MonoidalCategory (TaylorBundle B) :=
  letI := F.operations
  letI := F.fullyFaithful.faithful
  Monoidal.induced F.functor F.inducingData

/-- Strong monoidality with the tensor and unit identifications over the
identity. These are the maps `tensorIso` and `unitIso` on underlying diagrams. -/
@[expose, instance_reducible] def strong :
    letI := F.monoidal
    F.functor.Monoidal :=
  letI := F.operations
  letI := F.fullyFaithful.faithful
  Monoidal.fromInducedMonoidal F.functor F.inducingData

/-- The pointwise symmetry lifts to the tensor connections. -/
@[expose, instance_reducible] def symmetric :
    letI := F.monoidal
    SymmetricCategory (TaylorBundle B) :=
  letI := F.monoidal
  letI := F.strong
  letI := F.fullyFaithful.full
  letI := F.fullyFaithful.faithful
  SymmetricCategory.ofFullyFaithful F.functor

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The Taylor functor preserves the symmetry
as well as the associator and unitors. -/
@[expose, instance_reducible] def braided :
    letI := F.monoidal
    letI := F.symmetric
    F.functor.Braided := by
  letI := F.monoidal
  letI := F.strong
  letI := F.fullyFaithful.full
  letI := F.fullyFaithful.faithful
  letI := F.symmetric
  refine { braided := ?_ }
  intro X Y
  let e := (Functor.Monoidal.μIso F.functor X Y).symm ≪≫
    β_ (F.functor.obj X) (F.functor.obj Y) ≪≫ Functor.Monoidal.μIso F.functor Y X
  have h : (β_ X Y).hom = F.functor.preimage e.hom := rfl
  rw [h, Functor.map_preimage]
  exact (Functor.Monoidal.μIso F.functor X Y).hom_inv_id_assoc _

end TaylorModel
end Masullo.ADIV
