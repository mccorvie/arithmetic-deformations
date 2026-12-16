module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericComparison

/-! Complete II.3.8.4.1. The maps to all marked tests give one cochain map
from the original affine to the sections of the associated sheaf complex. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
universe u

open CategoryTheory Limits Opposite HomologicalComplex TauCeti Reflection
open LiftConstants GenericZero
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "Z" => ComplexShape.up ℤ
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)
local notation "N" => ComplexShape.embeddingUpNat

variable (p R)

/-- Restriction from the original affine along the marking of every test. -/
@[expose] public def augmentation :
    ((Functor.const (𝒫)ᵒᵖᵒᵖ).mapHomologicalComplex Z).obj
      ((Generic.complex p.val).obj (CommRingCat.of R)) ⟶ presheaves p R where
  f i :=
    { app := fun X ↦ (extendMap ((Generic.restrict p R).app X.unop.unop) N).f i
      naturality := by
        intro X Y f
        have h := (Generic.restrict p R).naturality f.unop.unop
        change 𝟙 _ ≫ (Generic.restrict p R).app _ = _ at h
        rw [Category.id_comp] at h
        change 𝟙 _ ≫ (extendMap ((Generic.restrict p R).app Y.unop.unop) N).f i = _ ≫ _
        rw [Category.id_comp, h, extendMap_comp, comp_f]
        rfl }
  comm' i j _ := NatTrans.ext (funext fun X ↦
    (extendMap ((Generic.restrict p R).app X.unop.unop) N).comm i j)

/-- A compatible family in a complex of sheaves gives a map into the
complex obtained by applying the section functor degree by degree. -/
@[expose] public def assemble {K : CochainComplex AddCommGrpCat.{u+1} ℤ}
    {I : CochainComplex (Sheaf (testTopology p R) AddCommGrpCat.{u+1}) ℤ}
    (a : ((Functor.const (𝒫)ᵒᵖᵒᵖ).mapHomologicalComplex Z).obj K ⟶
      ((sheafToPresheaf _ _).mapHomologicalComplex Z).obj I) :
    K ⟶ ((ResidueFibre.sections p R).mapHomologicalComplex Z).obj I where
  f i := limit.lift _ ⟨K.X i, a.f i⟩
  comm' i j _ := by
    apply limit.hom_ext
    intro U
    symm
    change (K.d i j ≫ limit.lift (I.X j).obj ⟨K.X j, a.f j⟩) ≫ limit.π (I.X j).obj U =
      (limit.lift (I.X i).obj ⟨K.X i, a.f i⟩ ≫ limMap (I.d i j).hom) ≫ limit.π (I.X j).obj U
    simp only [Category.assoc, limit.lift_π, limMap_π, limit.lift_π_assoc]
    exact (NatTrans.congr_app (a.comm i j) U).symm

/-- Restrict and sheafify before applying the derived functor unit. -/
@[expose] public def restrict :
    (Generic.complex p.val).obj (CommRingCat.of R) ⟶
      ((ResidueFibre.sections p R).mapHomologicalComplex Z).obj (model p R).obj :=
  assemble p R (augmentation p R ≫
    (NatTrans.mapHomologicalComplex
      (sheafificationAdjunction (testTopology p R) AddCommGrpCat.{u+1}).unit Z).app
        (presheaves p R))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
