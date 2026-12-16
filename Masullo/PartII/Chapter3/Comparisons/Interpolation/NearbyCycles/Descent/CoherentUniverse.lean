module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentSpecialization
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.SheafifiedCohomologyPresheaf

/-! Complete II.3.8.4.1. Lifting the rings before taking the fixed
complex agrees with the universe convention in the affine statement. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
open CategoryTheory CochainComplex AlgebraicTopology PrimeComparison ArtinSchreier FiniteFixed
open Stacks.Cohomology.HigherDirectImagePresheaf
attribute [local instance] HasDerivedCategory.standard
universe u

private def coneChange {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℤ}
    (a : K ⟶ K) (b : L ⟶ L) (e : K ≅ L) (h : a ≫ e.hom = e.hom ≫ b) :
    mappingCone a ≅ mappingCone b where
  hom := mappingCone.map a b e.hom e.hom h
  inv := mappingCone.map b a e.inv e.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, h, e.inv_hom_id_assoc])
  hom_inv_id := by rw [← mappingCone.map_comp]; simp only [e.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp only [e.inv_hom_id, mappingCone.map_id]

private theorem compose_naturality {C : Type*} [Category* C] {S T U V W Y : C}
    {f : S ⟶ T} {g : T ⟶ U} {a : V ⟶ W} {b : W ⟶ Y}
    {x : S ⟶ V} {y : T ⟶ W} {z : U ⟶ Y}
    (h : x ≫ a = f ≫ y) (k : y ≫ b = g ≫ z) :
    x ≫ (a ≫ b) = (f ≫ g) ≫ z := by
  rw [← Category.assoc, h, Category.assoc, k, Category.assoc]

private def liftRows {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (V : C ⥤ D) [V.Additive] :
    alternate C ⋙ V.mapHomologicalComplex (.up ℤ) ≅
      (Functor.whiskeringRight _ _ _).obj V ⋙ alternate D := by
  let e := Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso V
  let G := ComplexShape.embeddingUpNat.extendFunctor D
  refine NatIso.ofComponents (fun X ↦
    derivedMapExtendIso V ComplexShape.embeddingUpNat ((alternatingCofaceMapComplex C).obj X) ≪≫
    G.mapIso (e.app X)) ?_
  intro X Y f
  have h := congrArg G.map (e.hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact compose_naturality (derivedMapExtendIso_naturality V
    ((alternatingCofaceMapComplex C).map f)) h

variable {X : CosimplicialObject CommRingCat.{u}} (φ : X ⟶ X)

/-- The two universe conventions give isomorphic cochain complexes,
including the shifted cone of one minus Frobenius. -/
public def changeUniverse :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).obj
      (mappingCocone (𝟙 _ - cochains.map φ)) ≅
    mappingCocone (𝟙 _ - cochains.map (Functor.whiskerRight φ upper)) := by
  let U := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let V := AddCommGrpCat.uliftFunctor.{u+1,u}
  let H := V.mapHomologicalComplex (.up ℤ)
  let e : H.obj (cochains.obj X) ≅ cochains.obj (X ⋙ upper) := (liftRows V).app (X ⋙ U)
  have h : H.map (cochains.map φ) ≫ e.hom =
      e.hom ≫ cochains.map (Functor.whiskerRight φ upper) :=
    (liftRows V).hom.naturality (Functor.whiskerRight φ U)
  let f := 𝟙 _ - cochains.map φ
  have he : H.map f ≫ e.hom = e.hom ≫ (𝟙 _ - cochains.map (Functor.whiskerRight φ upper)) := by
    rw [show f = _ from (rfl : f = 𝟙 _ - cochains.map φ), Functor.map_sub,
      CategoryTheory.Functor.map_id, Preadditive.sub_comp, Category.id_comp, h,
      Preadditive.comp_sub, Category.comp_id]
  exact (H.commShiftIso (-1 : ℤ)).app (mappingCone f) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso f V ≪≫ coneChange _ _ e he)

/-- Evaluating the lifted diagram computes the fixed object used in
the common-target reduction, with no loss of coefficients. -/
public def changeUniverseDerived :
    Choices.fixedObject φ ≅ DerivedCategory.Q.obj
      (mappingCocone (𝟙 _ - cochains.map (Functor.whiskerRight φ upper))) :=
  DerivedCategory.Q.mapIso (changeUniverse φ)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Coherent
