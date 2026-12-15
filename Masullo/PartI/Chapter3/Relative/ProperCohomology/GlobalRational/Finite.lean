module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.Projectivity

/-! Complete, Part I, Chapter 3.

ADII v1, (9.3.1), p. 27. Finite two-open descent preserves the
property that termwise change of rings computes derived change of rings. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ

open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

section Comparison

variable {C D : Type*} [Category* C] [Category* D]

private lemma app_biprod [Preadditive C] [Preadditive D] [HasBinaryBiproducts C]
    [HasBinaryBiproducts D] {F G : C ⥤ D} [F.Additive] [G.Additive] (u : F ⟶ G)
    {X Y : C} (hx : IsIso (u.app X)) (hy : IsIso (u.app Y)) : IsIso (u.app (X ⊞ Y)) := by
  have h : u.app (X ⊞ Y) ≫ (G.mapBiprod X Y).hom =
      (F.mapBiprod X Y).hom ≫ biprod.map (u.app X) (u.app Y) := by
    ext <;> simp only [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      biprod.map_fst, biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, u.naturality]
  let e := F.mapBiprod X Y ≪≫ biprod.mapIso (asIso (u.app X)) (asIso (u.app Y)) ≪≫
    (G.mapBiprod X Y).symm
  have hu : u.app (X ⊞ Y) = e.hom := by
    rw [← cancel_mono (G.mapBiprod X Y).hom, h]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [hu]
  infer_instance

private lemma app_cone [Abelian C] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    {F G : CochainComplex C ℤ ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
    (u : F ⟶ G) [NatTrans.CommShift u ℤ] {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (hF : F.mapTriangle.obj (mappingCone.triangle f) ∈ distTriang D)
    (hG : G.mapTriangle.obj (mappingCone.triangle f) ∈ distTriang D)
    (hx : IsIso (u.app X)) (hy : IsIso (u.app Y)) :
    IsIso (u.app (mappingCone f)) := by
  let T := mappingCone.triangle f
  let v : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
    Triangle.homMk _ _ (u.app _) (u.app _) (u.app _) (u.naturality T.mor₁)
      (u.naturality T.mor₂) (by
        dsimp
        simp only [Category.assoc, NatTrans.shift_app_comm u 1 T.obj₁, u.naturality_assoc])
  exact isIso₃_of_isIso₁₂ v hF hG hx hy

private lemma app_shift [HasShift C ℤ] [HasShift D ℤ] {F G : C ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] (u : F ⟶ G) [NatTrans.CommShift u ℤ] {X : C}
    (hx : IsIso (u.app X)) (n : ℤ) : IsIso (u.app (X⟦n⟧)) := by
  rw [u.app_shift n X]
  infer_instance

end Comparison

section Finite

variable {A B : Type} [CommRing A] [CommRing B] (p : A →+* B)

/-- Termwise extension computes the derived extension on the Mayer–Vietoris
fibre if it does on both opens and on their intersection. -/
theorem comparison_fibre {X Y Z : CochainComplex (ModuleCat.{0} A) ℤ}
    (u : X ⟶ Z) (v : Y ⟶ Z)
    (hx : IsIso ((totalDerivedExtensionScalars.{0,0,0} p).comparison.app X))
    (hy : IsIso ((totalDerivedExtensionScalars.{0,0,0} p).comparison.app Y))
    (hz : IsIso ((totalDerivedExtensionScalars.{0,0,0} p).comparison.app Z)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} p).comparison.app
      ((mappingCone (biprod.desc u (-v)))⟦(-1 : ℤ)⟧)) := by
  let T := totalDerivedExtensionScalars.{0,0,0} p
  let g := biprod.desc u (-v)
  let E := ModuleCat.extendScalars.{0,0,0} p
  let F := E.mapHomologicalComplex upZ ⋙ Q
  have hF : F.mapTriangle.obj (mappingCone.triangle g) ∈ distTriang _ :=
    isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _) _
      ((Functor.mapTriangleCompIso _ _).app _ ≪≫
        Q.mapTriangle.mapIso (mappingCone.mapTriangleIso g E))
  have hT : (Q ⋙ T.functor).mapTriangle.obj (mappingCone.triangle g) ∈ distTriang _ :=
    isomorphic_distinguished _ (T.functor.map_distinguished _
      (DerivedCategory.mappingCone_triangle_distinguished g)) _
        ((Functor.mapTriangleCompIso _ _).app _)
  let a : Q ⋙ T.functor ⟶ F := T.comparison
  have : NatTrans.CommShift a ℤ := T.comparison_commShift
  exact app_shift a (app_cone a g hT hF (app_biprod a hx hy) hz) _

end Finite
end Masullo.ADII.Scholze.Projectivity.GlobalRational
