module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Mayer

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, (9.3.1). Totalization of finite
products of cospans, with its compatibility for additive functors and
natural transformations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits HomologicalComplex CochainComplex DerivedCategory
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard
local notation "upZ" => ComplexShape.up ℤ

local notation "Ch(" C ")" => CochainComplex C ℤ
local notation "hc(" F ")" => CategoryTheory.Functor.mapHomologicalComplex F upZ

variable {I : Type*} [Category* I] {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D]

/-- Take the two-open Mayer–Vietoris fibre in the final variable. -/
@[expose] def step (I C : Type*) [Category* I] [Category* C] [Abelian C] :
    (I × WalkingCospan ⥤ Ch(C)) ⥤ I ⥤ Ch(C) :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj (mayer C)

/-- Mayer–Vietoris fibres carry objectwise quasi-isomorphisms to objectwise
quasi-isomorphisms, also for a family of open pairs. -/
theorem step_quasi {X Y : I × WalkingCospan ⥤ Ch(C)} (u : X ⟶ Y)
    (hu : ∀ i, QuasiIso (u.app i)) (i : I) :
    QuasiIso (((step I C).map u).app i) :=
  mayer_quasi ((Functor.curry.map u).app i) (fun j => hu (i,j))

/-- Termwise extension commutes with each step. -/
def stepIso (H : C ⥤ D) [H.Additive] (X : I × WalkingCospan ⥤ Ch(C)) :
    (step I C).obj X ⋙ hc(H) ≅ (step I D).obj (X ⋙ hc(H)) :=
  Iso.symm <| NatIso.ofComponents (fun i => mayerIso H ((Functor.curry.obj X).obj i))
    (fun f => mayerIso_natural H ((Functor.curry.obj X).map f))

/-- The scalar comparison commutes with changing the coefficient functor. -/
theorem stepIso_trans {H K : C ⥤ D} [H.Additive] [K.Additive] (a : H ⟶ K)
    (X : I × WalkingCospan ⥤ Ch(C)) :
    (stepIso H X).hom ≫ (step I D).map (Functor.whiskerLeft X (a.mapHomologicalComplex upZ)) =
      Functor.whiskerLeft ((step I C).obj X) (a.mapHomologicalComplex upZ) ≫ (stepIso K X).hom := by
  apply NatTrans.ext
  funext i
  rw [NatTrans.comp_app, NatTrans.comp_app, ← cancel_epi ((stepIso H X).inv.app i),
    Iso.inv_hom_id_app_assoc, ← cancel_mono ((stepIso K X).inv.app i), Category.assoc,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  exact mayerIso_trans a ((Functor.curry.obj X).obj i)

end Masullo.ADII.Scholze.Projectivity.GlobalRational
