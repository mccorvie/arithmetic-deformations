module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericRecovery

/-! Complete II.3.8.4.1. The restriction map really is given component by
component by the original ring maps to the marked tests. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
universe u

open CategoryTheory Limits Opposite HomologicalComplex TauCeti Reflection
open GenericZero LiftConstants
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}
local notation "Z" => ComplexShape.up ℤ
local notation "𝒫" => ObjectProperty.FullSubcategory (tests p R)
variable {I : CochainComplex.Plus (Sheaf (testTopology p R) AddCommGrpCat.{u+1})}

/-- The ordinary sheafification unit followed by the replacement. -/
@[expose] public def unit (t : model p R ⟶ I) :
    presheaves p R ⟶ ((sheafToPresheaf _ _).mapHomologicalComplex Z).obj I.obj :=
  (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (testTopology p R) AddCommGrpCat.{u+1}).unit Z).app
      (presheaves p R) ≫ ((sheafToPresheaf _ _).mapHomologicalComplex Z).map t.hom

/-- Projecting to one test gives restriction along its marking followed
by the local comparison to the injective replacement, on the nose. -/
public theorem projection (t : model p R ⟶ I) (i : ℤ) (X : 𝒫) :
    (resolved t).f i ≫ limit.π (I.obj.X i).obj (op (op X)) =
      ((Generic.complex p.val).map ((Generic.perfectMarking p R).app X)).f i ≫
        ((unit t).f i).app (op (op X)) := by
  let M := model p R
  let a := augmentation p R ≫ (NatTrans.mapHomologicalComplex
    (sheafificationAdjunction (testTopology p R) AddCommGrpCat.{u+1}).unit Z).app
      (presheaves p R)
  change (limit.lift (M.obj.X i).obj ⟨(affine p R).X i, a.f i⟩ ≫
    limMap (t.hom.f i).hom) ≫ _ = _
  rw [Category.assoc, limMap_π, limit.lift_π_assoc]
  exact Category.assoc (((augmentation p R).f i).app (op (op X)))
    (((NatTrans.mapHomologicalComplex
      (sheafificationAdjunction (testTopology p R) AddCommGrpCat.{u+1}).unit Z).app
        (presheaves p R)).f i |>.app (op (op X))) ((t.hom.f i).hom.app (op (op X)))


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericUnit
