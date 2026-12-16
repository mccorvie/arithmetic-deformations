module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftFirst
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.CoherentDiagram

/-! Complete II.3.8.4.1. A natural transformation from lifted integral
constant sections to completed Laurent coefficients. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open CategoryTheory Coherent
universe u

variable (p : ℕ) [Fact p.Prime]

/-- The original coefficient universe is retained on the constant side. -/
@[expose] public def scalar (A : CommRingCat.{u}) : (ULift.{u+1} (ZMod 0)) →+* A :=
  (Int.castRingHom A).comp ULift.ringEquiv.toRingHom

private theorem scalar_map {A B : CommRingCat.{u}} (g : A ⟶ B) (z : (ULift.{u+1} (ZMod 0))) :
    g.hom (scalar A z) = scalar B z :=
  map_intCast g.hom (z.down : ℤ)

/-- Additive coefficients on completed rings, lifted after completion. -/
@[expose] public def groups : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
  completion p ⋙ upper ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- Evaluate closed-fibre functions with integer values in the completion. -/
@[expose] public def value (A : CommRingCat.{u}) :
    LocallyConstant (PrimeSpectrum (ModP A p)) (ULift.{u+1} (ZMod 0)) →+ ULift.{u+1} ((completion p).obj A) :=
  ULift.ringEquiv.symm.toRingHom.toAddMonoidHom.comp
    (evaluate (first_lifting p A) (scalar ((completion p).obj A)))

/-- The evaluation maps respect all ring homomorphisms. -/
@[expose] public def lift :
    Sharp.modFunctor.{u} p ⋙ Sharp.functions (ULift.{u+1} (ZMod 0)) ⟶ groups p where
  app A := AddCommGrpCat.ofHom (value p A)
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro u
    exact congrArg ULift.up (natural (first_lifting p A) (first_lifting p B)
      ((completion p).map f).hom (Sharp.modMap p f.hom) (first_natural p f) _ _
      (scalar_map ((completion p).map f)) u).symm

/-- Every endomorphism lifting the p-power map fixes these integer sections. -/
public theorem lift_fixed (A : CommRingCat.{u}) (φ : A ⟶ A)
    (h : ∀ x, Sharp.modMap p φ.hom x = x ^ p) :
    (lift p).app A ≫ (groups p).map φ = (lift p).app A := by
  apply ConcreteCategory.hom_ext
  intro u
  exact congrArg ULift.up (invariant (first_lifting p A) ((completion p).map φ).hom p
    (fun x ↦ (first_natural p φ x).trans (h _))
    _ (scalar_map ((completion p).map φ)) u)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
