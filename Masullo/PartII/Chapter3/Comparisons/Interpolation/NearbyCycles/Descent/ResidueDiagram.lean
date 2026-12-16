module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueSections
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentArtinSchreier.Reduction
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-! Complete II.3.8.4.1. Natural reduction of the lifted constants and
the completed Laurent coefficients, before totalization. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory Limits Coherent PrimeComparison.ArtinSchreier
variable (p : Nat.Primes) [Fact p.val.Prime]

/-- Additive groups of the closed fibres in the same universe as the cochains. -/
@[expose] public def residueGroups : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} :=
  Sharp.modFunctor p.val ⋙ upper ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- The first precision map for completed sections. -/
@[expose] public def project : groups.{u} p.val ⟶ residueGroups p where
  app A := AddCommGrpCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
    ((first p.val A).comp ULift.ringEquiv.toRingHom)).toAddMonoidHom
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (first_natural p.val f x.down)

/-- Reduction of the locally constant integers on the closed fibres. -/
@[expose] public def reduceNat :
    Sharp.modFunctor.{u} p.val ⋙ Sharp.functions (ULift.{u+1} (ZMod 0)) ⟶
      Sharp.modFunctor p.val ⋙ Sharp.functions (ULift.{u+1} (ZMod p.val)) :=
  Functor.whiskerLeft (Sharp.modFunctor p.val)
    (Sharp.post (reduceScalar p.val).toAddMonoidHom)

/-- Residue evaluation is a natural transformation of the actual diagrams. -/
@[expose] public def residueNat :
    Sharp.modFunctor.{u} p.val ⋙ Sharp.functions (ULift.{u+1} (ZMod p.val)) ⟶
      residueGroups p where
  app A := AddCommGrpCat.ofHom (ULift.ringEquiv.symm.toRingHom.toAddMonoidHom.comp
    (residue (killed p.val A)))
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up
      (residue_map (killed p.val A) (killed p.val B) (Sharp.modMap p.val f.hom) x).symm

/-- The map used for the integral comparison reduces to the fixed-point inclusion. -/
public theorem reduce_square :
    lift.{u} p.val ≫ project p = reduceNat p ≫ residueNat p := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro f
  exact congrArg ULift.up (first_value p.val A f)

/-- The difference has the same sign as the integral mapping cocone. -/
@[expose] public def difference : residueGroups.{u} p ⟶ residueGroups p :=
  𝟙 _ - Functor.whiskerRight (absoluteFrobenius p)
    (upper ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

/-- First precision commutes with a Frobenius lift. -/
public theorem project_difference (A : CommRingCat.{u}) (φ : A ⟶ A)
    (h : ∀ x, Sharp.modMap p.val φ.hom x = x ^ p.val) :
    (𝟙 _ - (groups p.val).map φ) ≫ (project p).app A =
      (project p).app A ≫ (difference p).app A := by
  apply ConcreteCategory.hom_ext
  intro x
  apply ULift.ext
  change first p.val A (x.down - ((completion p.val).map φ).hom x.down) =
    first p.val A x.down - (first p.val A x.down) ^ p.val
  erw [map_sub, first_natural, h]


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
