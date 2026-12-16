module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ResidueKernel
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftSections

/-! Complete II.3.8.4.1. The integral map into the completion induces
the prime-field evaluation on reduction, functorially. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
universe u

open CategoryTheory
variable (p : ℕ)

/-- Reduce the lifted coefficient ring of integral sections. -/
@[expose] public def reduceScalar : ULift.{u+1} (ZMod 0) →+* ULift.{u+1} (ZMod p) :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((ZMod.castHom (dvd_zero p) (ZMod p)).comp ULift.ringEquiv.toRingHom)

/-- Reduce the values of a locally constant function. -/
@[expose] public def reduceSection (X : Type u) [TopologicalSpace X] :
    LocallyConstant X (ULift.{u+1} (ZMod 0)) →+
      LocallyConstant X (ULift.{u+1} (ZMod p)) :=
  LocallyConstant.mapAddMonoidHom (reduceScalar p).toAddMonoidHom

/-- The characteristic equation in the reduction of a ring. -/
public theorem killed (A : CommRingCat.{u}) : (p : ModP A p) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

variable [Fact p.Prime]

private theorem scalar_reduce (A : CommRingCat.{u}) (z : ULift.{u+1} (ZMod 0)) :
    first p A (scalar ((completion p).obj A) z) = modScalar (killed p A) (reduceScalar p z) := by
  obtain ⟨z⟩ := z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  change first p A (scalar ((completion p).obj A) (n : ULift.{u+1} (ZMod 0))) =
    modScalar (killed p A) (reduceScalar p (n : ULift.{u+1} (ZMod 0)))
  erw [map_intCast, map_intCast, map_intCast, map_intCast]
  rfl

/-- The actual lifted integral section has the expected closed-fibre value. -/
public theorem first_value (A : CommRingCat.{u})
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ULift.{u+1} (ZMod 0))) :
    first p A (value p A f).down =
      residue (killed p A) (reduceSection p _ f) := by
  apply Represents.unique _ (specification (id_lifting _) _ _)
    (id_lifting _).surj (id_lifting _).radical
  intro x
  obtain ⟨s, hs, he⟩ := specification (first_lifting p A) (scalar ((completion p).obj A)) f x
  refine ⟨first p A s, hs, ?_⟩
  change first p A s * first p A (evaluate _ _ f) =
    first p A s * modScalar (killed p A) (reduceScalar p (f x))
  erw [← scalar_reduce, ← map_mul, ← map_mul, he]
  rfl


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
