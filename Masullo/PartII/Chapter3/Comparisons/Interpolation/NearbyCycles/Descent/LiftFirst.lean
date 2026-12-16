module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftAdic
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion

/-! Complete II.3.8.4.1. Lift functions on the original reduction
to the p-adic completion, naturally in the ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open TauCeti CategoryTheory
universe u

variable (p : ℕ) (A : CommRingCat.{u})

local notation "W" => AdicCompletion (Ideal.span {(p : A)}) A
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : W)})

/-- Modulo p the map to the completion has a canonical inverse. -/
@[expose] public def modEquiv : ModP A p ≃+* ModP (W) p :=
  RingEquiv.ofBijective _ (bijective p A)

/-- Evaluate the completion at the first precision level. -/
@[expose] public def first : (W) →+* ModP A p :=
  (modEquiv p A).symm.toRingHom.comp π

/-- On the original ring this is reduction. -/
public theorem first_unit (x : A) :
    first p A (((unit p).app A).hom x) = Ideal.Quotient.mk _ x :=
  (modEquiv p A).symm_apply_apply (Ideal.Quotient.mk _ x)

variable {A} in
/-- The inverse comparison of the closed fibres is natural. -/
public theorem first_natural {B : CommRingCat.{u}} (f : A ⟶ B) (x : (completion p).obj A) :
    first p B (((completion p).map f).hom x) = Sharp.modMap p f.hom (first p A x) := by
  obtain ⟨a, ha⟩ := (modEquiv p A).surjective (π x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : π (((unit p).app A).hom a) = π x := ha
  let b := ((completion p).map f).hom
  change (modEquiv p B).symm (Sharp.modMap p b (π x)) =
    Sharp.modMap p f.hom ((modEquiv p A).symm (π x))
  rw [← hx]
  change first p B (b (((unit p).app A).hom a)) =
    Sharp.modMap p f.hom (first p A (((unit p).app A).hom a))
  have hb : b (((unit p).app A).hom a) = ((unit p).app B).hom (f.hom a) :=
    Completed.adicHom_of f.hom (map_natCast _ p) a
  rw [hb, first_unit, first_unit]
  rfl

variable [Fact p.Prime]

/-- The closed fibre of the original ring supports unique lifts to its completion. -/
public theorem first_lifting : Lifting (first p A) := by
  have h := complete p A
  have h₀ := closed p (W)
  refine ⟨(modEquiv p A).symm.surjective.comp h₀.surj, ?_, ?_⟩
  · intro x hx
    apply h₀.radical
    rw [RingHom.mem_ker] at hx ⊢
    exact (modEquiv p A).symm.injective (hx.trans (map_zero _).symm)
  · intro x hx
    obtain ⟨y, hy, he⟩ := h₀.exists_lift _ (hx.map (modEquiv p A))
    exact ⟨y, hy, (congrArg (modEquiv p A).symm he).trans
      ((modEquiv p A).symm_apply_apply x)⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
