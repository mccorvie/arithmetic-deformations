module

public import TauCeti.RingTheory.DeltaRing.ColimPerfection

/-! Complete II.3.8.4.1. The direct perfection step as a universal
property of ring maps with the δ condition written separately. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    {B : Type*} [CommRing B] [DeltaRing p B]

/-- The inclusion into the direct limit before completion. -/
@[expose] public def initial (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] :
    A →+* ColimPerfection p A :=
  RingHom.IterateColimit.of (DeltaRing.frobenius p A)

/-- Stage zero respects δ. -/
public theorem initial_delta : IsDeltaMap p (initial p A) :=
  ColimPerfection.isDeltaMap_of p A

/-- The direct limit has the universal property for all δ-maps into perfect rings. -/
public theorem colimit_lift (hb : IsPerfect p B) {f : A →+* B} (hf : IsDeltaMap p f) :
    ∃! g : ColimPerfection p A →+* B, IsDeltaMap p g ∧ g.comp (initial p A) = f := by
  let e := ColimPerfection.lift p A hb
  let a := (⟨f, hf⟩ : {k : A →+* B // IsDeltaMap p k})
  refine ⟨(e a).val, ⟨(e a).property, RingHom.ext (ColimPerfection.lift_apply_of hb a)⟩, ?_⟩
  intro g hg
  have h : e.symm ⟨g, hg.1⟩ = a := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    exact (ColimPerfection.lift_symm_apply hb ⟨g, hg.1⟩ x).trans (RingHom.congr_fun hg.2 x)
  exact congrArg Subtype.val (e.symm_apply_eq.mp h)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
