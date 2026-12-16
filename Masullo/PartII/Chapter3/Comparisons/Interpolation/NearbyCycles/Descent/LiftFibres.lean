module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftLocal

/-! Complete II.3.8.4.1. Lift the clopen fibres of a locally constant
function to orthogonal idempotents and evaluate it in the original ring. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
open PrimeSpectrum TopologicalSpace

/-- The properties of a quotient required to evaluate locally constant
functions on its spectrum in the original ring. -/
public structure Lifting {A B : Type*} [CommRing A] [CommRing B] (q : A →+* B) : Prop where
  surj : Function.Surjective q
  radical : RingHom.ker q ≤ Ring.jacobson A
  exists_lift (x : B) : IsIdempotentElem x → ∃ y : A, IsIdempotentElem y ∧ q y = x

variable {A B L : Type*} [CommRing A] [CommRing B] [CommRing L]
    {q : A →+* B} {ι : L →+* A} {f g : LocallyConstant (PrimeSpectrum B) L} {a b : A}

private theorem vanishes (h : Lifting q) (ha : IsIdempotentElem a) (hz : q a = 0) :
    a = 0 := by
  have hu := Ring.mem_jacobson_iff.mp (h.radical (RingHom.mem_ker.mpr hz)) (-1)
  apply hu.mul_left_cancel
  rw [mul_zero, add_mul, one_mul, mul_neg_one, neg_mul, ha.eq, neg_add_cancel]

private theorem lift_fibre (h : Lifting q) (f : LocallyConstant (PrimeSpectrum B) L) (r : L) :
    ∃ a : A, IsIdempotentElem a ∧ ∀ x : PrimeSpectrum B, q a ∉ x.asIdeal ↔ f x = r := by
  let U : Clopens (PrimeSpectrum B) := ⟨_, f.isLocallyConstant.isClopen_fiber r⟩
  obtain ⟨s, hs⟩ := isIdempotentElemEquivClopens.surjective U
  obtain ⟨a, ha, he⟩ := h.exists_lift s.val s.property
  refine ⟨a, ha, fun x ↦ ?_⟩
  rw [he]
  change x ∈ isIdempotentElemEquivClopens s ↔ x ∈ U
  rw [hs]

private theorem orthogonal (h : Lifting q) (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hd : ∀ x : PrimeSpectrum B, q a ∉ x.asIdeal → q b ∉ x.asIdeal → False) :
    a * b = 0 := by
  apply vanishes h (ha.mul hb)
  rw [map_mul]
  let e : {x : B // IsIdempotentElem x} := ⟨_, (ha.map q).mul (hb.map q)⟩
  let z : {x : B // IsIdempotentElem x} := ⟨0, mul_zero _⟩
  suffices e = z from congrArg Subtype.val this
  apply isIdempotentElemEquivClopens.injective
  apply SetLike.ext
  intro x
  change q a * q b ∉ x.asIdeal ↔ (0 : B) ∉ x.asIdeal
  exact ⟨fun hx ↦ (hd x (fun hy ↦ hx (Ideal.mul_mem_right _ _ hy))
    (fun hy ↦ hx (Ideal.mul_mem_left _ _ hy))).elim, fun hx ↦ (hx x.asIdeal.zero_mem).elim⟩

/-- Evaluate a locally constant function using the lifted fibre idempotents.
This also applies to the empty spectrum. -/
public theorem exists_rep (h : Lifting q) (ι : L →+* A) (f : LocallyConstant (PrimeSpectrum B) L) :
    ∃ a : A, Represents q ι f a := by
  classical
  choose d hd hp using lift_fibre h f
  refine ⟨∑ r ∈ f.range_finite.toFinset, d r * ι r, fun x ↦ ?_⟩
  refine ⟨d (f x), (hp _ x).mpr rfl, ?_⟩
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem (f x)
    (f.range_finite.mem_toFinset.mpr ⟨x, rfl⟩)]
  · rw [← mul_assoc, (hd _).eq]
  · intro r _ hn
    have he := orthogonal h (hd (f x)) (hd r) (fun y h₁ h₂ ↦
      hn (((hp r y).mp h₂).symm.trans ((hp _ y).mp h₁)))
    rw [← mul_assoc, he, zero_mul]

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.LiftConstants
