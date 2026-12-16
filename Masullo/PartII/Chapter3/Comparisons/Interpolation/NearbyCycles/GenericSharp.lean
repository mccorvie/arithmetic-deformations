module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.GenericRoots
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.TiltOpen

/-! Complete II.3.8.4.1. The multiplicative comparison and idempotents of the generic opens. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti Perfection

variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]
    (P : Prism p T) (D : P.Orientation)

local notation "B" => T ⧸ P.ideal
local notation "π" => Ideal.Quotient.mk (Ideal.span {(p : T)})
local notation "W" => Localization.Away (p : B)

private theorem inj_generic (hr : IsLeftRegular (p : B)) :
    Function.Injective (algebraMap B (W)) := by
  apply IsLocalization.injective (M := Submonoid.powers (p : B))
  exact Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr
    (isLeftRegular_iff_right_eq_zero_of_mul.mp hr))

variable [Fact (¬IsUnit (p : T ⧸ P.ideal))]

/-- On the generic opens of a transversal perfect prism the multiplicative
monoid on the tilt is the inverse limit under p-th powers on the untilt. -/
public def genericRoots (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : B)) :
    Localization.Away (equiv P D perf (π D.gen)) ≃* Perfection (W) p := by
  let := PrimeComparison.boundedPrism_residue_complete P hb D
  let t := equiv P D perf (π D.gen)
  let q : PreTilt B p ≃* Perfection B p := (quotientMulEquiv p (Ideal.span {(p : B)})).symm
  have h : Associated (coeffMonoidHom B p 0 (q t)) (p : B) :=
    (roots_zero t).symm ▸ sharp P D hb perf
  have : IsLocalization.Away (coeffMonoidHom B p 0 (q t)) (W) :=
    IsLocalization.Away.of_associated h.symm
  exact genericEquiv q t (inj_generic P hr) (root_closed P D perf hr (W))

/-- Evaluating the comparison at coordinate zero extends the sharp map. -/
public theorem genericRoots_zero (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : B))
    (x : PreTilt B p) :
    letI := PrimeComparison.boundedPrism_residue_complete P hb D
    coeffMonoidHom (W) p 0 (genericRoots P D hb perf hr
      (algebraMap _ (Localization.Away (equiv P D perf (π D.gen))) x)) =
      algebraMap B (W) x.untilt := by
  let := PrimeComparison.boundedPrism_residue_complete P hb D
  let t := equiv P D perf (π D.gen)
  let q : PreTilt B p ≃* Perfection B p := (quotientMulEquiv p (Ideal.span {(p : B)})).symm
  have h : Associated (coeffMonoidHom B p 0 (q t)) (p : B) :=
    (roots_zero t).symm ▸ sharp P D hb perf
  have : IsLocalization.Away (coeffMonoidHom B p 0 (q t)) (W) :=
    IsLocalization.Away.of_associated h.symm
  refine (congrArg (coeffMonoidHom (W) p 0)
    (genericEquiv_apply q t (inj_generic P hr) (root_closed P D perf hr (W)) x)).trans ?_
  exact congrArg (algebraMap B (W)) (roots_zero x)

private def constIdem (U : Type*) [CommMonoid U] (p : ℕ) [h : Fact p.Prime] :
    {x : Perfection U p // IsIdempotentElem x} ≃ {x : U // IsIdempotentElem x} where
  toFun x := ⟨coeffMonoidHom _ _ 0 x.val, x.property.map _⟩
  invFun x := ⟨⟨fun _ => x.val, fun _ => x.property.pow_eq h.out.ne_zero⟩,
    extMonoid fun _ => x.property⟩
  left_inv x := by
    apply Subtype.ext
    apply extMonoid
    intro n
    have hi : IsIdempotentElem (coeffMonoidHom U p n x.val) := x.property.map _
    exact (coeffMonoidHom_pow_p_pow_self x.val n).symm.trans
      (hi.pow_eq (pow_ne_zero n h.out.ne_zero))
  right_inv _ := rfl

/-- Idempotents agree on the two generic opens. This is the comparison
of clopens, hence the geometric data for sections of finite constants. -/
public def genericIdempotents (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : B)) :
    {x : Localization.Away (equiv P D perf (π D.gen)) // IsIdempotentElem x} ≃
      {x : W // IsIdempotentElem x} := by
  let i := genericRoots P D hb perf hr
  refine (i.toEquiv.subtypeEquiv (p := IsIdempotentElem) (q := IsIdempotentElem)
    (fun x => ?_)).trans (constIdem (W) p)
  change x * x = x ↔ i x * i x = i x
  rw [← map_mul, i.injective.eq_iff]

/-- The idempotent comparison is induced by a multiplicative map on the
entire generic ring. -/
public theorem genericIdempotents_apply (hb : P.IsBounded)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (hr : IsLeftRegular (p : B))
    (x : {x : Localization.Away (equiv P D perf (π D.gen)) // IsIdempotentElem x}) :
    (genericIdempotents P D hb perf hr x).val =
      coeffMonoidHom (W) p 0 (genericRoots P D hb perf hr x.val) := by rfl

/-- Idempotent root sequences are constant. -/
public def constantIdempotents (U : Type*) [CommMonoid U] (p : ℕ) [Fact p.Prime] :
    {x : Perfection U p // IsIdempotentElem x} ≃ {x : U // IsIdempotentElem x} :=
  constIdem U p

public theorem constantIdempotents_apply (U : Type*) [CommMonoid U] (p : ℕ) [Fact p.Prime]
    (x : {x : Perfection U p // IsIdempotentElem x}) :
    (constantIdempotents U p x).val = coeffMonoidHom _ _ 0 x.val := by rfl

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
