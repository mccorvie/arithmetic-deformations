module

public import TauCeti.RingTheory.AdicCompletion.Perfection
public import TauCeti.RingTheory.Prismatic.Orientation

/-! Complete II.3.8.4.1. The tilt of the coefficient ring for the empty presentation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt

open TauCeti
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime] {T : Type*} [CommRing T]

/-- In a reduced ring the torsion at a single element is killed by that
element. This gives separatedness even when the element is a zero divisor. -/
private theorem complete_of_reduced [IsReduced T] (e : T)
    (hd : IsDerivedComplete (Ideal.span {e}) T) : IsAdicComplete (Ideal.span {e}) T := by
  let K := ⨅ n : ℕ, Ideal.span {e ^ n}
  have hk : K ≤ e • K := by
    intro x hx
    have div (n : ℕ) : ∃ y, x = e ^ n * y :=
      Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp hx n)
    obtain ⟨y, hy⟩ := div 2
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨e * y,
      (Submodule.mem_iInf _).mpr fun n => ?_, by rw [smul_eq_mul, ← mul_assoc, ← sq, hy]⟩
    obtain ⟨z, hz⟩ := div (2 + n)
    have h : e * (y - e ^ n * z) = 0 := by
      apply IsReduced.eq_zero
      refine ⟨2, ?_⟩
      rw [mul_pow, sq (y - _), ← mul_assoc, mul_sub (e ^ 2), ← mul_assoc, ← pow_add, ← hz, ← hy,
        sub_self, zero_mul]
    rw [mul_sub, sub_eq_zero, mul_left_comm] at h
    exact Ideal.mem_span_singleton.mpr ⟨e * z, h⟩
  have hzero := hd.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self _) hk
  refine (TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton _)).mpr ⟨hd, ⟨fun x hx =>
      (Submodule.eq_bot_iff K).mp hzero x ((Submodule.mem_iInf _).mpr fun n => ?_)⟩⟩
  simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] using hx n

variable [DeltaRing p T]

/-- Bijective lifted Frobenius induces bijective absolute Frobenius. -/
public theorem perfect (perf : Function.Bijective (DeltaRing.frobenius p T)) :
    PerfectRing (ModP T p) p := by
  let π := Ideal.Quotient.mk (Ideal.span {(p : T)})
  have hz : π (p : T) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h (x : T) : π (DeltaRing.frobenius p T x) = (π x)^p := by
    rw [DeltaRing.frobenius_apply, map_add, map_pow, map_mul, hz, zero_mul, add_zero]
  constructor
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hx : π (DeltaRing.frobenius p T x) = π (DeltaRing.frobenius p T y) := by
      rw [h, h]; exact hab
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at hx ⊢
    obtain ⟨z, hz⟩ := hx
    obtain ⟨w, rfl⟩ := perf.surjective z
    exact ⟨w, perf.injective (by rw [map_sub, map_mul, map_natCast, hz])⟩
  · intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := perf.surjective x
    exact ⟨π y, (h y).symm⟩

variable (P : Prism p T)

/-- The characteristic-p reduction is complete at the reduced equation.
This uses neither transversality nor a Noetherian assumption. -/
public theorem reduction_complete (D : P.Orientation)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) :
    IsAdicComplete (P.ideal.map (Ideal.Quotient.mk (Ideal.span {(p : T)}))) (ModP T p) := by
  let S := ModP T p
  have hred : IsReduced S := by
    apply (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr
    intro x hx
    exact (perfect perf).bijective_frobenius.injective (hx.trans (zero_pow hp.out.ne_zero).symm)
  have hd : IsDerivedComplete P.ideal T := P.isDerivedComplete.of_le le_sup_right
  have hd' : IsDerivedComplete P.ideal S := by
    let l := LinearMap.toSpanSingleton T T (p : T)
    have he : LinearMap.range l = Ideal.span {(p : T)} := LinearMap.range_toSpanSingleton _
    dsimp only [S, ModP]
    rw [← he]
    exact hd.quotient_range hd l
  rw [D.ideal_eq] at hd' ⊢
  rw [Ideal.map_span, Set.image_singleton]
  apply complete_of_reduced
  apply TauCeti.isDerivedComplete_span_singleton_iff.mpr
  have h := TauCeti.isDerivedComplete_span_singleton_iff.mp hd'
  convert h using 1
  ext x n
  simp only [TauCeti.telescope_apply, Algebra.smul_def]
  rfl

/-- Interchange the two principal quotients in the perfect prism. -/
public def swap :
    ModP T p ⧸ P.ideal.map (Ideal.Quotient.mk (Ideal.span {(p : T)})) ≃+*
      ModP (T ⧸ P.ideal) p :=
  (DoubleQuot.quotQuotEquivComm _ _).trans (Ideal.quotEquivOfEq (by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]))

private theorem transport {S U V : Type*} [CommRing S] [CommRing U] [CommRing V]
    [CharP S p] [CharP U p] [CharP V p] [PerfectRing S p] {π : S →+* U}
    (h : PerfectionMap p π) (i : U ≃+* V) :
    PerfectionMap p (i.toRingHom.comp π) where
  injective _ _ he := h.injective fun n => i.injective (he n)
  surjective f hf := by
    obtain ⟨x, hx⟩ := h.surjective (fun n => i.symm (f n))
      (fun n => by rw [← map_pow, hf])
    exact ⟨x, fun n => by rw [RingHom.comp_apply, hx, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]⟩

/-- In a nonzero prism quotient the residue characteristic is a nonunit. -/
public theorem nonunit [Nontrivial (T ⧸ P.ideal)] : ¬IsUnit (p : T ⧸ P.ideal) := by
  intro hu
  obtain ⟨x, hx⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := Ring.mem_jacobson_iff.mp P.natCast_mem_jacobson (-y)
  have h' := h.map (Ideal.Quotient.mk P.ideal)
  rw [map_add, map_one, map_mul, map_natCast, map_neg, mul_neg, hx, neg_add_cancel] at h'
  exact not_isUnit_zero h'

variable [Fact (¬IsUnit (p : T ⧸ P.ideal))]

/-- The characteristic-p reduction of a perfect prism is the inverse limit
of Frobenius on its residue ring modulo p. -/
public def equiv (D : P.Orientation)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) :
    ModP T p ≃+* PreTilt (T ⧸ P.ideal) p := by
  have : Fact (¬IsUnit (p : T)) := ⟨fun h => Fact.out (p := ¬IsUnit (p : T ⧸ P.ideal))
    (by simpa only [map_natCast] using h.map (Ideal.Quotient.mk P.ideal))⟩
  let J := P.ideal.map (Ideal.Quotient.mk (Ideal.span {(p : T)}))
  have : CharP (ModP T p ⧸ J) p :=
    (swap P).toRingHom.charP (swap P).injective p
  have := perfect perf
  have := reduction_complete P D perf
  exact (transport (PerfectionMap.of_isAdicComplete p J) (swap P)).equiv

/-- The zeroth coordinate is the canonical reduction from the prism. -/
public theorem coeff_equiv (D : P.Orientation)
    (perf : Function.Bijective (DeltaRing.frobenius p T)) (x : T) :
    PreTilt.coeff 0 (equiv P D perf (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk (Ideal.span {(p : T ⧸ P.ideal)}) (Ideal.Quotient.mk P.ideal x) := by
  change swap P (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) = _
  rw [swap, RingEquiv.trans_apply]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.PrismTilt
