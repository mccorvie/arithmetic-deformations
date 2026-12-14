module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Toric
public import Masullo.PartII.Chapter3.PrimewiseComparison.FreePD

/-! §II.3.7.1. Polynomial tests for the maps in the crystalline evaluation square. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open Crystalline TauCeti

universe u

section

variable {p : ℕ} [Fact p.Prime] {S : DividedPowerRing.{u}} {V : Type u}
    {J : Ideal (MvPolynomial V S)} {hJ : S.ideal.map MvPolynomial.C ≤ J}
    (D : DividedPowerEnvelope S MvPolynomial.C J hJ)

local notation "R" => D.object.carrier
local notation "L" => AdicCompletion (Ideal.span {(p : R)}) R
local notation "k" => algebraMap R L

/-- A presentation of a ring as a completed polynomial PD envelope gives an
extensionality test on the preimages of coefficients and variables. -/
theorem completedPD_equiv_ext {M B T : Type u} [CommRing M] [CommRing B] [CommRing T]
    [IsAdicComplete (Ideal.span {(p : T)}) T] (hr : IsLeftRegular (p : T))
    (e : M ≃+* L) (ρ : B →+* S) (hρ : Function.Surjective ρ)
    (c : B →+* M) (x : V → M)
    (hc : ∀ z, e (c z) = k (D.structureMap (ρ z)))
    (hx : ∀ i, e (x i) = k (D.algebraMap.toRingHom (MvPolynomial.X i)))
    {f g : M →+* T} (hb : ∀ z, f (c z) = g (c z))
    (hv : ∀ i, f (x i) = g (x i)) : f = g := by
  have he : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply completedPD_ext D hr
    apply MvPolynomial.ringHom_ext
    · intro s
      obtain ⟨z, rfl⟩ := hρ s
      have ha : e.symm (k (D.algebraMap.toRingHom (MvPolynomial.C (ρ z)))) = c z :=
        e.symm_apply_eq.mpr ((congrArg (k) (RingHom.congr_fun D.algebraMap_comp _)).trans
          (hc z).symm)
      exact (congrArg f ha).trans ((hb z).trans (congrArg g ha).symm)
    · intro i
      have ha := e.symm_apply_eq.mpr (hx i).symm
      exact (congrArg f ha).trans ((hv i).trans (congrArg g ha).symm)
  exact RingHom.ext fun z => (congrArg f (e.symm_apply_apply z)).symm.trans
    ((RingHom.congr_fun he (e z)).trans (congrArg g (e.symm_apply_apply z)))

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. An identification of a quotient with a
completed PD envelope respects δ if the base maps agree with δ, the
quotient carries the induced δ and Frobenius is toric on the variables.
Cancellation of p is needed only in the completed PD target. -/
theorem toricPD_reduction_delta {M B : Type u} [CommRing M] [CommRing B]
    [DeltaRing p M] {I : Ideal M} [DeltaRing p (M ⧸ I)]
    (hπ : DeltaRing.IsDeltaMap p (Ideal.Quotient.mk I))
    (ρ : B →+* S) (hρ : Function.Surjective ρ)
    (b : B →+* M) (x : V → M) (hx : ∀ i, DeltaRing.frobenius p M (x i) = x i ^ p)
    [IsAdicComplete (Ideal.span {(p : L)}) L] (hr : IsLeftRegular (p : L)) [DeltaRing p L]
    (hv : ∀ i, DeltaRing.delta p (k (D.algebraMap.toRingHom (MvPolynomial.X i))) = 0)
    (e : (M ⧸ I) ≃+* L)
    (he : ∀ z, e (Ideal.Quotient.mk I (b z)) = k (D.structureMap (ρ z)))
    (hex : ∀ i, e (Ideal.Quotient.mk I (x i)) = k (D.algebraMap.toRingHom (MvPolynomial.X i)))
    (hc : ∀ z, e (Ideal.Quotient.mk I (DeltaRing.delta p (b z))) =
      DeltaRing.delta p (e (Ideal.Quotient.mk I (b z)))) :
    DeltaRing.IsDeltaMap p (e.toRingHom.comp (Ideal.Quotient.mk I)) := by
  let π := Ideal.Quotient.mk I
  suffices h : DeltaRing.IsDeltaMap p e.toRingHom from h.comp hπ
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius (isLeftRegular_iff_isRegular.mp hr) _).mpr
  apply completedPD_equiv_ext D hr e ρ hρ (π.comp b) (π ∘ x) he hex
  · intro z
    change e (DeltaRing.frobenius p _ (π (b z))) = DeltaRing.frobenius p L (e (π (b z)))
    rw [← hπ.map_frobenius, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast,
      map_add, map_pow, map_mul, map_natCast, DeltaRing.frobenius_apply, hc]
  · intro i
    change e (DeltaRing.frobenius p _ (π (x i))) = DeltaRing.frobenius p L (e (π (x i)))
    rw [← hπ.map_frobenius, hx, map_pow, map_pow, hex, DeltaRing.frobenius_apply,
      hv, mul_zero, add_zero]

end

section

variable (p : ℕ) (S : DividedPowerRing.{u}) {V : Type u} (J : Ideal (MvPolynomial V S))

local notation "r" => MvPolynomial.rename (R := S.carrier) (fun i : V => (i, (0 : ℕ)))
local notation "t" => MvPolynomial.rename (R := S.carrier) (id : V → V)
local notation "tor" => ambientEnvelope S MvPolynomial.C (J.map (AlgHom.toRingHom t))
local notation "free" => ambientEnvelope S MvPolynomial.C (J.map (AlgHom.toRingHom r))
local notation "Dt" => DividedPowerRing.carrier (DividedPowerEnvelope.object tor)
local notation "Df" => DividedPowerRing.carrier (DividedPowerEnvelope.object free)
local notation:max "hat" T:arg => AdicCompletion (Ideal.span {(p : T)}) T
local notation "kt" => algebraMap Dt (hat Dt)
local notation "kf" => algebraMap Df (hat Df)

/-- Paper: Theorem II.3.7.1.2, p. 203. The ordinary section of specialization
preserves coefficients and picks out the zeroth variables. -/
theorem freePDSectionHat_formulas :
    (∀ b : S, freePDSectionHat p S J (kt ((tor).structureMap b)) =
      kf ((free).structureMap b)) ∧
    ∀ i, freePDSectionHat p S J (kt ((tor).algebraMap.toRingHom (MvPolynomial.X i))) =
      kf ((free).algebraMap.toRingHom (MvPolynomial.X (i, 0))) := by
  have he (z) : freePDSectionHat p S J (kt ((tor).algebraMap.toRingHom z)) =
      kf ((free).algebraMap.toRingHom ((r) z)) :=
    (RingHom.congr_fun (freePDSectionHat_comp p S J) _).trans
      (congrArg (kf) (RingHom.congr_fun (freePDSection_algebraMap S J) z))
  constructor
  · intro b
    have h := he (MvPolynomial.C b)
    rw [MvPolynomial.rename_C] at h
    exact (congrArg ((freePDSectionHat p S J).comp (kt))
      (RingHom.congr_fun (tor).algebraMap_comp b).symm).trans
        (h.trans (congrArg (kf) (RingHom.congr_fun (free).algebraMap_comp b)))
  · intro i
    simpa only [MvPolynomial.rename_X] using he (MvPolynomial.X i)

/-- Paper: Theorem II.3.7.1.2, pp. 203–204. Specialization on the completed PD envelopes
preserves coefficients, sends the zeroth variables to the toric variables
and sends every positive iterate to zero. -/
theorem freePDSpecializationHat_formulas :
    (∀ b : S, freePDSpecializationHat p S J (kf ((free).structureMap b)) =
      kt ((tor).structureMap b)) ∧
    ∀ i j, freePDSpecializationHat p S J (kf ((free).algebraMap.toRingHom (MvPolynomial.X (i,j)))) =
      if j = 0 then kt ((tor).algebraMap.toRingHom (MvPolynomial.X i)) else 0 := by
  have hs := freePDSectionHat_formulas p S J
  have hr := RingHom.congr_fun (freePD_retract_hat p S J)
  constructor
  · intro b
    rw [← hs.1]
    exact hr _
  · rintro i (_ | j)
    · rw [← hs.2, ite_eq_left rfl]
      exact hr _
    · rw [ite_eq_right (Nat.succ_ne_zero j)]
      refine (RingHom.congr_fun (freePDSpecializationHat_comp p S J) _).trans ?_
      have hz : freePDSpecialization S J ((free).algebraMap.toRingHom
          (MvPolynomial.X (i, j+1))) = 0 :=
        (congrArg (MvPolynomial.eval 0) (freePDEquiv_X_succ S J i j)).trans (MvPolynomial.eval_X _)
      exact (congrArg (kt) hz).trans (map_zero _)

end

end Masullo.ADIV.PrimeComparison
