module

public import Masullo.PartI.Chapter3.Absolute.TaylorComplex
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.Prismatic.QDeRham
import Masullo.AppendixA.Preparations.GaussianAnalogs
import Masullo.PartI.Chapter3.Absolute.Frobenius.JacksonFrobenius.Coefficients
import Masullo.PartII.Chapter3.PrimeBase.PrimePrism
import Masullo.PartII.Chapter3.PrimewiseComparison.Complete
import StacksFrontier.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.PowerSeries.Adic.Complete
import TauCeti.RingTheory.PowerSeries.Dvd

/-! Complete, Part I, Chapter 3.

ADII v1, Proposition 9.1.2, p. 23 (`prop:s2-ops`) and Theorem 9.2.1, p. 24
(`thm:s2-period`). Complete, Theorem I.3.5.3.1, p. 102 (`1:thm:s2-period`).

The substitution `qPow p` on the actual h-adic completion of ℤ[q] is a Frobenius
lift. Passage to `D_p = ℤ_p⟦h⟧` intertwines it with the q-de Rham δ-structure. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open TauCeti

local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "q₀" => algebraMap S Sh Polynomial.X

variable (p : ℕ) [Fact p.Prime]

local notation "Dp" => PowerSeries ℤ_[p]
local notation "qₚ" => (1 + PowerSeries.X : Dp)

section Series

private def taylorSeriesEquiv : Sh ≃+* PowerSeries ℤ :=
  Masullo.ADI.completion_base.choose

private theorem taylorSeriesEquiv_h :
    taylorSeriesEquiv (algebraMap S Sh h) = PowerSeries.X :=
  Masullo.ADI.completion_base.choose_spec

/-- Paper: Complete Theorem I.3.5.3.1 (proof), p. 102. The coefficient inclusion from
the Taylor ring into `D_p` extends each integral coefficient to ℤ_p. -/
def toPadicTaylor : Sh →+* Dp :=
  (PowerSeries.map (Int.castRingHom ℤ_[p])).comp taylorSeriesEquiv.toRingHom

/-- The h-adic generator goes to the power series variable. -/
theorem toPadicTaylor_h : toPadicTaylor p (algebraMap S Sh h) = PowerSeries.X := by
  rw [toPadicTaylor, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    taylorSeriesEquiv_h, PowerSeries.map_X]

/-- The polynomial coordinate goes to `1 + h`. -/
theorem toPadicTaylor_q : toPadicTaylor p q₀ = qₚ := by
  have hq : (Polynomial.X : S) = 1 + h := by rw [h, add_sub_cancel]
  rw [hq, map_add, map_one, map_add, map_one, toPadicTaylor_h]

/-- The two q-integer conventions coincide after extension to `D_p`. -/
theorem toPadicTaylor_qInt :
    toPadicTaylor p (algebraMap S Sh (qInt p)) = QCrys.qInteger qₚ p := by
  rw [qInt_eq_sum, QCrys.qInteger_eq_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_pow, map_pow, toPadicTaylor_q]

/-- The Taylor ring embeds into the power series ring over ℤ_p. -/
theorem toPadicTaylor_injective : Function.Injective (toPadicTaylor p) :=
  (PowerSeries.map_injective (Int.castRingHom ℤ_[p]) (Int.cast_injective (α := ℤ_[p]))).comp
    taylorSeriesEquiv.injective

private theorem p_pow_dvd_series {R : Type*} [CommRing R] (n : ℕ) (f : PowerSeries R) :
    (p : PowerSeries R) ^ n ∣ f ↔ ∀ i, (p : R) ^ n ∣ PowerSeries.coeff i f := by
  rw [← map_natCast PowerSeries.C, ← map_pow, PowerSeries.C_dvd_iff_dvd_coeff]

/-- Inclusion into `D_p` detects divisibility by each power of the prime. -/
theorem toPadicTaylor_dvd (n : ℕ) (x : Sh) :
    (p : Dp) ^ n ∣ toPadicTaylor p x ↔ (p : Sh) ^ n ∣ x := by
  rw [← map_dvd_iff taylorSeriesEquiv, map_pow, map_natCast, p_pow_dvd_series,
    p_pow_dvd_series, toPadicTaylor, RingHom.comp_apply]
  refine forall_congr' fun i => ?_
  rw [PowerSeries.coeff_map, Int.coe_castRingHom, PadicInt.pow_p_dvd_int_iff]
  rfl

end Series

section Frobenius

private theorem padicTaylor_separated :
    IsHausdorff ((Ih).map ((toPadicTaylor p).comp (algebraMap S Sh))) Dp := by
  change IsHausdorff (Ideal.map ((toPadicTaylor p).comp (algebraMap S Sh)) (Ideal.span {h})) Dp
  rw [Ideal.map_span, Set.image_singleton, RingHom.comp_apply, toPadicTaylor_h]
  refine ⟨fun x hx => PowerSeries.ext fun i => ?_⟩
  have hi := hx (i + 1)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hi
  rw [hi i (Nat.lt_succ_self i), map_zero]

/-- Paper: Complete Proposition I.3.5.2.2, p. 101. The substitution `qPow p` becomes the
Frobenius of the q-de Rham prism on passing to p-adic coefficients. -/
theorem toPadicTaylor_qPow :
    letI := DeltaRing.qDeRham p
    (toPadicTaylor p).comp (qPow p) = (DeltaRing.frobenius p Dp).comp (toPadicTaylor p) := by
  let := DeltaRing.qDeRham p
  have := padicTaylor_separated p
  obtain ⟨u, hu⟩ := qPow_X (p : ℤ)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hu
  apply JacksonFrobenius.parameter_ext ((toPadicTaylor p).comp (algebraMap S Sh)) p
  · rw [RingHom.comp_apply, hu, map_pow]
    rfl
  · rw [RingHom.comp_apply, toPadicTaylor_q, DeltaRing.frobenius_one_add_X_qDeRham,
      RingHom.comp_apply, toPadicTaylor_q]

/-- The integral Taylor endomorphism really lifts Frobenius modulo p. -/
theorem qPow_isFrobeniusLift : DeltaRing.IsFrobeniusLift p (qPow p) := by
  let := DeltaRing.qDeRham p
  refine ⟨fun x => ?_⟩
  have hφ := RingHom.congr_fun (toPadicTaylor_qPow p) x
  rw [RingHom.comp_apply, RingHom.comp_apply] at hφ
  have hd := toPadicTaylor_dvd p 1 (qPow p x - x ^ p)
  rw [pow_one, pow_one, map_sub, map_pow, hφ] at hd
  exact hd.mp (DeltaRing.natCast_dvd_frobenius_sub_pow _)

/-- Multiplication by p is injective on the integral Taylor ring. -/
theorem taylor_p_regular : IsRegular (p : Sh) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  apply (toPadicTaylor_injective p)
  have he := congrArg (toPadicTaylor p) hxy
  rw [map_mul, map_mul, map_natCast] at he
  exact (PowerSeries.isRegular_natCast_iff.mpr PadicInt.isRegular_natCast_p).left he

/-- The integral Taylor δ-ring, defined by the existing substitution `qPow p`. -/
@[instance_reducible] def taylorDeltaRing : DeltaRing p Sh :=
  DeltaRing.ofFrobeniusLift (taylor_p_regular p) _ (qPow_isFrobeniusLift p)

/-- Frobenius in the integral Taylor δ-ring is the substitution of §9.1. -/
theorem taylor_frobenius :
    letI := taylorDeltaRing p
    DeltaRing.frobenius p Sh = qPow p :=
  DeltaRing.frobenius_ofFrobeniusLift _ _ (qPow_isFrobeniusLift p)

/-- The inclusion of Taylor coefficients into the q-de Rham prism preserves δ. -/
theorem toPadicTaylor_isDeltaMap :
    letI := taylorDeltaRing p
    letI := DeltaRing.qDeRham p
    DeltaRing.IsDeltaMap p (toPadicTaylor p) := by
  let := taylorDeltaRing p
  let := DeltaRing.qDeRham p
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius
    (PowerSeries.isRegular_natCast_iff.mpr PadicInt.isRegular_natCast_p), taylor_frobenius]
  exact toPadicTaylor_qPow p

end Frobenius

section Completions

local notation "Ip" => Ideal.span ({(p : Sh)} : Set Sh)
local notation "Iph" => Ideal.span ({(p : Sh), algebraMap S Sh h} : Set Sh)
local notation "Jp" => Ideal.comap (PowerSeries.constantCoeff (R := ℤ_[p]))
  (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]))

private theorem padicTaylor_p_mem : (p : Dp) ∈ Jp := by
  rw [Ideal.mem_comap, map_natCast]
  exact Ideal.mem_span_singleton_self _

private theorem padicTaylor_surj_mod_p (y : Dp) :
    ∃ x : Sh, (p : Dp) ∣ y - toPadicTaylor p x := by
  let z : PowerSeries ℤ := PowerSeries.mk fun i => (PowerSeries.coeff i y).appr 1
  refine ⟨taylorSeriesEquiv.symm z, ?_⟩
  rw [← map_natCast PowerSeries.C, PowerSeries.C_dvd_iff_dvd_coeff]
  intro i
  rw [map_sub, toPadicTaylor, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, PowerSeries.coeff_map, Int.coe_castRingHom]
  simpa only [z, PowerSeries.coeff_mk, Int.cast_natCast, pow_one] using
    (Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 (PowerSeries.coeff i y)))

private theorem exists_padicTaylorEquiv :
    ∃ e : AdicCompletion Ip Sh ≃+* Dp,
      ∀ x : Sh, e (algebraMap Sh _ x) = toPadicTaylor p x := by
  let : Algebra ℤ Dp := Ring.toIntAlgebra _
  let : Algebra ℤ Sh := Ring.toIntAlgebra _
  let f := (toPadicTaylor p).toIntAlgHom
  have hs : ∀ y, ∃ x, f (p : Sh) ∣ y - f x := by
    rw [map_natCast]
    exact padicTaylor_surj_mod_p p
  have hd : ∀ (n : ℕ) (x : Sh), f (p : Sh) ^ n ∣ f x → (p : Sh) ^ n ∣ x := by
    rw [map_natCast]
    exact fun n x => (toPadicTaylor_dvd p n x).mp
  let K := Ideal.span {f (p : Sh)}
  have hc : IsAdicComplete K Dp := by
    refine isAdicComplete_of_le_of_fg_of_isAdicComplete (J := Jp) ?_
      (PowerSeries.isAdicComplete_comap_constantCoeff _) (Submodule.fg_span_singleton _)
    rw [Ideal.span_singleton_le_iff_mem, map_natCast]
    exact padicTaylor_p_mem p
  let e := AdicCompletion.mapEquivOfSpanSingleton f (I := Ip) rfl hs hd
  refine ⟨e.toRingEquiv.trans (AdicCompletion.ofAlgEquiv K).symm.toRingEquiv, fun x => ?_⟩
  show (AdicCompletion.ofAlgEquiv K).symm (e (AdicCompletion.of Ip Sh x)) = _
  exact (congrArg (AdicCompletion.ofAlgEquiv K).symm
    (AdicCompletion.mapEquivOfSpanSingleton_of f (I := Ip) rfl hs hd x)).trans
      ((AdicCompletion.ofAlgEquiv K).symm_apply_apply (f x))

/-- The p-adic completion of the integral Taylor ring is `D_p`. -/
def padicTaylorEquiv : AdicCompletion Ip Sh ≃+* Dp :=
  (exists_padicTaylorEquiv p).choose

/-- The equivalence on a Taylor series is inclusion of all its coefficients. -/
theorem padicTaylorEquiv_algebraMap (x : Sh) :
    padicTaylorEquiv p (algebraMap Sh _ x) = toPadicTaylor p x :=
  (exists_padicTaylorEquiv p).choose_spec x

private theorem exists_phTaylorEquiv :
    ∃ e : AdicCompletion Iph Sh ≃+* Dp,
      ∀ x : Sh, e (algebraMap Sh _ x) = toPadicTaylor p x := by
  let g := taylorSeriesEquiv.toIntAlgEquiv
  let L := Ideal.span {(p : PowerSeries ℤ), PowerSeries.X}
  have hg : Ideal.map g Iph = L := by
    rw [Ideal.map_span, Set.image_pair, map_natCast]
    change Ideal.span {_, taylorSeriesEquiv (algebraMap S Sh h)} = _
    rw [taylorSeriesEquiv_h]
  obtain ⟨b, hb⟩ := Masullo.ADIV.cyclotomic_completion ⟨p, Fact.out⟩
  refine ⟨(AdicCompletion.congrₐ g hg).toRingEquiv.trans b, fun x => ?_⟩
  show b (AdicCompletion.congrₐ g hg (AdicCompletion.of Iph Sh x)) = _
  exact (congrArg b (AdicCompletion.congrₐ_of g hg x)).trans (hb (g x))

/-- The (p,h)-adic completion used by the common complex of §9.1 gives
the same power series coefficients as the p-adic completion. -/
def phTaylorEquiv : AdicCompletion Iph Sh ≃+* Dp :=
  (exists_phTaylorEquiv p).choose

/-- The (p,h)-adic identification also respects all Taylor coefficients. -/
theorem phTaylorEquiv_algebraMap (x : Sh) :
    phTaylorEquiv p (algebraMap Sh _ x) = toPadicTaylor p x :=
  (exists_phTaylorEquiv p).choose_spec x

private theorem completion_isDeltaMap {I : Ideal Sh} (fg : I.FG) (hp : (p : Sh) ∈ I)
    (hle : I ≤ Iph) (e : AdicCompletion I Sh ≃+* Dp)
    (he : ∀ x : Sh, e (algebraMap Sh _ x) = toPadicTaylor p x) :
    letI := taylorDeltaRing p
    letI := DeltaRing.qDeRham p
    letI := DeltaRing.adicCompletion hp
    DeltaRing.IsDeltaMap p e.toRingHom := by
  let := taylorDeltaRing p
  let := DeltaRing.qDeRham p
  let := DeltaRing.adicCompletion hp
  have := PowerSeries.isAdicComplete_comap_constantCoeff (Ideal.span {(p : ℤ_[p])})
  have hJ : I.map (toPadicTaylor p) ≤ Jp := by
    refine (Ideal.map_mono hle).trans ?_
    rw [Ideal.map_span, Set.image_pair, map_natCast, toPadicTaylor_h, Ideal.span_le,
      Set.pair_subset_iff]
    exact ⟨padicTaylor_p_mem p, by
      rw [SetLike.mem_coe, Ideal.mem_comap, PowerSeries.constantCoeff_X]
      exact Ideal.zero_mem _⟩
  obtain ⟨f, ⟨hf, hcomp⟩, _⟩ := Masullo.ADIV.PrimeComparison.deltaCompletionLift fg hp
    (toPadicTaylor p) (toPadicTaylor_isDeltaMap p) hJ
  have he' : e.toRingHom.comp (algebraMap Sh _) = toPadicTaylor p := RingHom.ext he
  have hef : e.toRingHom = f := by
    apply AdicCompletion.ringHom_ext (J := Jp) fg _ _ (he'.trans hcomp.symm)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, he']
      exact hJ
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hcomp]
      exact hJ
  exact hef.symm ▸ hf

/-- The p-adic identification respects the δ-operation on the completion. -/
theorem padicTaylorEquiv_isDeltaMap :
    letI := taylorDeltaRing p
    letI := DeltaRing.qDeRham p
    letI := DeltaRing.adicCompletion (show (p : Sh) ∈ Ip from Ideal.mem_span_singleton_self _)
    DeltaRing.IsDeltaMap p (padicTaylorEquiv p).toRingHom :=
  completion_isDeltaMap p (Submodule.fg_span_singleton _) (Ideal.mem_span_singleton_self _)
    (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
    _ (padicTaylorEquiv_algebraMap p)

/-- The (p,h)-adic identification respects the δ-operation on the completion. -/
theorem phTaylorEquiv_isDeltaMap :
    letI := taylorDeltaRing p
    letI := DeltaRing.qDeRham p
    letI := DeltaRing.adicCompletion (show (p : Sh) ∈ Iph from Ideal.subset_span (Set.mem_insert _ _))
    DeltaRing.IsDeltaMap p (phTaylorEquiv p).toRingHom :=
  completion_isDeltaMap p (Submodule.fg_span (Set.toFinite _))
    (Ideal.subset_span (Set.mem_insert _ _)) le_rfl _ (phTaylorEquiv_algebraMap p)

end Completions

end Masullo.ADII.Scholze
