module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre
import Masullo.PartII.Chapter3.PrimewiseComparison
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.Pair

/-!
# Prime-power reduction of the completed diagonal

ADIV v1, Lemma 5.1.1, p. 28, and Theorem 5.3.1, pp. 30–31.
Complete, Lemma II.3.7.1.1, pp. 201–202, and Theorem II.3.8.2.1, p. 208.

The cancellation in the proof of Lemma II.3.7.1.1 works on the cofinal
diagonal of the two precisions. Keeping the old factorial in the transition
gives a colon bound before passing to the inverse limit.
-/

public section
noncomputable section

namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)

local notation "E" => C.envelope a N
local notation "F" => C.precisionSystem a N
local notation "Ê" => C.completedEnvelope a N

section Estimates

-- Truncating rational jets commutes with evaluation by uniqueness.
private theorem orderIdeal_anti : Antitone (C.orderIdeal a N) := by
  intro r t hrt
  let q := Ideal.Quotient.factorₐ ℤ (Ideal.pow_le_pow_right (I := C.kernel a)
    (show r.val ≤ t.val from hrt))
  let π := Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) q
  have hjet (n : ℕ+) : (C.rationalJet a N n).comp (C.polynomialMap a N) =
      C.polynomialJet a n := (C.jet_exists a N n).exists.choose_spec
  have he : π.toRingHom.comp (C.rationalJet a N t) = C.rationalJet a N r := by
    apply (C.jet_exists a N r).unique ?_ (hjet r)
    rw [RingHom.comp_assoc, hjet]
    apply RingHom.ext
    intro x
    simp only [polynomialJet, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Algebra.TensorProduct.includeRight_apply, π,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, q, Ideal.Quotient.factorₐ_apply_mk]
  intro x hx
  exact RingHom.mem_ker.mpr (by rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero])

private theorem factorial_le_primePow (N : Normalization G) (p : Nat.Primes) (m : ℕ) (hm : 1 ≤ m)
    {s t : ℕ} (hst : s ≤ t) (hcount : (s + 1) / p.val + (s + 1) + m ≤ (t + 1) / p.val) :
    factorialIdeal G (t + 1) ≤
      (Ideal.span {(p.val : A) ^ m} ⊔ G.I ^ (s + 1)) * factorialIdeal G (s + 1) := by
  obtain ⟨c, hc, hmem⟩ := PrimeComparison.factorial_transition N p (s + 1) (t + 1)
    s.succPNat ⟨m, hm⟩ (Nat.succ_le_succ hst) hcount
  rw [factorialIdeal_eq_span N, factorialIdeal_eq_span N, Ideal.span_singleton_le_iff_mem,
    hc, mul_comm _ c]
  exact Ideal.mul_mem_mul hmem (Ideal.mem_span_singleton_self _)

private theorem weightedIdeal_le_primePow (p : Nat.Primes) (m : ℕ) (hm : 1 ≤ m)
    {s t : ℕ} (hst : s ≤ t) (hcount : (s + 1) / p.val + (s + 1) + m ≤ (t + 1) / p.val) :
    C.weightedIdeal a N t.succPNat ≤
      (Ideal.span {(p.val : E) ^ m} ⊔ (G.I ^ (s + 1)).map (algebraMap A E)) *
        C.weightedIdeal a N s.succPNat := by
  rw [weightedIdeal, weightedIdeal, ← mul_assoc]
  refine Ideal.mul_mono ?_ (orderIdeal_anti C a N (Nat.succPNat_mono hst))
  have h := Ideal.map_mono (f := algebraMap A E) (factorial_le_primePow N p m hm hst hcount)
  rw [Ideal.map_mul, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at h
  exact h

end Estimates

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. On the diagonal, increasing the level by
`p * (s + 1 + m)` supplies enough extra factors of `d p` to extract `p^m`
modulo `I^(s+1)` while retaining the old weight. -/
theorem precisionSystem_level_le_primePow (p : Nat.Primes) (m : ℕ) (hm : 1 ≤ m) (s : ℕ) :
    (F).level (s + p.val * (s + 1 + m)) ≤
      (p.val : E) ^ m • (F).level s ⊔ (G.I ^ (s + 1)).map (algebraMap A E) := by
  let t := s + p.val * (s + 1 + m)
  have hst : s ≤ t := Nat.le_add_right _ _
  have hcount : (s + 1) / p.val + (s + 1) + m ≤ (t + 1) / p.val := by
    rw [show t + 1 = s + 1 + p.val * (s + 1 + m) from Nat.add_right_comm _ _ _,
      Nat.add_mul_div_left _ _ p.property.pos, Nat.add_assoc]
  rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul]
  apply sup_le
  · exact le_sup_of_le_right (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.succ_le_succ hst)))
  · refine (weightedIdeal_le_primePow C a N p m hm hst hcount).trans ?_
    rw [Ideal.sup_mul]
    exact sup_le_sup (Ideal.mul_mono_right le_sup_right) Ideal.mul_le_left

section Cancellation

open RingTheory.Sequence

private theorem primePow_regular_mod_map {B : Type*} [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) [IsAddTorsionFree (A ⧸ I)]
    (hI : I = ⊥ ∨ ∃ h : A, IsLeftRegular h ∧ I = Ideal.span {h})
    (p : Nat.Primes) (m s : ℕ) :
    IsSMulRegular (B ⧸ (I ^ (s + 1)).map (algebraMap A B)) ((p.val : B) ^ m) := by
  have hp : IsSMulRegular (A ⧸ I) (p.val : A) := by
    apply isSMulRegular_iff_right_eq_zero_of_smul.mpr
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp
      (by simpa only [Nat.cast_smul_eq_nsmul] using hx)
  rcases hI with rfl | ⟨h, hh, rfl⟩
  · have hr : IsSMulRegular A (p.val : A) :=
      ((Submodule.quotEquivOfEqBot ⊥ rfl).isSMulRegular_congr _).mp hp
    rw [← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero _), Ideal.zero_eq_bot, Ideal.map_bot]
    apply ((Submodule.quotEquivOfEqBot ⊥ rfl).isSMulRegular_congr _).mpr
    simpa only [map_natCast] using (hr.of_flat (S := B)).pow m
  · have hpair : IsWeaklyRegular A [h, (p.val : A)] := by
      rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
      exact ⟨hh.isSMulRegular, ((QuotSMulTop.equivQuotSpanSingleton h).isSMulRegular_congr _).mpr hp⟩
    have hflat := hpair.of_flat (S := B)
    simp only [List.map_cons, List.map_nil, map_natCast] at hflat
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    exact ((QuotSMulTop.equivQuotSpanSingleton _).isSMulRegular_congr _).mp
      (hflat.isSMulRegular_quotSMulTop_pow (s + 1) m)

end Cancellation

/-- Paper: Complete Lemma II.3.7.1.1, pp. 201–202. The transition kills
prime-power torsion on the diagonal tower of finite chart rings. -/
theorem precisionSystem_colonShrinks_primePow [Smooth f] (p : Nat.Primes) (m : ℕ) (hm : 1 ≤ m) :
    (F).ColonShrinks ((p.val : E) ^ m) := by
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have : Module.Flat A E := C.envelope_flat a N
  intro s
  refine ⟨s + p.val * (s + 1 + m), Nat.le_add_right _ _, fun x hx => ?_⟩
  obtain ⟨w, hw, z, hz, he⟩ := Submodule.mem_sup.mp
    (C.precisionSystem_level_le_primePow a N p m hm s hx)
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
  have hdiff : (p.val : E) ^ m * (x - y) ∈ (G.I ^ (s + 1)).map (algebraMap A E) := by
    rw [smul_eq_mul] at he
    rwa [mul_sub, ← he, add_sub_cancel_left]
  have hreg := primePow_regular_mod_map (B := E) G.I N.principal p m s
  have hmem : x - y ∈ (G.I ^ (s + 1)).map (algebraMap A E) :=
    mem_of_isSMulRegular_quotient_of_smul_mem hreg hdiff
  exact sub_add_cancel x y ▸ ((F).level s).add_mem (Ideal.mem_sup_left hmem) hy

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The colon estimate implies that every positive
prime power acts injectively on the factorially completed diagonal. -/
theorem completedEnvelope_primePow_regular [Smooth f] (p : Nat.Primes) (m : ℕ) (hm : 1 ≤ m) :
    IsRegular ((p.val : Ê) ^ m) := by
  have h := (F).regular_of_colonShrinks _ (C.precisionSystem_colonShrinks_primePow a N p m hm)
  rw [map_pow, map_natCast] at h
  exact isLeftRegular_iff_isRegular.mp h

/-- Paper: Complete Lemma II.3.7.1.1, p. 201. The colon estimate identifies the quotient of
the completed envelope by `p^m` with the limit after adding `p^m` to each level. -/
@[expose] def completedEnvelope_quotientPrimePowEquiv [Smooth f] (p : Nat.Primes)
    (m : ℕ) (hm : 1 ≤ m) :
    Ê ⧸ Ideal.span {(p.val : Ê) ^ m} ≃+* ((F).addIdeal (Ideal.span {(p.val : E) ^ m})).limit :=
  (Ideal.quotEquivOfEq (show Ideal.span {(p.val : (F).limit) ^ m} =
      Ideal.span {(F).of ((p.val : E) ^ m)} by rw [map_pow, map_natCast])).trans
    ((F).quotientAddIdealEquiv _ (C.precisionSystem_colonShrinks_primePow a N p m hm))

/-- On classes of completed elements the equivalence reduces each coordinate. -/
theorem completedEnvelope_quotientPrimePowEquiv_mk [Smooth f] (p : Nat.Primes)
    (m : ℕ) (hm : 1 ≤ m) (x : Ê) :
    C.completedEnvelope_quotientPrimePowEquiv a N p m hm (Ideal.Quotient.mk _ x) =
      (F).addIdealMap (Ideal.span {(p.val : E) ^ m}) x :=
  (F).quotientAddIdealEquiv_mk _ (C.precisionSystem_colonShrinks_primePow a N p m hm) x

end Masullo.ADIV.DiagonalChart
