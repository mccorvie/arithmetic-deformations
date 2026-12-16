module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope.Regular
import TauCeti.RingTheory.Ideal.Maps

/-! ADII Theorem 9.2.1, p. 24. The completed tensor as a q-PD pair.
The old ideal and the new base equation are stable under γ on generators.
For passage to their closure we use the adic estimate on division by [p]. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PeriodEnvelope

open TauCeti TauCeti.DeltaRing
open scoped TensorProduct

section Closure

variable {p : ℕ} [Fact p.Prime] {B D : Type*} [CommRing B] [CommRing D]
  [DeltaRing p B] [DeltaRing p D]

/-- Naturality of γ on the Frobenius divisibility ideal with regular
denominator in the receiving ring. -/
theorem map_gamma {q : B} {q' : D} {f : B →+* D} (hf : IsDeltaMap p f)
    (hq : f q = q') (hr : IsRegular (QCrys.qInteger q' p))
    {z : B} (hz : z ∈ QCrys.frobeniusPreimageIdeal p q) :
    f z ∈ QCrys.frobeniusPreimageIdeal p q' ∧
      QCrys.gamma p q' (f z) = f (QCrys.gamma p q z) := by
  have he := congrArg f (QCrys.pAnalog_mul_gamma hz)
  rw [map_mul, QCrys.map_qInteger, hq, map_add, hf.map_delta, hf.map_frobenius] at he
  exact ⟨QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_, he.symm⟩, QCrys.gamma_eq_of_mul_eq hr he⟩

private theorem approx {I M : Ideal D} {x : D} (hx : x ∈ close I M) (n : ℕ) :
    ∃ y ∈ M, x - y ∈ I ^ n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx n)
  exact ⟨y, hy, by rwa [add_sub_cancel_left]⟩

private theorem frob_sub {I : Ideal D} (hp : (p : D) ∈ I)
    {x y : D} {n : ℕ} (h : x - y ∈ I ^ n) :
    DeltaRing.frobenius p D x - DeltaRing.frobenius p D y ∈ I ^ n := by
  rw [← map_sub]
  apply Ideal.map_mem_pow_of_le_comap _ _ h
  intro z hz
  rw [Ideal.mem_comap, frobenius_apply]
  exact I.add_mem (I.pow_mem_of_mem hz p (Fact.out : p.Prime).pos) (I.mul_mem_right _ hp)

/-- If the denominator admits continuous division, the q-PD conditions
extend to the closure. Divisibility is proved by taking limits of quotients. -/
theorem gamma_close {I : Ideal D} [IsAdicComplete I D] (hp : (p : D) ∈ I)
    {q : D} (hd : DivisionBound I (QCrys.qInteger q p))
    {M : Ideal D} (hM : M ≤ QCrys.gammaIdeal hd.regular M) :
    close I M ≤ QCrys.gammaIdeal hd.regular (close I M) := by
  intro x hx
  have hxN : x ∈ QCrys.frobeniusPreimageIdeal p q := by
    apply QCrys.mem_frobeniusPreimageIdeal.mpr
    apply hd.dvd
    intro n
    obtain ⟨y, hy, hxy⟩ := approx hx n
    have hyN := ((QCrys.mem_gammaIdeal hd.regular).mp (hM hy)).2.1
    refine ⟨QCrys.gamma p q y + delta p y, ?_⟩
    rw [QCrys.pAnalog_mul_gamma hyN]
    exact frob_sub hp hxy
  refine (QCrys.mem_gammaIdeal hd.regular).mpr ⟨hx, hxN, Ideal.mem_iInf.mpr fun n => ?_⟩
  obtain ⟨m, hm⟩ := hd n
  obtain ⟨y, hy, hxy⟩ := approx hx (max m (n+1))
  obtain ⟨_, hyN, hyγ⟩ := (QCrys.mem_gammaIdeal hd.regular).mp (hM hy)
  have hδ := delta_sub_delta_mem_pow hp (Ideal.pow_le_pow_right (le_max_right m (n+1)) hxy)
  have hsub : QCrys.gamma p q x + delta p x - (QCrys.gamma p q y + delta p y) ∈ I ^ n := by
    apply hm
    rw [mul_sub, QCrys.pAnalog_mul_gamma hxN, QCrys.pAnalog_mul_gamma hyN]
    exact frob_sub hp (Ideal.pow_le_pow_right (le_max_left m (n+1)) hxy)
  rw [add_sub_add_comm] at hsub
  have hγ := ((I ^ n).add_mem_iff_left hδ).mp hsub
  exact Submodule.mem_sup.mpr ⟨_, hyγ, _, hγ, add_sub_cancel _ _⟩

variable {A : Type*} [CommRing A] [DeltaRing p A]

/-- A complete tensor with the adic division estimate is a q-PD pair
when both maps respect δ, q, and the two input ideals admit γ. -/
theorem joint_target {i : A →+* D} {j : B →+* D} (hi : IsDeltaMap p i) (hj : IsDeltaMap p j)
    {q : A} {q' : B} (he : j q' = i q) {ξ : A}
    (hξ : ξ ∈ QCrys.frobeniusPreimageIdeal p q)
    (hγ : QCrys.gamma p q ξ ∈ Ideal.span {ξ}) {L : Ideal B}
    (hL : L ≤ QCrys.frobeniusPreimageIdeal p q') (hLγ : ∀ z ∈ L, QCrys.gamma p q' z ∈ L)
    [IsAdicComplete (Ideal.span {(p : D), i ξ}) D]
    (hd : DivisionBound (Ideal.span {(p : D), i ξ}) (QCrys.qInteger (i q) p)) :
    IsTarget p (i q) (i ξ) (jointIdeal p ξ i j L) := by
  let I := Ideal.span {(p : D), i ξ}
  let M := Ideal.span {i ξ} ⊔ L.map j
  have hm : M ≤ QCrys.gammaIdeal hd.regular M := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_)
    · obtain ⟨hn, hg⟩ := map_gamma hi rfl hd.regular hξ
      refine (QCrys.mem_gammaIdeal hd.regular).mpr
        ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), hn, ?_⟩
      rw [hg]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr
        (map_dvd i (Ideal.mem_span_singleton.mp hγ)))
    · intro z hz
      obtain ⟨hn, hg⟩ := map_gamma hj he hd.regular (hL hz)
      refine (QCrys.mem_gammaIdeal hd.regular).mpr
        ⟨Ideal.mem_sup_right (Ideal.mem_map_of_mem j hz), hn, ?_⟩
      rw [hg]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem j (hLγ z hz))
  have hc := gamma_close (show (p : D) ∈ I from Ideal.subset_span (Set.mem_insert _ _)) hd hm
  exact ⟨inferInstance, close_close _ _, hd.regular,
    hc.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _), fun _ hz =>
      ((QCrys.mem_gammaIdeal hd.regular).mp (hc hz)).2.2⟩

end Closure

local notation "S" => Polynomial ℤ
universe u v
variable (p : Nat.Primes) {P : Type u} [CommRing P] [Algebra S P]
  {R : Type v} [CommRing R] [Algebra S R] (V : Setup P R)
local instance factQPD : Fact p.val.Prime := ⟨p.property⟩

section Tensor

variable {A : Type*} [CommRing A] [DeltaRing p.val A] (ξ : A)
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "qₚ" => (1 + PowerSeries.X : Dp)
local notation "E" => CommAlgCat.of P (V.E p)
local notation "F" => primeCompletion p E
local notation "l₁" => left Dp p.val ξ F
local notation "r₁" => right Dp p.val ξ F
local notation "L" => RingHom.ker (V.primeFactorAug p)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The base changed p-factor
is itself a complete q-PD pair. The new generator needs fraction one. -/
theorem baseChange_qPD (β : Dp →+* A) (hfin : V.indices.Finite)
    (hβ : letI := DeltaRing.qDeRham p.val
          IsDeltaMap p.val β)
    (hf : β.Flat) (hx : β PowerSeries.X ∈ Ideal.span {ξ})
    (hd : QCrys.qInteger (β qₚ) p.val = DeltaRing.frobenius p.val A ξ)
    (hγ : QCrys.gamma p.val (β qₚ) ξ ∈ Ideal.span {ξ}) :
    letI := DeltaRing.qDeRham p.val
    letI := primeCompletionDelta p E
    letI : Algebra Dp A := β.toAlgebra
    letI := (factorBase p V).toAlgebra
    letI := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
    IsTarget p.val (l₁ (β qₚ)) (l₁ ξ) (jointIdeal p.val ξ l₁ r₁ L) := by
  let := DeltaRing.qDeRham p.val
  let := primeCompletionDelta p E
  let : Algebra Dp A := β.toAlgebra
  let := (factorBase p V).toAlgebra
  let := tensorDelta Dp p.val ξ F hβ (factorBase_delta p V)
  have := complete Dp p.val ξ F
  obtain ⟨hi, hj⟩ := delta_factors Dp p.val ξ F hβ (factorBase_delta p V)
  obtain ⟨_, _, hL, hLγ, _⟩ := V.primeFactor_qPD p hfin
  have he : r₁ (algebraMap P F (algebraMap S P Polynomial.X)) = l₁ (β qₚ) := by
    have hq : factorBase p V qₚ = algebraMap P F (algebraMap S P Polynomial.X) := by
      rw [factorBase, RingHom.comp_apply, ambientBase_q]
      exact (primeCompletionMap p (A := CommAlgCat.of P P) (A' := E) (Algebra.ofId P E)).commutes _
    rw [← hq]
    exact RingHom.congr_fun (balance Dp p.val ξ F).symm qₚ
  have hN : ξ ∈ QCrys.frobeniusPreimageIdeal p.val (β qₚ) := by
    rw [QCrys.mem_frobeniusPreimageIdeal, hd]
  apply joint_target hi hj he hN hγ hL hLγ
  rw [← QCrys.map_qInteger, hd]
  exact denominator_bound p V ξ β hf (Ideal.mem_span_singleton.mp hx) _
    (natCast_dvd_frobenius_sub_pow ξ)

end Tensor
end Masullo.ADII.Scholze.PeriodEnvelope
