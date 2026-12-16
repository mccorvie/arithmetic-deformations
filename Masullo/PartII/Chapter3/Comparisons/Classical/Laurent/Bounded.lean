module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Complete
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# Boundedness of the completed scalar extension

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1814).
Complete, Equation (II.3.8.4.2), pp. 210–211 (`2:eq:p-etale-scalar`,
lines 17471–17482).

The perfect target need not be Noetherian. Flatness is used before
completion. The bounded p-power torsion modulo e controls division by e
uniformly at finite precision and shows that the completed ideal is closed.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti

section Division

variable {U : Type*} [CommRing U] (p : ℕ) (e : U) {c : ℕ}

local notation "H" => Ideal.span {(p : U)} ⊔ Ideal.span {(e : U)}
local notation "W" => AdicCompletion H U
local notation "j" => algebraMap U W
local notation "J" => Ideal.map j H
local notation:max "depth" n:arg c:arg => (n + c + (n + 1))

private theorem cancel_finite (he : IsLeftRegular e)
    (hb : ∀ (x : U) (k : ℕ), e ∣ (p : U)^k * x → e ∣ (p : U)^c * x)
    (n : ℕ) (y : U) (hy : e * y ∈ (H) ^ depth n c) : y ∈ (H) ^ n := by
  obtain ⟨a, ha, b, hb', h⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hy)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb'
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb'
  rw [pow_succ' e, mul_assoc] at h
  obtain ⟨w, hw⟩ := hb u (n+c) ⟨y - e^n * v, by rw [mul_sub, ← h, add_sub_cancel_right]⟩
  rw [pow_add, mul_assoc, hw, mul_left_comm, ← mul_add] at h
  rw [← he h]
  exact add_mem
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_left
      (Ideal.mem_span_singleton_self _)) n))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _)) n))

private theorem modulo_finite
    (hb : ∀ (x : U) (k : ℕ), e ∣ (p : U)^k * x → e ∣ (p : U)^c * x)
    (x y : U) (k n : ℕ) (h : (p : U)^k * x - e * y ∈ (H) ^ (k+n+1)) :
    ∃ t : U, (p : U)^c * x - e * t ∈ (H) ^ n := by
  obtain ⟨a, ha, b, hb', heq⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow h)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb'
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb'
  rw [pow_one] at heq
  have hd : e ∣ (p : U)^k * (x - (p : U)^n * u) := by
    refine ⟨v + y, ?_⟩
    rw [mul_sub, ← mul_assoc, ← pow_add, mul_add]
    rw [eq_sub_iff_add_eq] at heq
    rw [← heq]
    abel
  obtain ⟨t, ht⟩ := hb _ _ hd
  refine ⟨t, ?_⟩
  rw [← ht, mul_sub, sub_sub_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) n))

private theorem joint_fg : (H).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)

private theorem cancel_complete (he : IsLeftRegular e)
    (hb : ∀ (x : U) (k : ℕ), e ∣ (p : U)^k * x → e ∣ (p : U)^c * x)
    (n : ℕ) (y : W) (hy : j e * y ∈ J ^ depth n c) : y ∈ J ^ n := by
  let k := depth n c
  obtain ⟨u, hu⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (joint_fg p e) k y
  rw [Ideal.map_pow] at hu
  have hv : j (e * u) ∈ J ^ k := by
    rw [map_mul, ← sub_sub_cancel y (j u), mul_sub]
    exact sub_mem hy (Ideal.mul_mem_left _ _ hu)
  rw [← Ideal.map_pow, AdicCompletion.algebraMap_mem_map_pow_iff] at hv
  have hw := Ideal.mem_map_of_mem j (cancel_finite p e he hb n u hv)
  rw [Ideal.map_pow] at hw
  exact (sub_add_cancel y (j u)) ▸ add_mem (Ideal.pow_le_pow_right (by dsimp [k]; omega : n ≤ k) hu) hw

private theorem closed_principal {S : Type*} [CommRing S] (I : Ideal S) [IsAdicComplete I S]
    (d : S) (c : ℕ) (h : ∀ (n : ℕ) (y : S), d * y ∈ I ^ depth n c → y ∈ I ^ n)
    (x : S) (hx : ∀ n : ℕ, ∃ t : S, x - d * t ∈ I ^ n) : d ∣ x := by
  choose t ht using fun n => hx (depth n c)
  have hseq {a b : ℕ} (hab : a ≤ b) : t a ≡ t b [SMOD (I ^ a • (⊤ : Ideal S))] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    apply h
    rw [mul_sub, show d * t a - d * t b = x - d * t b - (x - d * t a) by abel]
    exact sub_mem (Ideal.pow_le_pow_right (by omega : depth a c ≤ depth b c) (ht b)) (ht a)
  obtain ⟨v, hv⟩ := IsPrecomplete.prec' (I := I) t hseq
  refine ⟨v, sub_eq_zero.mp ?_⟩
  apply IsHausdorff.haus' (I := I)
  intro n
  have ht' : t n - v ∈ I ^ n := by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hv n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have h₁ := Ideal.pow_le_pow_right (by omega : n ≤ depth n c) (ht n)
  have h₂ := Ideal.mul_mem_left _ d ht'
  rw [mul_sub] at h₂
  simpa only [sub_add_sub_cancel] using add_mem h₁ h₂

private theorem bounded_complete (he : IsLeftRegular e)
    (hb : ∀ (x : U) (k : ℕ), e ∣ (p : U)^k * x → e ∣ (p : U)^c * x) :
    IsLeftRegular (j e) ∧
    ∀ (x : W) (k : ℕ), j e ∣ (p : W)^k * x → j e ∣ (p : W)^c * x := by
  have hc : IsAdicComplete J W :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete (joint_fg p e))
  constructor
  · apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro y hy
    apply IsHausdorff.haus' (I := J)
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact cancel_complete p e he hb n y (by rw [hy]; exact Ideal.zero_mem _)
  rintro x k ⟨y, hy⟩
  apply closed_principal J (j e) c (cancel_complete p e he hb)
  intro n
  let l := k + n + 1
  obtain ⟨u, hu⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (joint_fg p e) l x
  obtain ⟨v, hv⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (joint_fg p e) l y
  have h : (p : U)^k * u - e * v ∈ (H)^l := by
    apply (AdicCompletion.algebraMap_mem_map_pow_iff l).mp
    rw [map_sub, map_mul, map_pow, map_natCast, map_mul]
    have h₁ := Ideal.mul_mem_left _ ((p : W)^k) hu
    have h₂ := Ideal.mul_mem_left _ (j e) hv
    rw [mul_sub, hy] at h₁
    rw [mul_sub] at h₂
    simpa only [sub_sub_sub_cancel_left] using sub_mem h₂ h₁
  obtain ⟨t, ht⟩ := modulo_finite p e hb u v k n h
  refine ⟨j t, ?_⟩
  have h₁ := Ideal.mem_map_of_mem j ht
  rw [map_sub, map_mul, map_pow, map_natCast, map_mul, Ideal.map_pow] at h₁
  rw [Ideal.map_pow] at hu
  have h₂ := Ideal.mul_mem_left _ ((p : W)^c) (Ideal.pow_le_pow_right (by dsimp [l]; omega : n ≤ l) hu)
  rw [mul_sub] at h₂
  simpa only [sub_add_sub_cancel] using add_mem h₂ h₁

end Division

section Prism

variable {B U : Type*} [CommRing B] [CommRing U] [Algebra B U]
    {p : ℕ} [Fact p.Prime] [DeltaRing p B] [DeltaRing p U]
    (P : Prism p B) (e : B)

local notation "d" => algebraMap B U e
local notation "H" => Ideal.span {(p : U)} ⊔ Ideal.span {d}
local notation "W" => AdicCompletion H U

-- Apply flatness to the single relation p^k x = e y. Each scalar
-- relation over B satisfies the bound on the original Cartier quotient.
omit [DeltaRing p U] in
private theorem transfer_bound [Module.Flat B U] (hP : P.ideal = Ideal.span {e}) (c : ℕ)
    (hc : ∀ x : B ⧸ P.ideal, (∃ m : ℕ, (p : B ⧸ P.ideal)^m * x = 0) →
      (p : B ⧸ P.ideal)^c * x = 0) :
    ∀ (x : U) (k : ℕ), d ∣ (p : U)^k * x → d ∣ (p : U)^c * x := by
  rintro x k ⟨y, hy⟩
  let r : Bool → B := fun i => if i then (p : B)^k else -e
  let z : Bool → U := fun i => if i then x else y
  have hz : ∑ i, r i • z i = 0 := by
    simp [r, z, Algebra.smul_def, hy]
  obtain ⟨n, a, t, ha, hr⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hz
  have hm (i : Fin n) : (p : B)^c * a true i ∈ P.ideal := by
    have hk : (p : B)^k * a true i ∈ P.ideal := by
      rw [hP, Ideal.mem_span_singleton]
      exact ⟨a false i, by simpa [r, ← sub_eq_add_neg, sub_eq_zero] using hr i⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast] at hk ⊢
    exact hc _ ⟨k, hk⟩
  rw [show x = ∑ i, a true i • t i from ha true, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hP ▸ hm i)
  refine ⟨algebraMap B U w * t i, ?_⟩
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap B U), ← map_pow,
    ← map_mul, hw, map_mul, mul_assoc]

-- Outside the joint closed fibre, p is a unit or the quotient by d vanishes.
-- On the fibre the exponent is the same at all primes because it comes from B.
omit [DeltaRing p U] in
private theorem transfer_bound_local (hb : P.IsBounded) (hP : P.ideal = Ideal.span {e})
    (hl : ∀ (q : Ideal U) [q.IsPrime], (p : B) ∈ q.comap (algebraMap B U) →
      e ∈ q.comap (algebraMap B U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat) :
    ∃ c : ℕ, ∀ (x : U) (k : ℕ), d ∣ (p : U)^k * x → d ∣ (p : U)^c * x := by
  obtain ⟨c, hc⟩ := P.isBounded_iff.mp hb
  refine ⟨c, ?_⟩
  intro x k hx
  apply Ideal.mem_span_singleton.mp
  apply Ideal.mem_of_localization_maximal
  intro q hq
  let L := Localization.AtPrime q
  let l := algebraMap U L
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_mul, map_pow,
    map_natCast]
  have hx' := map_dvd l hx
  rw [map_mul, map_pow, map_natCast] at hx'
  by_cases hd : d ∈ q
  · by_cases hp : (p : U) ∈ q
    · have hf := hl q (Ideal.mem_comap.mpr (by rwa [map_natCast])) hd
      rw [← IsScalarTower.algebraMap_eq B U L, RingHom.flat_algebraMap_iff] at hf
      rw [← IsScalarTower.algebraMap_apply B U L] at hx' ⊢
      exact transfer_bound P e hP c hc _ k hx'
    · have hu : IsUnit (p : L) := by
        rw [← map_natCast l]
        exact IsLocalization.map_units L (⟨(p : U), hp⟩ : q.primeCompl)
      exact dvd_mul_of_dvd_right ((hu.pow k).dvd_mul_left.mp hx') _
  · exact (IsLocalization.map_units L (⟨d, hd⟩ : q.primeCompl)).dvd

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. It suffices to check flatness
on the joint closed fibre if the generator is already regular. This applies
to saturated division algebras before completion. -/
theorem boundedPrism_completedFlatAt (hb : P.IsBounded) (hP : P.ideal = Ideal.span {e})
    (hr : IsLeftRegular d)
    (hl : ∀ (q : Ideal U) [q.IsPrime], (p : B) ∈ q.comap (algebraMap B U) →
      e ∈ q.comap (algebraMap B U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap B U)).Flat)
    (hf : DeltaRing.IsDeltaMap p (algebraMap B U)) :
    letI := DeltaRing.adicCompletion (show (p : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    ∃ Q : Prism p W, Q.IsBounded ∧ Q.ideal = Ideal.span {algebraMap B W e} := by
  have hp : (p : U) ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let := DeltaRing.adicCompletion hp
  have hj : DeltaRing.IsDeltaMap p (algebraMap U W) :=
    ⟨fun x => (DeltaRing.delta_adicCompletion_algebraMap hp x).symm⟩
  have hδ : DeltaRing.IsDeltaMap p (algebraMap B W) := by
    rw [IsScalarTower.algebraMap_eq B U W]
    exact hj.comp hf
  have hmap : P.ideal.map (algebraMap B W) = Ideal.span {algebraMap B W e} := by
    rw [hP, Ideal.map_span, Set.image_singleton]
  have hW : IsAdicComplete (Ideal.span {(p : W)} ⊔ P.ideal.map (algebraMap B W)) W := by
    have h : IsAdicComplete ((H).map (algebraMap U W)) W := (IsAdicComplete.map_algebraMap_iff _ _).mpr
      (AdicCompletion.isAdicComplete (joint_fg p d))
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton, map_natCast, ← IsScalarTower.algebraMap_apply B U W, ← hmap] at h
    exact h
  let o : P.Orientation := ⟨e, hP⟩
  obtain ⟨c, hc⟩ := transfer_bound_local P e hb hP hl
  obtain ⟨he, ht⟩ := bounded_complete p d hr hc
  rw [← IsScalarTower.algebraMap_apply B U W] at he ht
  obtain ⟨Q, hQ⟩ := (P.exists_ideal_eq_map_iff hδ IsDerivedComplete.of_isAdicComplete).mpr
    (fun x hx => he ((hx e o.gen_mem).trans (mul_zero _).symm))
  have hgen := hQ.trans hmap
  refine ⟨Q, Q.isBounded_iff.mpr ⟨c, ?_⟩, hgen⟩
  rintro x ⟨k, hx⟩
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_natCast (Ideal.Quotient.mk Q.ideal), ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, hgen, Ideal.mem_span_singleton] at hx ⊢
  exact ht u k hx

end Prism

section Prism

variable {B U : Type*} [CommRing B] [CommRing U] [Algebra B U] [Module.Flat B U]
    {p : ℕ} [Fact p.Prime] [DeltaRing p B] [DeltaRing p U]
    (P : Prism p B) (e : B)

local notation "d" => algebraMap B U e
local notation "H" => Ideal.span {(p : U)} ⊔ Ideal.span {d}
local notation "W" => AdicCompletion H U

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For a flat δ-algebra over a bounded
oriented prism, joint completion gives a bounded prism with the indicated
extended Cartier ideal. The completed algebra need not be assumed flat. -/
theorem boundedPrism_completedFlat (hb : P.IsBounded) (hP : P.ideal = Ideal.span {e})
    (hf : DeltaRing.IsDeltaMap p (algebraMap B U)) :
    letI := DeltaRing.adicCompletion (show (p : U) ∈ H from
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    ∃ Q : Prism p W, Q.IsBounded ∧ Q.ideal = Ideal.span {algebraMap B W e} := by
  let o : P.Orientation := ⟨e, hP⟩
  refine boundedPrism_completedFlatAt P e hb hP o.isRegular.isSMulRegular.of_flat ?_ hf
  intro q _ _ _
  exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization.AtPrime q) q.primeCompl))

end Prism

end Masullo.ADIV.PrimeComparison
