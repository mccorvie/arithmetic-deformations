module

public import Masullo.PartII.Chapter3.Comparisons.Classical
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentBaseChange.Reduction
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Flat.Stability
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Regularity of p on the Laurent rings

ADIV v1, Theorem 5.5.1, p. 32 (`thm:p-etale`, lines 1806–1838).
Complete, II.3.8.4.1, pp. 210–211 (`2:eq:p-etale-scalar`,
`2:eq:p-etale-affine`, lines 17460–17521).

The perfect target has reduced quotient modulo p. Consequently the e-power
torsion modulo p is killed by e, and this transfers to flat algebras. This
bound controls division by p through joint completion, even when e is a
zero divisor modulo p. Only the uncompleted scalar extension needs flatness.
-/

public section

namespace Masullo.ADIV.PrimeComparison.LaurentChart

open CategoryTheory TauCeti

universe u

section Perfect

open DeltaRing

variable {S : Type*} [CommRing S] {l : ℕ} [hl : Fact l.Prime] [DeltaRing l S]

private theorem prime_regular (hf : Function.Injective (DeltaRing.frobenius l S)) :
    IsRegular (l : S) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  apply hf
  rw [map_zero, frobenius_apply]
  have h := congrArg (DeltaRing.delta l) hx
  rw [delta_zero, delta_mul, delta_natCast_self] at h
  have he : (l : S) * (l : S) ^ (l-1) = (l : S)^l := by
    rw [← pow_succ', Nat.sub_add_cancel hl.out.pos]
  have hz : (l : S) ^ (l-1) * x ^ l = 0 := by
    have h₁ := dvd_pow_self (l : S) (show l-1 ≠ 0 by have := hl.out.two_le; omega)
    have h₂ := dvd_pow_self x hl.out.ne_zero
    have h₃ := mul_dvd_mul h₁ h₂
    rwa [hx, zero_dvd_iff] at h₃
  rw [mul_sub, mul_one, mul_comm (x ^ l), hz, sub_zero, mul_sub, mul_one, he, sub_mul] at h
  rw [← h]
  abel

private theorem prime_radical (hf : Function.Bijective (DeltaRing.frobenius l S)) :
    IsRadical (l : S) := by
  apply (isRadical_iff_pow_one_lt l hl.out.one_lt).mpr
  intro x hx
  have h : (l : S) ∣ DeltaRing.frobenius l S x := by
    rw [frobenius_apply]
    exact dvd_add hx (dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, rfl⟩ := hf.surjective y
  exact ⟨z, hf.injective (by rw [map_mul, map_natCast, hy])⟩

-- In the opposite direction the distinguished generator controls
-- p-power torsion in the residue ring of the perfect prism.
private theorem prime_dvd_of_product {e y : S} (he : IsUnit (DeltaRing.delta l e))
    (hr : IsRadical (l : S)) (h : (l : S)^2 ∣ e * y) : (l : S) ∣ y := by
  have h' : (l : S) ∣ e * y := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
  have hd : (l : S) ∣ DeltaRing.delta l (e * y) := by
    obtain ⟨z, hz⟩ := h
    rw [hz, sq, mul_assoc, delta_mul]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ hl.out.ne_zero) _)
      (dvd_mul_of_dvd_left ((dvd_mul_right _ z).trans (dvd_pow_self _ hl.out.ne_zero)) _))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [delta_mul] at hd
  have hd' := (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right (l : S) _) _)).mp hd
  have h₁ : (l : S) ∣ e^l * DeltaRing.delta l y * y := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (h'.trans
      (mul_dvd_mul_right (dvd_pow_self _ hl.out.ne_zero) _)) _
  have h₂ := dvd_mul_of_dvd_left hd' y
  rw [add_mul, dvd_add_right h₁, mul_right_comm, ← pow_succ] at h₂
  apply hr (l+1)
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp he
  simpa only [mul_assoc, hz, mul_one] using dvd_mul_of_dvd_left h₂ z

private theorem perfect_bound (hf : Function.Bijective (DeltaRing.frobenius l S))
    {e : S} (he : IsUnit (DeltaRing.delta l e)) (n : ℕ) (x : S) (h : e ∣ (l : S)^n * x) :
    e ∣ (l : S) * x := by
  induction n with
  | zero => rw [pow_zero, one_mul] at h; exact dvd_mul_of_dvd_right h _
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at h
    | succ n =>
      obtain ⟨y, hy⟩ := h
      have hd : (l : S)^2 ∣ e * y := by
        rw [← hy]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
      obtain ⟨z, rfl⟩ := prime_dvd_of_product he (prime_radical hf) hd
      rw [pow_succ', mul_assoc, mul_left_comm e] at hy
      exact ih ⟨z, (prime_regular hf.injective).left hy⟩

end Perfect

section Division

variable {S U : Type*} [CommRing S] [CommRing U] [Algebra S U] [Module.Flat S U]

private theorem flat_transfer (r a b : S) (hb : ∀ y, r ∣ a * y → r ∣ b * y)
    (x : U) (hx : algebraMap S U r ∣ algebraMap S U a * x) :
    algebraMap S U r ∣ algebraMap S U b * x := by
  obtain ⟨y, hy⟩ := hx
  let f : Bool → S := fun i => if i then a else -r
  let z : Bool → U := fun i => if i then x else y
  have hz : ∑ i, f i • z i = 0 := by simp [f, z, Algebra.smul_def, hy]
  obtain ⟨n, c, t, ha, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := z) hz
  rw [show x = ∑ i, c true i • t i from ha true, Finset.mul_sum]
  apply Finset.dvd_sum
  intro i _
  have h : r ∣ a * c true i :=
    ⟨c false i, by simpa [f, ← sub_eq_add_neg, sub_eq_zero] using hf i⟩
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
  exact dvd_mul_of_dvd_left (map_dvd _ (hb _ h)) _

/-- Over a perfect prism, p-power torsion in any flat algebra over the
Cartier quotient is killed by p. -/
theorem flat_perfect_residue_bound {p : ℕ} [Fact p.Prime] [DeltaRing p S]
    (hf : Function.Bijective (DeltaRing.frobenius p S))
    {e : S} (he : IsUnit (DeltaRing.delta p e)) {H : Ideal S} (hH : H = Ideal.span {e})
    {R : Type*} [CommRing R] [Algebra (S ⧸ H) R] [Module.Flat (S ⧸ H) R]
    (n : ℕ) (x : R) (h : (p : R)^n * x = 0) : (p : R) * x = 0 := by
  have ht : ∀ y : S ⧸ H, 0 ∣ (p : S ⧸ H)^n * y → 0 ∣ (p : S ⧸ H) * y := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    intro hz
    rw [zero_dvd_iff, ← map_natCast (Ideal.Quotient.mk H), ← map_pow,
      ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hH, Ideal.mem_span_singleton] at hz
    rw [zero_dvd_iff, ← map_natCast (Ideal.Quotient.mk H),
      ← map_mul, Ideal.Quotient.eq_zero_iff_mem, hH, Ideal.mem_span_singleton]
    exact perfect_bound hf he n z hz
  have hu := flat_transfer 0 _ _ ht x
  rw [map_zero, map_pow, map_natCast, zero_dvd_iff, zero_dvd_iff] at hu
  exact hu h

private theorem flat_bound (r e : S) (hr : IsRadical r)
    (k : ℕ) (x : U) (hx : algebraMap S U r ∣ algebraMap S U e ^ (k+1) * x) :
    algebraMap S U r ∣ algebraMap S U e * x := by
  rw [← map_pow] at hx
  refine flat_transfer r (e^(k+1)) e (fun y hy => ?_) x hx
  apply hr (k+1)
  rw [mul_pow]
  exact hy.trans (mul_dvd_mul_left _ (dvd_pow_self _ (Nat.succ_ne_zero _)))

variable (r e : U)
local notation "H" => Ideal.span {(r : U)} ⊔ Ideal.span {(e : U)}
local notation "W" => AdicCompletion H U
local notation "j" => algebraMap U W
local notation "J" => Ideal.map j H

private theorem cancel_at_depth (hr : IsLeftRegular r)
    (hb : ∀ (k : ℕ) (x : U), r ∣ e^(k+1) * x → r ∣ e * x)
    (n : ℕ) (x : U) (hx : r * x ∈ (H)^((n+1)+(n+1))) : x ∈ (H)^n := by
  obtain ⟨a, ha, b, hb', h⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hx)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb'
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb'
  rw [pow_succ' r, mul_assoc] at h
  obtain ⟨w, hw⟩ := hb n v ⟨x - r^n * u, by rw [mul_sub, ← h, add_sub_cancel_left]⟩
  rw [pow_succ e, mul_assoc (e ^ n), hw, mul_left_comm (e ^ n), ← mul_add] at h
  rw [← hr h]
  exact add_mem
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_left
      (Ideal.mem_span_singleton_self _)) n))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self _)) n))

private theorem complete_of_cancel
    (hc : ∀ (n : ℕ) (x : U), r * x ∈ (H)^((n+1)+(n+1)) → x ∈ (H)^n) :
    IsLeftRegular (j r) := by
  have hfg : (H).FG := (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  have : IsAdicComplete J W :=
    (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete hfg)
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  apply IsHausdorff.haus' (I := J)
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  let k := (n+1)+(n+1)
  obtain ⟨u, hu⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hfg k x
  have hv : r * u ∈ (H)^k := by
    apply (AdicCompletion.algebraMap_mem_map_pow_iff k).mp
    have h := Ideal.mul_mem_left _ (j r) hu
    rwa [mul_sub, hx, zero_sub, neg_mem_iff, ← map_mul] at h
  have hw := Ideal.mem_map_of_mem j (hc n u hv)
  rw [Ideal.map_pow] at hw hu
  exact (sub_add_cancel x (j u)) ▸ add_mem (Ideal.pow_le_pow_right (by dsimp [k]; omega : n ≤ k) hu) hw

private theorem completion_regular (hr : IsLeftRegular r)
    (hb : ∀ (k : ℕ) (x : U), r ∣ e^(k+1) * x → r ∣ e * x) :
    IsLeftRegular (j r) := complete_of_cancel r e (cancel_at_depth r e hr hb)

private theorem flat_completion_regular (r e : S) (hr : IsRegular r) (hd : IsRadical r) :
    IsSMulRegular (AdicCompletion (Ideal.span {algebraMap S U r} ⊔
      Ideal.span {algebraMap S U e}) U) r := by
  have h := completion_regular (algebraMap S U r) (algebraMap S U e)
    hr.isSMulRegular.of_flat (flat_bound r e hd)
  rw [← IsScalarTower.algebraMap_apply S U] at h
  let Z := AdicCompletion (Ideal.span {algebraMap S U r} ⊔ Ideal.span {algebraMap S U e}) U
  exact (isSMulRegular_algebraMap_iff Z (M := Z)).mp h

end Division

section Local

variable {S U : Type*} [CommRing S] [CommRing U] [Algebra S U]

private theorem joint_map {W : Type*} [CommRing W] (f : U →+* W) (r e : U) (n : ℕ) :
    ((Ideal.span {r} ⊔ Ideal.span {e})^n).map f =
      (Ideal.span {f r} ⊔ Ideal.span {f e})^n := by
  rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]

private theorem cancel_local (r e : S) (hr : IsRegular r) (hd : IsRadical r)
    (hl : ∀ (q : Ideal U) [q.IsPrime], r ∈ q.comap (algebraMap S U) →
      e ∈ q.comap (algebraMap S U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap S U)).Flat)
    (n : ℕ) (x : U) :
    let i := algebraMap S U
    let I := Ideal.span {i r} ⊔ Ideal.span {i e}
    i r * x ∈ I^((n+1)+(n+1)) → x ∈ I^n := by
  intro i I hx
  apply Ideal.mem_of_localization_maximal
  intro q hq
  let L := Localization.AtPrime q
  let l := algebraMap U L
  by_cases h : I ≤ q
  · have hf := hl q (h (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    rw [← IsScalarTower.algebraMap_eq S U L, RingHom.flat_algebraMap_iff] at hf
    have hv := Ideal.mem_map_of_mem l hx
    dsimp only [I, i, l] at hv ⊢
    rw [joint_map, ← IsScalarTower.algebraMap_apply S U L,
      ← IsScalarTower.algebraMap_apply S U L] at hv ⊢
    rw [map_mul, ← IsScalarTower.algebraMap_apply S U L] at hv
    exact cancel_at_depth _ _ hr.isSMulRegular.of_flat (flat_bound r e hd) n _ hv
  · obtain ⟨y, hy, hyq⟩ := Set.not_subset.mp (show ¬ (I : Set U) ⊆ q from h)
    have htop : I.map l = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem l hy)
      (IsLocalization.map_units L (⟨y, hyq⟩ : q.primeCompl))
    rw [Ideal.map_pow, htop, Ideal.top_pow]
    trivial

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. For a perfect base,
p is regular on the joint completion if the original algebra is flat
at primes in the joint closed fibre. -/
theorem regular_prime_of_flatAt {p : ℕ} [Fact p.Prime] [DeltaRing p S]
    (hf : Function.Bijective (DeltaRing.frobenius p S)) (e : S)
    (hl : ∀ (q : Ideal U) [q.IsPrime], (p : S) ∈ q.comap (algebraMap S U) →
      e ∈ q.comap (algebraMap S U) →
      ((algebraMap U (Localization.AtPrime q)).comp (algebraMap S U)).Flat) :
    IsLeftRegular (p : AdicCompletion (Ideal.span {(p : U)} ⊔ Ideal.span {algebraMap S U e}) U) := by
  have hc := complete_of_cancel _ _ (cancel_local _ e (prime_regular hf.injective)
    (prime_radical hf) hl)
  rw [map_natCast, map_natCast] at hc
  exact hc

end Local

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes}
    {N : Normalization G} {B' : CommAlgCat.{u} (CompletedBase G p)}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {T : PerfectTarget p N B'} {D : MarkedDiagram N V p}
    (L : LaurentChart T D)

local instance laurentArtinPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- In the residue of an uncompleted flat extension of the perfect
target, p-power torsion is killed by p itself. -/
theorem flat_residue_torsion (T : PerfectTarget p N B') {U : Type u} [CommRing U]
    [Algebra B' U] [Module.Flat B' U] (n : ℕ) (x : U)
    (hx : algebraMap B' U T.e ∣ (p.val : U)^n * x) :
    algebraMap B' U T.e ∣ (p.val : U) * x := by
  let := T.delta
  let o : T.prism.Orientation := ⟨T.e, T.generated⟩
  have he : IsUnit (DeltaRing.delta p.val T.e) := DeltaRing.isDistinguished_iff.mp o.isDistinguished
  have h := flat_transfer T.e ((p.val : B')^n) (p.val : B')
    (perfect_bound T.perfect he n) x
  rw [map_pow, map_natCast] at h
  exact h hx

/-- Paper: ADIV Theorem 5.5.1, p. 32. The completed scalar extension in each
Čech degree has injective multiplication by p. -/
theorem chart_prime_regular (hD : D.IsCechAlexander) (a : SimplexCategory) :
    IsLeftRegular (p.val : L.charts.obj a) := by
  let := T.delta
  let U := TensorProduct (CompletedBase G p) B' (D.algebras.obj a)
  have := cechAlexander_flat_completedBase D hD a
  have h := flat_completion_regular (U := U) (p.val : B') T.e
    (prime_regular T.perfect.injective) (prime_radical T.perfect)
  rw [map_natCast] at h
  obtain ⟨_, b, _⟩ := L.tensorComparison_factor a hD
  have h' := (isSMulRegular_algebraMap_iff (L.charts.obj a)).mpr
    ((b.toLinearEquiv.isSMulRegular_congr (p.val : B')).mp h)
  rw [map_natCast] at h'
  exact h'

/-- Paper: ADIV Equation (5.5.1), p. 32. Regularity survives inversion of
the entire forward Frobenius orbit, for the specified localization. -/
theorem laurent_prime_regular (hD : D.IsCechAlexander) (a : SimplexCategory) :
    IsLeftRegular (p.val : L.laurent.obj a) := by
  let := (L.loc a).toAlgebra
  let φ := @DeltaRing.frobenius p.val B' _ _ T.delta
  let M := Submonoid.closure (Set.range (fun n : ℕ =>
    algebraMap B' (L.charts.obj a) (φ^[n] T.e)))
  have : IsLocalization M (L.laurent.obj a) := L.localizes a
  have := IsLocalization.flat (L.laurent.obj a) M
  have hr : IsSMulRegular (L.charts.obj a) (p.val : L.charts.obj a) := L.chart_prime_regular hD a
  have h : IsSMulRegular (L.laurent.obj a) (algebraMap _ _ (p.val : L.charts.obj a)) :=
    hr.of_flat
  rw [map_natCast] at h
  exact h

end Masullo.ADIV.PrimeComparison.LaurentChart
