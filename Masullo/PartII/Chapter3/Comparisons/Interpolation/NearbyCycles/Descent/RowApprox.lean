module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowFactor

/-! Complete II.3.8.4.1. Finite reductions of the completion step,
without assuming that the direct limit is separated or Noetherian. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing
universe u

local notation:max "M" p:arg A:arg => Ideal.span {(p : A)}
local notation:max "π" p:arg A:arg => Ideal.Quotient.mk (M p A)
local notation:max "Q" p:arg A:arg => (A ⧸ M p A)

variable {A S : Type u} [CommRing A] [CommRing S]

/-- Reduction of a ring map at a natural number. -/
@[expose] public def reduce (p : ℕ) (v : A →+* S) : Q p A →+* Q p S :=
  Ideal.quotientMap _ v (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast])

public theorem reduce_mk (p : ℕ) (v : A →+* S) (x : A) :
    reduce p v (π p A x) = π p S (v x) :=
  Ideal.quotientMap_mk

private theorem reduced_dvd (p : ℕ) (d : A) (n : ℕ) (x : A) :
    (π p A d)^n ∣ π p A x ↔ x ∈ joint p (d^n) := by
  rw [joint, sup_comm, ← Ideal.mem_quotient_iff_mem_sup,
    Ideal.map_span, Set.image_singleton, map_pow, Ideal.mem_span_singleton]

private theorem open_power (p : ℕ) (d : A) (n : ℕ) :
    joint p d ^ (1+n) ≤ joint p (d^n) := by
  rw [joint, joint, ← Ideal.span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow.trans (by rw [pow_one])

variable {p : ℕ} {d : A} {v : A →+* S}
local notation "Ĉ" => AdicCompletion (joint p d) A
local notation "j" => algebraMap A (AdicCompletion (joint p d) A)

/-- Elements can be approximated through the direct limit at any precision. -/
public theorem dense (b : Ĉ ≃+* S) (hb : ∀ a, b (j a) = v a)
    (n : ℕ) (y : Q p S) :
    ∃ x, (reduce p v (π p A d))^n ∣ y - reduce p v x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (joint_fg p d) (1+n) (b.symm y)
  refine ⟨π p A x, ?_⟩
  rw [reduce_mk, reduce_mk, ← map_sub, reduced_dvd]
  have h := Ideal.mem_map_of_mem b.toRingHom (Ideal.map_mono (open_power p d n) hx)
  rw [Ideal.map_map, joint_map, RingHom.comp_apply, map_pow, map_sub] at h
  simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, b.apply_symm_apply,
    map_pow, hb] using h

/-- Divisibility after completion and reduction is already detected on
the direct limit, degree by degree for all powers of the parameter. -/
public theorem detects (b : Ĉ ≃+* S) (hb : ∀ a, b (j a) = v a)
    (n : ℕ) (x : Q p A)
    (h : (reduce p v (π p A d))^n ∣ reduce p v x) :
    (π p A d)^n ∣ x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [reduce_mk, reduce_mk, reduced_dvd] at h
  rw [reduced_dvd]
  have ht := Ideal.mem_map_of_mem b.symm.toRingHom h
  have he (x : A) : b.symm.toRingHom (v x) = j x := by
    rw [← hb]
    exact b.symm_apply_apply _
  rw [joint_map, map_pow, he, he, ← map_pow, ← joint_map] at ht
  have hK : ∃ k : ℕ, joint p d ^ k ≤ joint p (d^n) := ⟨_, open_power p d n⟩
  rw [← AdicCompletion.ker_toQuotient _ hK (joint_fg p d), RingHom.mem_ker] at ht
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← AdicCompletion.toQuotient_of _ hK]
  exact ht

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
