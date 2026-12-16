module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowStages
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Away

/-! Complete II.3.8.4.1. Exactness of the comparison row for a
completed direct limit, after reduction and localization. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing Completed Perfection
universe u

local notation:max "π" p:arg A:arg => Ideal.Quotient.mk (Ideal.span {(p : A)})
local notation:max "Q" p:arg A:arg => (A ⧸ Ideal.span {(p : A)})

variable (p : Nat.Primes) [Fact p.val.Prime] {A S : Type u} [CommRing A] [DeltaRing p.val A]
    [CommRing S] [DeltaRing p.val S]

/-- At any stage of the direct limit the parameter can be represented
by a power of the input parameter. Thus contraction persists there. -/
public theorem direct_contracts {t : Q p.val A} (h : IsDerivedComplete (Ideal.span {t}) (Q p.val A)) :
    Contracts p.val (reduce p.val (initial p.val A) t) := by
  have hc (n : ℕ) : Contracts p.val (t ^ (p.val^n)) :=
    contracts_of_complete p.property (prime_zero _ _) (h.of_le
      (Ideal.span_singleton_le_span_singleton.mpr
        (dvd_pow_self _ (pow_ne_zero _ p.property.ne_zero))))
  constructor
  · intro x
    obtain ⟨i, a, rfl⟩ := stage_exists p.val A x
    obtain ⟨b, hb⟩ := (hc i).1 a
    refine ⟨reduce p.val (RingHom.IterateColimit.mk (DeltaRing.frobenius p.val A) i) b, ?_⟩
    rw [← stage_power p.val A i t, ← map_mul, hb, map_sub, map_pow, map_mul]
  · intro x
    obtain ⟨i, a, rfl⟩ := stage_exists p.val A x
    let f := reduce p.val (RingHom.IterateColimit.mk (DeltaRing.frobenius p.val A) i)
    rw [← stage_power p.val A i t]
    simpa only [map_sub, map_one, map_pow, map_mul] using ((hc i).2 a).map f

variable {d : A} {v : A →+* S}
    {U V : Type u} [CommRing U] [CommRing V] [Algebra (Q p.val A) U] [Algebra (Q p.val S) V]

/-- The second factor, from a perfect ring to its universal completion,
preserves the kernel and cokernel of one minus Frobenius on the opens. -/
public theorem complete_row (ha : IsPerfect p.val A) (hs : IsPerfect p.val S)
    (hv : IsDeltaMap p.val v) (hu : Universal p.val d v)
    (hc : IsAdicComplete (joint p.val (v d)) S)
    (ht : Contracts p.val (π p.val A d)) (ht' : Contracts p.val (π p.val S (v d)))
    [IsLocalization.Away (π p.val A d) U] [IsLocalization.Away (π p.val S (v d)) V]
    (g : U →+* V)
    (comm : ∀ a, g (algebraMap (Q p.val A) U a) =
      algebraMap (Q p.val S) V (reduce p.val v a)) :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val) g := by
  obtain ⟨b, hb⟩ := completion_model ha hs hv hu hc
  have hU : (p.val : U) = 0 := by rw [← map_natCast (algebraMap (Q p.val A) U), prime_zero, map_zero]
  have hV : (p.val : V) = 0 := by rw [← map_natCast g, hU, map_zero]
  have ht'' : Contracts p.val (reduce p.val v (π p.val A d)) := by rwa [reduce_mk]
  have : IsLocalization.Away (reduce p.val v (π p.val A d)) V := by rw [reduce_mk]; infer_instance
  obtain ⟨h₁, h₂, h₃⟩ := exact_row p.property hU hV ht ht''
    (algebraMap (Q p.val A) U) (algebraMap (Q p.val S) V) g
    (Completed.reflect _ _ g comm (detects b hb)) (approximate _ _ g comm (dense b hb))
  exact ⟨h₁, h₂, h₃⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
