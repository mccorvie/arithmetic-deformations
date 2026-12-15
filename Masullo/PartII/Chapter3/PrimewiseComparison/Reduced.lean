module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Base
public import Masullo.PartII.Chapter1.Adams.Fractions
import TauCeti.RingTheory.DeltaRing.Quotient

/-! §II.3.7.1. Descent of δ to the ordinary crystalline fibre. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison

open TauCeti TauCeti.DeltaRing

section

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    (N : Normalization G) (p : Nat.Primes)
local notation "B" => CompletedBase G p
local notation "IB" => G.I.map (algebraMap A B)
local instance sec5_reducedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The δ-ring on the wrapped base, with the precise coefficient formula used
in the definition of marked prisms. -/
theorem completedBase_delta :
    ∃ δ : DeltaRing p.val B, ∀ b, δ.delta b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)) := by
  let := G.completedDeltaRing p (N.bounded p)
  let e := (completedBaseEquiv G p).toRingEquiv
  refine ⟨{ delta := fun x => e.symm (delta p.val (e x))
            delta_zero := by rw [map_zero, delta_zero, map_zero]
            delta_one := by rw [map_one, delta_one, map_zero]
            delta_add := ?_
            delta_mul := ?_ }, fun _ => rfl⟩
  · intro x y
    apply e.injective
    simp only [map_add, RingEquiv.apply_symm_apply, delta_add, map_addCorrection]
  · intro x y
    apply e.injective
    simp only [map_mul, map_add, map_pow, map_natCast, RingEquiv.apply_symm_apply, delta_mul]

include N in
private theorem sec5_delta_mem {x : A} (hx : x ∈ G.I) :
    canonicalDelta G.lambda p x ∈ G.I := by
  let π := Ideal.Quotient.mk G.I
  have : IsAddTorsionFree (A ⧸ G.I) := N.torsionFree
  have h := congrArg π (adams_eq_pow_add_delta G.lambda G.special p x)
  have hz : π (G.lambda.adams p.val x) = 0 := by
    rw [← G.special.coe_adamsRingHom p.property.ne_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (N.adams_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ hx))
  rw [hz, map_add, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_pow p.property.ne_zero,
    zero_add, map_mul, map_natCast, ← nsmul_eq_mul] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((nsmul_eq_zero_iff_right p.property.ne_zero).mp h.symm)

/-- The coefficient condition on a marking implies δ descends modulo IB.
This argument only cancels p on A/I, even if the marked algebra has torsion. -/
theorem reduced_delta {T : Type*} [CommRing T] [Algebra B T] [DeltaRing p.val T]
    (hb : ∀ b : B, delta p.val (algebraMap B T b) =
      algebraMap B T ((completedBaseEquiv G p).symm
        ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b)))) :
    let K := (IB).map (algebraMap B T)
    ∃! δ : DeltaRing p.val (T ⧸ K), letI := δ
      IsDeltaMap p.val (Ideal.Quotient.mk K) := by
  intro K
  apply (existsUnique_isDeltaMap_quotient_mk_iff _).mpr
  let f := (algebraMap B T).comp (algebraMap A B)
  have hK : K = Ideal.span (f '' (G.I : Set A)) := Ideal.map_map _ _
  rw [hK, forall_delta_mem_span_iff]
  rintro _ ⟨a, ha, rfl⟩
  have he : delta p.val (f a) = f (canonicalDelta G.lambda p a) := by
    rw [RingHom.comp_apply, hb, AlgEquiv.commutes, GlobalPrism.completedDeltaRing_apply,
      AlgEquiv.commutes, RingHom.comp_apply]
  rw [he]
  exact Ideal.subset_span ⟨_, sec5_delta_mem N p ha, rfl⟩

/-- The crystalline coefficient ring S inherits its δ-structure from B. -/
theorem crystallineBase_delta :
    ∃ δ : DeltaRing p.val (B ⧸ IB), ∀ b : B,
      δ.delta (Ideal.Quotient.mk IB b) = Ideal.Quotient.mk IB
        ((completedBaseEquiv G p).symm
          ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b))) := by
  obtain ⟨D, hD⟩ := completedBase_delta N p
  let := D
  have hb := reduced_delta (T := B) N p hD
  have he : (IB).map (algebraMap B B) = IB := Ideal.map_id _
  dsimp only at hb
  rw [he] at hb
  obtain ⟨δ, hδ, _⟩ := hb
  exact ⟨δ, fun b => (hδ.map_delta b).symm.trans (congrArg (Ideal.Quotient.mk IB) (hD b))⟩

include N in
/-- Every coefficient map through the crystalline base sends the marked
ideal to the ordinary crystalline ideal (p). -/
theorem crystallineBase_ideal {T : Type*} [CommRing T] (b : B →+* T)
    (hb : IB ≤ RingHom.ker b) :
    ((G.J p).map (algebraMap A B)).map b = Ideal.span {(p.val : T)} := by
  let f := b.comp (algebraMap A B)
  have hI : G.I ≤ RingHom.ker f := by
    rw [← RingHom.comap_ker, ← Ideal.map_le_iff_le_comap]
    exact hb
  have hd : f (N.d p) = (p.val : T) := by
    let r := Ideal.Quotient.lift G.I f fun _ hx => hI hx
    exact (congrArg r (N.residue p)).trans (map_natCast r p.val)
  rw [Ideal.map_map, ← N.generates, Ideal.map_span, Set.image_singleton, hd]

end

end Masullo.ADIV.PrimeComparison
