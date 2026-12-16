module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowCompletion

/-! Complete II.3.8.4.1. The universal completed perfection map
induces an equivalence on the localized Artin–Schreier rows. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
open TauCeti DeltaRing Completed Perfection
universe u

local notation:max "π" p:arg A:arg => Ideal.Quotient.mk (Ideal.span {(p : A)})
local notation:max "Q" p:arg A:arg => (A ⧸ Ideal.span {(p : A)})

variable (p : Nat.Primes) [Fact p.val.Prime] {A S : Type u} [CommRing A] [DeltaRing p.val A]
    [CommRing S] [DeltaRing p.val S] {d : A} {v : A →+* S}
    {U V : Type u} [CommRing U] [CommRing V] [Algebra (Q p.val A) U] [Algebra (Q p.val S) V]

/-- For any model of each localization, the integral unit of reflection
gives an exact comparison row after reduction. -/
public theorem unit_row (hs : IsPerfect p.val S)
    (hv : IsDeltaMap p.val v) (hu : Universal p.val d v)
    (hc : IsAdicComplete (joint p.val (v d)) S)
    (ht : IsDerivedComplete (Ideal.span {π p.val A d}) (Q p.val A))
    (ht' : IsDerivedComplete (Ideal.span {π p.val S (v d)}) (Q p.val S))
    [IsLocalization.Away (π p.val A d) U] [IsLocalization.Away (π p.val S (v d)) V]
    (g : U →+* V)
    (comm : ∀ a, g (algebraMap (Q p.val A) U a) =
      algebraMap (Q p.val S) V (reduce p.val v a)) :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val) g := by
  obtain ⟨w, hw, hwv, huw⟩ := through_direct hs hv hu
  let C := ColimPerfection p.val A
  let j := initial p.val A
  let t := π p.val A d
  let s := π p.val C (j d)
  have es : reduce p.val j t = s := reduce_mk p.val j d
  have ew : w (j d) = v d := RingHom.congr_fun hwv d
  let B := Localization.Away s
  have : IsLocalization.Away (reduce p.val j t) B := by rw [es]; infer_instance
  have : IsLocalization.Away (reduce p.val w s) V := by rw [reduce_mk, ew]; infer_instance
  let f := IsLocalization.Away.map U B (reduce p.val j) t
  let h := IsLocalization.Away.map B V (reduce p.val w) s
  have hf (x) : f (algebraMap (Q p.val A) U x) =
      algebraMap (Q p.val C) B (reduce p.val j x) := IsLocalization.map_eq _ _
  have hh (x) : h (algebraMap (Q p.val C) B x) =
      algebraMap (Q p.val S) V (reduce p.val w x) := IsLocalization.map_eq _ _
  have he : g = h.comp f := by
    refine IsLocalization.ringHom_ext (S := U) (Submonoid.powers t) (RingHom.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, comm, hf, hh,
      reduce_mk, reduce_mk, reduce_mk]
    exact congrArg (fun a ↦ algebraMap (Q p.val S) V (π p.val S a)) (RingHom.congr_fun hwv x).symm
  have hU : (p.val : U) = 0 := by rw [← map_natCast (algebraMap (Q p.val A) U), prime_zero, map_zero]
  have hB : (p.val : B) = 0 := by rw [← map_natCast f, hU, map_zero]
  have hV : (p.val : V) = 0 := by rw [← map_natCast g, hU, map_zero]
  rw [he]
  refine row_comp p hV (row_away p t (reduce p.val j) f hf hU hB
    (stage_image p.val A) (stage_kernel p.val A)) ?_
  have : IsLocalization.Away (π p.val S (w (j d))) V := by rw [ew]; infer_instance
  apply complete_row p (ColimPerfection.isPerfect p.val A) hs hw huw _ _ _ h hh
  · rwa [ew]
  · have hx : Contracts p.val (reduce p.val j t) := direct_contracts p ht
    rw [es] at hx
    exact hx
  · rw [ew]
    exact contracts_of_complete p.property (prime_zero _ _) ht'

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.Reflection
