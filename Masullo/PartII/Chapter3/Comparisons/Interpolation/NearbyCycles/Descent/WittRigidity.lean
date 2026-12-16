module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.WittSection
public import TauCeti.RingTheory.DeltaRing.WittVector
public import Mathlib.RingTheory.WittVector.Complete
import Mathlib.LinearAlgebra.SModEq.Pow

/-! Complete II.3.8.4.1. Rigidity of maps out of perfect δ-rings.
Surjectivity of Frobenius improves congruence by a power of p. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent
open TauCeti

variable {p : ℕ} [Fact p.Prime] {T : Type*} [CommRing T] [DeltaRing p T]

/-- Two ring maps from a δ-ring with surjective Frobenius to a
p-adically separated ring agree if their reductions agree. -/
public theorem hom_ext_mod_p (hs : Function.Surjective (DeltaRing.frobenius p T))
    {A : Type*} [CommRing A] [IsHausdorff (Ideal.span {(p : A)}) A]
    {f g : T →+* A} (h : ∀ x, Ideal.Quotient.mk (Ideal.span {(p : A)}) (f x) =
      Ideal.Quotient.mk _ (g x)) : f = g := by
  let I := Ideal.span {(p : A)}
  have hp : (p : A) ∈ I := Ideal.subset_span rfl
  have H (n : ℕ) (x : T) : f x ≡ g x [SMOD I ^ (n + 1)] := by
    induction n generalizing x with
    | zero =>
      rw [zero_add, pow_one, SModEq.idealQuotientMk]
      exact h x
    | succ n ih =>
      obtain ⟨y, rfl⟩ := hs x
      rw [DeltaRing.frobenius_apply, map_add, map_add, map_pow, map_pow, map_mul, map_mul,
        map_natCast, map_natCast]
      refine (SModEq.pow_add_one hp (Nat.succ_ne_zero _) (ih y)).add ?_
      rw [SModEq.sub_mem, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul hp (SModEq.sub_mem.mp (ih _))
  ext x
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  exact (H n x).mono (Ideal.pow_le_pow_right n.le_succ)

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- The constant coefficient determines a map into perfect Witt vectors. -/
public theorem hom_ext_witt (hs : Function.Surjective (DeltaRing.frobenius p T))
    {f g : T →+* WittVector p k} (h : ∀ x, (f x).coeff 0 = (g x).coeff 0) : f = g := by
  apply hom_ext_mod_p hs
  intro x
  rw [Ideal.Quotient.eq, ← WittVector.ker_constantCoeff, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  exact h x

/-- Every lift of the constant coefficient respects δ. -/
public theorem delta_of_witt (hs : Function.Surjective (DeltaRing.frobenius p T))
    (f : T →+* WittVector p k) : DeltaRing.IsDeltaMap p f := by
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius WittVector.isRegular_natCast f).mpr
  apply hom_ext_witt hs
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, DeltaRing.frobenius_apply,
    DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]
  simp only [← WittVector.constantCoeff_apply]
  simp only [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

/-- A map from a perfect δ-ring to a perfect characteristic p ring
lifts uniquely to Witt vectors. The lift respects δ by `delta_of_witt`. -/
public theorem unique_witt_lift (hf : Function.Bijective (DeltaRing.frobenius p T))
    (r : T →+* k) : ∃! f : T →+* WittVector p k, ∀ x, (f x).coeff 0 = r x := by
  obtain ⟨s, h, _⟩ := exists_witt_section hf.1
  let f := (WittVector.map (p := p) r).comp s
  have e (x : T) : (f x).coeff 0 = r x := congrArg r (h x)
  exact ⟨f, e, fun g hg ↦ hom_ext_witt hf.2 fun x ↦ (hg x).trans (e x).symm⟩

end Masullo.ADIV.Interpolation.NearbyCycles.Descent
