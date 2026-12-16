module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Puncture
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Completed.Away

/-! Complete II.3.8.4.1. Map from a Laurent term to the punctured
completion of the Frobenius colimit, reduced modulo the prime. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Completed
open CategoryTheory TauCeti PrimeComparison.ArtinSchreier Perfection

universe u

local notation:max "I" a:arg => Ideal.span (singleton a)
local notation:max "C(" A "," a ")" => AdicCompletion (I a) A
local notation:max "p₀(" A "," a ")" => algebraMap A (C(A,a)) a
local notation:max "L(" A "," a ")" => Localization.Away (p₀(A,a))
local notation:max "j(" A "," a ")" => algebraMap (C(A,a)) (L(A,a))

variable (p : Nat.Primes)

private theorem puncture_row {R : Type*} [CommRing R] (t : R) (hp : (p.val : R) = 0)
    (h : Contracts p.val t) (g : Localization.Away t →+* L(R,t))
    (hg : ∀ a, g (algebraMap R (Localization.Away t) a) = into t a) :
    Row (fun x => x - x ^ p.val) (fun x => x - x ^ p.val) g := by
  obtain ⟨a,b,c⟩ := completed_row t p.property hp h g hg
  exact ⟨a,b,c⟩

private theorem quotient_row (B : CommRingCat.{u}) (hb : (p.val : B) = 0) :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val)
      (Ideal.Quotient.mk (Ideal.span {(p.val : B)})) := by
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : B)})
  let u := Stacks.ArtinSchreier.frobeniusRingHom B p.property hb
  refine row_of_iterates u.toAddMonoidHom (frob p B).toAddMonoidHom q.toAddMonoidHom
    (fun x => map_pow q x p.val) ?_ ?_
  · intro y
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨0,x,hx.symm⟩
  · intro x hx
    have hm : x ∈ Ideal.span {(p.val : B)} := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [hb, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact ⟨0,hm⟩

variable (A : CommRingCat.{u}) (t : (modPrime p).obj A)
local notation "P∞" => (CategoryTheory.Functor.obj (Perfection.ring p) A : CommRingCat)
local notation "σ" => CommRingCat.Hom.hom (NatTrans.app (stage p 0) A)
local notation "d" => (σ) t

private theorem local_row {B : Type*} [CommRing B] [Algebra ((modPrime p).obj A) B]
    [IsLocalization.Away t B] (f : B →+* Localization.Away (d))
    (hf : ∀ a, f (algebraMap _ B a) = algebraMap (P∞) (Localization.Away (d)) (σ a)) :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val) f := by
  have h₀ : (p.val : B) = 0 := by
    rw [← map_natCast (algebraMap ((modPrime p).obj A) B), prime_zero, map_zero]
  have h₁ : (p.val : Localization.Away (d)) = 0 := by
    rw [← map_natCast (algebraMap (P∞) _), prime_zero_ring, map_zero]
  refine row_away p t (σ) f hf h₀ h₁ ?_ ?_
  · intro y
    obtain ⟨n,x,h⟩ := iterate_image p A y
    exact ⟨n,x,(congrFun (pow_iterate p.val n) y).symm.trans h⟩
  · intro x hx
    obtain ⟨n,h⟩ := iterate_kernel p A x hx
    exact ⟨n,(congrFun (pow_iterate p.val n) x).symm.trans h⟩

/-- Termwise Artin–Schreier comparison for any model of the Laurent open.
Only the reduction of the integral term must be derived complete. -/
public theorem row_puncture (hd : IsDerivedComplete (I t) ((modPrime p).obj A))
    {B : Type*} [CommRing B] [Algebra ((modPrime p).obj A) B] [IsLocalization.Away t B]
    (h : B →+* (modPrime p).obj (puncture (d)))
    (hh : ∀ a, h (algebraMap _ B a) =
      Ideal.Quotient.mk (Ideal.span {(p.val : puncture (d))}) (into (d) (σ a))) :
    Row (fun x => x - x ^ p.val) (fun y => y - y ^ p.val) h := by
  let Y := Localization.Away (d)
  let f : B →+* Y := IsLocalization.Away.map B Y (σ) t
  have hf (a) : f (algebraMap _ B a) = algebraMap (P∞) Y (σ a) := IsLocalization.map_eq _ _
  let g : Y →+* L(P∞,d) := IsLocalization.Away.lift (S := Localization.Away (d)) (d) (unit_into (d))
  have hg (a) : g (algebraMap (P∞) Y a) = into (d) a :=
    IsLocalization.Away.lift_eq (S := Localization.Away (d)) (d) (unit_into (d)) a
  let q := Ideal.Quotient.mk (Ideal.span {(p.val : puncture (d))})
  have eq : h = q.comp (g.comp f) := by
    refine IsLocalization.ringHom_ext (S := B) (Submonoid.powers t) (RingHom.ext fun a => ?_)
    exact (hh a).trans (congrArg q ((congrArg g (hf a)).trans (hg _))).symm
  have hz : (p.val : L(P∞,d)) = 0 := by rw [← map_natCast (into (d)), prime_zero_ring, map_zero]
  rw [eq]
  exact row_comp p (prime_zero p (puncture (d)))
    (row_comp p hz (local_row p A t f hf)
      (puncture_row p (d) (prime_zero_ring p A) (contracts_limit p A t hd) g hg))
    (quotient_row p (puncture (d)) hz)

end Masullo.ADIV.Interpolation.NearbyCycles.Completed
