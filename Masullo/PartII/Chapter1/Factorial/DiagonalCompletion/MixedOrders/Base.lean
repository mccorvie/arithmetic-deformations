module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Weights
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionEstimate.Weight

/-!
# Denominators at mixed orders

Complete (2026-12-13), Lemma II.1.3.2.2, p. 143, distinguishes Cₙ + I = A
from the normalization of the independently specified Cartier equations dₙ.
The calculation with Cₙ below has no completeness assumption. Starting with
`Normalization`, we specialize to the I-adically complete bases of ADIV v1,
Definition 2.1.1, p. 8, as in Complete, Example II.1.2.2.2, p. 141.
-/

public section
noncomputable section

namespace Masullo.ADIV

universe u v
variable {A : Type u} [CommRing A]

namespace MixedOrders

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. The sum Cₙ of the images of Jₚ under
ψ^(n/p), with only the positive Adams operations needed here. -/
@[expose] def adamsSum (J : Nat.Primes → Ideal A)
    (ψ : ∀ m : ℕ, m ≠ 0 → A →+* A) (n : ℕ) (hn : 1 < n) : Ideal A :=
  ⨆ (p : Nat.Primes) (hp : p.val ∣ n), (J p).map
    (ψ (n / p.val) (Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn) hp) p.property.pos).ne')

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. Cₙ + Iˢ = A at mixed orders.
Only preservation of I and the prime residues are needed. -/
theorem adamsSum_sup_pow (I : Ideal A) (J : Nat.Primes → Ideal A)
    (ψ : ∀ m : ℕ, m ≠ 0 → A →+* A)
    (hI : ∀ m hm, I.map (ψ m hm) ≤ I)
    (hJ : ∀ p : Nat.Primes, (p.val : A) ∈ J p ⊔ I)
    {n : ℕ} (hn : IsMixed n) (s : ℕ) : adamsSum J ψ n hn.1 ⊔ I ^ s = ⊤ := by
  apply Ideal.sup_pow_eq_top
  let H := adamsSum J ψ n hn.1 ⊔ I
  have hmem (p : Nat.Primes) (hp : p.val ∣ n) : (p.val : A) ∈ H := by
    let m := n / p.val
    have hm : m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn.1) hp) p.property.pos).ne'
    have h : (J p).map (ψ m hm) ≤ adamsSum J ψ n hn.1 :=
      le_iSup₂ (f := fun q hq => (J q).map (ψ (n / q.val)
        (Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt hn.1) hq) q.property.pos).ne')) p hp
    have ha := Ideal.mem_map_of_mem (ψ m hm) (hJ p)
    rw [map_natCast, Ideal.map_sup] at ha
    exact sup_le_sup h (hI m hm) ha
  obtain ⟨_, p, q, hpq, hp, hq⟩ := (isMixed_iff n).mp hn
  have hc := (Nat.coprime_primes p.property q.property).mpr (fun h => hpq (Subtype.ext h))
  have hc' : IsCoprime (p.val : A) (q.val : A) := by
    simpa only [map_natCast] using hc.isCoprime.map (Int.castRingHom A)
  obtain ⟨a, b, he⟩ := hc'
  exact (Ideal.eq_top_iff_one H).mpr (he ▸ H.add_mem
    (H.mul_mem_left a (hmem p hp)) (H.mul_mem_left b (hmem q hq)))

end MixedOrders

open MixedOrders

/-- The extra Cartier equations used on mixed orders. Only their values
at mixed indices matter. A unit residue also allows a change of orientation. -/
structure MixedDenominators (I : Ideal A) where
  d : ℕ → A
  unit_mod : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))

/-- Paper: Complete Definition II.1.2.1.2, p. 140. The printed normalization
dₙ ≡ 1 modulo I at mixed orders supplies the unit hypothesis. -/
@[expose] def MixedDenominators.ofResidue {I : Ideal A} (d : ℕ → A)
    (hd : ∀ n, IsMixed n → Ideal.Quotient.mk I (d n) = 1) : MixedDenominators I where
  d := d
  unit_mod n hn := (hd n hn).symm ▸ isUnit_one

namespace Normalization

variable {G : GlobalPrism A} (N : Normalization G) (D : MixedDenominators G.I)

/-- Paper: Complete Lemma II.1.3.2.2, p. 143. On this complete base all the specified
mixed equations are units of A, before passing to any quotient. -/
theorem mixed_isUnit (N : Normalization G) (D : MixedDenominators G.I)
    (n : ℕ) (hn : IsMixed n) : IsUnit (D.d n) := by
  have : IsAdicComplete G.I A := N.complete
  exact (isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson G.I)).map_nonunit _
    (D.unit_mod n hn)

/-- Use the existing prime-power orbit at every prime power, and the
chosen dₙ at all remaining nontrivial orders. -/
@[expose] def mixedDenom (n : ℕ) : A :=
  if IsPrimePow n then N.allOrderDenom n else D.d n

/-- At mixed n the chosen generator has unit residue. -/
theorem mixedDenom_residue (n : ℕ) (hn : IsMixed n) :
    IsUnit (Ideal.Quotient.mk G.I (N.mixedDenom D n)) := by
  rw [mixedDenom, ite_eq_right hn.2]
  exact D.unit_mod n hn

/-- The mixed denominators are invertible in any A-algebra. -/
theorem mixedDenom_units (B : Type*) [CommRing B] [Algebra A B] (n : ℕ) (hn : IsMixed n) :
    IsUnit (algebraMap A B (N.mixedDenom D n)) := by
  rw [mixedDenom, ite_eq_right hn.2]
  exact (N.mixed_isUnit D n hn).map _

/-- Paper: ADIV Definition 2.2.1, p. 12 and Complete Definition II.1.4.1.1,
p. 146. On this complete base the full weight with the given generators
spans precisely the existing factorial ideal, before reduction. -/
theorem mixedWeight_span (r : ℕ) :
    factorialIdeal G r = Ideal.span {weight (N.mixedDenom D) r} := by
  apply N.factorialIdeal_eq_span_allOrders
  intro n hn
  rw [← N.span_allOrderDenom n hn, mixedDenom]
  split
  · rfl
  · rename_i hp
    rw [allOrderDenom, dite_eq_right hp, Ideal.span_singleton_one]
    exact Ideal.span_singleton_eq_top.mpr (N.mixed_isUnit D n ⟨hn, hp⟩)

variable {P : Type v} [CommRing P] [Algebra A P] (Λ : LambdaAlgebra G P) (K : Ideal P)

local notation "L" => Localization (N.allDenoms P)
local notation "F" => N.fractions Λ K
local notation "ops" => fun n x => Λ.lambda.adams n x

/-- Paper: Complete Definition II.1.3.1.1, p. 142. All-order Adams algebra F⁺ in the
existing localization of ADIV. Its extra generators use every equation of K. -/
@[expose] def mixedFractions : Subalgebra P L :=
  MixedOrders.fractions F K ops (N.mixedDenom D) (N.mixedDenom_units D L)

local notation "H" => N.mixedFractions D Λ K

/-- Paper: ADIV Definition 2.1.3, p. 8 and Complete Example II.1.2.2.2,
p. 141. On the normalized complete base F⁺ = F as actual subalgebras. -/
theorem mixedFractions_eq : H = F := by
  apply MixedOrders.fractions_eq_of_units
  intro n hn
  rw [mixedDenom, ite_eq_right hn.2]
  exact N.mixed_isUnit D n hn

/-- The canonical map on actual fractions. -/
@[expose] def mixedInclusion : F →ₐ[A] H :=
  MixedOrders.inclusion F K ops (N.mixedDenom D) (N.mixedDenom_units D L)

/-- The comparison of mixed fractions satisfies the general clearing criterion. -/
theorem mixedInclusion_clears : Clears G.I (N.mixedInclusion D Λ K) :=
  MixedOrders.clears F K ops (N.mixedDenom D) (N.mixedDenom_units D L) (N.mixedDenom_residue D)

/-- On the complete base, inclusion is bijective even before reduction. -/
theorem mixedInclusion_bijective : Function.Bijective (N.mixedInclusion D Λ K) := by
  refine ⟨MixedOrders.inclusion_injective F K ops (N.mixedDenom D) (N.mixedDenom_units D L), ?_⟩
  intro x
  have h : x.val ∈ F := (N.mixedFractions_eq D Λ K).le x.property
  exact ⟨⟨x.val, h⟩, Subtype.ext rfl⟩

/-- The identification of F and F⁺ over A induced by the actual inclusion. -/
@[expose] def mixedEquiv : F ≃ₐ[A] H :=
  AlgEquiv.ofBijective (N.mixedInclusion D Λ K) (N.mixedInclusion_bijective D Λ K)

end Normalization
end Masullo.ADIV
