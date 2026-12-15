module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Fractions
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Rational jets and the mixed factors of the scalar factorial

Complete (2026-12-13), II.1.3.3–II.1.5.3, pp. 145–154.
Both choices of fraction algebra in the final edition use the full factorial.
At a fixed I-adic precision one can also compare with the prime-power part
of the weight. Over an incomplete base this last step only concerns reductions.
-/

public section
noncomputable section
namespace Masullo.ADIV.MixedOrders

variable {A : Type*} [CommRing A]

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The full scalar bᵣ, including
every index n from 2 through r with multiplicity ⌊r/n⌋. -/
@[expose] def weight (d : ℕ → A) (r : ℕ) : A :=
  ∏ n ∈ Finset.Icc 2 r, d n ^ (r / n)

/-- The prime-power part of the scalar factorial. -/
@[expose] def primeWeight (d : ℕ → A) (r : ℕ) : A :=
  ∏ n ∈ Finset.Icc 2 r with IsPrimePow n, d n ^ (r / n)

/-- The mixed part, starting with d₆ when r = 6. -/
@[expose] def mixedWeight (d : ℕ → A) (r : ℕ) : A :=
  ∏ n ∈ Finset.Icc 2 r with ¬ IsPrimePow n, d n ^ (r / n)

/-- The two parts account for all orders, without a unit ambiguity. -/
theorem weight_eq (d : ℕ → A) (r : ℕ) :
    weight d r = primeWeight d r * mixedWeight d r :=
  (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 r) IsPrimePow
    (fun n => d n ^ (r / n))).symm

/-- At mixed orders the residue hypothesis guarantees that every extra
factor in bᵣ is invertible modulo I. -/
theorem mixedWeight_unit {I : Ideal A} {d : ℕ → A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (r : ℕ) :
    IsUnit (Ideal.Quotient.mk I (mixedWeight d r)) := by
  rw [mixedWeight, map_prod, IsUnit.prod_iff]
  intro n hn
  obtain ⟨h, hp⟩ := Finset.mem_filter.mp hn
  rw [map_pow]
  exact (hd n ⟨(Finset.mem_Icc.mp h).1, hp⟩).pow _

/-- With the normalization dₙ ≡ 1 at mixed n the residues of bᵣ and
of its prime-power part are equal as elements. -/
theorem weight_residue {I : Ideal A} {d : ℕ → A}
    (hd : ∀ n, IsMixed n → Ideal.Quotient.mk I (d n) = 1) (r : ℕ) :
    Ideal.Quotient.mk I (weight d r) = Ideal.Quotient.mk I (primeWeight d r) := by
  rw [weight_eq, map_mul, mixedWeight, map_prod]
  refine (congrArg (Ideal.Quotient.mk I (primeWeight d r) * ·) (Finset.prod_eq_one ?_)).trans (mul_one _)
  intro n hn
  obtain ⟨h, hp⟩ := Finset.mem_filter.mp hn
  rw [map_pow, hd n ⟨(Finset.mem_Icc.mp h).1, hp⟩, one_pow]

/-- Every multiplicity ⌊r/n⌋ is nondecreasing, including those at mixed n. -/
theorem weight_dvd (d : ℕ → A) {r s : ℕ} (h : r ≤ s) : weight d r ∣ weight d s := by
  refine dvd_trans (b := ∏ n ∈ Finset.Icc 2 r, d n ^ (s / n)) ?_ ?_
  · exact Finset.prod_dvd_prod_of_dvd _ _ fun n _ =>
      pow_dvd_pow (d n) (Nat.div_le_div_right h)
  · exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc le_rfl h)

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. The extra denominator is already
a unit in the integral jet P/Kʳ whenever IP ⊆ K. -/
theorem unit_mod_order {P : Type*} [CommRing P] [Algebra A P]
    {I : Ideal A} {K : Ideal P} (hK : I.map (algebraMap A P) ≤ K)
    {d : A} (hd : IsUnit (Ideal.Quotient.mk I d)) {r : ℕ} (hr : r ≠ 0) :
    IsUnit (Ideal.Quotient.mk (K ^ r) (algebraMap A P d)) := by
  have h : I ^ r ≤ (K ^ r).comap (algebraMap A P) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hK r
  exact ((Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I hr).mpr hd).map
    (Ideal.quotientMap _ _ h)

section Jet

variable {P L T : Type*} [CommRing P] [CommRing L] [CommRing T]
  [Algebra A P] [Algebra P L] [Algebra A L] [IsScalarTower A P L]
  (F : Subalgebra P L) (K : Ideal P) (ψ : ℕ → P → P) (d : ℕ → A)

/-- Paper: Complete Equation (II.1.3.3.1), p. 145. Restrict evaluation τ of the
common localization to the specified subalgebra of actual fractions. -/
@[expose] def jetOrder (F : Subalgebra P L) (τ : L →+* T) : Ideal F :=
  RingHom.ker (τ.comp F.val.toRingHom)

/-- The order ideal contracts exactly, without taking a quotient. -/
theorem jetOrder_comap (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) (τ : L →+* T) :
    (jetOrder (fractions F K ψ d hu) τ).comap (inclusion F K ψ d hu) = jetOrder F τ :=
  Ideal.ext fun _ => Iff.rfl

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. The mixed denominators contribute
nothing to the image in the rational jet. It suffices that τ kills Kʳ on P. -/
theorem jet_range_eq (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (τ : L →+* T)
    (r : ℕ) (hK : I.map (algebraMap A P) ≤ K)
    (hτ : K ^ r ≤ RingHom.ker (τ.comp (algebraMap P L))) :
    (τ.comp F.val.toRingHom).range =
      (τ.comp (fractions F K ψ d hu).val.toRingHom).range := by
  let H := fractions F K ψ d hu
  have hr : (I ^ r).map (algebraMap A H) ≤ RingHom.ker (τ.comp H.val.toRingHom) := by
    rw [IsScalarTower.algebraMap_eq A P H, ← Ideal.map_map, Ideal.map_pow,
      Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    exact (Ideal.pow_right_mono hK r).trans hτ
  exact (clears F K ψ d hu hd).range_eq _ r hr

/-- Paper: Complete Equation (II.1.5.3.2), p. 153. With the full printed weight
on both sides, extension gives exactly the two-parameter ideal on F⁺. -/
theorem map_full_precision (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (τ : L →+* T) (s r : ℕ) :
    (precision I s (weight d r) (jetOrder F τ)).map (inclusion F K ψ d hu) =
      precision I s (weight d r) (jetOrder (fractions F K ψ d hu) τ) := by
  have h := (clears F K ψ d hu hd).map_precision s (jetOrder (fractions F K ψ d hu) τ)
    (weight d r) 1 (isUnit_one.map _)
  rwa [jetOrder_comap, mul_one] at h

/-- One can also start with only the prime-power part of the weight on F.
The equality here retains the base precision term Iˢ. -/
theorem map_prime_precision (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (τ : L →+* T) (s r : ℕ) :
    (precision I s (primeWeight d r) (jetOrder F τ)).map (inclusion F K ψ d hu) =
      precision I s (weight d r) (jetOrder (fractions F K ψ d hu) τ) := by
  have h := (clears F K ψ d hu hd).map_precision s (jetOrder (fractions F K ψ d hu) τ)
    (primeWeight d r) (mixedWeight d r) (mixedWeight_unit hd r)
  rwa [jetOrder_comap, ← weight_eq] at h

/-- Paper: Complete Equation (II.1.5.3.2), p. 153. Inclusion identifies the terms
F/(IˢF + bᵣMᵣ) and F⁺/(IˢF⁺ + bᵣMᵣ⁺) for all independent s and r. -/
def coefficientEquiv (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (τ : L →+* T) (s r : ℕ) :
    (F ⧸ precision I s (weight d r) (jetOrder F τ)) ≃ₐ[A]
      (fractions F K ψ d hu ⧸
        precision I s (weight d r) (jetOrder (fractions F K ψ d hu) τ)) :=
  (clears F K ψ d hu hd).quotientEquiv (inclusion_injective F K ψ d hu)
    s le_sup_left (map_full_precision F K ψ d hu hd τ s r)

/-- Evaluation of the two-parameter comparison on a representative. -/
theorem coefficientEquiv_mk (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (τ : L →+* T) (s r : ℕ) (x : F) :
    coefficientEquiv F K ψ d hu hd τ s r (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (inclusion F K ψ d hu x) :=
  (clears F K ψ d hu hd).quotientEquiv_mk (inclusion_injective F K ψ d hu)
    s le_sup_left (map_full_precision F K ψ d hu hd τ s r) x

end Jet

section Naturality

variable {P L T P' L' T' : Type*}
  [CommRing P] [CommRing L] [CommRing T] [CommRing P'] [CommRing L'] [CommRing T']
  [Algebra A P] [Algebra P L] [Algebra A L] [IsScalarTower A P L]
  [Algebra A P'] [Algebra P' L'] [Algebra A L'] [IsScalarTower A P' L']
  {F : Subalgebra P L} {F' : Subalgebra P' L'} {K : Ideal P} {K' : Ideal P'}
  {ψ : ℕ → P → P} {ψ' : ℕ → P' → P'} {d : ℕ → A} {s t r k : ℕ}

/-- A substitution on localizations restricts to the finite quotients as
soon as it preserves the subalgebras and takes vanishing jets to vanishing
jets. Both precision indices are allowed to decrease independently. -/
theorem precision_le_comap (I : Ideal A) (d : ℕ → A)
    (σ : L →ₐ[A] L') (hF : Set.MapsTo σ (F : Set L) (F' : Set L'))
    (τ : L →+* T) (τ' : L' →+* T') (hτ : ∀ z, τ z = 0 → τ' (σ z) = 0)
    (hs : t ≤ s) (hr : k ≤ r) :
    precision I s (weight d r) (jetOrder F τ) ≤
      (precision I t (weight d k) (jetOrder F' τ')).comap (restrict σ hF) := by
  rw [precision, precision, ← Ideal.map_le_iff_le_comap, Ideal.map_sup, Ideal.map_mul,
    Ideal.map_span, Set.image_singleton, AlgHom.commutes]
  refine sup_le_sup (Ideal.map_le_iff_le_comap.mpr (pow_le_comap I _ hs)) (Ideal.mul_mono
    (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ (weight_dvd d hr))) ?_)
  exact Ideal.map_le_iff_le_comap.mpr fun z hz => hτ z hz

/-- Paper: Complete Definition II.1.4.1.1, p. 146 and Theorem II.1.5.3.2, p. 154.
Naturality of the full-weight comparisons for substitutions and truncations
before any completeness assumption. The second preservation hypothesis is
provided by `mapsTo_fractions` for Adams-compatible maps of presentations. -/
theorem coefficientEquiv_natural (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n)))
    (hu' : ∀ n, IsMixed n → IsUnit (algebraMap A L' (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n)))
    (σ : L →ₐ[A] L') (hF : Set.MapsTo σ (F : Set L) (F' : Set L'))
    (hH : Set.MapsTo σ (fractions F K ψ d hu : Set L) (fractions F' K' ψ' d hu' : Set L'))
    (τ : L →+* T) (τ' : L' →+* T') (hτ : ∀ z, τ z = 0 → τ' (σ z) = 0)
    (hs : t ≤ s) (hr : k ≤ r) (z : F ⧸ precision I s (weight d r) (jetOrder F τ)) :
    Ideal.quotientMapₐ _ (restrict σ hH) (precision_le_comap I d σ hH τ τ' hτ hs hr)
        (coefficientEquiv F K ψ d hu hd τ s r z) =
      coefficientEquiv F' K' ψ' d hu' hd τ' t k
        (Ideal.quotientMapₐ _ (restrict σ hF) (precision_le_comap I d σ hF τ τ' hτ hs hr) z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [coefficientEquiv_mk, Ideal.quotient_map_mkₐ, Ideal.quotient_map_mkₐ,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, coefficientEquiv_mk]
  rfl

end Naturality
end Masullo.ADIV.MixedOrders
