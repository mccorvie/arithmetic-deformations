module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Clearing
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Mixed Adams fractions in a common localization

Complete (2026-12-13), Definition II.1.3.1.1, p. 142, `2:eq:adams-all`.
Here P is an A-algebra and L the ambient P-algebra, typically S⁻¹P.
We use only the fact that each mixed denominator is invertible in L.
No cancellation of an element of P in L is required, so in particular
the results apply when S consists of regular denominators.
-/

public section
noncomputable section
namespace Masullo.ADIV.MixedOrders

/-- Mixed orders are the nontrivial orders other than prime powers. -/
@[expose] def IsMixed (n : ℕ) : Prop := 1 < n ∧ ¬ IsPrimePow n

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The index condition in (II.1.3.1.3). -/
theorem isMixed_iff (n : ℕ) :
    IsMixed n ↔ 1 < n ∧ ∃ p q : Nat.Primes, p ≠ q ∧ p.val ∣ n ∧ q.val ∣ n := by
  refine and_congr_right fun hn => ?_
  rw [Nat.not_isPrimePow_iff_nontrivial_of_two_le hn]
  constructor
  · rintro ⟨p, hp, q, hq, hne⟩
    obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨⟨p, pp⟩, ⟨q, pq⟩, fun e => hne (congrArg Subtype.val e), dp, dq⟩
  · rintro ⟨p, q, hne, hp, hq⟩
    have hn' := (Nat.zero_lt_of_lt hn).ne'
    exact ⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property, hp, hn'⟩, q.val,
      Nat.mem_primeFactors.mpr ⟨q.property, hq, hn'⟩, fun h => hne (Subtype.ext h)⟩

variable {A P L : Type*} [CommRing A] [CommRing P] [CommRing L]
  [Algebra A P] [Algebra P L] [Algebra A L] [IsScalarTower A P L]

/-- A denominator generating an ideal comaximal with I is invertible modulo I.
For a mixed sum Cₙ this applies when Cₙ is contained in (d). -/
theorem unit_of_sup {I J : Ideal A} {d : A} (hJ : J ⊔ I = ⊤)
    (hd : J ≤ Ideal.span {d}) : IsUnit (Ideal.Quotient.mk I d) := by
  have h : Ideal.span {d} ⊔ I = ⊤ := top_unique (hJ.ge.trans (sup_le_sup_right hd I))
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Ideal.Quotient.mk I a, ?_⟩
  have he := congrArg (Ideal.Quotient.mk I) hab
  rwa [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero, map_one,
    mul_comm] at he

section Generators

private theorem scalar_mem (F : Subalgebra P L) (a : A) : algebraMap A L a ∈ F := by
  rw [IsScalarTower.algebraMap_apply A P L]
  exact F.algebraMap_mem _

/-- Checking clearing only on the extra algebra generators suffices, with
no finite generation assumption on either algebra or the set of generators. -/
theorem clears_of_generators (I : Ideal A) {F H : Subalgebra P L} (h : F ≤ H)
    (E : Set L) (hg : H ≤ Algebra.adjoin P ((F : Set L) ∪ E))
    (hd : ∀ z ∈ E, ∃ d : A, IsUnit (Ideal.Quotient.mk I d) ∧ algebraMap A L d * z ∈ F) :
    Clears I ((Subalgebra.inclusion h).restrictScalars A) := by
  have aux (z : L) (hz : z ∈ Algebra.adjoin P ((F : Set L) ∪ E)) :
      ∃ d : A, IsUnit (Ideal.Quotient.mk I d) ∧ algebraMap A L d * z ∈ F := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨1, isUnit_one.map _, by rwa [map_one, one_mul]⟩
      · exact hd x hx
    | algebraMap x => exact ⟨1, isUnit_one.map _, by rw [map_one, one_mul]; exact F.algebraMap_mem x⟩
    | add x y _ _ hx hy =>
      obtain ⟨d, hd', hx⟩ := hx
      obtain ⟨e, he, hy⟩ := hy
      refine ⟨d * e, by rw [map_mul]; exact hd'.mul he, ?_⟩
      rw [map_mul, mul_add, mul_assoc, mul_left_comm (algebraMap A L d) _ x, mul_assoc]
      exact F.add_mem (F.mul_mem (scalar_mem F e) hx) (F.mul_mem (scalar_mem F d) hy)
    | mul x y _ _ hx hy =>
      obtain ⟨d, hd', hx⟩ := hx
      obtain ⟨e, he, hy⟩ := hy
      refine ⟨d * e, by rw [map_mul]; exact hd'.mul he, ?_⟩
      rw [map_mul, mul_mul_mul_comm]
      exact F.mul_mem hx hy
  intro z
  obtain ⟨d, hu, hz⟩ := aux z (hg z.property)
  exact ⟨d, hu, ⟨_, hz⟩, Subtype.ext rfl⟩

end Generators

/-- In the localization of Definition II.1.3.1.1 the dₙ are units because
their images in P belong to the chosen multiplicative set. -/
theorem localization_units (S : Submonoid P) [IsLocalization S L] (d : ℕ → A)
    (hd : ∀ n, IsMixed n → algebraMap A P (d n) ∈ S) (n : ℕ) (hn : IsMixed n) :
    IsUnit (algebraMap A L (d n)) := by
  rw [IsScalarTower.algebraMap_apply A P L]
  exact IsLocalization.map_units L (⟨_, hd n hn⟩ : S)

variable (F : Subalgebra P L) (K : Ideal P) (ψ : ℕ → P → P) (d : ℕ → A)

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The explicit extra fractions ψⁿ(x)/dₙ
in L, taking every equation x in K. -/
@[expose] def generators (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) : Set L :=
  {z | ∃ (n : ℕ) (hn : IsMixed n) (x : P), x ∈ K ∧
    z = ↑(hu n hn).unit⁻¹ * algebraMap P L (ψ n x)}

/-- Paper: Complete Definition II.1.3.1.1, p. 142. The P-subalgebra F⁺ obtained
by adjoining all mixed fractions to the given F in the common localization. -/
@[expose] def fractions (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) :
    Subalgebra P L :=
  Algebra.adjoin P ((F : Set L) ∪ generators K ψ d hu)

/-- The inclusion F ⊆ F⁺. -/
theorem le_fractions (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) :
    F ≤ fractions F K ψ d hu :=
  fun _ hz => Algebra.subset_adjoin (Or.inl hz)

/-- The inclusion F → F⁺ as an A-algebra map. -/
@[expose] def inclusion (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) :
    F →ₐ[A] fractions F K ψ d hu :=
  (Subalgebra.inclusion (le_fractions F K ψ d hu)).restrictScalars A

/-- Both algebras live inside L. -/
theorem inclusion_injective (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) :
    Function.Injective (inclusion F K ψ d hu) :=
  Subalgebra.inclusion_injective (le_fractions F K ψ d hu)

/-- Paper: Complete Lemma II.1.3.2.3, p. 145. Each new fraction is cleared by its
own denominator. The only condition at I is invertibility modulo I. -/
theorem clears (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) :
    Clears I (inclusion F K ψ d hu) := by
  apply clears_of_generators I (le_fractions F K ψ d hu) (generators K ψ d hu) le_rfl
  rintro _ ⟨n, hn, x, _, rfl⟩
  refine ⟨d n, hd n hn, ?_⟩
  rw [← mul_assoc, (hu n hn).mul_val_inv, one_mul]
  exact F.algebraMap_mem _

/-- Paper: Complete Lemma II.1.3.2.3, p. 145. The mixed and prime-power Adams algebras
agree at each base precision, including for noncomplete A. -/
def modPowEquiv (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (s : ℕ) :
    (F ⧸ (I ^ s).map (algebraMap A F)) ≃ₐ[A]
      (fractions F K ψ d hu ⧸ (I ^ s).map (algebraMap A (fractions F K ψ d hu))) :=
  (clears F K ψ d hu hd).modPowEquiv (inclusion_injective F K ψ d hu) s

/-- On the prime-power algebra the comparison is the original inclusion. -/
theorem modPowEquiv_mk (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n))) (s : ℕ) (x : F) :
    modPowEquiv F K ψ d hu hd s (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (inclusion F K ψ d hu x) :=
  (clears F K ψ d hu hd).modPowEquiv_mk (inclusion_injective F K ψ d hu) s x

/-- If the extra denominators are already units of A then F⁺ equals F
before any reduction, even when their chosen generators differ from 1. -/
theorem fractions_eq_of_units (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n)))
    (hd : ∀ n, IsMixed n → IsUnit (d n)) : fractions F K ψ d hu = F := by
  refine le_antisymm (Algebra.adjoin_le ?_) (le_fractions F K ψ d hu)
  rintro _ (hz | ⟨n, hn, x, _, rfl⟩)
  · exact hz
  · have he : (↑(hu n hn).unit⁻¹ : L) = algebraMap A L ↑(hd n hn).unit⁻¹ := by
      apply (hu n hn).isRegular.left
      dsimp only
      rw [(hu n hn).mul_val_inv, ← map_mul, (hd n hn).mul_val_inv, map_one]
    rw [he]
    exact F.mul_mem (scalar_mem F _) (F.algebraMap_mem _)

section Substitutions

variable {P' L' : Type*} [CommRing P'] [CommRing L'] [Algebra A P'] [Algebra P' L']
  [Algebra A L'] [IsScalarTower A P' L']
  {F : Subalgebra P L} {F' : Subalgebra P' L'} {K : Ideal P} {K' : Ideal P'}
  {ψ : ℕ → P → P} {ψ' : ℕ → P' → P'} {d : ℕ → A}

/-- Restriction of a map of common localizations to a pair of fraction algebras. -/
@[expose] def restrict (σ : L →ₐ[A] L') (h : Set.MapsTo σ (F : Set L) (F' : Set L')) :
    F →ₐ[A] F' where
  toFun x := ⟨σ x.val, h x.property⟩
  map_zero' := Subtype.ext (map_zero σ)
  map_one' := Subtype.ext (map_one σ)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  commutes' x := Subtype.ext (σ.commutes x)

/-- Paper: Complete Lemma II.1.3.3.1, p. 146. An Adams substitution preserving K
and F restricts to the all-order algebra, using the same base denominators. -/
theorem mapsTo_fractions (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n)))
    (hu' : ∀ n, IsMixed n → IsUnit (algebraMap A L' (d n)))
    (σ : L →ₐ[A] L') (φ : P →ₐ[A] P')
    (hσ : ∀ x, σ (algebraMap P L x) = algebraMap P' L' (φ x))
    (hF : Set.MapsTo σ (F : Set L) (F' : Set L')) (hK : K ≤ K'.comap φ)
    (hψ : ∀ n, IsMixed n → ∀ x, φ (ψ n x) = ψ' n (φ x)) :
    Set.MapsTo σ (fractions F K ψ d hu : Set L) (fractions F' K' ψ' d hu' : Set L') := by
  intro z hz
  change z ∈ Algebra.adjoin P ((F : Set L) ∪ generators K ψ d hu) at hz
  change σ z ∈ fractions F' K' ψ' d hu'
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | ⟨n, hn, x, hx, rfl⟩
    · exact le_fractions F' K' ψ' d hu' (hF hz)
    · refine Algebra.subset_adjoin (Or.inr ⟨n, hn, φ x, hK hx, ?_⟩)
      rw [map_mul, hσ, hψ n hn]
      congr 1
      apply (hu' n hn).isRegular.left
      dsimp only
      rw [(hu' n hn).mul_val_inv, ← σ.commutes (d n), ← map_mul,
        (hu n hn).mul_val_inv, map_one]
  | algebraMap x => rw [hσ]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- Naturality on the actual fraction subalgebras for a map of ambient
localizations preserving them, including changes of base precision. -/
theorem modPowEquiv_natural (hu : ∀ n, IsMixed n → IsUnit (algebraMap A L (d n)))
    (hu' : ∀ n, IsMixed n → IsUnit (algebraMap A L' (d n))) {I : Ideal A}
    (hd : ∀ n, IsMixed n → IsUnit (Ideal.Quotient.mk I (d n)))
    (σ : L →ₐ[A] L') (hF : Set.MapsTo σ (F : Set L) (F' : Set L'))
    (hH : Set.MapsTo σ (fractions F K ψ d hu : Set L) (fractions F' K' ψ' d hu' : Set L'))
    {s t : ℕ} (ht : t ≤ s) (z : F ⧸ (I ^ s).map (algebraMap A F)) :
    Ideal.quotientMapₐ _ (restrict σ hH) (pow_le_comap I _ ht) (modPowEquiv F K ψ d hu hd s z) =
      modPowEquiv F' K' ψ' d hu' hd t
        (Ideal.quotientMapₐ _ (restrict σ hF) (pow_le_comap I _ ht) z) :=
  (clears F K ψ d hu hd).modPowEquiv_natural (inclusion_injective F K ψ d hu)
    (clears F' K' ψ' d hu' hd) (inclusion_injective F' K' ψ' d hu') ht
    (restrict σ hF) (restrict σ hH) (fun _ => Subtype.ext rfl) z

end Substitutions

end Masullo.ADIV.MixedOrders
