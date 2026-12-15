module

public import Masullo.PartII.Chapter1.Adams.DiagonalFibre.Uncompleted.Naturality
public import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# The scalar factorial and the uncompleted weighted order ideals

Complete, Example II.1.2.2.2, p. 141 and Definition II.1.4.1.1, p. 146.
On the I-adically complete base of ADIV v1, Definition 2.1.1(i)–(ii), we use
the prime-power generators of ADIV v1 and choose 1 at all mixed orders.
This realizes the product over *all* orders in (II.1.4.1.1). We work with
the prime-power fraction algebra F of Complete, Definition II.1.3.1.1.
-/

public section
noncomputable section

namespace Masullo.ADIV

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}

namespace Normalization

variable (N : Normalization G)

/-- Paper: Complete Example II.1.2.2.2, p. 141. The generator at every order n > 1,
extended by 1 at indices 0 and 1 which never enter the product. -/
@[expose] def allOrderDenom (n : ℕ) : A :=
  if h : IsPrimePow n then
    let i := Nat.Primes.prodNatEquiv.symm ⟨n, h⟩
    N.denom i.1 i.2
  else 1

/-- Paper: Complete Example II.1.2.2.2, p. 141. At prime powers the generator is the
iterated Frobenius image of the original generator. -/
theorem allOrderDenom_primePower (p : Nat.Primes) (j : ℕ) :
    N.allOrderDenom (p.val ^ (j + 1)) = N.denom p j := by
  have h := p.property.isPrimePow.pow (Nat.succ_ne_zero j)
  have he : Nat.Primes.prodNatEquiv.symm ⟨p.val ^ (j + 1), h⟩ = (p, j) :=
    Nat.Primes.prodNatEquiv.symm_apply_apply (p, j)
  simp only [allOrderDenom, dite_eq_left h, he]

/-- Paper: Complete Example II.1.2.2.2, p. 141. The selected generators are regular,
including the unit generators. -/
theorem allOrderDenom_regular (n : ℕ) : IsLeftRegular (N.allOrderDenom n) := by
  rw [allOrderDenom]
  split
  · exact N.denom_regular _ _
  · exact isRegular_one.left

/-- Paper: Complete Definition II.1.2.1.2, p. 140. These generators satisfy precisely
the scalar normalization dₙ mod I = Φₙ(1) of (II.1.2.1.5). -/
theorem allOrderDenom_residue (n : ℕ) (hn : 1 < n) :
    Ideal.Quotient.mk G.I (N.allOrderDenom n) =
      Polynomial.eval 1 (Polynomial.cyclotomic n (A ⧸ G.I)) := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    let q : Nat.Primes := ⟨p, hp⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [N.allOrderDenom_primePower q k, Polynomial.eval_one_cyclotomic_prime_pow]
    have hd : N.denom q k - (p : A) ∈ G.I := by
      rw [denom]
      clear h hn hj
      induction k with
      | zero => exact Ideal.Quotient.eq.mp ((N.residue q).trans (map_natCast _ _).symm)
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← map_natCast (G.phi q), ← map_sub]
        exact Ideal.map_le_iff_le_comap.mp (N.adams_I p hp.ne_zero) ih
    exact (Ideal.Quotient.eq.mpr hd).trans (map_natCast _ _)
  · rw [allOrderDenom, dite_eq_right h, map_one,
      Polynomial.eval_one_cyclotomic_of_not_isPrimePow hn.ne' h]

/-- Paper: Complete Example II.1.2.2.2, p. 141. With the complete base convention, Jₙ
is the sum of Adams images called Cₙ in Complete. At mixed orders both are A. -/
theorem span_allOrderDenom (n : ℕ) (hn : 1 < n) :
    Ideal.span {N.allOrderDenom n} = orderIdeal G n hn := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff n).mp h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [N.allOrderDenom_primePower ⟨p, hp⟩ k, N.orderIdeal_primePower ⟨p, hp⟩ k]
  · obtain ⟨p, hp, q, hq, hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp h
    obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
    rw [allOrderDenom, dite_eq_right h, Ideal.span_singleton_one]
    exact (N.orderIdeal_mixed ⟨n, by omega⟩ ⟨p, pp⟩ ⟨q, pq⟩
      (fun e => hpq (congrArg Subtype.val e)) dp dq).symm

section

private theorem factorial_index_iff (r : ℕ) (i : Nat.Primes × ℕ) :
    i ∈ factorialIndices r ↔ i.1.val ^ (i.2 + 1) ≤ r := by
  let S : Finset Nat.Primes := Finset.subtype Nat.Prime (Finset.range (r + 1))
  have hs : i.1 ∈ S ↔ i.1.val < r + 1 :=
    (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (r + 1))
      (a := (⟨i.1.val, i.1.property⟩ : Subtype Nat.Prime))).trans Finset.mem_range
  have he : factorialIndices r = (S ×ˢ Finset.range r).filter
      (fun j : Nat.Primes × ℕ => j.1.val ^ (j.2 + 1) ≤ r) := rfl
  rw [he, Finset.mem_filter, Finset.mem_product, hs, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · exact Nat.lt_succ_of_le ((Nat.le_self_pow (Nat.succ_ne_zero i.2) _).trans h)
  · have hlt : i.2 + 1 < 2 ^ (i.2 + 1) := Nat.lt_two_pow_self
    exact (Nat.lt_succ_self _).trans (hlt.trans_le
      ((Nat.pow_le_pow_left i.1.property.two_le _).trans h))

end

/-- Paper: Complete Definition II.1.4.1.1, p. 146. For the indicated generators, the
all-order scalar bᵣ itself equals the ADIV v1 generator of Definition 2.2.1. -/
theorem factorialGenerator_eq_prod_allOrders (r : ℕ) :
    N.factorialGenerator r =
      ∏ n ∈ Finset.Icc 2 r, N.allOrderDenom n ^ (r / n) := by
  let s := (Finset.Icc 2 r).filter IsPrimePow
  trans ∏ n ∈ s, N.allOrderDenom n ^ (r / n)
  · rw [factorialGenerator]
    refine Finset.prod_bij (fun i _ => (Nat.Primes.prodNatEquiv i).val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨(Nat.Primes.prodNatEquiv i).property.one_lt, (factorial_index_iff r i).mp hi⟩,
        (Nat.Primes.prodNatEquiv i).property⟩
    · exact fun _ _ _ _ he => Nat.Primes.prodNatEquiv.injective (Subtype.ext he)
    · intro n hn
      obtain ⟨hnr, hp⟩ := Finset.mem_filter.mp hn
      obtain ⟨i, hi⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n, hp⟩
      have he : (Nat.Primes.prodNatEquiv i).val = n := congrArg Subtype.val hi
      exact ⟨i, (factorial_index_iff r i).mpr (he.le.trans (Finset.mem_Icc.mp hnr).2), he⟩
    · rintro ⟨p, j⟩ _
      rw [Nat.Primes.coe_prodNatEquiv_apply, allOrderDenom_primePower]
  · refine Finset.prod_subset (Finset.filter_subset _ _) fun n hn hs => ?_
    have h : ¬ IsPrimePow n := fun hp => hs (Finset.mem_filter.mpr ⟨hn, hp⟩)
    rw [allOrderDenom, dite_eq_right h, one_pow]

/-- Paper: Complete Definition II.1.4.1.1, p. 146. For any generators dₙ of these Jₙ,
the full product generates the existing orientation-independent factorial ideal. -/
theorem factorialIdeal_eq_span_allOrders (N : Normalization G) (d : ℕ → A)
    (hd : ∀ n (hn : 1 < n), Ideal.span {d n} = orderIdeal G n hn) (r : ℕ) :
    factorialIdeal G r = Ideal.span {∏ n ∈ Finset.Icc 2 r, d n ^ (r / n)} := by
  rw [factorialIdeal_eq_span N, N.factorialGenerator_eq_prod_allOrders,
    ← Ideal.prod_span_singleton, ← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl fun n hn => ?_
  have hn' : 1 < n := (Finset.mem_Icc.mp hn).1
  rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, hd n hn', N.span_allOrderDenom n hn']

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Increasing r by one introduces
exactly the factors at the nontrivial divisors of r+1. -/
theorem factorialGenerator_succ_allOrders (r : ℕ) :
    N.factorialGenerator (r + 1) =
      N.factorialGenerator r * ∏ n ∈ (r + 1).divisors.erase 1, N.allOrderDenom n := by
  have hdiv : (r + 1).divisors.erase 1 =
      (Finset.Icc 2 (r + 1)).filter (fun n => n ∣ r + 1) := by
    ext n
    rw [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hd, _⟩
      have := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos r)
      exact ⟨⟨by omega, Nat.le_of_dvd (Nat.succ_pos r) hd⟩, hd⟩
    · rintro ⟨⟨hn, _⟩, hd⟩
      exact ⟨by omega, hd, Nat.succ_ne_zero r⟩
  have he : N.factorialGenerator r =
      ∏ n ∈ Finset.Icc 2 (r + 1), N.allOrderDenom n ^ (r / n) := by
    rw [N.factorialGenerator_eq_prod_allOrders]
    refine Finset.prod_subset (Finset.Icc_subset_Icc le_rfl (Nat.le_succ r)) fun n hn hn' => ?_
    have hlt : r < n := lt_of_not_ge fun h =>
      hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, h⟩)
    rw [Nat.div_eq_of_lt hlt, pow_zero]
  rw [he, N.factorialGenerator_eq_prod_allOrders, hdiv, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Nat.succ_div, pow_add]
  split <;> simp only [pow_one, pow_zero]

/-- Paper: Complete Lemma II.1.4.1.2, p. 147. The scalar bᵣ reduces to r! itself.
Evaluating the cyclotomic product over divisors at 1 computes each successive factor. -/
theorem factorialGenerator_residue (r : ℕ) :
    Ideal.Quotient.mk G.I (N.factorialGenerator r) = (r.factorial : A ⧸ G.I) := by
  induction r with
  | zero =>
    rw [N.factorialGenerator_eq_prod_allOrders, Finset.Icc_eq_empty_of_lt (by decide : 0 < 2),
      Finset.prod_empty, map_one, Nat.factorial_zero, Nat.cast_one]
  | succ r ih =>
    rw [N.factorialGenerator_succ_allOrders, map_mul, ih, map_prod, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]
    congr 1
    have hp := congrArg (Polynomial.eval (1 : A ⧸ G.I))
      (Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos r) (A ⧸ G.I))
    simp only [Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hp
    refine Eq.trans (Finset.prod_congr rfl fun n hn => N.allOrderDenom_residue n ?_) hp
    obtain ⟨hne, hdiv⟩ := Finset.mem_erase.mp hn
    exact lt_of_le_of_ne (Nat.pos_of_mem_divisors hdiv) (Ne.symm hne)

end Normalization

namespace DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline

variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section AtChart

variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)

local notation "P" => MvPolynomial (Fin (a + 1) × C.V) A
local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "E" => C.envelope a N
local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope C a))

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The weighted kernel Gᵣ of evaluation
of actual fractions in the rational jet of order r. -/
@[expose] def fractionWeightedIdeal (r : ℕ+) : Ideal F :=
  (factorialIdeal G r.val).map (algebraMap A F) * C.fractionOrderIdeal a N r

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The formula bᵣ Mᵣ with the product
over all n from 2 to r, using the generators of Example II.1.2.2.2. -/
theorem fractionWeightedIdeal_allOrders (r : ℕ+) :
    C.fractionWeightedIdeal a N r =
      Ideal.span {algebraMap A F (∏ n ∈ Finset.Icc 2 r.val, N.allOrderDenom n ^ (r.val / n))} *
        C.fractionOrderIdeal a N r := by
  rw [fractionWeightedIdeal, factorialIdeal_eq_span N, N.factorialGenerator_eq_prod_allOrders,
    Ideal.map_span, Set.image_singleton]

/-- The completion map respects the base algebra structures on F and E. -/
theorem fractionCompletion_base :
    (C.fractionCompletion a N).comp (algebraMap A F) = algebraMap A E := by
  rw [IsScalarTower.algebraMap_eq A P F, ← RingHom.comp_assoc, C.fractionCompletion_comp]
  rfl

/-- Applying completion sends the uncompleted Gᵣ into ADIV v1's Gᵣ. -/
theorem fractionWeightedIdeal_map_completion (r : ℕ+) :
    (C.fractionWeightedIdeal a N r).map (C.fractionCompletion a N) ≤ C.weightedIdeal a N r := by
  rw [fractionWeightedIdeal, Ideal.map_mul, Ideal.map_map, C.fractionCompletion_base,
    weightedIdeal, C.fractionOrderIdeal_eq_comap]
  exact Ideal.mul_mono le_rfl Ideal.map_comap_le

/-- The two weighted ideals have the same image in the ordinary PD envelope.
Simultaneous approximation for the jet and the reduction suffices for Mᵣ. -/
theorem fractionWeightedIdeal_map_reduction [Smooth f] (r : ℕ+) :
    (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) =
      (C.weightedIdeal a N r).map (C.reduction a N) := by
  rw [fractionWeightedIdeal, weightedIdeal, Ideal.map_mul, Ideal.map_mul,
    C.fractionOrderIdeal_map_reduction, fractionReduction, ← Ideal.map_map,
    Ideal.map_map (algebraMap A F), C.fractionCompletion_base]

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. In the PD envelope the scalar weight
on the image of Mᵣ is exactly r!, without a crystallinity assumption. -/
theorem fractionWeightedIdeal_reduction_eq [Smooth f] (r : ℕ+) :
    (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) =
      Ideal.span {(r.val.factorial : D)} *
        (C.fractionOrderIdeal a N r).map (C.fractionReduction a N) := by
  have he : C.fractionReduction a N (algebraMap A F (N.factorialGenerator r.val)) =
      (r.val.factorial : D) := by
    let i : A ⧸ G.I →+* D := (C.pdEnvelope a).structureMap.toRingHom
    exact (RingHom.congr_fun (C.fractionReduction_base a N) _).trans
      ((congrArg i (N.factorialGenerator_residue r.val)).trans (map_natCast i _))
  rw [fractionWeightedIdeal, Ideal.map_mul, factorialIdeal_eq_span N, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton, he]

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The upper bound follows from the
unweighted inclusion (II.1.3.3.2) for F and reduction of the scalar factorial. -/
theorem fractionWeightedIdeal_upper [Smooth f] (r : ℕ+) :
    (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) ≤
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level r.val := by
  rw [C.fractionWeightedIdeal_reduction_eq]
  apply Ideal.span_singleton_mul_le_iff.mpr
  intro z hz
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨z, C.fractionReduction_upper a N r hz, rfl⟩

end AtChart

section Substitution

variable (N : Normalization G) {C D : DiagonalChart f} {a b : SimplexCategory}

/-- Paper: Complete Definition II.1.4.1.1, p. 146. The substitutions of ADIV v1,
Definition 3.1.3, preserve Gᵣ, also when the order decreases. -/
theorem fractionWeightedIdeal_map (g : C.Refines D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    (C.fractionWeightedIdeal a.len N r).map (fractionMap N g θ).toRingHom ≤
      D.fractionWeightedIdeal b.len N s := by
  rw [fractionWeightedIdeal, fractionWeightedIdeal, Ideal.map_mul, Ideal.map_map,
    AlgHom.toRingHom_eq_coe, (fractionMap N g θ).comp_algebraMap]
  exact Ideal.mul_mono (Ideal.map_mono (factorialIdeal_antitone N h))
    (fractionOrderIdeal_map N g θ h)

/-- The weighted ideals of F form a decreasing filtration. -/
theorem fractionWeightedIdeal_antitone (C : DiagonalChart f) (a : ℕ) (N : Normalization G) :
    Antitone (C.fractionWeightedIdeal a N) := by
  intro s r h
  have he := fractionWeightedIdeal_map N (refines_refl C) (𝟙 (SimplexCategory.mk a)) h
  rw [fractionMap_id] at he
  exact Ideal.map_le_iff_le_comap.mp he

/-- The reduced weighted ideals also respect refinement, position maps and
decrease of order under the ordinary PD substitution. -/
theorem fractionWeightedIdeal_reduction_map [Smooth f]
    (g : C.Refines D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    ((C.fractionWeightedIdeal a.len N r).map (C.fractionReduction a.len N)).map
      (pdMap_exists g θ).exists.choose ≤
        (D.fractionWeightedIdeal b.len N s).map (D.fractionReduction b.len N) := by
  rw [Ideal.map_map, fractionReduction_natural N g θ, ← Ideal.map_map]
  exact Ideal.map_mono (fractionWeightedIdeal_map N g θ h)

end Substitution
end DiagonalChart
end Masullo.ADIV
