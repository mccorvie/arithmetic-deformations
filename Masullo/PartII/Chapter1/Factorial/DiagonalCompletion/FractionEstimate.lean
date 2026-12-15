module

public import Masullo.PartII.Chapter3.Completed.FractionTruncation

/-!
# Uniform estimates on the uncompleted prime-power Adams algebra

Complete, Lemma II.1.4.3.1 and Theorem II.1.4.3.2, pp. 150–151,
lines 12487–12638. ADIV v1, Lemma 3.2.1 and Theorem 3.2.2, pp. 16–17,
use the I-adic completion E. We retain ADIV v1's normalized complete base
and smooth diagonal charts, and state the bounds on F with the reduction
of Complete, Lemma II.1.3.3.1. No comparison with F⁺ is used.
-/

public section
noncomputable section

namespace Masullo.ADIV

open AlgebraicGeometry CategoryTheory Crystalline
open scoped Pointwise TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section

private theorem no_exceptional_primes (N : Normalization G) (hI : G.I = ⊥) (r : ℕ) :
    {p : Nat.Primes | ¬ G.J p ≤ Ideal.span {(p.val : A)} ⊔ G.I ^ r} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  apply hp
  have hd : N.d p = (p.val : A) := by
    apply (RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk G.I)).mpr
      (Ideal.mk_ker.trans hI)
    rw [N.residue, map_natCast]
  rw [← N.generates p, hd]
  exact le_sup_left

end

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. When I = 0, normalization gives
Jₚ = (p) and hence I-crystallinity at every order. -/
theorem Normalization.isICrystalline_of_zeroIdeal (N : Normalization G) (hI : G.I = ⊥) :
    G.IsICrystalline := by
  intro r _
  rw [no_exceptional_primes N hI r]
  exact Set.finite_empty

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. At I = 0 the exceptional product is
empty, so the uniform jet bound has scalar (r−1)!. -/
theorem cofinalConstant_zeroIdeal (N : Normalization G) (hI : G.I = ⊥)
    (h : G.IsICrystalline) (r : ℕ+) : cofinalConstant h r = (r.val - 1).factorial := by
  have he : (h r.val r.pos).toFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    rw [Set.Finite.mem_toFinset, no_exceptional_primes N hI] at hp
    exact hp
  rw [cofinalConstant, he, Finset.prod_empty, mul_one]

/-- The explicit integer of (II.1.4.3.4) is positive also at r = 1. -/
theorem cofinalConstant_positive (h : G.IsICrystalline) (r : ℕ+) :
    0 < cofinalConstant h r :=
  Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun p _ => pow_pos p.property.pos _)

/-- Exceptional sets increase with r. Consequently the clearing integer at a
smaller jet order divides the one at any larger order. -/
theorem cofinalConstant_dvd (h : G.IsICrystalline) {r t : ℕ+} (hrt : r ≤ t) :
    cofinalConstant h r ∣ cofinalConstant h t := by
  have hsub : (h r.val r.pos).toFinset ⊆ (h t.val t.pos).toFinset := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp ⊢
    exact fun ht => hp (ht.trans (sup_le_sup_left (Ideal.pow_le_pow_right hrt) _))
  refine mul_dvd_mul (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right hrt 1)) ?_
  exact (Finset.prod_dvd_prod_of_dvd _ (fun p : Nat.Primes => p.val ^ (t.val - 1))
    (fun p _ => Nat.pow_dvd_pow p.val (Nat.sub_le_sub_right hrt 1))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. One admissible order chosen on the
base alone is s = r! cᵣ. -/
@[expose] def fractionCofinalOrder (h : G.IsICrystalline) (r : ℕ+) : ℕ+ :=
  ⟨r.val.factorial * cofinalConstant h r,
    Nat.mul_pos (Nat.factorial_pos _) (cofinalConstant_positive h r)⟩

/-- The explicit cofinal indices can be used as an increasing reindexing. -/
theorem fractionCofinalOrder_mono (h : G.IsICrystalline) :
    Monotone (fractionCofinalOrder h) := by
  intro r t hrt
  exact Nat.le_of_dvd (fractionCofinalOrder h t).pos
    (mul_dvd_mul (Nat.factorial_dvd_factorial hrt) (cofinalConstant_dvd h hrt))

/-- The single chosen order satisfies both numerical conditions of Theorem II.1.4.3.2. -/
theorem fractionCofinalOrder_spec (h : G.IsICrystalline) (r : ℕ+) :
    r ≤ fractionCofinalOrder h r ∧
      r.val.factorial * cofinalConstant h r ∣ (fractionCofinalOrder h r).val.factorial :=
  ⟨(Nat.self_le_factorial r.val).trans
      (Nat.le_mul_of_pos_right _ (cofinalConstant_positive h r)),
    Nat.dvd_factorial (fractionCofinalOrder h r).pos le_rfl⟩

namespace DiagonalChart

section AtChart

variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G)

local notation "F" => N.fractions (C.polynomialLambda a N) (C.kernel a)
local notation "D" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "γ" => DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "Jfac" => Masullo.System.level (pdSystem γ)

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. At one order, condition (II.1.4.3.3)
clears every jet of an actual fraction into the integral polynomial image. -/
@[expose] def FractionClearsJets (r c : ℕ+) : Prop :=
  ∀ x : F, (c.val : _) * C.fractionJet a N r x ∈ Set.range (C.polynomialJet a r)

/-- The clearing condition on F is equivalent to the ADIV v1 condition on E.
One can realize every completed jet by an actual fraction. -/
theorem fractionClearsJets_iff (r c : ℕ+) :
    C.FractionClearsJets a N r c ↔ C.ClearsJets a N r c := by
  constructor
  · intro h x
    obtain ⟨y, hy, _⟩ := C.exists_fraction_jet_mod a N r r.val x
    rw [← hy]
    exact h y
  · intro h y
    rw [C.fractionJet_eq]
    exact h (C.fractionCompletion a N y)

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. A bound on the jets of F at just r
implies r! c J^[r] ⊆ ρ(Gᵣ) in the ordinary PD envelope. -/
theorem fraction_estimate [Smooth f] (r c : ℕ+) (hc : C.FractionClearsJets a N r c) :
    (c.val : D) • Jfac r.val ≤
      (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) := by
  rw [C.fractionWeightedIdeal_map_reduction]
  exact C.estimate a N r c ((C.fractionClearsJets_iff a N r c).mp hc)

section

private theorem pd_factorial_le_multiple {R : Type*} [CommRing R] {J : Ideal R}
    (δ : DividedPowers J) {r c s : ℕ} (hrs : r ≤ s) (hd : r.factorial * c ∣ s.factorial) :
    (pdSystem δ).level s ≤ (c : R) • (pdSystem δ).level r := by
  obtain ⟨k, hk⟩ := hd
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have h : (c : R) • ((r.factorial : R) • y) ∈ (c : R) • (pdSystem δ).level r :=
    (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨y, δ.pdFiltration_antitone hrs hy, rfl⟩, rfl⟩
  rw [hk, Nat.cast_mul, Nat.cast_mul, smul_eq_mul, mul_comm _ (k : R),
    mul_comm (r.factorial : R), mul_assoc, mul_assoc]
  exact Ideal.mul_mem_left _ _ h

end

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. Every s ≥ r with r! c ∣ s! works for
the same uncompleted ideal Gᵣ. -/
theorem fraction_estimate_cofinal [Smooth f] (r c s : ℕ+)
    (hc : C.FractionClearsJets a N r c) (hrs : r ≤ s)
    (hd : r.val.factorial * c.val ∣ s.val.factorial) :
    Jfac s.val ≤ (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) := by
  exact (pd_factorial_le_multiple (γ) hrs hd).trans (C.fraction_estimate a N r c hc)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The integer of (II.1.4.3.4) clears
every jet of F, uniformly in the presentation. -/
theorem fraction_uniform_jet_bound [Smooth f] (h : G.IsICrystalline) (r : ℕ+) (x : F) :
    (cofinalConstant h r : _) * C.fractionJet a N r x ∈ Set.range (C.polynomialJet a r) := by
  rw [C.fractionJet_eq]
  exact C.uniform_jet_bound a N h r (C.fractionCompletion a N x)

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Both inclusions (II.1.4.3.5) for F,
with the single base-dependent integer (r−1)! ∏_{p ∈ Sᵣ} p^(r−1). -/
theorem fraction_uniform_bounds [Smooth f] (h : G.IsICrystalline) (r : ℕ+) :
    (cofinalConstant h r : D) • Jfac r.val ≤
        (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) ∧
      (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) ≤ Jfac r.val := by
  refine ⟨?_, C.fractionWeightedIdeal_upper a N r⟩
  rw [C.fractionWeightedIdeal_map_reduction]
  exact C.uniform_lower a N h r

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. At I = 0, the image of Gᵣ is the
factorial PD level itself, with no change of index and no clearing assumption. -/
theorem fraction_zeroIdeal_level [Smooth f] (hI : G.I = ⊥) (r : ℕ+) :
    (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) = Jfac r.val := by
  rw [C.fractionWeightedIdeal_map_reduction]
  exact C.zeroIdeal_level a N hI r

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. If I = 0, reduction itself identifies
the uncompleted prime-power algebra with the ordinary PD envelope. -/
theorem fractionReduction_bijective_of_zeroIdeal [Smooth f] (hI : G.I = ⊥) :
    Function.Bijective (C.fractionReduction a N) := by
  obtain ⟨hs, hk⟩ := C.fractionReduction_quotient a N
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, hs⟩
  rw [hk, hI, Ideal.map_bot]

/-- Paper: Complete Lemma II.1.4.3.1, p. 150. At I = 0 the unweighted order ideal
also identifies with the full PD filtration. Cancel r! in the rational jet. -/
theorem fraction_zeroIdeal_order [Smooth f] (hI : G.I = ⊥) (r : ℕ+) :
    (C.fractionOrderIdeal a N r).map (C.fractionReduction a N) = (γ).pdFiltration r.val := by
  have hb := C.fractionReduction_bijective_of_zeroIdeal a N hI
  refine le_antisymm (C.fractionReduction_upper a N r) ((Ideal.comap_le_iff_le_map _ hb).mp ?_)
  intro y hy
  have hw : (r.val.factorial : F) * y ∈ C.fractionWeightedIdeal a N r := by
    rw [← Ideal.comap_map_of_bijective (I := C.fractionWeightedIdeal a N r) _ hb,
      C.fraction_zeroIdeal_level a N hI,
      Ideal.mem_comap, map_mul, map_natCast]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, hy, rfl⟩
  have hm : (r.val.factorial : F) * y ∈ C.fractionOrderIdeal a N r :=
    (show C.fractionWeightedIdeal a N r ≤ C.fractionOrderIdeal a N r from Ideal.mul_le_right) hw
  rw [fractionOrderIdeal, RingHom.mem_ker, map_mul, map_natCast] at hm
  let T := ℚ ⊗[ℤ] (MvPolynomial (Fin (a + 1) × C.V) A ⧸ C.kernel a ^ r.val)
  have hu : IsUnit (r.val.factorial : T) := by
    rw [← map_natCast (algebraMap ℚ T)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).map _
  exact RingHom.mem_ker.mpr (hu.isRegular.left.mul_left_eq_zero_iff.mp hm)

end AtChart

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Every admissible s works simultaneously
for all smooth schemes over A₀, affine charts, sets of generators and degrees. -/
theorem fraction_uniform_cofinality (N : Normalization G) (h : G.IsICrystalline) (r s : ℕ+)
    (hrs : r ≤ s) (hd : r.val.factorial * cofinalConstant h r ∣ s.val.factorial) :
    ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
      (C : DiagonalChart f) (a : ℕ),
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level s.val ≤
        (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) :=
  fun {_} _ _ C a => C.fraction_estimate_cofinal a N r
    ⟨cofinalConstant h r, cofinalConstant_positive h r⟩ s
    (C.fraction_uniform_jet_bound a N h r) hrs hd

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. Explicit uniform cofinality in both
directions. The two indices are fixed before any chart data are supplied. -/
theorem fraction_uniform_order (N : Normalization G) (h : G.IsICrystalline) (r : ℕ+) :
    ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
      (C : DiagonalChart f) (a : ℕ),
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level (fractionCofinalOrder h r).val ≤
        (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) ∧
      (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) ≤
        (pdSystem (C.pdEnvelope a).object.dividedPowers).level r.val := by
  obtain ⟨hrs, hd⟩ := fractionCofinalOrder_spec h r
  exact fun {_} f _ C a =>
    ⟨fraction_uniform_cofinality N h r _ hrs hd f C a, C.fractionWeightedIdeal_upper a N r⟩

section

private theorem crystalline_of_all_factors (N : Normalization G)
    (hf : ∀ p, G.I.map (G.phi p) = G.I * G.J p) : G.IsICrystalline := by
  rcases N.principal with hI | ⟨x, hx, hI⟩
  · exact N.isICrystalline_of_zeroIdeal hI
  · exact G.isICrystalline_of_factorization x hI hx N.torsionFree
      (Set.finite_empty.subset fun p hp => False.elim (hp (hf p)))

end

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. With φₚ(I)A = I Jₚ at all primes, take
cᵣ = (2r−2)! and s = 3r−2 simultaneously for every chart. The factorization
already implies I-crystallinity on this normalized base. -/
theorem fraction_factorization_bounds (N : Normalization G)
    (hf : ∀ p, G.I.map (G.phi p) = G.I * G.J p) (r : ℕ+) :
    ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
      (C : DiagonalChart f) (a : ℕ),
      let J := pdSystem (C.pdEnvelope a).object.dividedPowers
      let H := (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N)
      ((2 * r.val - 2).factorial : (C.pdEnvelope a).object) • J.level r.val ≤ H ∧
        H ≤ J.level r.val ∧ J.level (3 * r.val - 2) ≤ H := by
  have hc := crystalline_of_all_factors N hf
  intro X f _ C a J H
  refine ⟨?_, C.fractionWeightedIdeal_upper a N r, ?_⟩
  · rw [show H = _ from C.fractionWeightedIdeal_map_reduction a N r]
    exact C.factorization_lower a N hc hf r
  · rw [show H = _ from C.fractionWeightedIdeal_map_reduction a N r]
    exact C.factorization_cofinal a N hc hf r

/-- Every later factorial level with the requisite divisibility also works
for the sharper constant under primewise factorization. -/
theorem fraction_factorization_cofinality (N : Normalization G)
    (hf : ∀ p, G.I.map (G.phi p) = G.I * G.J p) (r s : ℕ+) (hrs : r ≤ s)
    (hd : r.val.factorial * (2 * r.val - 2).factorial ∣ s.val.factorial) :
    ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
      (C : DiagonalChart f) (a : ℕ),
      (pdSystem (C.pdEnvelope a).object.dividedPowers).level s.val ≤
        (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) :=
  fun {_} f _ C a => (pd_factorial_le_multiple _ hrs hd).trans
    (fraction_factorization_bounds N hf r f C a).1

end DiagonalChart
end Masullo.ADIV
