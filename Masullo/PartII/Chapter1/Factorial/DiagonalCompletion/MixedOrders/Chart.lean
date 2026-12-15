module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Base
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Limit
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FactorialLimit
public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.FractionEstimate

/-!
# The all-order fraction model on the ADIV diagonal charts

ADIV v1, Lemma 3.1.2, p. 14 and Theorem 3.2.3, p. 17.
Complete (2026-12-13), II.1.3.3.1 and II.1.5.3.2, pp. 145–146, 154.
Here we use the complete base of ADIV. The jets are evaluated on actual
fractions in the localization, and the weights use all the chosen generators.
-/

public section
noncomputable section
namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline FactorialLimit
open scoped TensorProduct Pointwise

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section AtChart

variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G) (D : MixedDenominators G.I)

local notation "P" => MvPolynomial (Fin (a + 1) × C.V) A
local notation "Λ" => C.polynomialLambda a N
local notation "K" => C.kernel a
local notation "F" => N.fractions Λ K
local notation "H" => N.mixedFractions D Λ K
local notation "ι" => N.mixedInclusion D Λ K
local notation "T" => C.fractionFactorialSystem a N

/-- Paper: Complete Equation (II.1.3.3.1), p. 145. Evaluate F⁺ in the rational
order-r jet by restriction from the same localization as for F. -/
@[expose] def mixedFractionJet (r : ℕ+) : H →+* ℚ ⊗[ℤ] (P ⧸ K ^ r.val) :=
  (IsLocalization.lift (M := N.allDenoms P) (C.polynomialJet_denominator_isUnit a N r)).comp
    (H).val.toRingHom

/-- Restriction of the all-order jet to F is the existing rational jet. -/
theorem mixedFractionJet_comp (r : ℕ+) :
    (C.mixedFractionJet a N D r).comp (ι).toRingHom = C.fractionJet a N r := by
  exact RingHom.ext fun _ => rfl

/-- The order ideal Mᵣ⁺ of F⁺ counts both I and the diagonal equations. -/
@[expose] def mixedOrderIdeal (r : ℕ+) : Ideal H := RingHom.ker (C.mixedFractionJet a N D r)

/-- The rational jet kernels correspond under the actual inclusion. -/
theorem mixedOrderIdeal_comap (r : ℕ+) :
    (C.mixedOrderIdeal a N D r).comap ι = C.fractionOrderIdeal a N r := by
  rw [mixedOrderIdeal, ← Ideal.comap_coe, ← AlgHom.toRingHom_eq_coe, RingHom.comap_ker,
    C.mixedFractionJet_comp]
  rfl

/-- The exact image formula before reduction uses the complete base. -/
theorem mixedOrderIdeal_map (r : ℕ+) :
    (C.fractionOrderIdeal a N r).map ι = C.mixedOrderIdeal a N D r := by
  rw [← C.mixedOrderIdeal_comap a N D r]
  exact Ideal.map_comap_of_surjective _ (N.mixedInclusion_bijective D Λ K).2 _

/-- Paper: Complete Definition II.1.4.1.1, p. 146. Gᵣ⁺ = bᵣMᵣ⁺ with the chosen
mixed dₙ included to the power ⌊r/n⌋. -/
@[expose] def mixedWeightedIdeal (r : ℕ+) : Ideal H :=
  Ideal.span {algebraMap A H (MixedOrders.weight (N.mixedDenom D) r.val)} *
    C.mixedOrderIdeal a N D r

/-- On this complete base even the unreduced weighted ideals agree. -/
theorem mixedWeightedIdeal_map (r : ℕ+) :
    (C.fractionWeightedIdeal a N r).map ι = C.mixedWeightedIdeal a N D r := by
  rw [fractionWeightedIdeal, Ideal.map_mul, C.mixedOrderIdeal_map, N.mixedWeight_span D,
    Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    (ι).commutes, mixedWeightedIdeal]

/-- Paper: Complete Equation (II.1.5.3.2), p. 153. Both independent precisions on F⁺. -/
@[expose] def mixedPrecisionIdeal (s r : ℕ+) : Ideal H :=
  (G.I ^ s.val).map (algebraMap A H) ⊔ C.mixedWeightedIdeal a N D r

/-- The actual two-parameter ideal of the prime-power model maps to that of F⁺. -/
theorem mixedPrecisionIdeal_map (s r : ℕ+) :
    (C.fractionPrecisionIdeal a N s r).map ι = C.mixedPrecisionIdeal a N D s r := by
  rw [fractionPrecisionIdeal, Ideal.map_sup, C.mixedWeightedIdeal_map, ← Ideal.map_coe,
    Ideal.map_map, (ι).comp_algebraMap, mixedPrecisionIdeal]

/-- The inclusion of ADIV prime-power fractions induces the comparison at
each independent pair of precisions. -/
def mixedPrecisionEquiv (s r : ℕ+) :
    (F ⧸ C.fractionPrecisionIdeal a N s r) ≃ₐ[A] (H ⧸ C.mixedPrecisionIdeal a N D s r) :=
  (N.mixedInclusion_clears D Λ K).quotientEquiv (N.mixedInclusion_bijective D Λ K).1
    s.val le_sup_left (C.mixedPrecisionIdeal_map a N D s r)

/-- The comparison is induced by inclusion on representatives. -/
theorem mixedPrecisionEquiv_mk (s r : ℕ+) (x : F) :
    C.mixedPrecisionEquiv a N D s r (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ((ι) x) :=
  (N.mixedInclusion_clears D Λ K).quotientEquiv_mk (N.mixedInclusion_bijective D Λ K).1
    s.val le_sup_left (C.mixedPrecisionIdeal_map a N D s r) x

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The all-order quotient agrees with
the existing coefficient ring defined using the I-adic completion E. -/
def mixedCoefficientEquiv (s r : ℕ+) :
    (H ⧸ C.mixedPrecisionIdeal a N D s r) ≃ₐ[A] C.coefficient a N s r :=
  (C.mixedPrecisionEquiv a N D s r).symm.trans (C.fractionPrecisionEquiv a N s r)

/-- On prime-power fractions the coefficient comparison is completion. -/
theorem mixedCoefficientEquiv_mk (s r : ℕ+) (x : F) :
    C.mixedCoefficientEquiv a N D s r (Ideal.Quotient.mk _ ((ι) x)) =
      Ideal.Quotient.mk (C.precisionIdeal a N s r) (C.fractionCompletion a N x) := by
  rw [← C.mixedPrecisionEquiv_mk, mixedCoefficientEquiv, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, C.fractionPrecisionEquiv_mk]

/-- Paper: Complete Equation (II.1.5.1.1), p. 152. The factorial tower of F⁺ itself,
prior to adding any powers of the base ideal. -/
@[expose] def mixedFactorialSystem : Masullo.System H where
  level n := C.mixedWeightedIdeal a N D n.succPNat
  anti := by
    intro i j hij
    dsimp only
    rw [← C.mixedWeightedIdeal_map, ← C.mixedWeightedIdeal_map]
    exact Ideal.map_mono (C.fractionWeightedIdeal_antitone a N (Nat.succPNat_mono hij))

local notation "U" => C.mixedFactorialSystem a N D

/-- The systems on these charts realize the common-weight hypothesis
for the general transfer of colon bounds and reduction. -/
theorem mixedLevels : MixedOrders.WeightedLevels ι T U := by
  intro n
  refine ⟨MixedOrders.weight (N.mixedDenom D) n.succ, C.mixedOrderIdeal a N D n.succPNat, ?_, rfl⟩
  rw [fractionFactorialSystem_level, C.mixedOrderIdeal_comap, N.mixedWeight_span D,
    Ideal.map_span, Set.image_singleton]

/-- Paper: Complete Proposition II.1.5.3.1, p. 153. On a smooth chart the all-order
system satisfies the reduction criterion at every positive power. -/
theorem mixedFactorial_hypotheses [Smooth f] (s : ℕ+) :
    ReductionHypotheses U (G.I ^ s.val) :=
  (C.mixedLevels a N D).reduction (N.mixedInclusion_bijective D Λ K).1
    ((N.mixedInclusion_clears D Λ K).pow s.ne_zero) (C.fractionFactorial_hypotheses a N s)

/-- The inclusion identifies the reductions of the two factorial completions
as A/Iˢ-algebras, including the case I = 0. -/
def mixedFactorialEquiv [Smooth f] (s : ℕ+) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    letI : SMul (A ⧸ G.I ^ s.val) ((T).limit ⧸ (G.I ^ s.val).map (algebraMap A (T).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    letI : SMul (A ⧸ G.I ^ s.val) ((U).limit ⧸ (G.I ^ s.val).map (algebraMap A (U).limit)) :=
      (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
    ((T).limit ⧸ (G.I ^ s.val).map (algebraMap A (T).limit)) ≃ₐ[A ⧸ G.I ^ s.val]
      ((U).limit ⧸ (G.I ^ s.val).map (algebraMap A (U).limit)) :=
  (C.mixedLevels a N D).completionEquiv (N.mixedInclusion_bijective D Λ K).1
    ((N.mixedInclusion_clears D Λ K).pow s.ne_zero) (C.fractionFactorial_hypotheses a N s)

end AtChart
end Masullo.ADIV.DiagonalChart
