module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Chart

/-!
# The special fibre of the all-order algebra on the complete base

Complete (2026-12-13), Lemma II.1.3.3.1, pp. 145–146, and Theorem II.1.4.3.2,
pp. 150–151, using ADIV v1's complete base. We identify the uncompleted
special fibre and the images in it of the two weighted order systems.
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

local notation "Λ" => C.polynomialLambda a N
local notation "K" => C.kernel a
local notation "H" => N.mixedFractions D Λ K
local notation "ι" => N.mixedInclusion D Λ K
local notation "eqv" => N.mixedEquiv D Λ K
local notation "PD" => DividedPowerRing.carrier (DividedPowerEnvelope.object (pdEnvelope C a))
local notation "A₀" => A ⧸ G.I
local notation "J" => pdSystem (DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (pdEnvelope C a)))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The reduction of actual all-order
fractions into the ordinary PD envelope on the ADIV chart. -/
@[expose] def mixedReduction [Smooth f] : H →+* PD :=
  (C.fractionReduction a N).comp (eqv).symm.toRingEquiv.toRingHom

local notation "ρ" => C.mixedReduction a N D

/-- On F the new reduction is the one of the prime-power model. -/
theorem mixedReduction_comp [Smooth f] :
    (ρ).comp (ι).toRingHom = C.fractionReduction a N := by
  exact RingHom.ext fun x => congrArg (C.fractionReduction a N) ((eqv).symm_apply_apply x)

/-- On base scalars this is the PD structure map after reduction modulo I. -/
theorem mixedReduction_base [Smooth f] :
    (ρ).comp (algebraMap A H) =
      (C.pdEnvelope a).structureMap.toRingHom.comp (Ideal.Quotient.mk G.I) := by
  rw [← (ι).comp_algebraMap, ← RingHom.comp_assoc, ← AlgHom.toRingHom_eq_coe,
    C.mixedReduction_comp, C.fractionReduction_base]

/-- The reduction is a surjection with kernel IF⁺. -/
theorem mixedReduction_quotient [Smooth f] :
    Function.Surjective ρ ∧ RingHom.ker ρ = G.I.map (algebraMap A H) := by
  obtain ⟨hs, hk⟩ := C.fractionReduction_quotient a N
  refine ⟨hs.comp (eqv).symm.surjective, ?_⟩
  have h := congrArg RingHom.ker (C.mixedReduction_comp a N D)
  rw [← RingHom.comap_ker, hk] at h
  rw [← Ideal.map_comap_of_surjective (ι).toRingHom
    (N.mixedInclusion_bijective D Λ K).2 (RingHom.ker ρ), h, Ideal.map_map,
    AlgHom.toRingHom_eq_coe, (ι).comp_algebraMap]

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The degree-zero special fibre F⁺/IF⁺
is the ordinary PD envelope, with the canonical formula on fractions. -/
theorem mixed_discrete_fibre [Smooth f] :
    letI : Algebra A₀ PD := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
    ∃ i : (H ⧸ G.I.map (algebraMap A H)) ≃ₐ[A₀] PD,
      i.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _) = ρ := by
  let : Algebra A₀ PD := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  obtain ⟨hs, hk⟩ := C.mixedReduction_quotient a N D
  let i := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  have h : i.toRingHom.comp (Ideal.Quotient.mk _) = ρ := RingHom.ext fun _ => rfl
  refine ⟨AlgEquiv.ofCommutes i ?_, h⟩
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (RingHom.congr_fun h (algebraMap A H x)).trans
    (RingHom.congr_fun (C.mixedReduction_base a N D) x)

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The image of Mᵣ⁺ lies in the
unweighted divided order ideal. -/
theorem mixedReduction_upper [Smooth f] (r : ℕ+) :
    (C.mixedOrderIdeal a N D r).map ρ ≤ (C.pdEnvelope a).object.dividedPowers.pdFiltration r.val := by
  rw [← C.mixedOrderIdeal_map, ← Ideal.map_coe (f := ι), ← AlgHom.toRingHom_eq_coe, Ideal.map_map,
    C.mixedReduction_comp]
  exact C.fractionReduction_upper a N r

/-- Both weighted ideals have exactly the same image in the PD envelope. -/
theorem mixedWeightedIdeal_reduction [Smooth f] (r : ℕ+) :
    (C.mixedWeightedIdeal a N D r).map ρ =
      (C.fractionWeightedIdeal a N r).map (C.fractionReduction a N) := by
  rw [← C.mixedWeightedIdeal_map, ← Ideal.map_coe (f := ι), ← AlgHom.toRingHom_eq_coe, Ideal.map_map,
    C.mixedReduction_comp]

/-- Paper: Complete Theorem II.1.4.3.2, p. 151. The same uniform integer clears the
rational jets of every mixed fraction on every smooth chart. -/
theorem mixed_uniform_jet_bound [Smooth f] (h : G.IsICrystalline) (r : ℕ+) (x : H) :
    (cofinalConstant h r : _) * C.mixedFractionJet a N D r x ∈ Set.range (C.polynomialJet a r) := by
  obtain ⟨y, rfl⟩ := (N.mixedInclusion_bijective D Λ K).2 x
  exact C.fraction_uniform_jet_bound a N h r y

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The two uniform weighted bounds
hold for the all-order algebra. -/
theorem mixed_uniform_bounds [Smooth f] (h : G.IsICrystalline) (r : ℕ+) :
    (cofinalConstant h r : PD) • (J).level r.val ≤ (C.mixedWeightedIdeal a N D r).map ρ ∧
      (C.mixedWeightedIdeal a N D r).map ρ ≤ (J).level r.val := by
  rw [C.mixedWeightedIdeal_reduction]
  exact C.fraction_uniform_bounds a N h r

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The canonical comparison with
ordinary reduction is invertible for the actual algebra F⁺. -/
theorem mixed_discrete_derived : Toric.reductionDiscrete G H := by
  rw [N.mixedFractions_eq]
  exact C.fraction_discrete_derived a N

section Derived
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Derived reduction of F⁺ is the ordinary
PD envelope in degree zero via the identification induced by inclusion. -/
@[expose] def mixedDerivedFibre [Smooth f] :
    letI : Algebra A₀ PD := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
    (derivedReduction G).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A H)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0).obj (ModuleCat.of A₀ PD) := by
  let : Algebra A₀ PD := (C.pdEnvelope a).structureMap.toRingHom.toAlgebra
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  exact (derivedReduction G).mapIso (S.mapIso ((eqv).symm.toLinearEquiv.toModuleIso)) ≪≫
    C.fractionDerivedFibre a N

end Derived
end AtChart
end Masullo.ADIV.DiagonalChart
