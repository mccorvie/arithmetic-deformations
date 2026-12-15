module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Fibre

/-!
# Naturality of the two fraction models on the complete base

Complete, II.1.3.3.1, pp. 145–146 and II.1.5.3.2, p. 154.
ADIV v1, Definition 3.1.3, p. 15. A substitution acts on F⁺ through
the equality with F inside the existing localization.
-/

public section
noncomputable section
namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline FactorialLimit
open scoped TensorProduct Pointwise

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

variable (N : Normalization G) (D : MixedDenominators G.I)
  {C C' : DiagonalChart f} {a b : SimplexCategory}

local notation "F₁" => N.fractions (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "F₂" => N.fractions (C'.polynomialLambda b.len N) (C'.kernel b.len)
local notation "H₁" => N.mixedFractions D (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "H₂" => N.mixedFractions D (C'.polynomialLambda b.len N) (C'.kernel b.len)
local notation "ι₁" => N.mixedInclusion D (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "ι₂" => N.mixedInclusion D (C'.polynomialLambda b.len N) (C'.kernel b.len)
local notation "e₁" => N.mixedEquiv D (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "e₂" => N.mixedEquiv D (C'.polynomialLambda b.len N) (C'.kernel b.len)
local notation "U₁" => C.mixedFactorialSystem a.len N D
local notation "U₂" => C'.mixedFactorialSystem b.len N D

/-- The substitution on all-order fractions obtained using the two
identifications inside the respective common localizations. -/
@[expose] def mixedMap (g : C.Refines C') (θ : a ⟶ b) : H₁ →ₐ[A] H₂ :=
  (e₂).toAlgHom.comp ((fractionMap N g θ).comp (e₁).symm.toAlgHom)

/-- The square of the two actual inclusions commutes. -/
theorem mixedMap_inclusion (g : C.Refines C') (θ : a ⟶ b) (x : F₁) :
    mixedMap N D g θ ((ι₁) x) = (ι₂) (fractionMap N g θ x) := by
  exact congrArg (fun y => (ι₂) (fractionMap N g θ y)) ((e₁).symm_apply_apply x)

/-- The map really extends polynomial substitution. -/
theorem mixedMap_polynomial (g : C.Refines C') (θ : a ⟶ b) :
    (mixedMap N D g θ).toRingHom.comp (algebraMap (MvPolynomial (Fin (a.len + 1) × C.V) A) H₁) =
      (algebraMap (MvPolynomial (Fin (b.len + 1) × C'.V) A) H₂).comp (substitution g θ).toRingHom := by
  refine RingHom.ext fun x => ?_
  exact (mixedMap_inclusion N D g θ (algebraMap _ F₁ x)).trans
    (congrArg (ι₂) (RingHom.congr_fun (fractionMap_polynomial N g θ) x))

/-- Identity on the all-order presentation. -/
theorem mixedMap_id (C : DiagonalChart f) (a : SimplexCategory) :
    mixedMap N D (refines_refl C) (𝟙 a) = AlgHom.id A _ := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (N.mixedInclusion_bijective D (C.polynomialLambda a.len N) (C.kernel a.len)).2 x
  rw [mixedMap_inclusion, fractionMap_id]
  rfl

/-- The all-order substitutions respect composition of refinements and positions. -/
theorem mixedMap_comp {C'' : DiagonalChart f} {c : SimplexCategory}
    (g : C.Refines C') (g' : C'.Refines C'') (θ : a ⟶ b) (η : b ⟶ c) :
    mixedMap N D (g.trans g') (θ ≫ η) = (mixedMap N D g' η).comp (mixedMap N D g θ) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (N.mixedInclusion_bijective D (C.polynomialLambda a.len N) (C.kernel a.len)).2 x
  rw [AlgHom.comp_apply, mixedMap_inclusion, mixedMap_inclusion, mixedMap_inclusion,
    fractionMap_comp, AlgHom.comp_apply]

/-- Paper: Complete Lemma II.1.3.3.1, p. 146. Reduction of F⁺ commutes with the
actual map of divided power envelopes. -/
theorem mixedReduction_natural [Smooth f] (g : C.Refines C') (θ : a ⟶ b) :
    (pdMap_exists g θ).exists.choose.comp (C.mixedReduction a.len N D) =
      (C'.mixedReduction b.len N D).comp (mixedMap N D g θ).toRingHom := by
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (N.mixedInclusion_bijective D (C.polynomialLambda a.len N) (C.kernel a.len)).2 x
  have h := RingHom.congr_fun (mixedReduction_comp C a.len N D) y
  have h' := RingHom.congr_fun (mixedReduction_comp C' b.len N D) (fractionMap N g θ y)
  exact (congrArg (pdMap_exists g θ).exists.choose h).trans
    ((RingHom.congr_fun (fractionReduction_natural N g θ) y).trans
      (h'.symm.trans (congrArg (C'.mixedReduction b.len N D) (mixedMap_inclusion N D g θ y).symm)))

/-- The weighted order decreases under chart substitution and truncation. -/
theorem mixedWeightedIdeal_substitution (g : C.Refines C') (θ : a ⟶ b) {r t : ℕ+} (ht : t ≤ r) :
    (C.mixedWeightedIdeal a.len N D r).map (mixedMap N D g θ).toRingHom ≤
      C'.mixedWeightedIdeal b.len N D t := by
  have h : (mixedMap N D g θ).toRingHom.comp (ι₁).toRingHom =
      (ι₂).toRingHom.comp (fractionMap N g θ).toRingHom :=
    RingHom.ext (mixedMap_inclusion N D g θ)
  rw [← C.mixedWeightedIdeal_map, ← C'.mixedWeightedIdeal_map,
    ← Ideal.map_coe (f := ι₁), ← Ideal.map_coe (f := ι₂), ← AlgHom.toRingHom_eq_coe,
    ← AlgHom.toRingHom_eq_coe, Ideal.map_map, h, ← Ideal.map_map]
  exact Ideal.map_mono (fractionWeightedIdeal_map N g θ ht)

/-- Each substitution induces a map of factorial towers. -/
theorem mixedFactorialSystem_map (g : C.Refines C') (θ : a ⟶ b) (n : ℕ) :
    (U₁).level n ≤ ((U₂).level n).comap (mixedMap N D g θ).toRingHom :=
  Ideal.map_le_iff_le_comap.mp (mixedWeightedIdeal_substitution N D g θ (le_refl n.succPNat))

variable {s r s' r' : ℕ+}

/-- Substitution on finite coefficients of F⁺, allowing both precisions to decrease. -/
@[expose] def mixedCoefficientMap (g : C.Refines C') (θ : a ⟶ b) (hs : s' ≤ s) (hr : r' ≤ r) :
    (H₁ ⧸ C.mixedPrecisionIdeal a.len N D s r) →ₐ[A]
      (H₂ ⧸ C'.mixedPrecisionIdeal b.len N D s' r') :=
  Ideal.quotientMapₐ _ (mixedMap N D g θ) (by
    rw [← Ideal.map_le_iff_le_comap, mixedPrecisionIdeal, mixedPrecisionIdeal,
      Ideal.map_sup, ← Ideal.map_coe, Ideal.map_map, AlgHom.comp_algebraMap]
    exact sup_le_sup (Ideal.map_mono (Ideal.pow_le_pow_right hs))
      (mixedWeightedIdeal_substitution N D g θ hr))

/-- Naturality of the prime-power to all-order coefficient comparison. -/
theorem mixedPrecisionEquiv_natural (g : C.Refines C') (θ : a ⟶ b) (hs : s' ≤ s) (hr : r' ≤ r)
    (x : F₁ ⧸ C.fractionPrecisionIdeal a.len N s r) :
    mixedCoefficientMap N D g θ hs hr (C.mixedPrecisionEquiv a.len N D s r x) =
      C'.mixedPrecisionEquiv b.len N D s' r' (fractionCoefficientMap N g θ hs hr x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [C.mixedPrecisionEquiv_mk]
  change Ideal.Quotient.mk _ (mixedMap N D g θ ((ι₁) x)) =
    C'.mixedPrecisionEquiv b.len N D s' r' (Ideal.Quotient.mk _ (fractionMap N g θ x))
  rw [C'.mixedPrecisionEquiv_mk, mixedMap_inclusion]

/-- The all-order coefficient comparison is natural for the ADIV v1
coefficient maps, including changes in both precision indices. -/
theorem mixedCoefficientEquiv_natural [Smooth f] (g : C.Refines C') (θ : a ⟶ b)
    (hs : s' ≤ s) (hr : r' ≤ r) (x : H₁ ⧸ C.mixedPrecisionIdeal a.len N D s r) :
    coefficientMap N g θ hs hr (C.mixedCoefficientEquiv a.len N D s r x) =
      C'.mixedCoefficientEquiv b.len N D s' r' (mixedCoefficientMap N D g θ hs hr x) := by
  obtain ⟨y, rfl⟩ := (C.mixedPrecisionEquiv a.len N D s r).surjective x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : fractionCoefficientMap N g θ hs hr (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (fractionMap N g θ z) := rfl
  rw [mixedPrecisionEquiv_natural, he, C.mixedPrecisionEquiv_mk, C'.mixedPrecisionEquiv_mk,
    C.mixedCoefficientEquiv_mk, C'.mixedCoefficientEquiv_mk]
  exact congrArg (Ideal.Quotient.mk (C'.precisionIdeal b.len N s' r'))
    (RingHom.congr_fun (fractionCompletion_natural N g θ) z)

section Derived
attribute [local instance] HasDerivedCategory.standard

local notation "A₀" => A ⧸ G.I
local notation "PD₁" => DividedPowerRing.carrier
  (DividedPowerEnvelope.object (pdEnvelope C a.len))
local notation "PD₂" => DividedPowerRing.carrier
  (DividedPowerEnvelope.object (pdEnvelope C' b.len))

private theorem transport_square {Y : Type*} [Category* Y] {Z : Type*} [Category* Z]
    (W : Y ⥤ Z) {X₁ X₂ R₁ R₂ : Y} {B₁ B₂ : Z} (m : X₁ ⟶ X₂)
    (i : X₁ ⟶ R₁) (j : X₂ ⟶ R₂) (w : R₁ ⟶ R₂)
    (u : W.obj R₁ ⟶ B₁) (v : W.obj R₂ ⟶ B₂) (k : B₁ ⟶ B₂)
    (h : m ≫ j = i ≫ w) (hk : W.map w ≫ v = u ≫ k) :
    W.map m ≫ W.map j ≫ v = (W.map i ≫ u) ≫ k := by
  rw [← Category.assoc, ← W.map_comp, h, W.map_comp, Category.assoc, hk, Category.assoc]

/-- Paper: Complete Lemma II.1.3.3.1, pp. 145–146. The derived identification for
the uncompleted all-order algebra commutes with the actual PD substitutions. -/
theorem mixedDerivedFibre_natural [Smooth f] (g : C.Refines C') (θ : a ⟶ b) :
    letI : Algebra A₀ PD₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
    letI : Algebra A₀ PD₂ := (C'.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let W := DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0
    (derivedReduction G).map (S.map (ModuleCat.ofHom (mixedMap N D g θ).toLinearMap)) ≫
        (C'.mixedDerivedFibre b.len N D).hom =
      (C.mixedDerivedFibre a.len N D).hom ≫
        W.map (ModuleCat.ofHom (pdSubstitution g θ).toLinearMap) := by
  let : Algebra A₀ PD₁ := (C.pdEnvelope a.len).structureMap.toRingHom.toAlgebra
  let : Algebra A₀ PD₂ := (C'.pdEnvelope b.len).structureMap.toRingHom.toAlgebra
  intro S W
  let i := (e₁).symm.toLinearEquiv.toModuleIso.hom
  let j := (e₂).symm.toLinearEquiv.toModuleIso.hom
  let m := ModuleCat.ofHom (mixedMap N D g θ).toLinearMap
  let w := ModuleCat.ofHom (fractionMap N g θ).toLinearMap
  have he : m ≫ j = i ≫ w :=
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (e₂).symm_apply_apply (fractionMap N g θ ((e₁).symm x)))
  exact transport_square (S ⋙ derivedReduction G) m i j w (C.fractionDerivedFibre a.len N).hom
    (C'.fractionDerivedFibre b.len N).hom (W.map (ModuleCat.ofHom (pdSubstitution g θ).toLinearMap))
    he (fractionDerivedFibre_natural N g θ)

end Derived
end Masullo.ADIV.DiagonalChart
