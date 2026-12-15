module

public import Masullo.PartII.Chapter1.Factorial.DiagonalCompletion.MixedOrders.Naturality

/-!
# The factorial special fibre for the all-order Adams algebra

Complete (2026-12-13), Theorem II.1.5.3.2, p. 154, `2:thm:diag-fibre`.
This leaf takes the limit of the actual mixed algebra modulo bᵣMᵣ⁺,
then reduces modulo I. The comparison target is the completed PD envelope
of ADIV v1, Theorem 3.2.3, p. 17. Here the base is ADIV's complete base.
The earlier clearing and limit comparisons in this series also work without
base completeness.
-/

public section
noncomputable section
namespace Masullo.ADIV.DiagonalChart

open AlgebraicGeometry CategoryTheory Crystalline FactorialLimit
open scoped TensorProduct Pointwise

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

section

/-- A surjective map with mutually cofinal inverse images induces an
isomorphism of limits. The forward map uses the same index on both sides. -/
private theorem bijective_of_cofinal {B R : Type*} [CommRing B] [CommRing R]
    (S : Masullo.System B) (V : Masullo.System R) (g : B →+* R)
    (hg : Function.Surjective g) (h : ∀ n, S.level n ≤ (V.level n).comap g)
    (v : ℕ → ℕ) (hv : Monotone v) (hle : ∀ n, n ≤ v n)
    (hk : ∀ n, (V.level (v n)).comap g ≤ S.level n) :
    Function.Bijective (S.map V g id monotone_id h) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext n
    have he' : Ideal.quotientMap _ g (h (v n)) (x.val (v n)) =
        Ideal.quotientMap _ g (h (v n)) (y.val (v n)) :=
      congrArg (fun w : V.limit => w.val (v n)) he
    rw [← S.compat x (hle n), ← S.compat y (hle n)]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (v n))
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (v n))
    rw [← ha, ← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.Quotient.eq,
      ← map_sub] at he'
    rw [← ha, ← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.mpr (hk n he')
  · intro y
    choose a ha using fun n => (Ideal.Quotient.mk_surjective.comp hg :
      Function.Surjective ((Ideal.Quotient.mk (V.level (v n))) ∘ g)) (y.val (v n))
    have he (n) : Ideal.Quotient.mk _ (g (a n)) = y.val (v n) := ha n
    let x := fun n => Ideal.Quotient.mk (S.level n) (a n)
    have hx : x ∈ S.limit := by
      rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      have hxy := V.compat y (hv (Nat.le_succ n))
      rw [← he, ← he, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub] at hxy
      exact Ideal.Quotient.eq.mpr (hk n hxy)
    refine ⟨⟨x, hx⟩, Subtype.ext (funext fun n => ?_)⟩
    change Ideal.Quotient.mk (V.level n) (g (a n)) = y.val n
    rw [← V.compat y (hle n), ← he, Ideal.Quotient.factor_mk]

end

section AtChart

variable (C : DiagonalChart f) (a : ℕ) (N : Normalization G) (D : MixedDenominators G.I)

local notation "Λ" => C.polynomialLambda a N
local notation "K" => C.kernel a
local notation "H" => N.mixedFractions D Λ K
local notation "U" => C.mixedFactorialSystem a N D
local notation "A₀" => A ⧸ G.I
local notation "J" => pdSystem (DividedPowerRing.dividedPowers (DividedPowerEnvelope.object (pdEnvelope C a)))

local notation "ρ" => C.mixedReduction a N D
local notation "V" => Masullo.System.addIdeal U (G.I.map (algebraMap A H))

section

private theorem reduced_upper [Smooth f] (n : ℕ) :
    (V).level n ≤ ((J).level n).comap ρ := by
  rw [Masullo.System.addIdeal_level]
  refine sup_le (Ideal.map_le_iff_le_comap.mp ?_) ?_
  · change (C.mixedWeightedIdeal a N D n.succPNat).map ρ ≤ (J).level n
    rw [C.mixedWeightedIdeal_reduction]
    exact (C.fractionWeightedIdeal_upper a N n.succPNat).trans ((J).anti (Nat.le_succ n))
  · rw [← (C.mixedReduction_quotient a N D).2, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le

private theorem reduced_lower [Smooth f] (hc : G.IsICrystalline) (n : ℕ) :
    ((J).level (fractionCofinalOrder hc n.succPNat).val).comap ρ ≤ (V).level n := by
  have hh := (fraction_uniform_order N hc n.succPNat f C a).1
  rw [← C.mixedWeightedIdeal_reduction a N D] at hh
  refine (Ideal.comap_mono (f := ρ) hh).trans ?_
  obtain ⟨hs, hk⟩ := C.mixedReduction_quotient a N D
  rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, hk]
  exact le_rfl

private theorem reduced_bijective [Smooth f] (hc : G.IsICrystalline) :
    Function.Bijective ((V).map J ρ id monotone_id (reduced_upper C a N D)) := by
  apply bijective_of_cofinal _ _ _ (C.mixedReduction_quotient a N D).1 _
    (fun n => (fractionCofinalOrder hc n.succPNat).val) _ _ (reduced_lower C a N D hc)
  · exact fun _ _ h => fractionCofinalOrder_mono hc (Nat.succPNat_mono h)
  · exact fun n => (Nat.le_succ n).trans (fractionCofinalOrder_spec hc n.succPNat).1

end

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The limit of F⁺/(IF⁺+Gᵣ⁺) is
the completed PD envelope. The comparison sends each coordinate by ρ. -/
def mixedReducedFibre [Smooth f] (hc : G.IsICrystalline) :
    letI := reducedAlgebra U G.I
    (V).limit ≃ₐ[A₀] C.completedPD a := by
  letI := reducedAlgebra U G.I
  let k := (V).map J ρ id monotone_id (reduced_upper C a N D)
  refine AlgEquiv.ofCommutes (RingEquiv.ofBijective k (reduced_bijective C a N D hc)) ?_
  intro t
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
  change k ((V).of (algebraMap A H x)) =
    (J).of ((C.pdEnvelope a).structureMap.toRingHom (Ideal.Quotient.mk G.I x))
  exact ((V).map_of J ρ id monotone_id _ _).trans
    (congrArg (J).of (RingHom.congr_fun (C.mixedReduction_base a N D) x))

/-- The reduction criterion for the special fibre follows at exponent one. -/
theorem mixedFactorial_special [Smooth f] : ReductionHypotheses U G.I := by
  simpa only [PNat.val_ofNat, pow_one] using C.mixedFactorial_hypotheses a N D 1

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Degree-zero comparison as an
A₀-algebra isomorphism after ordinary base change of the factorial limit. -/
def mixedCompletedFibre [Smooth f] (hc : G.IsICrystalline) :
    letI := limitAlgebra U A
    (A₀ ⊗[A] (U).limit) ≃ₐ[A₀] C.completedPD a := by
  letI := limitAlgebra U A
  letI := reducedAlgebra U G.I
  exact (tensorEquiv U G.I (C.mixedFactorial_special a N D)).trans (C.mixedReducedFibre a N D hc)

/-- The degree-zero isomorphism evaluates a representative at the given
order by ordinary reduction. The target includes its trivial level zero. -/
theorem mixedCompletedFibre_apply [Smooth f] (hc : G.IsICrystalline) (x : (U).limit)
    (n : ℕ) (y : H) (hy : Ideal.Quotient.mk ((U).level n) y = x.val n) :
    letI := limitAlgebra U A
    (C.mixedCompletedFibre a N D hc (1 ⊗ₜ[A] x)).val n =
      Ideal.Quotient.mk ((J).level n) ((ρ) y) := by
  let := limitAlgebra U A
  let := reducedAlgebra U G.I
  change Ideal.quotientMap _ _ (reduced_upper C a N D n)
    ((tensorEquiv U G.I (C.mixedFactorial_special a N D) (1 ⊗ₜ[A] x)).val n) = _
  rw [tensorEquiv_apply, ← hy]
  rfl

section Derived
attribute [local instance] HasDerivedCategory.standard
open CochainComplex.DerivedExtensionScalars

local notation "T" => C.fractionFactorialSystem a N
local notation "ι" => N.mixedInclusion D Λ K

/-- Paper: Complete Proposition II.1.5.3.1, pp. 153–154. The inclusion induces an
isomorphism on derived reductions of the two factorial limits at every
positive power of I, even without I-crystallinity. -/
theorem mixedFactorialDerived_isIso [Smooth f] (s : ℕ+) :
    letI := limitAlgebra T A
    letI := limitAlgebra U A
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk (G.I ^ s.val))).functor.map
      (S.map (ModuleCat.ofHom (limitMap T U ι (C.mixedLevels a N D).map).toLinearMap))) :=
  (C.mixedLevels a N D).derived_isIso (N.mixedInclusion_bijective D Λ K).1
    ((N.mixedInclusion_clears D Λ K).pow s.ne_zero) (C.fractionFactorial_hypotheses a N s)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The derived special fibre of the
factorial completion of F⁺ is the completed PD envelope in degree zero,
for the I-crystalline normalized complete base and smooth diagonal charts. -/
@[expose] def mixedCompletedDerived [Smooth f] (hc : G.IsICrystalline) :
    letI := limitAlgebra U A
    (derivedReduction G).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (U).limit)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0).obj (ModuleCat.of A₀ (C.completedPD a)) := by
  letI := limitAlgebra U A
  letI := reducedAlgebra U G.I
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0
  exact derivedEquiv U G.I (C.mixedFactorial_special a N D) ≪≫
    S.mapIso (C.mixedReducedFibre a N D hc).toLinearEquiv.toModuleIso

end Derived
end AtChart
section Substitution

variable (N : Normalization G) (D : MixedDenominators G.I)
  {C C' : DiagonalChart f} {a b : SimplexCategory}

local notation "H₁" => N.mixedFractions D (C.polynomialLambda a.len N) (C.kernel a.len)
local notation "U₁" => C.mixedFactorialSystem a.len N D
local notation "U₂" => C'.mixedFactorialSystem b.len N D
local notation "A₀" => A ⧸ G.I
local notation "V₁" => Masullo.System.addIdeal U₁ (G.I.map (algebraMap A H₁))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. The identification of the limit of
the reduced levels commutes with all presentation substitutions. -/
theorem mixedReducedFibre_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) (x : (V₁).limit) :
    completedPDMap g θ (C.mixedReducedFibre a.len N D hc x) =
      C'.mixedReducedFibre b.len N D hc
        (reducedMap U₁ G.I U₂ (mixedMap N D g θ) (mixedFactorialSystem_map N D g θ) x) := by
  apply Subtype.ext
  funext n
  let h := mixedFactorialSystem_map N D g θ
  change Ideal.quotientMap _ _ _ (Ideal.quotientMap _ _ _ (x.val n)) =
    Ideal.quotientMap _ _ _ ((reducedMap U₁ G.I U₂ (mixedMap N D g θ) h x).val n)
  rw [reducedMap_apply]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun (mixedReduction_natural N D g θ) z)

section

private theorem compose_squares {Y : Type*} [Category* Y] {Z : Type*} [Category* Z]
    (W : Y ⥤ Z) {X₁ X₂ : Z} {R₁ R₂ B₁ B₂ : Y}
    (m : X₁ ⟶ X₂) (i : X₁ ⟶ W.obj R₁) (j : X₂ ⟶ W.obj R₂)
    (u : R₁ ⟶ B₁) (v : R₂ ⟶ B₂) (w : R₁ ⟶ R₂) (k : B₁ ⟶ B₂)
    (h : m ≫ j = i ≫ W.map w) (hk : w ≫ v = u ≫ k) :
    m ≫ j ≫ W.map v = (i ≫ W.map u) ≫ W.map k := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← W.map_comp, ← W.map_comp, hk]

end

attribute [local instance] HasDerivedCategory.standard

/-- The naturality square of Theorem II.1.5.3.2 in the derived category,
for the completed all-order algebra and the ordinary completed PD map. -/
theorem mixedCompletedDerived_natural [Smooth f] (hc : G.IsICrystalline)
    (g : C.Refines C') (θ : a ⟶ b) :
    letI := limitAlgebra U₁ A
    letI := limitAlgebra U₂ A
    let h := mixedFactorialSystem_map N D g θ
    let k : C.completedPD a.len →ₐ[A₀] C'.completedPD b.len :=
      { completedPDMap g θ with commutes' := completedPDMap_commutes g θ }
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let W := DerivedCategory.singleFunctor (ModuleCat.{u} A₀) 0
    (derivedReduction G).map
        (S.map (ModuleCat.ofHom (limitMap U₁ U₂ (mixedMap N D g θ) h).toLinearMap)) ≫
        (C'.mixedCompletedDerived b.len N D hc).hom =
      (C.mixedCompletedDerived a.len N D hc).hom ≫ W.map (ModuleCat.ofHom k.toLinearMap) := by
  let := limitAlgebra U₁ A
  let := limitAlgebra U₂ A
  let := reducedAlgebra U₁ G.I
  let := reducedAlgebra U₂ G.I
  intro h k S W
  let u := (C.mixedReducedFibre a.len N D hc).toLinearEquiv.toModuleIso.hom
  let v := (C'.mixedReducedFibre b.len N D hc).toLinearEquiv.toModuleIso.hom
  let w := ModuleCat.ofHom (reducedMap U₁ G.I U₂ (mixedMap N D g θ) h).toLinearMap
  have he : w ≫ v = u ≫ ModuleCat.ofHom k.toLinearMap :=
    ModuleCat.hom_ext (LinearMap.ext fun x => (mixedReducedFibre_natural N D hc g θ x).symm)
  have h₁ := C.mixedFactorial_special a.len N D
  have h₂ := C'.mixedFactorial_special b.len N D
  have hx := derivedEquiv_natural U₁ G.I U₂ (mixedMap N D g θ) h h₁ h₂
  let m := ModuleCat.ofHom (limitMap U₁ U₂ (mixedMap N D g θ) h).toLinearMap
  exact compose_squares W ((derivedReduction G).map (S.map m)) (derivedEquiv U₁ G.I h₁).hom
    (derivedEquiv U₂ G.I h₂).hom u v w (ModuleCat.ofHom k.toLinearMap) hx he

end Substitution
end Masullo.ADIV.DiagonalChart
