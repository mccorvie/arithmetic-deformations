module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Envelope
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeNerve

/-! Complete (I.3.5.4.2), p. 106. Base operators on the finite
h-factorial envelopes and on their filtered colimit. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory SimplexCategory Hab
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
variable {E E' : (smoothAlgebras R).FullSubcategory} {a b : SimplexCategory}

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Differentiate the
single common copy of tᵢ on the actual finite envelope. -/
@[expose] def stagePartial (V : generators F E) (a : SimplexCategory) (i : Fin d) :
    (toric F V a).habiroEnvelope →ₗ[Habiro] (toric F V a).habiroEnvelope :=
  envelopePartial (toric F V a) (indices F V a (.inl i))

/-- On the prime factors this is the given localized operator. -/
theorem stagePartial_prime (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (p : Nat.Primes) (x : (toric F V a).toAmbient.Ef (toric F V a).J p) :
    stagePartial F V a i (primeCoefficient F V a p x) =
      primeCoefficient F V a p (primePartial F V a i p x) := by
  let U := toric F V a
  exact (envelopePartial_of U _ _).trans
    (congrArg U.toHabiroEnvelope (fractionPartial_prime U _ p x))

/-- On the polynomial presentation this is differentiation with all
moving coordinates held fixed. -/
theorem stagePartial_coefficient (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (x : P[d + (a.len + 1) * V.val.card]) :
    stagePartial F V a i (coefficient F V a x) =
      coefficient F V a (jacksonPolynomial (indices F V a (.inl i)) x) := by
  let U := toric F V a
  exact (envelopePartial_of U _ _).trans
    (congrArg U.toHabiroEnvelope (fractionPartial_coeff U _ x))

section

private theorem fraction_map_partial (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d) :
    let g := ToricPresentation.fractionalMap (substitution F f V W hw θ).toPresentationMap
    ∀ x, g (fractionPartial (toric F V a) (indices F V a (.inl i)) x) =
      fractionPartial (toric F W b) (indices F W b (.inl i)) (g x) := by
  let U := toric F V a
  let U' := toric F W b
  let u := substitution F f V W hw θ
  refine fractionPartial_natural U U' _ _ _ ?_ ?_
  · refine (fractional_coeff (U := U) (U' := U') u.toPresentationMap _).trans ?_
    refine congrArg (algebraMap _ _) ((RingHom.congr_fun u.toPresentationMap_toRingHom _).trans ?_)
    change MvPolynomial.rename (reindex F f V W hw θ)
      (MvPolynomial.C h * MvPolynomial.X (indices F V a (.inl i))) = _
    rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, reindex_base]
  · intro p x
    have he (y : U.toAmbient.Ef U.J p) :
        ToricPresentation.fractionalMap u.toPresentationMap
          (U.toAmbient.includeFraction U.J p y) =
          U'.toAmbient.includeFraction U'.J p (primeMap F f V W hw θ p y) :=
      ToricPresentation.fractionalMap_includeFraction u.toPresentationMap p y
    erw [fractionPartial_prime, he, he, fractionPartial_prime]
    exact congrArg (U'.toAmbient.includeFraction U'.J p) (primeMap_partial F f V W hw θ i p x)

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Simultaneous
substitution of slots and algebra labels commutes with differentiation on
the full h-factorial envelope. -/
theorem envelopeMap_partial (f : E ⟶ E') (V : generators F E) (W : generators F E')
    (hw : ∀ v ∈ V.val, f.hom.hom v ∈ W.val) (θ : a ⟶ b) (i : Fin d)
    (x : (toric F V a).habiroEnvelope) :
    envelopeMap F f V W hw θ (stagePartial F V a i x) =
      stagePartial F W b i (envelopeMap F f V W hw θ x) := by
  let g := (substitution F f V W hw θ).toPresentationMap
  exact (envelopePartial_residue (toric F V a) (indices F V a (.inl i))).natural
    (envelopePartial_residue (toric F W b) (indices F W b (.inl i)))
    (ToricPresentation.fractionalMap g) (ToricPresentation.fractionalMap_H g)
    (fraction_map_partial F f V W hw θ i) x

section

private theorem common_stage (x y : (nerve F E).obj a) :
    ∃ (V : generators F E) (s t : (toric F V a).habiroEnvelope),
      (inclusion F V).app a s = x ∧ (inclusion F V).app a t = y := by
  let := generators_filtered F E
  obtain ⟨V, s, rfl⟩ := exists_representative F a x
  obtain ⟨W, t, rfl⟩ := exists_representative F a y
  exact ⟨_, _, _, transition_inclusion_apply F (IsFiltered.leftToMax V W) a s,
    transition_inclusion_apply F (IsFiltered.rightToMax V W) a t⟩

private theorem inclusion_compatible {V W : generators F E} (u : V ⟶ W)
    (a : SimplexCategory) (i : Fin d) (x : (toric F V a).habiroEnvelope) :
    (inclusion F W).app a (stagePartial F W a i (((stages F E).map u).app a x)) =
      (inclusion F V).app a (stagePartial F V a i x) := by
  refine Eq.trans ?_ (transition_inclusion_apply F u a _)
  exact congrArg ((inclusion F W).app a)
    (envelopeMap_partial F (𝟙 E) V W (fun _ hv => leOfHom u hv) (𝟙 a) i x).symm

private theorem nerve_partial_exists (E : (smoothAlgebras R).FullSubcategory)
    (a : SimplexCategory) (i : Fin d) :
    ∃ D : (nerve F E).obj a →ₗ[Habiro] (nerve F E).obj a,
      ∀ (V : generators F E) (x : (toric F V a).habiroEnvelope),
        D ((inclusion F V).app a x) = (inclusion F V).app a (stagePartial F V a i x) := by
  choose V t ht using fun x : (nerve F E).obj a => exists_representative F a x
  let D (x : (nerve F E).obj a) := (inclusion F (V x)).app a (stagePartial F (V x) a i (t x))
  have hD (W : generators F E) (x : (toric F W a).habiroEnvelope) :
      D ((inclusion F W).app a x) = (inclusion F W).app a (stagePartial F W a i x) := by
    let y := (inclusion F W).app a x
    obtain ⟨Z, u, v, huv⟩ := (inclusion_eq_iff F (V y) W a (t y) x).mp (ht y)
    exact (inclusion_compatible F u a i (t y)).symm.trans
      ((congrArg (fun z => (inclusion F Z).app a (stagePartial F Z a i z)) huv).trans
        (inclusion_compatible F v a i x))
  refine ⟨{ toFun := D
            map_add' := ?_
            map_smul' := ?_ }, hD⟩
  · intro x y
    obtain ⟨W, s, t, rfl, rfl⟩ := common_stage F x y
    have ha (x y : (toric F W a).habiroEnvelope) :
        (inclusion F W).app a (x + y) = (inclusion F W).app a x + (inclusion F W).app a y :=
      map_add ((inclusion F W).app a).hom x y
    rw [← ha, hD, hD, hD, map_add, ha]
  · intro c x
    obtain ⟨W, s, rfl⟩ := exists_representative F a x
    have hs (x : (toric F W a).habiroEnvelope) :
        (inclusion F W).app a (c • x) = c • (inclusion F W).app a x :=
      map_smul ((inclusion F W).app a).hom c x
    rw [RingHom.id_apply, ← hs, hD, hD, map_smul, hs]

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The Habiro-linear
operator on the degreewise filtered colimit of h-factorial envelopes. -/
def nervePartial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) (i : Fin d) :
    (nerve F E).obj a →ₗ[Habiro] (nerve F E).obj a :=
  (nerve_partial_exists F E a i).choose

/-- Any finite representative computes the operator, independently of enlargements. -/
theorem nervePartial_inclusion (V : generators F E) (a : SimplexCategory) (i : Fin d)
    (x : (toric F V a).habiroEnvelope) :
    nervePartial F E a i ((inclusion F V).app a x) =
      (inclusion F V).app a (stagePartial F V a i x) :=
  (nerve_partial_exists F E a i).choose_spec V x

/-- The common polynomial block in a nerve term. -/
@[expose] def nervePolynomial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) :
    P[d] →+* (nerve F E).obj a := (nerveBase F E a).comp (baseSystem d).of

/-- The factor htᵢ multiplying the derivative in the dilation. -/
@[expose] def nerveFactor (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) (i : Fin d) :
    (nerve F E).obj a := nervePolynomial F E a (MvPolynomial.C h * MvPolynomial.X i)

/-- The derivative on the common block is the specified polynomial operator. -/
theorem nervePartial_polynomial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (p : P[d]) :
    nervePartial F E a i (nervePolynomial F E a p) =
      nervePolynomial F E a (jacksonPolynomial i p) := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  rw [nervePolynomial, RingHom.comp_apply, RingHom.comp_apply, nerveBase_of F V,
    nerveBase_of F V, nervePartial_inclusion, stagePartial_coefficient, basePolynomial_jackson]

/-- Paper: Complete (I.3.5.4.2), p. 106. The derivative kills *every*
moving label, including the image of a base coordinate. -/
theorem nervePartial_Y (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (j : Fin (a.len + 1)) (v : E.obj) :
    nervePartial F E a i (nerveY F E a j v) = 0 := by
  obtain ⟨V, hv⟩ := exists_label F (E := E) v
  rw [← inclusion_Y F V a j ⟨v, hv⟩, nervePartial_inclusion, stagePartial_coefficient,
    jackson_Y, map_zero]
  exact map_zero ((inclusion F V).app a).hom

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. All simplex
operators, including every codegeneracy, commute with differentiation. -/
theorem simplex_partial (E : (smoothAlgebras R).FullSubcategory) (θ : a ⟶ b) (i : Fin d)
    (x : (nerve F E).obj a) :
    (nerve F E).map θ (nervePartial F E a i x) = nervePartial F E b i ((nerve F E).map θ x) := by
  obtain ⟨V, y, rfl⟩ := exists_representative F a x
  erw [nervePartial_inclusion, simplex_inclusion_apply, simplex_inclusion_apply, nervePartial_inclusion]
  exact congrArg ((inclusion F V).app b) (envelopeMap_partial F (𝟙 E) V V (fun _ h => h) θ i y)

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Naturality on
all algebra maps, without a restriction on the image of the moving labels. -/
theorem nerveMap_partial (f : E ⟶ E') (a : SimplexCategory) (i : Fin d)
    (x : (nerve F E).obj a) :
    (nerveMap F f).app a (nervePartial F E a i x) =
      nervePartial F E' a i ((nerveMap F f).app a x) := by
  obtain ⟨V, y, rfl⟩ := exists_representative F a x
  obtain ⟨W, hw⟩ := exists_target F f V
  erw [nervePartial_inclusion, nerveMap_inclusion_apply F f V W hw,
    nerveMap_inclusion_apply F f V W hw, nervePartial_inclusion]
  exact congrArg ((inclusion F W).app a) (envelopeMap_partial F f V W hw (𝟙 a) i y)

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The colimit operators commute. -/
theorem nervePartial_commute (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i j : Fin d) : Function.Commute (nervePartial F E a i) (nervePartial F E a j) := by
  intro x
  obtain ⟨V, y, rfl⟩ := exists_representative F a x
  rw [nervePartial_inclusion, nervePartial_inclusion, nervePartial_inclusion, nervePartial_inclusion]
  exact congrArg ((inclusion F V).app a) (envelopePartial_commute (toric F V a)
    (indices F V a (.inl i)) (indices F V a (.inl j)) y)

section

private theorem factor_stage (V : generators F E) (a : SimplexCategory) (i : Fin d) :
    nerveFactor F E a i = (inclusion F V).app a
      (coefficient F V a (MvPolynomial.C h * MvPolynomial.X (indices F V a (.inl i)))) := by
  rw [nerveFactor, nervePolynomial, RingHom.comp_apply, nerveBase_of F V,
    basePolynomial, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]

end

/-- Paper: Complete proof of Corollary I.3.5.5.2, p. 109. Twisted Leibniz for
arbitrary pairs in the filtered colimit, using one common finite stage. -/
theorem nervePartial_mul (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x y : (nerve F E).obj a) :
    nervePartial F E a i (x * y) = nervePartial F E a i x * y +
      (x + nerveFactor F E a i * nervePartial F E a i x) * nervePartial F E a i y := by
  obtain ⟨V, s, t, rfl, rfl⟩ := common_stage F x y
  have hm (u v : (toric F V a).habiroEnvelope) :
      (inclusion F V).app a (u * v) = (inclusion F V).app a u * (inclusion F V).app a v :=
    map_mul ((inclusion F V).app a).hom u v
  have ha (u v : (toric F V a).habiroEnvelope) :
      (inclusion F V).app a (u + v) = (inclusion F V).app a u + (inclusion F V).app a v :=
    map_add ((inclusion F V).app a).hom u v
  rw [← hm, nervePartial_inclusion, nervePartial_inclusion, nervePartial_inclusion, factor_stage F V,
    ← hm, ← hm, ← ha, ← hm, ← ha]
  exact congrArg ((inclusion F V).app a)
    (envelopePartial_mul (toric F V a) (indices F V a (.inl i)) s t)

/-- The constant one has zero derivative. -/
theorem nervePartial_one (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) (i : Fin d) :
    nervePartial F E a i 1 = 0 := by
  have hz : jacksonPolynomial i 1 = 0 := by
    have hh : h ≠ 0 := by
      simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
    rw [mul_zero, jacksonPolynomial_difference, map_one, sub_self]
  rw [← map_one (nervePolynomial F E a), nervePartial_polynomial, hz, map_zero]

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Scaling on the
nerve as a Habiro algebra endomorphism. -/
def nerveShift (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory) (i : Fin d) :
    (nerve F E).obj a →ₐ[Habiro] (nerve F E).obj a where
  toFun x := x + nerveFactor F E a i * nervePartial F E a i x
  map_zero' := by rw [map_zero, mul_zero, add_zero]
  map_one' := by rw [nervePartial_one, mul_zero, add_zero]
  map_add' x y := by rw [map_add]; ring
  map_mul' x y := by rw [nervePartial_mul]; ring
  commutes' c := by
    have hz := map_smul (nervePartial F E a i) c 1
    rw [nervePartial_one, smul_zero, Algebra.smul_def, mul_one] at hz
    rw [hz, mul_zero, add_zero]

/-- The difference formula in every degree. -/
theorem nerveShift_apply (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (x : (nerve F E).obj a) :
    nerveShift F E a i x = x + nerveFactor F E a i * nervePartial F E a i x := by rfl

/-- Scaling fixes the moving labels, even base-valued ones. -/
theorem nerveShift_Y (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (j : Fin (a.len + 1)) (v : E.obj) :
    nerveShift F E a i (nerveY F E a j v) = nerveY F E a j v := by
  rw [nerveShift_apply, nervePartial_Y, mul_zero, add_zero]

/-- Scaling restricts to the usual polynomial dilation. -/
theorem nerveShift_polynomial (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (p : P[d]) :
    nerveShift F E a i (nervePolynomial F E a p) = nervePolynomial F E a (jacksonShift i p) := by
  rw [nerveShift_apply, nervePartial_polynomial, nerveFactor, ← map_mul,
    jacksonPolynomial_difference, map_sub, add_sub_cancel]

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The twisted
Leibniz rule over the common polynomial block. -/
theorem nervePartial_leibniz (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i : Fin d) (p : P[d]) (x : (nerve F E).obj a) :
    nervePartial F E a i (nervePolynomial F E a p * x) =
      nervePolynomial F E a (jacksonPolynomial i p) * x +
        nervePolynomial F E a (jacksonShift i p) * nervePartial F E a i x := by
  rw [nervePartial_mul, ← nerveShift_apply, nervePartial_polynomial, nerveShift_polynomial]

/-- Simplicial compatibility of the dilations. -/
theorem simplex_shift (E : (smoothAlgebras R).FullSubcategory) (θ : a ⟶ b) (i : Fin d)
    (x : (nerve F E).obj a) :
    (nerve F E).map θ (nerveShift F E a i x) = nerveShift F E b i ((nerve F E).map θ x) := by
  have he : (nerve F E).map θ (nerveFactor F E a i) = nerveFactor F E b i :=
    simplex_nerveBase F E θ _
  rw [nerveShift_apply, nerveShift_apply, map_add ((nerve F E).map θ).hom,
    map_mul ((nerve F E).map θ).hom, he, simplex_partial]

/-- Compatibility of the dilations with maps of smooth algebras. -/
theorem nerveMap_shift (f : E ⟶ E') (a : SimplexCategory) (i : Fin d)
    (x : (nerve F E).obj a) :
    (nerveMap F f).app a (nerveShift F E a i x) =
      nerveShift F E' a i ((nerveMap F f).app a x) := by
  have he : (nerveMap F f).app a (nerveFactor F E a i) = nerveFactor F E' a i :=
    nerveMap_nerveBase F f a _
  rw [nerveShift_apply, nerveShift_apply, map_add ((nerveMap F f).app a).hom,
    map_mul ((nerveMap F f).app a).hom, he, nerveMap_partial]

/-- Differentiation commutes with scaling in another direction. -/
theorem nervePartial_shift (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i j : Fin d) (hij : i ≠ j) (x : (nerve F E).obj a) :
    nervePartial F E a i (nerveShift F E a j x) =
      nerveShift F E a j (nervePartial F E a i x) := by
  have hs : jacksonShift i (MvPolynomial.C h * MvPolynomial.X j) =
      MvPolynomial.C h * MvPolynomial.X j := by
    rw [map_mul, show jacksonShift i (MvPolynomial.C h) = MvPolynomial.C h from
      (jacksonShift i).commutes h, jacksonShift, MvPolynomial.aeval_X, ite_eq_right (Ne.symm hij)]
  have hz : jacksonPolynomial i (MvPolynomial.C h * MvPolynomial.X j) = 0 := by
    have hh : h ≠ 0 := by
      simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
    rw [mul_zero, jacksonPolynomial_difference, hs, sub_self]
  rw [nerveShift_apply, map_add, nerveFactor, nervePartial_leibniz, hz, map_zero, zero_mul,
    zero_add, hs, nervePartial_commute F E a i j x, nerveShift_apply, nerveFactor]

/-- Dilations in all directions commute. -/
theorem nerveShift_commute (E : (smoothAlgebras R).FullSubcategory) (a : SimplexCategory)
    (i j : Fin d) : Function.Commute (nerveShift F E a i) (nerveShift F E a j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  intro x
  have hfix : nerveShift F E a i (nerveFactor F E a j) = nerveFactor F E a j := by
    rw [nerveFactor, nerveShift_polynomial, map_mul, show jacksonShift i (MvPolynomial.C h) =
      MvPolynomial.C h from (jacksonShift i).commutes h, jacksonShift,
      MvPolynomial.aeval_X, ite_eq_right (Ne.symm hij)]
  rw [nerveShift_apply F E a j x, map_add, map_mul, hfix,
    ← nervePartial_shift F E a j i (Ne.symm hij), nerveShift_apply F E a j]

end Masullo.ADII.Scholze.RelativeNerve
