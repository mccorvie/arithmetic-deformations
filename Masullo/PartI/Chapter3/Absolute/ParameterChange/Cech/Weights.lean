module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Section
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.JacksonAction
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
The inverse correction operators on actual toric coefficients. We clear
negative powers before summing, as in the framed Jackson action. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech

open Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "Ih" => Ideal.span {(h : S)}
local notation "hat(" B ")" => AdicCompletion (Ideal.span {algebraMap S B h}) B

section Operators

variable {T T' : Type} [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']

/-- The geometric sum in qγ, as an S-linear operator. -/
@[expose] def geometric (m : ℕ) (γ : Module.End S T) : Module.End S T :=
  ∑ j ∈ Finset.range m, (Polynomial.X ^ j : S) • γ ^ j

/-- The factor on the right of the equation determining the inverse
operator. The dilation power is nonzero precisely for negative b. -/
@[expose] def denominator (b : ℤ) (γ : Module.End S T) : Module.End S T :=
  qInt b.natAbs • γ ^ (-b).toNat

private theorem pow_map (f : T →ₗ[S] T') (γ : Module.End S T) (γ' : Module.End S T')
    (hf : ∀ x, γ' (f x) = f (γ x)) (m : ℕ) (x : T) :
    (γ' ^ m) (f x) = f ((γ ^ m) x) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hf]

private theorem geom_map (f : T →ₗ[S] T') (γ : Module.End S T) (γ' : Module.End S T')
    (hf : ∀ x, γ' (f x) = f (γ x)) (m : ℕ) (x : T) :
    geometric m γ' (f x) = f (geometric m γ x) := by
  simp only [geometric, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    pow_map f γ γ' hf]

private theorem denom_map (f : T →ₗ[S] T') (γ : Module.End S T) (γ' : Module.End S T')
    (hf : ∀ x, γ' (f x) = f (γ x)) (b : ℤ) (x : T) :
    denominator b γ' (f x) = f (denominator b γ x) := by
  rw [denominator, denominator, LinearMap.smul_apply, LinearMap.smul_apply, pow_map f γ γ' hf,
    map_smul]

private theorem lift_linear [IsAdicComplete Ih T] (f : Module.End S T) (a : T) (ha : IsUnit a)
    (hf : ∀ x, f x - a * x ∈ Ih • (⊤ : Submodule S T)) : Function.Bijective f := by
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  have huf (x : T) : x - u * f x ∈ Ih • (⊤ : Submodule S T) := by
    have hmem := hf x
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at hmem ⊢
    have hh := Ideal.mul_mem_left _ (-u) hmem
    rwa [neg_mul, mul_sub, ← mul_assoc, mul_comm u a, hu, one_mul, neg_sub] at hh
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply IsHausdorff.haus (inferInstance : IsHausdorff Ih T)
    intro n
    rw [SModEq.zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    induction n with
    | zero => exact ⟨x, Submodule.mem_top, by rw [pow_zero]; exact one_smul S x⟩
    | succ n ih =>
      obtain ⟨y, -, hy⟩ := ih
      have he := huf y
      rw [Submodule.ideal_span_singleton_smul] at he
      obtain ⟨z, -, hz⟩ := he
      refine ⟨z, Submodule.mem_top, ?_⟩
      change h ^ n • y = x at hy
      change h • z = y - u * f y at hz
      change h ^ (n + 1) • z = x
      rw [pow_succ, mul_smul, hz, smul_sub, ← mul_smul_comm, ← map_smul, hy, hx,
        mul_zero, sub_zero]
  · apply surjective_of_mkQ_comp_surjective (I := Ih)
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have he := hf (u * x)
    rw [← mul_assoc, hu, one_mul] at he
    exact ⟨u * x, SModEq.sub_mem.mpr he⟩

private theorem geom_bijective [IsAdicComplete Ih T] (b : ℤ) (hb : IsUnit (b : T))
    (γ : Module.End S T) (hγ : ∀ x, γ x - x ∈ (Ih).map (algebraMap S T)) :
    Function.Bijective (geometric b.natAbs γ) := by
  have hu : IsUnit (b.natAbs : T) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases le_total 0 b with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Int.cast_neg]
      exact hb.neg
  let π := Ideal.Quotient.mk ((Ih).map (algebraMap S T))
  have hq : π (algebraMap S T Polynomial.X) = 1 := by
    rw [← map_one π, Ideal.Quotient.eq, ← map_one (algebraMap S T), ← map_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self h)
  have hp (x : T) (j : ℕ) : π ((γ ^ j) x) = π x := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (Ideal.Quotient.eq.mpr (hγ _)).trans ih
  apply lift_linear _ _ hu
  intro x
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, ← Ideal.Quotient.eq]
  change π (geometric b.natAbs γ x) = π ((b.natAbs : T) * x)
  simp only [geometric, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [Algebra.smul_def, map_sum, map_mul, map_pow, hq, hp, one_pow, one_mul, Finset.sum_const, Finset.card_range,
    map_natCast]
  rfl

end Operators

section Toric

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- The dilation of one toric coordinate, in the form supplied by the
completed twisted Leibniz rule of Lemma I.1.5.1.1. -/
def shift (i : Fin e) : Module.End S U.coeff :=
  1 + h • (U.polynomial (MvPolynomial.X i) • U.partialOp i)

/-- The dilation is the identity modulo h. -/
theorem shift_apply (i : Fin e) (x : U.coeff) :
    shift U i x = x + h • (U.polynomial (MvPolynomial.X i) * U.partialOp i x) := by
  rfl

/-- Invertibility of the cleared geometric operator on the actual toric ring. -/
theorem geometric_bijective (b : ℤ) (hb : IsUnit (b : U.coeff)) (i : Fin e) :
    Function.Bijective (geometric b.natAbs (shift U i)) := by
  have : IsAdicComplete Ih U.coeff := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := U.coeff) Ih U.coeff).mp
    rw [Ideal.map_span, Set.image_singleton]
    exact Parameter.complete U
  refine geom_bijective b hb _ fun x => ?_
  rw [shift_apply, add_sub_cancel_left, Ideal.map_span, Set.image_singleton, Algebra.smul_def]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- Paper: Proposition I.3.5.2.2, p. 101. The inverse of the operator Uᵢ on
completed toric coefficients, defined without dividing by a coordinate. -/
def inverse (b : ℤ) (hb : IsUnit (b : U.coeff)) (i : Fin e) : Module.End S U.coeff :=
  (LinearEquiv.ofBijective _ (geometric_bijective U b hb i)).symm.toLinearMap.comp
    (denominator b (shift U i))

/-- Cleared equation determining the inverse on a coefficient. -/
theorem inverse_spec (b : ℤ) (hb : IsUnit (b : U.coeff)) (i : Fin e) (x : U.coeff) :
    geometric b.natAbs (shift U i) (inverse U b hb i x) = denominator b (shift U i) x :=
  (LinearEquiv.ofBijective _ (geometric_bijective U b hb i)).apply_symm_apply _

/-- Intertwining dilations suffices to intertwine the inverse correction.
The source and target may have different numbers of variables. -/
theorem inverse_map {e' : ℕ} {R' : Type} [CommRing R'] [Algebra S R']
    (V : ToricPresentation e' R') (b : ℤ) (hU : IsUnit (b : U.coeff)) (hV : IsUnit (b : V.coeff))
    (f : U.coeff →ₗ[S] V.coeff) (i : Fin e) (j : Fin e')
    (hf : ∀ x, shift V j (f x) = f (shift U i x)) (x : U.coeff) :
    inverse V b hV j (f x) = f (inverse U b hU i x) := by
  apply (geometric_bijective V b hV j).injective
  rw [inverse_spec, geom_map _ _ _ hf, inverse_spec, denom_map _ _ _ hf]

/-- The twisted product rule on the toric ring, with the above dilation. -/
theorem partial_mul (i : Fin e) (x y : U.coeff) :
    U.partialOp i (x * y) = U.partialOp i x * y + shift U i x * U.partialOp i y := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  have he : shift U i x =
      x + U.polynomial (MvPolynomial.C h * MvPolynomial.X i) * U.partialOp i x := by
    rw [shift_apply, Algebra.smul_def, map_mul, mul_assoc]
    rfl
  rw [he]
  exact c.jacksonCcD_mul U.toric i x y

/-- Partial derivatives of the actual toric presentation coordinates. -/
theorem partial_variable (i j : Fin e) :
    U.partialOp i (U.polynomial (MvPolynomial.X j)) = if j = i then 1 else 0 := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩
  let Y := OrderRing.localD U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let B := U.toAmbient.Bf U.J
  let P := MvPolynomial (Fin e) S
  have hp (p : P) : U.partialOp i (U.polynomial p) = U.polynomial (jacksonPolynomial i p) := by
    change c.jacksonCcD U.toric i (Y.HSystem.of (algebraMap P (completed B) p)) =
      Y.HSystem.of (algebraMap P (completed B) (jacksonPolynomial i p))
    rw [c.jacksonCcD_of, c.jacksonD_coeff]
  rw [hp]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl, ← pow_one (MvPolynomial.X i : MvPolynomial (Fin e) S), jacksonPolynomial_X_pow]
    simp only [qInt_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, map_one,
      mul_one]
  · have hm (m : Fin e →₀ ℕ) (a : S) : jacksonPolynomial i (MvPolynomial.monomial m a) =
        qInt (m i) • MvPolynomial.monomial (m - Finsupp.single i 1) a :=
      Finsupp.lsum_single S (fun d : Fin e →₀ ℕ =>
        qInt (d i) • MvPolynomial.monomial (d - Finsupp.single i 1)) m a
    rw [ite_eq_right hji, MvPolynomial.X, hm, Finsupp.single_eq_of_ne' hji,
      qInt_eq_sum, Finset.range_zero, Finset.sum_empty, zero_smul, map_zero]

private theorem partial_commute (i j : Fin e) (x : U.coeff) :
    U.partialOp i (U.partialOp j x) = U.partialOp j (U.partialOp i x) :=
  (CompletionPair.localPolynomial U.toPresentation ⟨_, ⟨AlgEquiv.refl⟩⟩).jacksonCcD_commute
    U.toric i j x

private theorem shift_other {i j : Fin e} (hij : j ≠ i) (x : U.coeff) :
    shift U i (U.polynomial (MvPolynomial.X j) * x) =
      U.polynomial (MvPolynomial.X j) * shift U i x := by
  have hx : shift U i (U.polynomial (MvPolynomial.X j)) = U.polynomial (MvPolynomial.X j) := by
    rw [shift_apply, partial_variable, ite_eq_right hij, mul_zero, smul_zero, add_zero]
  rw [shift_apply, partial_mul, hx, partial_variable, ite_eq_right hij, zero_mul, zero_add,
    shift_apply, mul_add, mul_smul_comm, mul_left_comm]

/-- Derivatives in different variables commute with the toric dilation. -/
theorem partial_shift {i j : Fin e} (hij : j ≠ i) (x : U.coeff) :
    shift U j (U.partialOp i x) = U.partialOp i (shift U j x) := by
  rw [shift_apply, shift_apply, map_add, map_smul, partial_mul, partial_variable, ite_eq_right hij,
    zero_mul, zero_add, shift_apply, partial_variable, ite_eq_right hij, mul_zero, smul_zero,
    add_zero, partial_commute U i j]

private theorem shift_commute (i j : Fin e) (x : U.coeff) :
    shift U j (shift U i x) = shift U i (shift U j x) := by
  by_cases hji : j = i
  · rw [hji]
  rw [shift_apply U i, map_add, map_smul, shift_other U (Ne.symm hji), partial_shift U hji,
    shift_apply U i]

private theorem inverse_commute (b : ℤ) (hb : IsUnit (b : U.coeff)) (i j : Fin e) :
    Commute (inverse U b hb i) (inverse U b hb j) := by
  apply LinearMap.ext
  intro x
  exact inverse_map U U b hb hb (inverse U b hb j) i i
    (fun z => (inverse_map U U b hb hb (shift U i) j j (shift_commute U i j) z).symm) x

variable {l n : ℕ}

/-- Paper: Proposition I.3.5.2.2, p. 101. Place the inverse factors in the
directions selected by r, using only the exterior indices in J. -/
def weight (b : ℤ) (hb : IsUnit (b : U.coeff)) (r : Fin l → Fin e)
    (J : Fin n ↪o Fin l) : Module.End S U.coeff :=
  (Finset.univ.image J).noncommProd (fun i => inverse U b hb (r i))
    (fun i _ j _ _ => inverse_commute U b hb (r i) (r j))

theorem weight_zero (b : ℤ) (hb : IsUnit (b : U.coeff)) (r : Fin l → Fin e)
    (J : Fin 0 ↪o Fin l) : weight U b hb r J = 1 := by
  simp only [weight, Finset.univ_eq_empty, Finset.image_empty, Finset.noncommProd_empty]

private theorem omitted (J : Fin (n+1) ↪o Fin l) (j : Fin (n+1)) :
    J j ∉ Finset.univ.image (j.succAboveOrderEmb.trans J) := by
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  exact Fin.succAbove_ne j i (J.injective hi)

/-- Separate one factor from the product on an ordered symbol. -/
theorem weight_omit (b : ℤ) (hb : IsUnit (b : U.coeff)) (r : Fin l → Fin e)
    (J : Fin (n+1) ↪o Fin l) (j : Fin (n+1)) :
    weight U b hb r J =
      weight U b hb r (j.succAboveOrderEmb.trans J) * inverse U b hb (r (J j)) := by
  have hJ : Finset.univ.image J =
      insert (J j) (Finset.univ.image (j.succAboveOrderEmb.trans J)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hkj : k = j
      · exact Or.inl (congrArg J hkj)
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
      exact Or.inr ⟨l, rfl⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨j, rfl⟩
      · exact ⟨j.succAbove k, rfl⟩
  refine (congrArg (fun t : Finset (Fin l) =>
    t.noncommProd (fun i => inverse U b hb (r i))
      (fun i _ k _ _ => inverse_commute U b hb (r i) (r k))) hJ).trans ?_
  exact Finset.noncommProd_insert_of_notMem' _ _ (fun i => inverse U b hb (r i))
    (fun i _ k _ _ => inverse_commute U b hb (r i) (r k)) (omitted J j)

/-- The derivative for the omitted index commutes with the other factors. -/
theorem partial_weight (b : ℤ) (hb : IsUnit (b : U.coeff)) (r : Fin l → Fin e)
    (hr : Function.Injective r) (J : Fin (n+1) ↪o Fin l) (j : Fin (n+1)) :
    Commute (U.partialOp (r (J j))) (weight U b hb r (j.succAboveOrderEmb.trans J)) := by
  apply Finset.noncommProd_commute
  intro i hi
  have hne : r i ≠ r (J j) := fun he => omitted J j (hr he ▸ hi)
  exact LinearMap.ext fun x =>
    (inverse_map U U b hb hb (U.partialOp (r (J j))) _ _ (partial_shift U hne) x).symm

/-- The correction on forms is natural for maps intertwining the chosen dilations. -/
theorem weight_map {e' : ℕ} {R' : Type} [CommRing R'] [Algebra S R']
    (V : ToricPresentation e' R') (b : ℤ) (hU : IsUnit (b : U.coeff)) (hV : IsUnit (b : V.coeff))
    (f : U.coeff →ₗ[S] V.coeff) (r : Fin l → Fin e) (r' : Fin l → Fin e')
    (hf : ∀ i x, shift V (r' i) (f x) = f (shift U (r i) x)) (J : Fin n ↪o Fin l)
    (x : U.coeff) :
    weight V b hV r' J (f x) = f (weight U b hU r J x) := by
  induction n generalizing x with
  | zero => rw [weight_zero, weight_zero]; rfl
  | succ n ih =>
    rw [weight_omit V b hV r' J 0, weight_omit U b hU r J 0, mul_apply_eq_comp, mul_apply_eq_comp,
      inverse_map U V b hU hV f _ _ (hf (J 0)), ih]

end Toric

section Frame

variable (A : SmoothZ) {d k n : ℕ} (b : ℤ)
local notation "R" => S ⊗[ℤ] A.obj
variable (P : FramedPresentation d k (S ⊗[ℤ] A.obj))

/-- Invertibility on the constant algebra implies invertibility on the
actual toric coefficients via the completed section. -/
theorem unit (hb : IsUnit (b : A.obj)) : IsUnit (b : P.presentation.coeff) := by
  have hu := (JacksonAction.unit A b hb).map P.sectionQ
  rwa [map_intCast] at hu

private theorem section_shift (i : Fin d) (x : hat(R)) :
    shift P.presentation (Fin.castAdd k i) (P.sectionQ x) = P.sectionQ (P.shift i x) := by
  have he : P.shift i x = x + h • (P.t i * P.partialOp i x) := by
    rw [Algebra.smul_def, ← mul_assoc, P.partial_difference, add_sub_cancel]
  rw [shift_apply, P.partial_sectionQ, he, map_add, map_smul, map_mul, sectionQ_t]

private theorem section_inverse (hb : IsUnit (b : A.obj)) (i : Fin d) (x : hat(R)) :
    inverse P.presentation b (unit A b P hb) (Fin.castAdd k i) (P.sectionQ x) =
      P.sectionQ (JacksonAction.inverse P.toEtaleFrame b (JacksonAction.unit A b hb) i x) := by
  let f := P.sectionQ.toLinearMap
  let γ := (P.shift i).toLinearMap
  let γ' := shift P.presentation (Fin.castAdd k i)
  have hf : ∀ z, γ' (f z) = f (γ z) := section_shift A P i
  apply (geometric_bijective P.presentation b (unit A b P hb) (Fin.castAdd k i)).injective
  rw [inverse_spec]
  refine (denom_map f γ γ' hf b x).trans ?_
  let y := JacksonAction.inverse P.toEtaleFrame b (JacksonAction.unit A b hb) i x
  refine Eq.trans ?_ (geom_map f γ γ' hf b.natAbs y).symm
  apply congrArg f
  have hd : denominator b γ x = JacksonAction.denominator P.toEtaleFrame b i x := by
    rw [denominator, LinearMap.smul_apply, pow_apply_eq_iterate, Algebra.smul_def,
      JacksonAction.denominator_apply]
    rfl
  have hg : geometric b.natAbs γ y = JacksonAction.geometric P.toEtaleFrame b.natAbs i y := by
    rw [geometric, LinearMap.sum_apply, JacksonAction.geometric_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, pow_apply_eq_iterate, Algebra.smul_def, map_pow]
    rfl
  rw [hd, hg]
  exact (JacksonAction.inverse_spec P.toEtaleFrame b (JacksonAction.unit A b hb) i x).symm

/-- Paper: Proposition I.3.5.2.2, p. 101. All inverse operators on a pure
parameter symbol commute with the coefficient comparison. -/
theorem section_weight (hb : IsUnit (b : A.obj)) (J : Fin n ↪o Fin d) (x : hat(R)) :
    weight P.presentation b (unit A b P hb) id
      (J.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) (P.sectionQ x) =
        P.sectionQ (JacksonAction.weight P.toEtaleFrame b (JacksonAction.unit A b hb) J x) := by
  induction n generalizing x with
  | zero => rw [weight_zero, JacksonAction.weight_zero]; rfl
  | succ n ih =>
    rw [weight_omit _ _ _ _ _ 0, JacksonAction.weight_omit _ _ _ J 0,
      mul_apply_eq_comp, mul_apply_eq_comp]
    erw [section_inverse A b P hb (J 0) x]
    exact ih ((0 : Fin (n+1)).succAboveOrderEmb.trans J) _

/-- Paper: Equation (I.3.2.3.1), p. 86 and Proposition I.3.5.2.2, p. 101.
On the actual L → K comparison, every coefficient of the toric action
agrees with the action on the framed Jackson complex. The auxiliary symbols
vanish on both sides. -/
theorem comparison_apply (hb : IsUnit (b : A.obj))
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    (s : IntegralOp P.presentation (qPow b)) (x : P.L.X n)
    (J : Fin n ↪o Fin (d+k)) :
    weight P.presentation b (unit A b P hb) id J (s.s (P.comparison.f n x J)) =
      P.comparison.f n (fun I => JacksonAction.onSymbol A b hb P.toEtaleFrame I (x I)) J := by
  by_cases hJ : ∀ i, (J i).val < d
  · let I := OrderEmbedding.ofStrictMono (fun i => (J i).castLT (hJ i))
      (fun _ _ h => J.strictMono h)
    have he : I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k)) = J := by ext i; rfl
    erw [← he, P.comparison_coord, P.comparison_coord, sectionQ_apply A P hc b hb s,
      JacksonAction.onSymbol_apply]
    exact section_weight A b P hb I _
  · have ha : ∃ i, d ≤ (J i).val := by simpa only [not_forall, Nat.not_lt] using hJ
    erw [P.comparison_aux _ _ _ ha, P.comparison_aux _ _ _ ha, map_zero, map_zero]
    rfl

end Frame

end Masullo.ADII.Scholze.QPowerCech
