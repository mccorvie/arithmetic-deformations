module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.RingTheory.DeltaRing.Completion
import Masullo.ArithmeticDeformations.IV.Sec5_RelativeFrob_Imports

/-!
# Relative Frobenius on the crystalline fibre

ADIV v1, Theorem 5.1.2, pp. 28–29 (TeX `thm:p-comparison`, lines 1572–1626).
To implement the relative Frobenius step on p. 29, adjoin variables whose
Frobenius images are the specified coordinates and all their δ-iterates.
The coefficient map uses constant polynomials, with no Frobenius twist.
The calculation is degreewise and allows arbitrary repeated coordinates.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.RelativeFrob

open MvPolynomial TauCeti TauCeti.DeltaRing

universe u

section Cancellation

variable {A : Type*} [CommRing A]

-- If b is regular modulo (a) + I, a stays regular after adjoining b to I.
private theorem cancel_insert {a b : A} {I : Ideal A}
    (ha : ∀ x, a * x ∈ I → x ∈ I)
    (hb : ∀ z, b * z ∈ Ideal.span {a} ⊔ I → z ∈ Ideal.span {a} ⊔ I)
    (x : A) (hx : a * x ∈ Ideal.span {b} ⊔ I) : x ∈ Ideal.span {b} ⊔ I := by
  obtain ⟨z, i, hi, he⟩ := Ideal.mem_span_singleton_sup.mp hx
  have hz := hb z (Ideal.mem_span_singleton_sup.mpr ⟨x, -i, I.neg_mem hi, by
    rw [mul_comm x, ← he, add_neg_cancel_right, mul_comm]⟩)
  obtain ⟨c, j, hj, rfl⟩ := Ideal.mem_span_singleton_sup.mp hz
  refine Ideal.mem_span_singleton_sup.mpr ⟨c, x - c * b, ha _ ?_, add_sub_cancel _ _⟩
  rw [mul_sub, ← he, add_mul, mul_comm c a, mul_assoc, add_assoc, add_sub_cancel_left]
  exact I.add_mem (I.mul_mem_right _ hj) hi

private theorem cancel_range {W : Type*} (r : W → A) (a : A)
    (h : ∀ (s : Finset W) (x : A), a * x ∈ Ideal.span (r '' (s : Set W)) →
      x ∈ Ideal.span (r '' (s : Set W))) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.range r)) a) := by
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hz
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.span_mono (Set.image_subset_range r c.support) (h c.support x ?_)
  rw [← hc, Finsupp.sum]
  exact Ideal.sum_mem _ fun w hw => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w, hw, rfl⟩)

end Cancellation

section Fresh

variable {A : Type*} [CommRing A] {W : Type*}

private theorem polynomial_regular (p : ℕ) (hp : IsLeftRegular (p : A)) :
    IsLeftRegular (p : MvPolynomial W A) := by
  rw [← map_natCast (C (σ := W) (R := A))]
  intro f g h
  apply MvPolynomial.ext
  intro m
  apply hp
  exact (coeff_C_mul m _ f).symm.trans
    ((congrArg (fun b : MvPolynomial W A => b.coeff m) h).trans (coeff_C_mul m _ g))

-- As in the variable test in ADIV §2, evaluate at the original variable to
-- recover the quotient map. This tests regularity without choosing a basis.
private theorem cancel_fresh (p : ℕ) (hp : p ≠ 0) (y : W → A)
    (t : W → MvPolynomial W A) (s : Set W) (w : W) (hw : w ∉ s) :
    let r := fun i => X i ^ p + (p : MvPolynomial W A) * t i - C (y i)
    let J := Ideal.span {(p : MvPolynomial W A)} ⊔ Ideal.span (r '' s)
    ∀ z, r w * z ∈ J → z ∈ J := by
  classical
  intro r J
  let q := Ideal.Quotient.mk J
  let F := eval₂Hom (Polynomial.C.comp (q.comp C))
    (fun i => if i = w then Polynomial.X else Polynomial.C (q (X i)))
  have recover : (Polynomial.evalRingHom (q (X w))).comp F = q := by
    apply ringHom_ext
    · intro a
      change Polynomial.eval _ (eval₂Hom _ _ (C a)) = _
      rw [eval₂Hom_C]
      exact Polynomial.eval_C
    · intro i
      change Polynomial.eval _ (eval₂Hom _ _ (X i)) = _
      rw [eval₂Hom_X']
      split_ifs with h
      · subst i
        exact Polynomial.eval_X
      · exact Polynomial.eval_C
  have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have hF : F p = 0 := by
    rw [map_natCast, ← map_natCast Polynomial.C, ← map_natCast q, hq, map_zero]
  have formula (i : W) : F (r i) = F (X i) ^ p - Polynomial.C (q (C (y i))) := by
    dsimp only [r]
    rw [map_sub, map_add, map_mul, map_pow, hF, zero_mul, add_zero]
    exact congrArg (_ - ·) (eval₂Hom_C _ _ _)
  have hJ : J ≤ RingHom.ker F := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hF))
      (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, hi, rfl⟩
    have hiw : i ≠ w := fun e => hw (e ▸ hi)
    have hqi : q (r i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.subset_span ⟨i, hi, rfl⟩))
    dsimp only [r] at hqi
    rw [map_sub, map_add, map_mul, map_pow, hq, zero_mul, add_zero] at hqi
    have hxi : F (X i) = Polynomial.C (q (X i)) :=
      (eval₂Hom_X' _ _ _).trans (ite_eq_right hiw)
    apply RingHom.mem_ker.mpr
    rw [formula, hxi, ← map_pow, ← map_sub, hqi, map_zero]
  have hr : IsLeftRegular (F (r w)) := by
    have hxw : F (X w) = Polynomial.X := (eval₂Hom_X' _ _ _).trans (ite_eq_left rfl)
    rw [formula, hxw]
    exact (Polynomial.monic_X_pow_sub_C _ hp).isRegular.left
  intro z hz
  have hz' := RingHom.mem_ker.mp (hJ hz)
  rw [map_mul] at hz'
  have he := isLeftRegular_iff_right_eq_zero_of_mul.mp hr _ hz'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q z = 0
  rw [← recover, RingHom.comp_apply, he, map_zero]

private theorem regular_family (p : ℕ) (hp : p ≠ 0) (ha : IsLeftRegular (p : A))
    (y : W → A) (t : W → MvPolynomial W A) :
    IsLeftRegular (p : MvPolynomial W A ⧸
      Ideal.span (Set.range fun w => X w ^ p + (p : MvPolynomial W A) * t w - C (y w))) := by
  classical
  let r := fun w => X w ^ p + (p : MvPolynomial W A) * t w - C (y w)
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span (Set.range r)))]
  apply cancel_range
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    exact isLeftRegular_iff_right_eq_zero_of_mul.mp (polynomial_regular p ha)
  | @insert w s hw ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    exact cancel_insert ih (cancel_fresh p hp y t s w hw)

end Fresh

section Reduction

variable {A B : Type*} [CommRing A] [CommRing B] (p : ℕ)

local notation:max "pI" T:arg => Ideal.span {(p : T)}

private theorem ker_mk_comp (f : A →+* B) (hf : Function.Surjective f)
    (I : Ideal A) (J : Ideal B) (h : I.map f = J) :
    RingHom.ker ((Ideal.Quotient.mk J).comp f) = I ⊔ RingHom.ker f := by
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← h, Ideal.comap_map_of_surjective f hf,
    RingHom.ker_eq_comap_bot]

-- Compare the two orders of imposing the relations and reducing coefficients.
private theorem reduce_quotient (f : A →+* B) (hf : Function.Surjective f)
    (hk : RingHom.ker f = pI A) (I : Ideal A) (J : Ideal B) (h : I.map f = J) :
    ∃ e : (A ⧸ I) ⧸ pI (A ⧸ I) ≃+* B ⧸ J,
      ∀ a, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk J (f a) := by
  let g := (Ideal.Quotient.mk (pI (A ⧸ I))).comp (Ideal.Quotient.mk I)
  let k := (Ideal.Quotient.mk J).comp f
  have hg : Function.Surjective g :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hk' : Function.Surjective k := Ideal.Quotient.mk_surjective.comp hf
  have he : RingHom.ker g = RingHom.ker k := by
    have hmap : (pI A).map (Ideal.Quotient.mk I) = pI (A ⧸ I) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [ker_mk_comp _ Ideal.Quotient.mk_surjective _ _ hmap, Ideal.mk_ker,
      ker_mk_comp f hf I J h, hk, sup_comm]
  refine ⟨(RingHom.quotientKerEquivOfSurjective hg).symm.trans
    ((Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective hk')), fun a => ?_⟩
  change RingHom.quotientKerEquivOfSurjective hk' (Ideal.quotEquivOfEq he
    ((RingHom.quotientKerEquivOfSurjective hg).symm (g a))) = k a
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

local notation "H" => AdicCompletion (pI A) A

private theorem reduce_completion :
    ∃ e : H ⧸ pI H ≃+* A ⧸ pI A,
      ∀ a, e (Ideal.Quotient.mk _ (algebraMap A H a)) = Ideal.Quotient.mk _ a := by
  let f := (AdicCompletion.evalOneₐ (pI A)).toRingHom
  have hf : Function.Surjective f := AdicCompletion.evalOneₐ_surjective _
  have h : pI H = RingHom.ker f := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
      Ideal.map_span, Set.image_singleton, map_natCast]
  refine ⟨(Ideal.quotEquivOfEq h).trans (RingHom.quotientKerEquivOfSurjective hf), fun a => ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

end Reduction

section Presentation

variable (p : ℕ) {A : Type u} [CommRing A] [DeltaRing p A] {V : Type u} (y : V → A)

local notation "P" => MvPolynomial (V × ℕ) A
local notation:max "pI" T:arg => Ideal.span {(p : T)}
local notation "k" => A ⧸ pI A

/-- The equation identifying the Frobenius of a variable with a coefficient.
Only the variables on the left are subjected to relative Frobenius. -/
@[expose] def relation (w : V × ℕ) : P :=
  X w ^ p + (p : P) * X (w.1, w.2 + 1) - C ((delta p)^[w.2] (y w.1))

/-- Defining ideal of the uncompleted relative Frobenius extension. -/
@[expose] def relations : Ideal P :=
  Ideal.span (Set.range (relation p y))

local notation "I" => relations p y
local notation "U₀" => P ⧸ I
local notation "U" => AdicCompletion (pI U₀) U₀

/-- The polynomial map into the p-completed relative Frobenius extension. -/
@[expose] def ofPolynomial : P →+* U :=
  (algebraMap U₀ U).comp (Ideal.Quotient.mk I)

/-- Coefficients are included via constant polynomials, without a Frobenius twist. -/
@[expose] def coeffMap : A →+* U :=
  (ofPolynomial p y).comp C

/-- The labelled variable of order `j` in the completed ring. -/
@[expose] def variableAt (i : V) (j : ℕ) : U :=
  ofPolynomial p y (X (i, j))

/-- Image of an arbitrary polynomial under the defining map. -/
theorem ofPolynomial_apply (f : P) :
    ofPolynomial p y f = algebraMap U₀ U (Ideal.Quotient.mk I f) := rfl

theorem ofPolynomial_C (a : A) : ofPolynomial p y (C a) = coeffMap p y a := rfl

theorem ofPolynomial_X (w : V × ℕ) :
    ofPolynomial p y (X w) = variableAt p y w.1 w.2 := rfl

/-- The equations hold in the completed ring, including at order zero. -/
theorem variableAt_pow_add (i : V) (j : ℕ) :
    variableAt p y i j ^ p + (p : U) * variableAt p y i (j + 1) =
      coeffMap p y ((delta p)^[j] (y i)) := by
  have h : ofPolynomial p y (relation p y (i, j)) = 0 := by
    rw [ofPolynomial_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (show relation p y (i, j) ∈ I from Ideal.subset_span (Set.mem_range_self _)), map_zero]
  rw [relation, map_sub, map_add, map_pow, map_mul, map_natCast, sub_eq_zero] at h
  exact h

/-- Multiplication by p is injective on the uncompleted quotient. The proof
uses finite sets of equations in the full polynomial ring. -/
theorem regular_quotient [hp : Fact p.Prime] (ha : IsLeftRegular (p : A)) :
    IsLeftRegular (p : U₀) :=
  regular_family p hp.out.ne_zero ha (fun w : V × ℕ => (delta p)^[w.2] (y w.1))
    (fun w => X (w.1, w.2 + 1))

/-- Multiplication by p stays injective on the completed extension. -/
theorem regular_completion [Fact p.Prime] (ha : IsLeftRegular (p : A)) :
    IsLeftRegular (p : U) := by
  simpa only [map_natCast] using
    (isLeftRegular_iff_isRegular.mp (regular_quotient p y ha)).adicCompletion.left

/-- Completeness for the intrinsic ideal generated by p. -/
theorem complete : IsAdicComplete (pI U) U := by
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
    AdicCompletion.isAdicComplete_self (pI U₀) (Submodule.fg_span_singleton _)

/-- Coefficients of the root equations on the special fibre. -/
@[expose] def ybar (w : V × ℕ) : k :=
  Ideal.Quotient.mk (pI A) ((delta p)^[w.2] (y w.1))

local notation "J" => Ideal.span (Set.range fun w => X w ^ p - C (ybar p y w))
local notation "D" => MvPolynomial (V × ℕ) k ⧸ J
local notation "red" => MvPolynomial.map (σ := V × ℕ) (Ideal.Quotient.mk (pI A))

/-- Reducing the defining ideal drops the next-variable terms. -/
theorem map_relations : (I).map (red) = J := by
  have hz : (p : k) = 0 := (map_natCast (Ideal.Quotient.mk (pI A)) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hz' : (p : MvPolynomial (V × ℕ) k) = 0 := by
    rw [← map_natCast (C (R := k)), hz, map_zero]
  rw [relations, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext w
  rw [Function.comp_apply, relation, map_sub, map_add, map_pow, map_mul, map_natCast,
    hz', zero_mul, add_zero, map_X, map_C]
  rfl

private theorem exists_quotientModPEquiv :
    ∃ e : U₀ ⧸ pI U₀ ≃+* D, ∀ f : P,
      e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I f)) = Ideal.Quotient.mk J (red f) := by
  apply reduce_quotient p (red) (map_surjective _ Ideal.Quotient.mk_surjective) _ I J
    (map_relations p y)
  rw [ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]

/-- Reduction of the uncompleted quotient in the literal root presentation. -/
def quotientModPEquiv : U₀ ⧸ pI U₀ ≃+* D :=
  (exists_quotientModPEquiv p y).choose

theorem quotientModPEquiv_apply (f : P) :
    quotientModPEquiv p y (Ideal.Quotient.mk _ (Ideal.Quotient.mk I f)) =
      Ideal.Quotient.mk J (red f) :=
  (exists_quotientModPEquiv p y).choose_spec f

/-- Reduction of the completed extension. This needs no regularity or
independence assumption on the coefficients. -/
def modPEquiv : U ⧸ pI U ≃+* D :=
  (reduce_completion (A := U₀) p).choose.trans (quotientModPEquiv p y)

theorem modPEquiv_apply (f : P) :
    modPEquiv p y (Ideal.Quotient.mk _ (ofPolynomial p y f)) = Ideal.Quotient.mk J (red f) := by
  rw [modPEquiv, RingEquiv.trans_apply, ofPolynomial_apply,
    (reduce_completion (A := U₀) p).choose_spec, quotientModPEquiv_apply]

/-- The coefficient action on the special fibre is ordinary reduction. -/
theorem modPEquiv_coeff (a : A) :
    modPEquiv p y (Ideal.Quotient.mk _ (coeffMap p y a)) =
      Ideal.Quotient.mk J (C (Ideal.Quotient.mk (pI A) a)) := by
  rw [← ofPolynomial_C, modPEquiv_apply, map_C]

/-- The reduction equivalence preserves every labelled variable. -/
theorem modPEquiv_variable (i : V) (j : ℕ) :
    modPEquiv p y (Ideal.Quotient.mk _ (variableAt p y i j)) =
      Ideal.Quotient.mk J (X (i, j)) := by
  simpa only [ofPolynomial_X, map_X] using modPEquiv_apply p y (X (i, j))

end Presentation

section Delta

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
    (V : Type u)

local notation "P" => MvPolynomial (V × ℕ) A

-- Put the free δ-structure directly on the same polynomial ring as the
-- presentation. The endomorphism used here is absolute Frobenius on P.
private theorem exists_polynomialDelta (h : IsLeftRegular (p : A)) :
    ∃ _ : DeltaRing p P, IsDeltaMap p (C : A →+* P) ∧
      ∀ w : V × ℕ, delta p (X w : P) = X (w.1, w.2 + 1) := by
  let φ : P →+* P := eval₂Hom (C.comp (DeltaRing.frobenius p A))
    (fun w => X w ^ p + (p : P) * X (w.1, w.2 + 1))
  have hC (a : A) : φ (C a) = C (DeltaRing.frobenius p A a) := eval₂Hom_C ..
  have hX (w : V × ℕ) : φ (X w) = X w ^ p + (p : P) * X (w.1, w.2 + 1) :=
    eval₂Hom_X' ..
  have hφ : IsFrobeniusLift p φ := by
    refine ⟨frobenius_congruence (RingHom.id P) φ (fun a => ?_) (fun w => ?_)⟩
    · rw [hC, RingHom.id_apply, frobenius_apply, map_add, map_mul, map_pow,
        map_natCast, add_sub_cancel_left]
      exact dvd_mul_right _ _
    · rw [hX, RingHom.id_apply, add_sub_cancel_left]
      exact dvd_mul_right _ _
  have hr : IsRegular (p : P) := isLeftRegular_iff_isRegular.mp (polynomial_regular p h)
  let := ofFrobeniusLift hr φ hφ
  refine ⟨ofFrobeniusLift hr φ hφ, ?_, fun w => ?_⟩
  · rw [isDeltaMap_iff_comp_frobenius hr, frobenius_ofFrobeniusLift]
    exact RingHom.ext fun a => (hC a).symm
  · apply hr.left
    change (p : P) * _ = (p : P) * _
    rw [natCast_mul_delta_ofFrobeniusLift, hX, add_sub_cancel_left]

/-- The δ-structure on the polynomial ring over a p-regular δ-ring with
`δ(X(i,j)) = X(i,j+1)`. -/
@[instance_reducible] def polynomialDelta (ha : IsLeftRegular (p : A)) : DeltaRing p P :=
  (exists_polynomialDelta p V ha).choose

theorem polynomialDelta_C (ha : IsLeftRegular (p : A)) :
    letI := polynomialDelta p V ha
    IsDeltaMap p (C : A →+* P) :=
  (exists_polynomialDelta p V ha).choose_spec.1

theorem polynomialDelta_X (ha : IsLeftRegular (p : A)) (w : V × ℕ) :
    letI := polynomialDelta p V ha
    delta p (X w : P) = X (w.1, w.2 + 1) :=
  (exists_polynomialDelta p V ha).choose_spec.2 w

-- Subtraction in a δ-ring has a correction term even when p = 2.
private theorem delta_difference_mem {T : Type*} [CommRing T] [DeltaRing p T]
    {J : Ideal T} {x z : T} (h : x - z ∈ J) (h' : delta p x - delta p z ∈ J) :
    delta p (x - z) ∈ J := by
  have eq := delta_add (p := p) (x - z) z
  rw [sub_add_cancel, add_right_comm] at eq
  rw [eq, add_sub_cancel_right] at h'
  simpa only [add_sub_cancel_right] using J.sub_mem h' (addCorrection_mem_of_mem_left (p := p) z h)

variable {V} (y : V → A)

local notation "I" => relations p y
local notation "U₀" => P ⧸ I
local notation "pU₀" => Ideal.span {(p : U₀)}
local notation "U" => AdicCompletion pU₀ U₀

/-- The literal ideal of relations is δ-stable. For each generator the
difference of the two δ-images is the next relation. -/
theorem delta_mem_relations (ha : IsLeftRegular (p : A)) :
    letI := polynomialDelta p V ha
    ∀ f ∈ I, delta p f ∈ I := by
  let := polynomialDelta p V ha
  have hφ (w : V × ℕ) :
      relation p y w = DeltaRing.frobenius p P (X w) - C ((delta p)^[w.2] (y w.1)) := by
    rw [relation, frobenius_apply, polynomialDelta_X p V ha]
  have mem (w : V × ℕ) : relation p y w ∈ I := Ideal.subset_span (Set.mem_range_self w)
  apply forall_delta_mem_span_iff.mpr
  rintro _ ⟨w, rfl⟩
  rw [hφ]
  apply delta_difference_mem p ((hφ w) ▸ mem w)
  rw [delta_frobenius, polynomialDelta_X p V ha, ← (polynomialDelta_C p V ha).map_delta]
  have hn := mem (w.1, w.2 + 1)
  rw [hφ, Function.iterate_succ_apply'] at hn
  exact hn

/-- δ on the uncompleted relative Frobenius extension. -/
@[instance_reducible] def quotientDeltaRing (ha : IsLeftRegular (p : A)) : DeltaRing p U₀ :=
  let := polynomialDelta p V ha
  quotient I (delta_mem_relations p y ha)

/-- δ on the p-completion of the relative Frobenius extension. -/
@[instance_reducible] def completionDeltaRing (ha : IsLeftRegular (p : A)) : DeltaRing p U :=
  let := quotientDeltaRing p y ha
  DeltaRing.adicCompletion (Ideal.mem_span_singleton_self _)

theorem isDeltaMap_mk (ha : IsLeftRegular (p : A)) :
    letI := polynomialDelta p V ha
    letI := quotientDeltaRing p y ha
    IsDeltaMap p (Ideal.Quotient.mk I) :=
  let := polynomialDelta p V ha
  isDeltaMap_quotient_mk (delta_mem_relations p y ha)

theorem isDeltaMap_ofPolynomial (ha : IsLeftRegular (p : A)) :
    letI := polynomialDelta p V ha
    letI := completionDeltaRing p y ha
    IsDeltaMap p (ofPolynomial p y) := by
  let := polynomialDelta p V ha
  let := quotientDeltaRing p y ha
  let := completionDeltaRing p y ha
  have h : IsDeltaMap p (algebraMap U₀ U) :=
    ⟨fun a => (delta_adicCompletion_algebraMap (Ideal.mem_span_singleton_self _) a).symm⟩
  exact h.comp (isDeltaMap_mk p y ha)

/-- The coefficient map respects the specified δ on the given ring. -/
theorem isDeltaMap_coeffMap (ha : IsLeftRegular (p : A)) :
    letI := completionDeltaRing p y ha
    IsDeltaMap p (coeffMap p y) := by
  let := polynomialDelta p V ha
  let := completionDeltaRing p y ha
  exact (isDeltaMap_ofPolynomial p y ha).comp (polynomialDelta_C p V ha)

/-- The variables form δ-towers after completion. -/
theorem delta_variableAt (ha : IsLeftRegular (p : A)) (i : V) (j : ℕ) :
    letI := completionDeltaRing p y ha
    delta p (variableAt p y i j) = variableAt p y i (j + 1) := by
  let := polynomialDelta p V ha
  let := completionDeltaRing p y ha
  exact ((isDeltaMap_ofPolynomial p y ha).map_delta (X (i, j))).symm.trans
    (congrArg (ofPolynomial p y) (polynomialDelta_X p V ha (i, j)))

/-- Frobenius on a variable recovers the prescribed δ-iterate. -/
theorem frobenius_variableAt (ha : IsLeftRegular (p : A)) (i : V) (j : ℕ) :
    letI := completionDeltaRing p y ha
    DeltaRing.frobenius p U (variableAt p y i j) =
      coeffMap p y ((delta p)^[j] (y i)) := by
  let := completionDeltaRing p y ha
  rw [frobenius_apply, delta_variableAt p y ha, variableAt_pow_add]

end Delta

section Lifting

variable (p : ℕ) {A : Type u} [CommRing A] [DeltaRing p A] {V : Type u} (y : V → A)
    {T : Type*} [CommRing T]

local notation "P" => MvPolynomial (V × ℕ) A
local notation "I" => relations p y
local notation "U₀" => P ⧸ I
local notation:max "pI" R:arg => Ideal.span {(p : R)}
local notation "U" => AdicCompletion (pI U₀) U₀

/-- Maps to a p-adically separated ring agree if they agree on the coefficients
and on all the labelled variables. -/
theorem hom_ext [IsHausdorff (pI T) T] {g h : U →+* T}
    (hc : g.comp (coeffMap p y) = h.comp (coeffMap p y))
    (hx : ∀ i j, g (variableAt p y i j) = h (variableAt p y i j)) : g = h := by
  have le (m : U →+* T) : (pI U₀).map (algebraMap U₀ U) ≤ (pI T).comap m := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  apply AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (le g) (le h)
  have eq : g.comp (ofPolynomial p y) = h.comp (ofPolynomial p y) :=
    ringHom_ext (RingHom.congr_fun hc) (fun w => hx w.1 w.2)
  apply RingHom.ext
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun eq f

variable [Fact p.Prime] [DeltaRing p T]

/-- A δ-map only needs to be tested on the order-zero variables and coefficients. -/
theorem deltaHom_ext (ha : IsLeftRegular (p : A)) [IsHausdorff (pI T) T] {g h : U →+* T}
    (hc : g.comp (coeffMap p y) = h.comp (coeffMap p y))
    (hx : ∀ i, g (variableAt p y i 0) = h (variableAt p y i 0)) :
    letI := completionDeltaRing p y ha
    IsDeltaMap p g → IsDeltaMap p h → g = h := by
  let := completionDeltaRing p y ha
  intro hg hh
  apply hom_ext p y hc
  intro i j
  induction j with
  | zero => exact hx i
  | succ j ih =>
    rw [← delta_variableAt p y ha, hg.map_delta, hh.map_delta, ih]

private theorem eval_roots (ha : IsLeftRegular (p : A))
    (f : A →+* T) (hf : IsDeltaMap p f) (t : V → T)
    (ht : ∀ i, DeltaRing.frobenius p T (t i) = f (y i)) :
    letI := polynomialDelta p V ha
    ∃ g : P →+* T, IsDeltaMap p g ∧ I ≤ RingHom.ker g ∧
      g.comp C = f ∧ ∀ i, g (X (i, 0)) = t i := by
  let := polynomialDelta p V ha
  let g : P →+* T := eval₂Hom f (fun w => (delta p)^[w.2] (t w.1))
  have gc (a : A) : g (C a) = f a := eval₂Hom_C ..
  have gx (w : V × ℕ) : g (X w) = (delta p)^[w.2] (t w.1) := eval₂Hom_X' ..
  have dx (w : V × ℕ) : g (delta p (X w)) = delta p (g (X w)) := by
    rw [polynomialDelta_X p V ha, gx, gx, Function.iterate_succ_apply']
  refine ⟨g, ⟨fun a => ?_⟩, ?_, RingHom.ext gc, fun i => gx (i, 0)⟩
  · induction a using MvPolynomial.induction_on with
    | C a => rw [← (polynomialDelta_C p V ha).map_delta, gc, gc, hf.map_delta]
    | add x z hx hz =>
      rw [delta_add, map_add, map_add, hx, hz, map_addCorrection, map_add, delta_add]
    | mul_X x w hx =>
      simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hx, dx]
  · have eq (i : V) (j : ℕ) :
        DeltaRing.frobenius p T ((delta p)^[j] (t i)) = f ((delta p)^[j] (y i)) := by
      induction j with
      | zero => exact ht i
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← delta_frobenius,
          ih, hf.map_delta]
    apply Ideal.span_le.mpr
    rintro _ ⟨w, rfl⟩
    apply RingHom.mem_ker.mpr
    rw [relation, map_sub, map_add, map_mul, map_natCast, map_pow, gx, gx, gc,
      sub_eq_zero, Function.iterate_succ_apply', ← frobenius_apply, eq]

/-- The completed extension represents a choice of Frobenius preimage for each
`f (y i)` in a p-complete δ-ring. No p-regularity of the target is required. -/
theorem existsUnique_lift (ha : IsLeftRegular (p : A)) [IsAdicComplete (pI T) T]
    (f : A →+* T) (hf : IsDeltaMap p f) (t : V → T)
    (ht : ∀ i, DeltaRing.frobenius p T (t i) = f (y i)) :
    letI := completionDeltaRing p y ha
    ∃! g : U →+* T, IsDeltaMap p g ∧ g.comp (coeffMap p y) = f ∧
      ∀ i, g (variableAt p y i 0) = t i := by
  let := polynomialDelta p V ha
  let := quotientDeltaRing p y ha
  let := completionDeltaRing p y ha
  obtain ⟨b, hb, hi, hc, hx⟩ := eval_roots p y ha f hf t ht
  let l := Ideal.Quotient.lift I b (fun _ h => hi h)
  have hl : IsDeltaMap p l :=
    isDeltaMap_quotient_lift (delta_mem_relations p y ha) hb (fun _ h => hi h)
  have hm : (pI U₀).map l ≤ pI T := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨g, ⟨hg, he⟩, _⟩ := deltaCompletionLift (Submodule.fg_span_singleton _)
    (Ideal.mem_span_singleton_self _) l hl hm
  have hgc : g.comp (coeffMap p y) = f := RingHom.ext fun a =>
    (RingHom.congr_fun he (Ideal.Quotient.mk I (C a))).trans (RingHom.congr_fun hc a)
  have hgx (i : V) : g (variableAt p y i 0) = t i :=
    (RingHom.congr_fun he (Ideal.Quotient.mk I (X (i, 0)))).trans (hx i)
  refine ⟨g, ⟨hg, hgc, hgx⟩, ?_⟩
  rintro k ⟨hk, hkc, hkx⟩
  exact deltaHom_ext p y ha (hkc.trans hgc.symm) (fun i => (hkx i).trans (hgx i).symm) hk hg

end Lifting

section Reindex

variable (p : ℕ) [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] {V W : Type u} (y : V → A) (z : W → B)

local notation "U₀" => MvPolynomial (V × ℕ) A ⧸ relations p y
local notation "U" => AdicCompletion (Ideal.span {(p : U₀)}) U₀
local notation "T₀" => MvPolynomial (W × ℕ) B ⧸ relations p z
local notation "T" => AdicCompletion (Ideal.span {(p : T₀)}) T₀

/-- A compatible substitution acts by reindexing all the towers. This is a
statement about ring maps, valid also when two labels have the same image. -/
theorem existsUnique_reindex (ha : IsLeftRegular (p : A)) (hb : IsLeftRegular (p : B))
    (f : A →+* B) (hf : IsDeltaMap p f) (σ : V → W) (hσ : ∀ i, f (y i) = z (σ i)) :
    letI := completionDeltaRing p y ha
    letI := completionDeltaRing p z hb
    ∃! g : U →+* T, IsDeltaMap p g ∧
      g.comp (coeffMap p y) = (coeffMap p z).comp f ∧
      ∀ i j, g (variableAt p y i j) = variableAt p z (σ i) j := by
  let := completionDeltaRing p y ha
  let := completionDeltaRing p z hb
  have := complete p z
  have ht (i : V) : DeltaRing.frobenius p T (variableAt p z (σ i) 0) =
      ((coeffMap p z).comp f) (y i) := by
    rw [frobenius_variableAt p z hb, RingHom.comp_apply, hσ, Function.iterate_zero_apply]
  obtain ⟨g, ⟨hg, hc, hx⟩, hu⟩ := existsUnique_lift p y ha _
    ((isDeltaMap_coeffMap p z hb).comp hf) (fun i => variableAt p z (σ i) 0) ht
  refine ⟨g, ⟨hg, hc, fun i j => ?_⟩, fun h hh =>
    hu h ⟨hh.1, hh.2.1, fun i => hh.2.2 i 0⟩⟩
  induction j with
  | zero => exact hx i
  | succ j ih =>
    rw [← delta_variableAt p y ha, hg.map_delta, ih, delta_variableAt p z hb]

end Reindex

end Masullo.ADIV.PrimeComparison.RelativeFrob
