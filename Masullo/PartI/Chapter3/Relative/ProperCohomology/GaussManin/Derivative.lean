module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GaussManin.Absolute
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeOperators.Nerve
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineForms.Envelope

/-! Complete I.3.5.5.2, p. 109. The actual Jackson operator modulo h,
on the same quotient as the ordered comparison. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison.GaussManin

open CategoryTheory Crystalline RelativeNerve RelativeTotal Limits MvPolynomial
open Affine.ClassicalCech (complete completeMap)
open scoped Simplicial
open KaehlerDifferential
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
variable {E E' : (smoothAlgebras R).FullSubcategory}
local notation "B[" V "," n "]" =>
  MvPolynomial (Fin (n + 1) × {v // v ∈ Subtype.val V}) A₀
local notation "O[" V "," n "]" => DividedPowerEnvelope.object (ordinary F V ⦋n⦌)
local notation "Ω[" E "," n "]" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential ℤ ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "X[" E "," n "]" =>
  (Functor.obj (Functor.obj (specialNerve F) E) ⦋n⦌ : CommAlgCat R)

open Hab
variable (V : generators F E) (n : ℕ)
local notation "N[" E "," n "]" => (Functor.obj (nerve F E) ⦋n⦌ : CommAlgCat Habiro)
local notation "H[" V "," n "]" => ToricPresentation.habiroEnvelope (toric F V ⦋n⦌)

/-- The projection to the special fibre of the relative nerve. -/
@[expose] def reduce (E : Sm) : N[E,n] →+* X[E,n] :=
  Ideal.Quotient.mk (fibreIdeal _)

private theorem stable (E : Sm) (i : Fin d) :
    ∀ x ∈ fibreIdeal N[E,n], nervePartial F E ⦋n⦌ i x ∈ fibreIdeal N[E,n] := by
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩

/-- Paper: Complete I.3.5.5.2, p. 109. Reduction of the colimit Jackson operator. -/
def derivative (E : Sm) (i : Fin d) : X[E,n] →+ X[E,n] :=
  let J := (fibreIdeal N[E,n]).restrictScalars ℤ
  (J.mapQ J (nervePartial F E ⦋n⦌ i).toAddMonoidHom.toIntLinearMap (stable F n E i)).toAddMonoidHom

theorem derivative_reduce (E : Sm) (i : Fin d) (x : N[E,n]) :
    derivative F n E i (reduce F n E x) = reduce F n E (nervePartial F E ⦋n⦌ i x) := by rfl

theorem derivative_stage (i : Fin d) (x : H[V,n]) :
    derivative F n E i (stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ x)) =
      stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ (stagePartial F V ⦋n⦌ i x)) := by
  rw [stageι_specialize, stageι_specialize]
  exact (derivative_reduce F n E i _).trans
    (congrArg (reduce F n E) (nervePartial_inclusion F V ⦋n⦌ i x))

/-- Coefficients in the filtered special fibre. -/
@[expose] def coeff : B[V,n] →+* X[E,n] :=
  (stageι F ⦋n⦌ V).comp (pdCoefficient F V ⦋n⦌)

private theorem base (p : MvPolynomial (Fin d) (Polynomial ℤ)) :
    reduce F n E (nervePolynomial F E ⦋n⦌ p) =
      coeff F V n (C (MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ)) p)) := by
  rw [nervePolynomial, RingHom.comp_apply, nerveBase_of F V]
  exact (stageι_specialize F ⦋n⦌ V _).symm.trans
    (congrArg (stageι F ⦋n⦌ V) (stageSpecialize_base F V ⦋n⦌ p))

private theorem factor_zero (E : Sm) (i : Fin d) : reduce F n E (nerveFactor F E ⦋n⦌ i) = 0 := by
  let := generators_filtered F E
  obtain ⟨V⟩ := IsFiltered.nonempty (C := generators F E)
  rw [nerveFactor, base F V]
  simp only [map_mul, MvPolynomial.map_C, h, map_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, map_one, sub_self, map_zero, zero_mul]

theorem derivative_mul (E : Sm) (i : Fin d) (x y : X[E,n]) :
    derivative F n E i (x*y) = derivative F n E i x * y + x * derivative F n E i y := by
  have surj : Function.Surjective (reduce F n E) := Ideal.Quotient.mk_surjective
  obtain ⟨a,rfl⟩ := surj x
  obtain ⟨b,rfl⟩ := surj y
  rw [← map_mul, derivative_reduce, derivative_reduce, derivative_reduce,
    nervePartial_mul, map_add, map_mul, map_mul, map_add, map_mul, factor_zero, zero_mul, add_zero]

theorem derivative_label (i : Fin d) (j : Fin (n+1)) (v : V.val) :
    derivative F n E i (coeff F V n (X (j,v))) = 0 := by
  have h : coeff F V n (X (j,v)) = reduce F n E (nerveY F E ⦋n⦌ j v.val) := by
    rw [← inclusion_Y F V ⦋n⦌ j v]
    exact (congrArg (stageι F ⦋n⦌ V) (stageSpecialize_Y F V ⦋n⦌ j v).symm).trans
      (stageι_specialize F ⦋n⦌ V _)
  rw [h, derivative_reduce, nervePartial_Y, map_zero]

private theorem derivative_coord (i j : Fin d) :
    derivative F n E i (coeff F V n (C (X j))) =
      coeff F V n (C (pderiv i (X j))) := by
  have heq := base F V n (X j)
  rw [MvPolynomial.map_X] at heq
  rw [← heq, derivative_reduce, nervePartial_polynomial, base F V]
  by_cases hj : j = i
  · subst j
    have hx : jacksonPolynomial i (X i) = 1 := by
      simpa only [pow_one, Nat.sub_self, pow_zero, qInt_eq_sum, Finset.sum_range_one,
        map_one, mul_one] using jacksonPolynomial_X_pow i 1
    rw [hx, pderiv_X_self, map_one]
  · have hx : jacksonPolynomial i (X j) = 0 := by
      have hh : h ≠ 0 := by simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
      apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hh) (X_ne_zero i))
      rw [mul_zero, jacksonPolynomial_difference, jacksonShift, aeval_X, ite_eq_right hj, sub_self]
    rw [hx, pderiv_X_of_ne hj, map_zero]

private theorem derivative_int (E : Sm) (i : Fin d) (z : ℤ) :
    derivative F n E i z = 0 := by
  have h : derivative F n E i 1 = 0 := by
    rw [← map_one (reduce F n E), derivative_reduce, nervePartial_one, map_zero]
  rw [← zsmul_one, map_zsmul, h, smul_zero]

theorem derivative_scalar (i : Fin d) (t : A₀) :
    derivative F n E i (coeff F V n (C t)) = coeff F V n (C (pderiv i t)) := by
  induction t using MvPolynomial.induction_on with
  | C a =>
    have e : C a = a • (1 : A₀) := by
      simpa only [zsmul_one, Int.cast_id, map_one] using map_zsmul (C : ℤ →+* A₀) a 1
    rw [pderiv_C, map_zero, map_zero, e, map_zsmul, map_zsmul, map_one, map_one, zsmul_one, derivative_int]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]
  | mul_X x j hx =>
    rw [map_mul, map_mul, derivative_mul, hx, derivative_coord, pderiv_mul, map_add, map_add,
      map_mul, map_mul, map_mul, map_mul]

private theorem derivative_block (i : Fin d) (j : Fin (n+1)) (x : MvPolynomial V.val ℤ) :
    derivative F n E i (coeff F V n (block A₀ j x)) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    rw [block, eval₂Hom_C, Algebra.algebraMap_eq_smul_one, map_zsmul, map_one, zsmul_one]
    exact derivative_int F n E i a
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | mul_X x k hx =>
    rw [map_mul, map_mul, derivative_mul, hx, show block A₀ j (X k) = X (j,k) from eval₂Hom_X' _ _ _,
      derivative_label, zero_mul, mul_zero, add_zero]

/-- Paper: Complete I.3.5.5.2, p. 109. The base partial differentiates
the single common coefficient and fixes every polynomial in moving labels. -/
theorem derivative_tensor (i : Fin d) (t : A₀) (w : Fin (n+1) → MvPolynomial V.val ℤ) :
    derivative F n E i (stageι F ⦋n⦌ V (tensor F V n t w)) =
      stageι F ⦋n⦌ V (tensor F V n (pderiv i t) w) := by
  have h (s : Finset (Fin (n+1))) :
      derivative F n E i (∏ j ∈ s, coeff F V n (block A₀ j (w j))) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, ← map_one (reduce F n E), derivative_reduce, nervePartial_one, map_zero]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, derivative_mul, derivative_block, ih, zero_mul, mul_zero, add_zero]
  change derivative F n E i (coeff F V n (C t * ∏ j, block A₀ j (w j))) =
    coeff F V n (C (pderiv i t) * ∏ j, block A₀ j (w j))
  rw [map_mul, map_prod, derivative_mul, derivative_scalar, h, mul_zero, add_zero, map_mul, map_prod]


/-- Paper: Complete I.3.5.5.2, p. 109. At any prescribed precision there
is a single ordinary envelope representative simultaneously computing the
value and all the derivatives. No flatness of a finite quotient is used. -/
theorem approximate (x : H[V,n]) (k : ℕ) :
    ∃ z : O[V,n],
      readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ x) =
        readLevel O[V,n] k ((pdSystem O[V,n].dividedPowers).of z) ∧
      ∃ y : H[V,n], stageSpecialize F V ⦋n⦌ y = (pdSystem O[V,n].dividedPowers).of z ∧
        ∀ i, readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ (stagePartial F V ⦋n⦌ i x)) =
          readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ (stagePartial F V ⦋n⦌ i y)) := by
  let U := toric F V ⦋n⦌
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val (3 * (k+1)))
  let z := (ordinaryIso F V ⦋n⦌).hom (U.fractional.rho b)
  let y := U.toHabiroEnvelope b
  refine ⟨z, stageSpecialize_residue F V ⦋n⦌ x k b
    (Residue.lower U.fractional.HSystem (show k ≤ 3*(k+1) by omega) hb.symm), y, ?_, ?_⟩
  · exact Subtype.ext (funext fun l => stageSpecialize_residue F V ⦋n⦌ y l b rfl)
  · intro i
    let j := indices F V ⦋n⦌ (.inl i)
    have h := envelopePartial_residue U j
    exact (stageSpecialize_residue F V ⦋n⦌ _ k _ (h k x b hb.symm)).trans
      (stageSpecialize_residue F V ⦋n⦌ _ k _ (h k y b rfl)).symm

/-- Density for identities involving a single differentiation in any
base direction. The output group alone needs to be torsion free. -/
theorem derivative_ext {M : Type} [AddCommGroup M]
    (ht : ∀ m : ℕ, m ≠ 0 → IsSMulRegular M m)
    (f g : X[E,n] →+ M) (k : ℕ)
    (hc : ∀ x y : H[V,n],
      readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ x) =
        readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ y) →
      (∀ i, readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ (stagePartial F V ⦋n⦌ i x)) =
        readLevel O[V,n] k (stageSpecialize F V ⦋n⦌ (stagePartial F V ⦋n⦌ i y))) →
      (f (stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ x)) = g (stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ x)) ↔
      f (stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ y)) = g (stageι F ⦋n⦌ V (stageSpecialize F V ⦋n⦌ y))))
    (hw : ∀ t w, f (stageι F ⦋n⦌ V (tensor F V n t w)) = g (stageι F ⦋n⦌ V (tensor F V n t w)))
    (x : complete O[V,n]) :
    f (stageι F ⦋n⦌ V x) = g (stageι F ⦋n⦌ V x) := by
  obtain ⟨x,rfl⟩ := stageSpecialize_surjective F V ⦋n⦌ x
  obtain ⟨z,hz,y,hy,hd⟩ := approximate F V n x k
  apply (hc x y (hz.trans (congrArg _ hy.symm)) hd).mpr
  rw [hy]
  obtain ⟨m,hm,a,he⟩ := ADIV.PrimeComparison.crystallineEnvelope_multiple (ordinary F V ⦋n⦌) z
  have ha (p : B[V,n]) : f (coeff F V n p) = g (coeff F V n p) := by
    refine block_induction (fun p : B[V,n] => f (coeff F V n p) = g (coeff F V n p)) ?_ hw p
    intro p q h k
    rw [map_add, map_add, map_add, h, k]
  let j : O[V,n] →+* complete O[V,n] := (pdSystem O[V,n].dividedPowers).of
  specialize ha a
  change f (stageι F ⦋n⦌ V (j ((ordinary F V ⦋n⦌).algebraMap.toRingHom a))) =
    g (stageι F ⦋n⦌ V (j ((ordinary F V ⦋n⦌).algebraMap.toRingHom a))) at ha
  rw [he, map_nsmul, map_nsmul, map_nsmul, map_nsmul] at ha
  exact ht m hm ha

end Masullo.ADII.Scholze.SpecialComparison.GaussManin
