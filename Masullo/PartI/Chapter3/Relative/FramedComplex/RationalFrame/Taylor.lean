module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeForms
public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Taylor coefficients of the relative Jackson operators

ADII v1, Theorem 9.3.1, pp. 26–27, equation (9.3.1).
Complete, Theorem I.3.5.5.1, pp. 107–108, equation (I.3.5.5.2).

On a fixed chart differentiate the dilation of a constant with respect to
the formal parameter. This gives an integral factorial identity before
passing to any quotient.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelFrame

open KaehlerDifferential
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "Ah(" R ")" => AdicCompletion (hIdeal(S ⊗[ℤ] R)) (S ⊗[ℤ] R)

variable {d e : ℕ} {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable (L : RelFrame d e R E)

/-- The ordinary relative partial derivative in the chosen coordinates. -/
def ordinary (i : Fin e) : Derivation R E E := (L.reduced_relPartial i).choose

private theorem ordinary_aug (i : Fin e) (x : Ah(E)) :
    L.ordinary i (constAug E x) = constAug E (L.relPartial i x) :=
  (L.reduced_relPartial i).choose_spec.1 x

/-- In the basis of relative differentials, these are the coordinates of `d`. -/
theorem ordinary_apply (i : Fin e) (x : E) :
    L.ordinary i x = L.differentialBasis.coord i (D R E x) := by
  have he := (L.ordinary_aug i (constIncl E x)).trans (L.coord_D_constAug i _).symm
  rwa [constAug_constIncl] at he

/-- Values on the fibre parameters. -/
theorem ordinary_param (i j : Fin e) :
    L.ordinary i (L.y (MvPolynomial.X j)) = if j = i then 1 else 0 :=
  (L.reduced_relPartial i).choose_spec.2 j

/-- Commutation follows from commutation on the completed lift and reduction. -/
theorem ordinary_commute (i j : Fin e) : Function.Commute (L.ordinary i) (L.ordinary j) := by
  intro x
  rw [← constAug_constIncl E x, ordinary_aug, ordinary_aug, ordinary_aug, ordinary_aug]
  exact congrArg (constAug E) (L.total.lift.partial_commute _ _ _)

section Taylor

open PowerSeries

private theorem fibre_coord (j : Fin e) :
    L.total.lift.t (Fin.natAdd d j) = constIncl E (L.y (MvPolynomial.X j)) := by
  rw [EtaleFrame.t, ZFrame.lift_g_X]
  simp only [total, MvPolynomial.aeval_X, coords, Fin.append_right]
  rfl

private def dilation (i : Fin e) : E →+* PowerSeries E :=
  (constLiftEquiv E).toRingHom.comp
    ((L.total.lift.shift (Fin.natAdd d i)).toRingHom.comp (constIncl E))

private theorem dilation_eq (i : Fin e) (x : E) :
    L.dilation i x = X * (C (L.y (MvPolynomial.X i)) *
      constLiftEquiv E (L.relPartial i (constIncl E x))) + C x := by
  have he := congrArg (constLiftEquiv E)
    (L.total.lift.partial_difference (Fin.natAdd d i) (constIncl E x))
  rw [map_mul, map_mul, (constLiftEquiv_spec E).1, fibre_coord,
    (constLiftEquiv_spec E).2, map_sub, (constLiftEquiv_spec E).2, mul_assoc] at he
  exact (sub_eq_iff_eq_add.mp he.symm)

private theorem dilation_param (i j : Fin e) :
    L.dilation i (L.y (MvPolynomial.X j)) =
      if j = i then (1 + X) * C (L.y (MvPolynomial.X j)) else C (L.y (MvPolynomial.X j)) := by
  change constLiftEquiv E (L.total.lift.shift _ (constIncl E _)) = _
  rw [← fibre_coord, EtaleFrame.shift_t]
  simp only [Fin.natAdd_inj]
  split
  · have hq : (Polynomial.X : S) = 1 + h := by rw [h, add_sub_cancel]
    rw [map_mul, hq, map_add, map_one, map_add, map_one, (constLiftEquiv_spec E).1,
      fibre_coord, (constLiftEquiv_spec E).2]
  · rw [fibre_coord, (constLiftEquiv_spec E).2]

private theorem dilation_base (i : Fin e) (r : R) :
    L.dilation i (algebraMap R E r) = C (algebraMap R E r) := by
  have hu : L.relPartial i 1 = 0 := by
    apply L.total.lift.ht_regular (Fin.natAdd d i)
    dsimp only
    rw [relPartial, EtaleFrame.partial_difference, map_one, sub_self, mul_zero]
  have hb := L.relPartial_baseLinear i (constIncl R r) 1
  rw [mul_one, baseMap_constIncl, hu, mul_zero] at hb
  rw [dilation_eq, hb, map_zero, mul_zero, mul_zero, zero_add]

private theorem derivative_along {B : Type} [CommRing B] {A : Type} [CommRing A] [Algebra A B]
    (i : Fin e) (f : E →+* B) (δB : Derivation A B B) (b : B)
    (hb : ∀ r : R, δB (f (algebraMap R E r)) = 0)
    (hc : ∀ j, δB (f (L.y (MvPolynomial.X j))) = b * f (L.ordinary i (L.y (MvPolynomial.X j))))
    (x : E) : δB (f x) = b * f (L.ordinary i x) := by
  let : Algebra E B := f.toAlgebra
  let : Algebra R B := (f.comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E B := IsScalarTower.of_algebraMap_eq' rfl
  let δ : Derivation R E B :=
    { toFun := fun a => δB (f a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r a => by
        change δB (f (r • a)) = f (algebraMap R E r) * δB (f a)
        rw [Algebra.smul_def, map_mul, Derivation.leibniz, hb,
          smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := by
        change δB (f 1) = 0
        rw [map_one, δB.map_one_eq_zero]
      leibniz' := fun a b => by
        change δB (f (a * b)) = f a * δB (f b) + f b * δB (f a)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] }
  let ε : Derivation R E B := b • ((Algebra.linearMap E B).compDer (L.ordinary i))
  have he : δ.liftKaehlerDifferential = ε.liftKaehlerDifferential := by
    apply L.differentialBasis.ext
    intro j
    rw [differentialBasis_apply, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact hc j
  have hδ := LinearMap.congr_fun he (D R E x)
  rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D] at hδ
  exact hδ

/-- Both sides are derivations along the dilation, so it suffices to compare
them on the étale coordinates. -/
private theorem dilation_derivative (i : Fin e) (x : E) :
    derivative (L.dilation i x) = C (L.y (MvPolynomial.X i)) * L.dilation i (L.ordinary i x) := by
  apply L.derivative_along i (L.dilation i) derivative (C (L.y (MvPolynomial.X i)))
  · intro r
    rw [dilation_base, derivative_C]
  · intro j
    rw [dilation_param, ordinary_param]
    split
    · subst j
      rw [Derivation.leibniz, derivative_C, smul_zero, zero_add, map_add, derivative_one,
        derivative_X, zero_add, map_one, smul_eq_mul]
    · rw [derivative_C, map_zero, mul_zero]

private theorem dilation_coeff (i : Fin e) (k : ℕ) (x : E) :
    (k.factorial : E) * coeff k (L.dilation i x) =
      L.y (MvPolynomial.X i) ^ k * (⇑(L.ordinary i))^[k] x := by
  induction k generalizing x with
  | zero =>
    rw [dilation_eq, coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_X,
      zero_mul, zero_add, constantCoeff_C, Nat.factorial_zero, Nat.cast_one, pow_zero]
    rfl
  | succ k ih =>
    have he := congrArg (coeff k) (L.dilation_derivative i x)
    rw [coeff_derivative, coeff_C_mul] at he
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, Function.iterate_succ_apply]
    calc
      _ = (k.factorial : E) * (coeff (k + 1) (L.dilation i x) * (k + 1)) := by ring
      _ = L.y (MvPolynomial.X i) *
          ((k.factorial : E) * coeff k (L.dilation i (L.ordinary i x))) := by
            rw [he, mul_left_comm]
      _ = _ := by rw [ih]; ring

private theorem param_regular (i : Fin e) :
    Function.Injective (L.y (MvPolynomial.X i) * ·) := by
  intro x y hxy
  apply Function.LeftInverse.injective (constAug_constIncl E)
  apply L.total.lift.ht_regular (Fin.natAdd d i)
  dsimp only at hxy ⊢
  rw [fibre_coord, mul_assoc, mul_assoc, ← map_mul, ← map_mul, hxy]

/-- Paper: Complete equation (I.3.5.5.2), p. 108, fixed chart. The coefficient
of order `k` of the Jackson derivative on a constant, after multiplying by
`(k+1)!`, is `yᵢ^k ∂ᵢ^(k+1)`. We extract order `k+1` of the dilation
in the complete ring, where the coordinate is regular. -/
theorem jackson_taylor (i : Fin e) (k : ℕ) (x : E) :
    ((k + 1).factorial : E) *
      coeff k (constLiftEquiv E (L.relPartial i (constIncl E x))) =
      L.y (MvPolynomial.X i) ^ k * (⇑(L.ordinary i))^[k + 1] x := by
  have hσ := L.dilation_coeff i (k + 1) x
  rw [dilation_eq, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_C,
    ite_eq_right (Nat.succ_ne_zero k), add_zero, pow_succ'] at hσ
  apply L.param_regular i
  dsimp only
  rw [mul_left_comm, ← mul_assoc (L.y _) (_ ^ _)]
  exact hσ

end Taylor

end Masullo.ADII.Scholze.RelFrame
