module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.PDCoefficients.Specialize

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.4.1 and Lemma 9.4.3, pp. 28–29.
Complete, Theorem I.3.5.6.1 and Lemma I.3.5.6.2, pp. 110–111.
Integral Taylor coefficients on the actual tests of Sec9g2. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze
open TauCeti
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

variable {d p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {F : ZFrame d R}
  {T : PDTest p} {a b : Ah(R) →+* T.B}

open PDNewton

private theorem difference_mem (c : Endpoints T F F a b) (i : Fin d) :
    b (F.lift.t i) - a (F.lift.t i) ∈ T.J := by
  rw [← neg_sub]; exact neg_mem (c.agree _)

/-- Paper: Complete (I.3.4.2.2), p. 93, and Lemma 9.4.3, p. 29. The coefficient
Γν for the two evaluations of a single frame in a complete q-PD test. -/
@[expose] def pdTaylorCoeff (T : PDTest p) (a b : Ah(R) →+* T.B) (c : Endpoints T F F a b)
    (ν : Fin d → ℕ) : T.B :=
  ∏ i, value T (a (F.lift.t i)) (b (F.lift.t i)) (c.x i) (c.y i)
    (by rw [← neg_sub]; exact neg_mem (c.agree _)) (ν i)

/-- Paper: Complete (I.3.4.2.2), p. 93. Clearing all q-factorials gives the product
of the Newton numerators with the second endpoint first in each difference. -/
theorem pdTaylorCoeff_factorial (c : Endpoints T F F a b) (ν : Fin d → ℕ) :
    (∏ i, qFactorial T.q (ν i)) * pdTaylorCoeff T a b c ν =
      ∏ i, ∏ j ∈ Finset.range (ν i), (b (F.lift.t i) - T.q^j * a (F.lift.t i)) := by
  rw [pdTaylorCoeff, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    factorial_mul_value (c.x i) (c.y i) (difference_mem c i) _

/-- The constant coefficient, including in the empty frame. -/
theorem pdTaylorCoeff_zero (c : Endpoints T F F a b) : pdTaylorCoeff T a b c 0 = 1 := by
  simp only [pdTaylorCoeff, Pi.zero_apply, value_zero, Finset.prod_const_one]

/-- The diagonal normalization required by the Taylor sum. -/
theorem pdTaylorCoeff_diag (T : PDTest p) (a : Ah(R) →+* T.B)
    (c : Endpoints T F F a a) (ν : Fin d → ℕ) :
    pdTaylorCoeff T a a c ν = if ν = 0 then 1 else 0 := by
  split
  · subst ν; exact pdTaylorCoeff_zero c
  · rename_i hν
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hν
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      ((value_diag (c.x i) (difference_mem c i) (ν i)).trans (ite_eq_right hi))

/-- The endpoint comparison itself forces the base parameter to be preserved. -/
theorem Endpoints.map_q (c : Endpoints T F F a b) {U : PDTest p} (f : T.B →+* U.B)
    (c' : Endpoints U F F (f.comp a) (f.comp b)) : f T.q = U.q :=
  (congrArg f c.first.symm).trans c'.first

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Functoriality in the test. The
endpoint data imply both preservation of q and the required memberships. -/
theorem pdTaylorCoeff_change (T : PDTest p) (a b : Ah(R) →+* T.B)
    (c : Endpoints T F F a b) (U : PDTest p) (f : T.B →+* U.B)
    (hf : DeltaRing.IsDeltaMap p f) (c' : Endpoints U F F (f.comp a) (f.comp b))
    (ν : Fin d → ℕ) :
    f (pdTaylorCoeff T a b c ν) = pdTaylorCoeff U _ _ c' ν := by
  rw [pdTaylorCoeff, pdTaylorCoeff, map_prod]
  exact Finset.prod_congr rfl fun i _ => value_map f (c.map_q f c') hf
    (c.x i) (c.y i) (difference_mem c i) (c'.x i) (c'.y i) (difference_mem c' i) _

section Single

local notation "coord(" c "," i "," n ")" =>
  value _ _ _ (Endpoints.x c i) (Endpoints.y c i) (difference_mem c i) n
local notation "rest(" c "," i "," ν ")" =>
  ∏ j ∈ Finset.univ.erase i, coord(c,j,ν j)

private theorem split_at (c : Endpoints T F F a b) (i : Fin d) (ν : Fin d → ℕ) :
    pdTaylorCoeff T a b c ν = coord(c,i,ν i) * rest(c,i,ν) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private theorem split_succ (c : Endpoints T F F a b) (i : Fin d) (ν : Fin d → ℕ) :
    pdTaylorCoeff T a b c (ν + Pi.single i 1) = coord(c,i,ν i+1) * rest(c,i,ν) := by
  rw [split_at c i, Pi.add_apply, Pi.single_eq_same]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]

/-- The integral recurrence for multiplication by a coordinate. -/
theorem pdTaylorCoeff_succ (c : Endpoints T F F a b) (i : Fin d) (ν : Fin d → ℕ) :
    QCrys.qInteger T.q (ν i+1) * pdTaylorCoeff T a b c (ν + Pi.single i 1) =
      (b (F.lift.t i) - T.q^(ν i)*a (F.lift.t i)) * pdTaylorCoeff T a b c ν := by
  rw [split_succ, ← mul_assoc, value_succ, mul_assoc, ← split_at]

/-- Degree one gives the ordinary difference in the chosen coordinate. -/
theorem pdTaylorCoeff_single (c : Endpoints T F F a b) (i : Fin d) :
    pdTaylorCoeff T a b c (Pi.single i 1) = b (F.lift.t i) - a (F.lift.t i) := by
  simpa [QCrys.qInteger_eq_sum, pdTaylorCoeff_zero] using pdTaylorCoeff_succ c i 0

private theorem congr_second {u v w : T.B} {hu hv hw hm hm'} (e : v = w) (n : ℕ) :
    value T u v hu hv hm n = value T u w hu hw hm' n := by subst w; rfl

private theorem rest_shift (c : Endpoints T F F a b) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom)) (ν : Fin d → ℕ) :
    rest(c',i,ν) = rest(c,i,ν) := by
  refine Finset.prod_congr rfl fun j hj => congr_second ?_ _
  change b (F.lift.shift i (F.lift.t j)) = _
  rw [F.lift.shift_t, ite_eq_right (Finset.mem_erase.mp hj).1]

/-- A coordinate dilation preserves coefficients of degree zero in that direction. -/
theorem pdTaylorCoeff_dilation_zero (c : Endpoints T F F a b) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom)) (ν : Fin d → ℕ) (hi : ν i = 0) :
    pdTaylorCoeff T a _ c' ν = pdTaylorCoeff T a b c ν := by
  rw [split_at c' i, split_at c i, hi, value_zero, value_zero, rest_shift c i c']

private theorem shift_value {u v w : T.B} {hu hv hw hm hm'} (e : w = T.q*v) (n : ℕ) :
    value T u w hu hw hm' (n+1) = value T u v hu hv hm (n+1) +
      (T.q-1)*v*value T u v hu hv hm n := by
  subst w; exact value_dilation hu hv hm hw hm' n

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Dilation in the second endpoint
adds the preceding coefficient multiplied by h times that endpoint's coordinate. -/
theorem pdTaylorCoeff_dilation_succ (c : Endpoints T F F a b) (i : Fin d)
    (c' : Endpoints T F F a (b.comp (F.lift.shift i).toRingHom)) (ν : Fin d → ℕ) :
    pdTaylorCoeff T a _ c' (ν + Pi.single i 1) =
      pdTaylorCoeff T a b c (ν + Pi.single i 1) +
        (T.q-1)*b (F.lift.t i)*pdTaylorCoeff T a b c ν := by
  have e : (b.comp (F.lift.shift i).toRingHom) (F.lift.t i) = T.q * b (F.lift.t i) := by
    change b (F.lift.shift i (F.lift.t i)) = _
    rw [F.lift.shift_t, ite_eq_left rfl, map_mul, c.second]
  rw [split_succ, split_succ, split_at c i, rest_shift c i c',
    shift_value (hv := c.y i) (hm := difference_mem c i) e, add_mul, mul_assoc]

end Single

end Masullo.ADII.Scholze
