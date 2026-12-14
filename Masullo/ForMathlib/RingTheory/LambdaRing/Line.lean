module

public import TauCeti.RingTheory.LambdaRing.Special

/-! Line elements in a special λ-ring: the exterior powers of a product with a line
element, and closure of line elements under multiplication. -/

public section
namespace TauCeti.PreLambdaStructure

open MvPolynomial

variable {B : Type*} [CommRing B] {Λ : PreLambdaStructure B}

/-- In a special λ-ring, `λⁿ (a * b) = aⁿ λⁿ b` when `a` is a line element. -/
theorem IsLine.lambda_mul_left (hΛ : Λ.IsSpecial) {a : B} (ha : Λ.IsLine a) (b : B) (n : ℕ) :
    Λ.lambda n (a * b) = a ^ n * Λ.lambda n b := by
  cases n with
  | zero => simp only [Λ.lambda_zero, pow_zero, one_mul]
  | succ n =>
    let g : ℕ ⊕ ℕ → MvPolynomial (ℕ ⊕ ℕ) ℤ :=
      Sum.elim (fun i ↦ if i = 0 then X (Sum.inl 0) else 0) (fun i ↦ X (Sum.inr i))
    have hp : aeval g (lambdaProductPoly (n + 1)) =
        X (Sum.inl 0) ^ (n + 1) * X (Sum.inr n) := by
      apply eq_of_forall_aeval_multiset_esymm_sumElim
      intro C _ s t
      let a₀ := s.esymm 1
      let e : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] C :=
        aeval (Sum.elim (fun i : ℕ ↦ s.esymm (i + 1)) (fun i : ℕ ↦ t.esymm (i + 1)))
      change e (aeval g _) = e (_ * _)
      have he : (fun i ↦ e (g i)) = Sum.elim
          (fun i : ℕ ↦ ({a₀} : Multiset C).esymm (i + 1))
          (fun i : ℕ ↦ t.esymm (i + 1)) := by
        funext i
        rcases i with (i | i)
        · cases i with
          | zero => simp [e, g, a₀, Multiset.esymm, Multiset.powersetCard_one]
          | succ i =>
            have hz : ({a₀} : Multiset C).esymm (i + 1 + 1) = 0 :=
              Multiset.esymm_of_card_lt (by simp)
            simp [e, g, hz]
        · simp [e, g]
      rw [comp_aeval_apply, he, aeval_lambdaProductPoly]
      simp only [map_mul, map_pow, e, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [← Multiset.cons_zero a₀]
      simp only [Multiset.cons_product, Multiset.zero_product,
        add_zero, Multiset.map_map, Function.comp_def, Multiset.esymm_map_mul, a₀]
    let e : MvPolynomial (ℕ ⊕ ℕ) ℤ →ₐ[ℤ] B :=
      aeval (Sum.elim (fun i : ℕ ↦ Λ.lambda (i + 1) a) (fun i : ℕ ↦ Λ.lambda (i + 1) b))
    have he : (fun i ↦ e (g i)) = Sum.elim (fun i : ℕ ↦ Λ.lambda (i + 1) a)
        (fun i : ℕ ↦ Λ.lambda (i + 1) b) := by
      funext i
      rcases i with (i | i)
      · cases i with
        | zero => simp only [e, g, Sum.elim_inl, ite_true, aeval_X]
        | succ i => simp only [e, g, Sum.elim_inl, Nat.succ_ne_zero, ite_false, map_zero,
            ha.lambda_eq_zero (show 2 ≤ i + 1 + 1 by omega)]
      · simp only [e, g, Sum.elim_inr, aeval_X]
    have h := congrArg e hp
    rw [comp_aeval_apply, he, ← hΛ.lambda_mul] at h
    simpa only [e, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Λ.lambda_one] using h

/-- In a special λ-ring the product of two line elements is a line element. -/
theorem IsLine.mul (hΛ : Λ.IsSpecial) {a b : B} (ha : Λ.IsLine a) (hb : Λ.IsLine b) :
    Λ.IsLine (a * b) := by
  rw [isLine_iff]
  intro n hn
  rw [ha.lambda_mul_left hΛ b n, hb.lambda_eq_zero hn, mul_zero]

end TauCeti.PreLambdaStructure
