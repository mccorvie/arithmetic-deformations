module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCartier.DeRham
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Algebra.CharP.Lemmas

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Cartier residues for arbitrary functions on a truncated polynomial algebra.
We differentiate the integral addition formula before reducing modulo p. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCartier

open MvPolynomial KaehlerDifferential

universe u

section Addition

local notation "P" => MvPolynomial Bool ℤ
local notation "d₀" => KaehlerDifferential.D ℤ P

private theorem integral_add (p : ℕ) [hp : Fact p.Prime] (a b : P) :
    ∃ c : P, (a+b)^(p-1) • d₀ (a+b) =
      a^(p-1) • d₀ a + b^(p-1) • d₀ b + d₀ c := by
  obtain ⟨z,hz⟩ := exists_add_pow_prime_eq hp.out a b
  have e : (a+b)^p = a^p + b^p + (p : P) * (a*b*z) := by
    rw [hz, mul_assoc (p : P) a b, mul_assoc (p : P)]
  have he := congrArg (d₀) e
  simp only [map_add, Derivation.leibniz_pow, Derivation.leibniz, Derivation.map_natCast,
    smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul P, ← smul_add] at he
  have hn : (p : P) ≠ 0 := by
    intro h
    have h' := congrArg (eval (fun _ : Bool => (0 : ℤ))) h
    rw [map_natCast, map_zero] at h'
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero h'
  refine ⟨a*b*z, ?_⟩
  simpa only [map_add, Derivation.leibniz] using smul_right_injective _ hn he

variable (Z : Type u) {U : Type u} [CommRing Z] [CommRing U] [Algebra Z U]
local notation "d" => KaehlerDifferential.D Z U

private theorem power_add (p : ℕ) [Fact p.Prime] (a b : U) :
    ∃ c : U, (a+b)^(p-1) • d (a+b) =
      a^(p-1) • d a + b^(p-1) • d b + d c := by
  let f : P →+* U := eval₂Hom (Int.castRingHom U) (fun i => if i then a else b)
  let := f.toAlgebra
  have hx : algebraMap P U (X true) = a := eval₂Hom_X' _ _ _
  have hy : algebraMap P U (X false) = b := eval₂Hom_X' _ _ _
  obtain ⟨c,hc⟩ := integral_add p (X true) (X false)
  refine ⟨algebraMap P U c, ?_⟩
  have he := congrArg (KaehlerDifferential.map ℤ Z P U) hc
  simp only [map_add, map_smul, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul U (R := P),
    map_pow, hx, hy] at he
  rw [map_add]
  exact he

end Addition

section Roots

variable {Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
    (p : ℕ) [hp : Fact p.Prime]
local notation "y" => (0 : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "b" => algebraMap Z U
local notation "d" => KaehlerDifferential.D Z U
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation:max "vec" hh:arg ee:arg a:arg => fun i : W => ee (partials p y hh i a) ^ p

private theorem add_pow_of_prime_zero {A : Type u} [CommRing A] (h : (p : A) = 0) (a c : A) :
    (a+c)^p = a^p + c^p := by
  obtain ⟨z,e⟩ := exists_add_pow_prime_eq hp.out a c
  rwa [h, zero_mul, zero_mul, zero_mul, add_zero] at e

/-- The p-th power of every function on the zero-root algebra is
the constant obtained by applying Frobenius to its augmentation. -/
theorem truncated_pow (hz : (p : Z) = 0) (aug : U →+* Z)
    (hb : ∀ a : Z, aug (b a) = a) (hx : ∀ i : W, aug (x i) = 0)
    (a : U) : a^p = b (aug a ^ p) := by
  have hu : (p : U) = 0 := (map_natCast (b) p).symm.trans (by rw [hz, map_zero])
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  induction z using MvPolynomial.induction_on with
  | C c =>
    change b c ^ p = b (aug (b c) ^ p)
    rw [hb, map_pow]
  | add _ _ h k =>
    rw [map_add, map_add, add_pow_of_prime_zero p hu, add_pow_of_prime_zero p hz, map_add, h, k]
  | mul_X a i _ =>
    rw [map_mul, map_mul, hx, mul_zero, zero_pow hp.out.ne_zero, map_zero,
      mul_pow, ← map_pow _ (X i) p, rootBasis_mk_X_pow, Pi.zero_apply, map_zero, mul_zero]

-- Multiplication by a root kills the term involving da since xᵢ^p = 0.
private theorem cartier_mul_root (hz : (p : Z) = 0) (aug : U →+* Z)
    (hb : ∀ a : Z, aug (b a) = a) (hx : ∀ i : W, aug (x i) = 0)
    (a : U) (i : W) :
    cartierOne p y (vec hz aug (a * x i)) = (a * x i)^(p-1) • d (a * x i) := by
  have he : cartierOne p y (vec hz aug (a * x i)) =
      (a^p * (x i)^(p-1)) • d (x i) := by
    rw [cartierOne, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, partials_apply, ite_eq_left rfl,
        mul_one, map_add, map_mul, hx, zero_mul, add_zero, ← truncated_pow p hz aug hb hx]
    · intro j _ hji
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, partials_apply, ite_eq_right hji.symm,
        mul_zero, zero_add, map_mul, hx, zero_mul, zero_pow hp.out.ne_zero, map_zero,
        zero_mul, zero_smul]
  have hp' : p-1+1 = p := Nat.sub_add_cancel hp.out.pos
  have e (w : U) : w^(p-1)*w = w^p := (pow_succ w _).symm.trans (congrArg (w ^ ·) hp')
  rw [he, Derivation.leibniz, smul_add, smul_smul, smul_smul, mul_pow,
    mul_right_comm _ _ a, e, mul_assoc, e, ← map_pow _ _ p, rootBasis_mk_X_pow, Pi.zero_apply,
    map_zero, mul_zero, zero_smul, add_zero]

private theorem cartier_one_exact (hz : (p : Z) = 0) (aug : U →+* Z)
    (hb : ∀ a : Z, aug (b a) = a) (hx : ∀ i : W, aug (x i) = 0)
    (a : U) : ∃ c, cartierOne p y (vec hz aug a) = d c + a^(p-1) • d a := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  induction z using MvPolynomial.induction_on with
  | C c =>
    change ∃ t, cartierOne p y (vec hz aug (b c)) = d t + b c ^ (p-1) • d (b c)
    refine ⟨0, ?_⟩
    simp only [cartierOne, Derivation.map_algebraMap, map_zero, zero_pow hp.out.ne_zero,
      zero_mul, zero_smul, smul_zero, Finset.sum_const_zero, add_zero]
  | add a c ha hc =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hc
    rw [map_add]
    obtain ⟨w,hw⟩ := power_add Z p (Ideal.Quotient.mk (rootIdeal p y) a)
      (Ideal.Quotient.mk (rootIdeal p y) c)
    have e (s t : U) : cartierOne p y (vec hz aug (s+t)) =
        cartierOne p y (vec hz aug s) + cartierOne p y (vec hz aug t) := by
      simp only [cartierOne, map_add, add_pow_of_prime_zero p hz, add_mul, add_smul, Finset.sum_add_distrib]
    refine ⟨u+v-w, ?_⟩
    rw [e,hu,hv,hw,map_sub,map_add]
    abel
  | mul_X a i _ =>
    rw [map_mul]
    exact ⟨0, by rw [map_zero, zero_add, cartier_mul_root p hz aug hb hx]⟩

end Roots

section Wedges

open Function

variable {Z U H : Type u} [CommRing Z] [CommRing U] [Algebra Z U] [AddCommGroup H]
    {n : ℕ}
local notation "d" => KaehlerDifferential.D Z U
local notation "Ω" => KaehlerDifferential Z U
local notation "Λ" => exteriorPower.ιMulti U n (M := Ω)

private theorem prod_update (v c : Fin n → U) (i : Fin n) (hi : c i = 1)
    (hc : ∀ k, ∃ a : U, d (c k) = a • d (v k)) (s : Finset (Fin n)) :
    Λ (update (d ∘ v) i (d (∏ k ∈ s, c k))) = 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Derivation.map_one_eq_zero, AlternatingMap.map_update_zero]
  | @insert k s h ih =>
    rw [Finset.prod_insert h, Derivation.leibniz, AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, ih, smul_zero, zero_add,
      AlternatingMap.map_update_smul]
    by_cases e : i = k
    · rw [← e, hi, Derivation.map_one_eq_zero, AlternatingMap.map_update_zero, smul_zero]
    obtain ⟨a,ha⟩ := hc k
    rw [ha, AlternatingMap.map_update_smul]
    have h0 : Λ (update (d ∘ v) i (d (v k))) = 0 :=
      AlternatingMap.map_update_self _ _ e
    rw [h0, smul_zero, smul_zero]

-- Absorb all coefficients into the primitive in slot i. Differentiating
-- their product contributes only terms with a repeated differential.
private theorem residue_scaled (L : (⋀[U]^n Ω) →+ H)
    (hL : ∀ v : Fin n → U, L (Λ (d ∘ v)) = 0)
    (v c : Fin n → U) (i : Fin n) (hi : c i = 1)
    (hc : ∀ k, ∃ a : U, d (c k) = a • d (v k)) :
    L (Λ (fun k => c k • d (v k))) = 0 := by
  let t := ∏ k, c k
  have e : d ∘ update v i (t * v i) = update (d ∘ v) i (d (t * v i)) := by
    funext k
    by_cases h : k = i
    · rw [h, comp_apply, update_self, update_self]
    · rw [comp_apply, update_of_ne h, update_of_ne h, comp_apply]
  have h := hL (update v i (t * v i))
  rw [e, Derivation.leibniz, AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, show d (v i) = (d ∘ v) i from rfl, update_eq_self,
    prod_update v c i hi hc, smul_zero, add_zero] at h
  rw [AlternatingMap.map_smul_univ]
  exact h

private theorem residue_correction (L : (⋀[U]^n Ω) →+ H)
    (hL : ∀ v : Fin n → U, L (Λ (d ∘ v)) = 0)
    (m : ℕ) (a f : Fin n → U) :
    L (Λ ((d ∘ a) + fun i => f i ^ m • d (f i))) =
      L (Λ (fun i => f i ^ m • d (f i))) := by
  rw [AlternatingMap.map_add_univ, map_sum, Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · rw [Finset.piecewise_empty]
  intro s _ hs
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
  let v := s.piecewise a f
  let c (k) := if k ∈ s then (1 : U) else f k ^ m
  have e : s.piecewise (d ∘ a) (fun i => f i ^ m • d (f i)) =
      fun k => c k • d (v k) := by
    funext k
    by_cases h : k ∈ s <;>
      simp only [v, c, Finset.piecewise, h, ↓reduceIte, one_smul, comp_apply]
  rw [e]
  apply residue_scaled L hL v c i (ite_eq_left hi)
  intro k
  by_cases h : k ∈ s
  · exact ⟨0, by rw [show c k = 1 from ite_eq_left h, Derivation.map_one_eq_zero, zero_smul]⟩
  · refine ⟨(m : U) * f k ^ (m-1), ?_⟩
    rw [show c k = f k ^ m from ite_eq_right h,
      show v k = f k from Finset.piecewise_eq_of_notMem _ _ _ h,
      Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul U, mul_smul]

end Wedges

section Residues

variable {Z W : Type u} [CommRing Z] [LinearOrder W] [Fintype W]
    (p : ℕ) [hp : Fact p.Prime]
local notation "y" => (0 : W → Z)
local notation "U" => MvPolynomial W Z ⧸ rootIdeal p y
local notation "d" => KaehlerDifferential.D Z U
local notation "x" i:arg => Ideal.Quotient.mk (rootIdeal p y) (X i)
local notation "Ω" => KaehlerDifferential Z U

private theorem exact_residue (hz : (p : Z) = 0) {n : ℕ} (v : Fin (n+1) → U) :
    residueAt p y (n+1) (wedgeCoefficients p y hz (n+1)
      (exteriorPower.ιMulti U (n+1) (d ∘ v))) = 0 := by
  have e := dTo_wedgeCoefficients p y _ hz (partials_apply p y hz) (v 0) (Fin.tail v)
  rw [Fin.cons_self_tail] at e
  rw [Function.comp_def, ← e, residueAt_dTo p y _ hz (partials_apply p y hz)]

/-- On the truncated root algebra at zero the residue of a wedge of
Cartier one-forms is the wedge of the Frobenius powers of their linear
coefficients. In particular the functions may satisfy relations. -/
theorem residue_functions (hz : (p : Z) = 0) (aug : U →+* Z)
    (hb : ∀ a : Z, aug (algebraMap Z U a) = a) (hx : ∀ i : W, aug (x i) = 0)
    {n : ℕ} (f : Fin (n+1) → U) :
    residueAt p y (n+1) (wedgeCoefficients p y hz (n+1)
      (exteriorPower.ιMulti U (n+1) (fun i => f i ^ (p-1) • d (f i)))) =
    ((Pi.basisFun Z W).exteriorPower (n+1)).equivFun (exteriorPower.ιMulti Z (n+1)
      (fun i k => aug (partials p y hz k (f i)) ^ p)) := by
  let z (i : Fin (n+1)) (k : W) := aug (partials p y hz k (f i)) ^ p
  let L : (⋀[U]^(n+1) Ω) →+ (Set.powersetCard W (n+1) → Z) :=
    (residueAt p y (n+1)).toAddMonoidHom.comp
      (wedgeCoefficients p y hz (n+1)).toLinearMap.toAddMonoidHom
  choose a ha using fun i => cartier_one_exact p hz aug hb hx (f i)
  have he : (fun i => cartierOne p y (z i)) =
      (d ∘ a) + fun i => f i ^ (p-1) • d (f i) := funext ha
  refine (residue_correction L (exact_residue p hz) (p-1) a f).symm.trans ?_
  rw [← he]
  exact (congrArg (residueAt p y (n+1)) (wedgeCoefficients_cartierOne p y hz z)).trans
    (residueAt_representativeAt _ _ _ _)

end Residues

end Masullo.ADIV.PrimeComparison.HodgeTateCartier
