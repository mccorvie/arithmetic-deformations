module

public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-! Complete, Proposition I.3.5.4.1, p. 106, and ADII v1, Lemma 5.1.1, p. 9.
The Jackson operator on the ordinary coproduct of the prime factors.
Encode the twisted product rule by a map to the algebra with ε² = htᵢ ε.
The coproduct property gives this map without cancelling a denominator in
the coproduct. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeNerve

open CategoryTheory CategoryTheory.Limits Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
attribute [local instance] jacksonBase

variable {n : ℕ} {T : Type} [CommRing T] [Algebra S T] (U : ToricPresentation n T)

section

private theorem fraction_induction {Q : Type} [CommRing Q] [Algebra S Q] (L : Ambient Q)
    (J : Ideal Q) (C : L.Bf J → Prop)
    (prime : ∀ p x, C (L.includeFraction J p x))
    (add : ∀ x y, C x → C y → C (x + y))
    (mul : ∀ x y, C x → C y → C (x * y)) (x : L.Bf J) : C x := by
  let v (z : Σ p : Nat.Primes, L.Ef J p) := L.includeFraction J z.1 z.2
  let A := Algebra.adjoin Q (Set.range v)
  let i (p : Nat.Primes) := (L.includeFraction J p).codRestrict A
    (fun a => Algebra.subset_adjoin ⟨⟨p, a⟩, rfl⟩)
  let k := Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of Q (L.Ef J p))
    (fun p => CommAlgCat.ofHom (i p))
  have hk : CommAlgCat.ofHom (A.val.comp k.hom) = 𝟙 (L.Bf J) := by
    apply colimit.hom_ext
    rintro ⟨p⟩
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (Sigma.ι_comp_desc (fun p => CommAlgCat.ofHom (i p)) p)) a)
  have hx : (k.hom x : L.Bf J) = x := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hk) x
  rw [← hx]
  refine Algebra.adjoin_induction (p := fun y _ => C y) ?_ ?_
    (fun a b _ _ => add a b) (fun a b _ _ => mul a b) (k.hom x).property
  · rintro _ ⟨⟨p, a⟩, rfl⟩
    exact prime p a
  · intro a
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [← (L.includeFraction J p).commutes a]
    exact prime p _

end

/-- The common polynomial derivative kills all ground scalars. -/
theorem polynomial_C (i : Fin n) (s : S) : jacksonPolynomial i (MvPolynomial.C s) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
  rw [mul_zero, jacksonPolynomial_difference,
    show jacksonShift i (MvPolynomial.C s) = MvPolynomial.C s from (jacksonShift i).commutes s,
    sub_self]

private def jetHom {A K : Type} [CommRing A] [CommRing K] (f : A →+* K) (k : K)
    (D : A →+ K) (h₁ : D 1 = 0)
    (hmul : ∀ x y, D (x * y) = D x * f y + (f x + k * D x) * D y) :
    A →+* QuadraticAlgebra K 0 k where
  toFun x := ⟨f x, D x⟩
  map_zero' := by ext <;> simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_one' := by ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, h₁]
  map_add' x y := by ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    ext
    · simp only [QuadraticAlgebra.re_mul, zero_mul, add_zero, map_mul]
    · simp only [QuadraticAlgebra.im_mul, hmul]
      ring

local notation "B(" U ")" => Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation U)) (Presentation.J (ToricPresentation.toPresentation U))
local notation "ι(" U ")" => Ambient.includeFraction (Presentation.toAmbient (ToricPresentation.toPresentation U)) (Presentation.J (ToricPresentation.toPresentation U))

private def primeD (i : Fin n) (p : Nat.Primes) :
    U.toAmbient.Ef U.J p →+ U.toAmbient.Ef U.J p where
  toFun x := ⟨U.toAmbient.jacksonLocalization p i x.val,
    U.toAmbient.jackson_mem_Ef U.toric U.J p i x.property⟩
  map_zero' := Subtype.ext (map_zero (U.toAmbient.jacksonLocalization p i))
  map_add' x y := Subtype.ext (map_add (U.toAmbient.jacksonLocalization p i) x.val y.val)

private theorem primeD_coeff (i : Fin n) (p : Nat.Primes) (x : P[n]) :
    primeD U i p (algebraMap P[n] _ x) = algebraMap P[n] _ (jacksonPolynomial i x) := by
  apply Subtype.ext
  let L := U.toAmbient
  change L.jacksonLocalization p i (algebraMap P[n] (Localization (L.denoms p)) x) =
    algebraMap P[n] (Localization (L.denoms p)) (jacksonPolynomial i x)
  rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
  exact (L.exists_jacksonLocalization p i).exists.choose_spec x 1

private theorem fraction_exists (i : Fin n) :
    ∃ D : B(U) →ₗ[S] B(U),
      (∀ p x, D (ι(U) p x) = ι(U) p (primeD U i p x)) ∧
      ∀ x y, D (x * y) = D x * y +
        (x + algebraMap P[n] B(U) (MvPolynomial.C h * MvPolynomial.X i) * D x) * D y := by
  let inc := algebraMap P[n] B(U)
  let k := inc (MvPolynomial.C h * MvPolynomial.X i)
  let Q := QuadraticAlgebra B(U) 0 k
  have hmul (x y : P[n]) : inc (jacksonPolynomial i (x * y)) =
      inc (jacksonPolynomial i x) * inc y + (inc x + k * inc (jacksonPolynomial i x)) *
        inc (jacksonPolynomial i y) := by
    have hs : inc (jacksonShift i x) = inc x + k * inc (jacksonPolynomial i x) := by
      rw [show k = inc (MvPolynomial.C h * MvPolynomial.X i) from rfl, ← map_mul, ← map_add,
        jacksonPolynomial_difference, add_sub_cancel]
    rw [jacksonPolynomial_mul, map_add, map_mul, map_mul, hs]
  let α : P[n] →+* Q := jetHom inc k
    (inc.toAddMonoidHom.comp (jacksonPolynomial i).toAddMonoidHom)
    (by
      change inc (jacksonPolynomial i 1) = 0
      rw [← MvPolynomial.C_1, polynomial_C, map_zero]) hmul
  let := α.toAlgebra
  let A (p : Nat.Primes) := CommAlgCat.of P[n] (U.toAmbient.Ef U.J p)
  have h₁ (p : Nat.Primes) : ι(U) p (primeD U i p 1) = 0 := by
    rw [← map_one (algebraMap P[n] (U.toAmbient.Ef U.J p)), primeD_coeff, ← MvPolynomial.C_1,
      polynomial_C, map_zero, map_zero]
  have hδ (p : Nat.Primes) (x y : A p) :
      primeD U i p (x * y) = primeD U i p x * y +
        (x + algebraMap P[n] (A p) (MvPolynomial.C h * MvPolynomial.X i) *
        primeD U i p x) * primeD U i p y :=
    Subtype.ext (U.toAmbient.jacksonLocalization_mul p i x.val y.val)
  have hm (p : Nat.Primes) (x y : A p) :
      ι(U) p (primeD U i p (x * y)) = ι(U) p (primeD U i p x) * ι(U) p y +
        (ι(U) p x + k * ι(U) p (primeD U i p x)) * ι(U) p (primeD U i p y) := by
    rw [hδ, map_add, map_mul, map_mul, map_add, map_mul, AlgHom.commutes]
  let j (p : Nat.Primes) : A p ⟶ CommAlgCat.of P[n] Q :=
    CommAlgCat.ofHom
      { jetHom (ι(U) p).toRingHom k
          ((ι(U) p).toRingHom.toAddMonoidHom.comp (primeD U i p)) (h₁ p) (hm p) with
        commutes' := fun b => by
          change (⟨ι(U) p (algebraMap P[n] (A p) b),
            ι(U) p (primeD U i p (algebraMap P[n] (A p) b))⟩ : Q) =
            ⟨inc b, inc (jacksonPolynomial i b)⟩
          rw [primeD_coeff, AlgHom.commutes, AlgHom.commutes] }
  let g : B(U) →ₐ[P[n]] Q := (Sigma.desc j).hom
  have hg (p : Nat.Primes) (x : A p) :
      g (ι(U) p x) = ⟨ι(U) p x, ι(U) p (primeD U i p x)⟩ :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Sigma.ι_comp_desc j p)) x
  have hre : ∀ x, (g x).re = x := by
    refine fraction_induction U.toAmbient U.J (fun x => (g x).re = x) ?_ ?_ ?_
    · intro p x
      rw [hg]
    · intro x y hx hy
      rw [map_add, QuadraticAlgebra.re_add, hx, hy]
    · intro x y hx hy
      rw [map_mul, QuadraticAlgebra.re_mul, zero_mul, zero_mul, add_zero, hx, hy]
  have hscalar (s : S) : g (inc (MvPolynomial.C s)) = ⟨inc (MvPolynomial.C s), 0⟩ := by
    refine (g.commutes (MvPolynomial.C s)).trans ?_
    change (⟨inc (MvPolynomial.C s), inc (jacksonPolynomial i (MvPolynomial.C s))⟩ : Q) = _
    rw [polynomial_C, map_zero]
  let D : B(U) →ₗ[S] B(U) :=
    { toFun := fun x => (g x).im
      map_add' := fun x y => by rw [map_add, QuadraticAlgebra.im_add]
      map_smul' := fun s x => by
        have hs (z : B(U)) : s • z = inc (MvPolynomial.C s) * z := Algebra.smul_def s z
        rw [RingHom.id_apply, hs, hs, map_mul, hscalar]
        change inc (MvPolynomial.C s) * (g x).im + 0 * (g x).re + k * 0 * (g x).im = _
        rw [zero_mul, mul_zero, zero_mul, add_zero, add_zero] }
  refine ⟨D, fun p x => congrArg QuadraticAlgebra.im (hg p x), fun x y => ?_⟩
  change (g (x * y)).im = (g x).im * y + (x + k * (g x).im) * (g y).im
  rw [map_mul, QuadraticAlgebra.im_mul, hre, hre]
  ring

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. Differentiate on
the primewise coproduct before taking the factorial completion. -/
def fractionPartial (i : Fin n) : B(U) →ₗ[S] B(U) := (fraction_exists U i).choose

private theorem fraction_prime (i : Fin n) (p : Nat.Primes) (x : U.toAmbient.Ef U.J p) :
    fractionPartial U i (ι(U) p x) = ι(U) p (primeD U i p x) :=
  (fraction_exists U i).choose_spec.1 p x

/-- The formula on any of the prime factors, with values in the ordinary coproduct. -/
theorem fractionPartial_prime (i : Fin n) (p : Nat.Primes) (x : U.toAmbient.Ef U.J p) :
    fractionPartial U i (ι(U) p x) = ι(U) p
      ⟨U.toAmbient.jacksonLocalization p i x.val,
        U.toAmbient.jackson_mem_Ef U.toric U.J p i x.property⟩ :=
  fraction_prime U i p x

/-- The polynomial structure map intertwines the two Jackson derivatives. -/
theorem fractionPartial_coeff (i : Fin n) (x : P[n]) :
    fractionPartial U i (algebraMap P[n] B(U) x) = algebraMap P[n] B(U) (jacksonPolynomial i x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (ι(U) p).commutes x, fraction_prime, primeD_coeff, AlgHom.commutes]

/-- The twisted product rule on arbitrary elements of the coproduct. -/
theorem fractionPartial_mul (i : Fin n) (x y : B(U)) :
    fractionPartial U i (x * y) = fractionPartial U i x * y +
      (x + algebraMap P[n] B(U) (MvPolynomial.C h * MvPolynomial.X i) * fractionPartial U i x) *
        fractionPartial U i y :=
  (fraction_exists U i).choose_spec.2 x y

section

/-- Coordinate derivatives commute on polynomials, including on the common block. -/
theorem polynomial_commute (i j : Fin n) :
    Function.Commute (jacksonPolynomial i) (jacksonPolynomial j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  have mon (k : Fin n) (m : Fin n →₀ ℕ) (a : S) :
      jacksonPolynomial k (MvPolynomial.monomial m a) =
        qInt (m k) • MvPolynomial.monomial (m - Finsupp.single k 1) a :=
    Finsupp.lsum_single S (fun d : Fin n →₀ ℕ =>
      qInt (d k) • MvPolynomial.monomial (d - Finsupp.single k 1)) m a
  intro a
  induction a using MvPolynomial.induction_on' with
  | monomial m c =>
    simp only [mon, LinearMap.map_smul, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), tsub_zero, smul_smul]
    rw [tsub_right_comm, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem prime_commute (i j : Fin n) (p : Nat.Primes) :
    Function.Commute (primeD U i p) (primeD U j p) := by
  intro x
  apply Subtype.ext
  let L := U.toAmbient
  change L.jacksonLocalization p i (L.jacksonLocalization p j x.val) =
    L.jacksonLocalization p j (L.jacksonLocalization p i x.val)
  have mk (k : Fin n) (a : P[n]) (s : L.denoms p) :
      L.jacksonLocalization p k (Localization.mk a s) = Localization.mk (jacksonPolynomial k a) s :=
    (L.exists_jacksonLocalization p k).exists.choose_spec a s
  generalize x.val = y
  induction y using Localization.induction_on with
  | H z => rw [mk, mk, mk, mk, polynomial_commute i j]

private theorem cross_zero (i j : Fin n) (hij : i ≠ j) :
    fractionPartial U i (algebraMap P[n] B(U) (MvPolynomial.C h * MvPolynomial.X j)) = 0 := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hz : jacksonPolynomial i (MvPolynomial.X j) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i))
    rw [mul_zero, jacksonPolynomial_difference, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (Ne.symm hij), sub_self]
  rw [fractionPartial_coeff, jacksonPolynomial_mul, polynomial_C, hz, mul_zero, zero_mul,
    zero_add, map_zero]

private theorem commute_product {A : Type} [CommRing A] [Algebra S A]
    (D E : A →ₗ[S] A) (k l : A)
    (hD : ∀ x y, D (x * y) = D x * y + (x + k * D x) * D y)
    (hE : ∀ x y, E (x * y) = E x * y + (x + l * E x) * E y)
    (hDl : D l = 0) (hEk : E k = 0) (x y : A)
    (hx : D (E x) = E (D x)) (hy : D (E y) = E (D y)) :
    D (E (x * y)) = E (D (x * y)) := by
  rw [hE x y, hD x y, map_add, map_add, hD, hD, hE, hE, map_add, map_add, hD, hE,
    hDl, hEk, hx, hy]
  ring

end

/-- Paper: Complete proof of Proposition I.3.5.4.1, p. 106. The coproduct
operators commute. The mixed product terms cancel because the two differentiation
directions kill one another's factors of the form h times a coordinate. -/
theorem fractionPartial_commute (i j : Fin n) :
    Function.Commute (fractionPartial U i) (fractionPartial U j) := by
  by_cases hij : i = j
  · subst j
    exact Function.Commute.refl _
  let D := fractionPartial U
  refine fraction_induction U.toAmbient U.J (fun x => D i (D j x) = D j (D i x)) ?_ ?_
    (commute_product _ _ _ _ (fractionPartial_mul U i) (fractionPartial_mul U j)
      (cross_zero U i j hij) (cross_zero U j i (Ne.symm hij)))
  · intro p x
    simp only [D, fraction_prime, prime_commute U i j p x]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- Naturality extends from prime factors and the common coordinate to
all sums and products. No injectivity on the other variables is required. -/
theorem fractionPartial_natural {m : ℕ} {T' : Type} [CommRing T'] [Algebra S T']
    (U' : ToricPresentation m T') (f : B(U) →+* B(U')) (i : Fin n) (j : Fin m)
    (hk : f (algebraMap P[n] B(U) (MvPolynomial.C h * MvPolynomial.X i)) =
      algebraMap P[m] B(U') (MvPolynomial.C h * MvPolynomial.X j))
    (hp : ∀ p x, f (fractionPartial U i (ι(U) p x)) = fractionPartial U' j (f (ι(U) p x)))
    (x : B(U)) : f (fractionPartial U i x) = fractionPartial U' j (f x) := by
  refine fraction_induction U.toAmbient U.J
    (fun y => f (fractionPartial U i y) = fractionPartial U' j (f y)) hp ?_ ?_ x
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro a b ha hb
    rw [fractionPartial_mul, map_add, map_mul, map_mul, map_add, map_mul, hk, ha, hb, map_mul f,
      fractionPartial_mul]

end Masullo.ADII.Scholze.RelativeNerve
