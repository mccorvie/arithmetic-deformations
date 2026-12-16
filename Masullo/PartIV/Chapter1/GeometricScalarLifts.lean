module

public import Masullo.PartIV.Chapter1.GenericFibres
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Masullo.PartIV.Chapter1.GeometricScalarLifts_Imports

/-! Complete IV.1.2.3, p. 381. The cubic cover, scalar lifts and parameter inertia. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.3 (part 1): Ramified cube-root cover over `F = ℚ` (p. 381) -/

section RationalCubeRootExample

/-- Paper: Complete IV.1.2.3, p. 381. For `F = ℚ` and `k = ℚ̄`, choosing a cube root `c_p ∈ k`
for each prime `p` defines a group homomorphism `c : ℚˣ → kˣ` with `c(a)^3 = a` for all
`a ∈ ℚˣ`. -/
theorem exists_rat_cubeRoot_hom :
    ∃ c : ℚˣ →* (AlgebraicClosure ℚ)ˣ,
      ∀ a : ℚˣ, c a ^ 3 = Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom a := by
  let K := AlgebraicClosure ℚ
  choose root hroot using fun p : ℕ ↦ IsAlgClosed.exists_pow_nat_eq (p : K) (n := 3) (by decide)
  let g : ℤ →*₀ K :=
    { toFun a := (a.sign : K) * a.natAbs.factorization.prod (fun p e ↦ root p ^ e)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        simp only [Int.sign_mul, Int.cast_mul, Int.natAbs_mul,
          Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
          Finsupp.prod_add_index' (fun p ↦ pow_zero (root p)) (fun p i j ↦ pow_add (root p) i j)]
        ac_rfl }
  have hg (a : ℤ) : g a ^ 3 = (a : K) := by
    by_cases ha : a = 0
    · simp [ha]
    have hs : ((a.sign : K) ^ 3) = (a.sign : K) := by
      rcases a with n | n
      · cases n <;> norm_num [Int.sign]
      · norm_num
    change ((a.sign : K) * a.natAbs.factorization.prod (fun p e ↦ root p ^ e)) ^ 3 = _
    have hp : (a.natAbs.factorization.prod (fun p e ↦ root p ^ e)) ^ 3 =
        (a.natAbs : K) := by
      calc
        _ = ((a.natAbs.factorization.prod (· ^ ·) : ℕ) : K) := by
          simp only [Finsupp.prod, ← Finset.prod_pow, pow_right_comm (root _) _ 3, hroot,
            Nat.cast_prod, Nat.cast_pow]
        _ = _ := congrArg (fun n : ℕ ↦ (n : K))
          (Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr ha))
    rw [mul_pow, hs, hp, ← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
  let L := IsLocalization.toLocalizationMap ℤ⁰ ℚ
  have hu (y : ℤ⁰) : IsUnit (g y) := by
    apply isUnit_iff_ne_zero.mpr
    intro hy
    exact (mem_nonZeroDivisors_iff_ne_zero.mp y.property) (Int.cast_eq_zero.mp
      (by simpa only [hy, zero_pow (by decide : (3 : ℕ) ≠ 0)] using (hg y).symm))
  let h := L.lift₀ g hu
  have h_int (x : ℤ) : h (L x) = g x := L.lift_eq hu x
  have h_cube (x : ℚ) : h x ^ 3 = algebraMap ℚ K x := by
    obtain ⟨⟨a, b⟩, hab⟩ := L.surj x
    have h₁ : h x ^ 3 * (b : ℤ) = (a : K) := by
      rw [← hg (b : ℤ), ← mul_pow, ← h_int, ← map_mul, hab, h_int, hg]
    have h₂ : algebraMap ℚ K x * (b : ℤ) = (a : K) := by
      change x * algebraMap ℤ ℚ (b : ℤ) = algebraMap ℤ ℚ a at hab
      simpa only [map_mul, algebraMap_int_eq, Int.coe_castRingHom, map_intCast] using
        congrArg (algebraMap ℚ K) hab
    exact mul_right_cancel₀ (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp b.property))
      (h₁.trans h₂.symm)
  exact ⟨Units.map h.toMonoidHom, fun a ↦ Units.ext (h_cube a)⟩

section CubicDescent

/-- A prime outside the discriminant has ramification index one at every prime above it.
If it were a cube, each such index would be divisible by three. -/
private theorem exists_prime_not_cube (K : Type*) [Field K] [NumberField K] :
    ∃ p : ℕ, p.Prime ∧ ∀ x : K, x ^ 3 ≠ p := by
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes ((NumberField.discr K).natAbs + 1)
  refine ⟨p, hp, fun x hx ↦ ?_⟩
  have hpd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro h
    exact (Nat.not_succ_le_self _)
      (hlarge.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) (Int.natCast_dvd.mp h)))
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hu := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp').mp hpd
  let I := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hp'.ne_zero
  have : I.IsMaximal := ((Ideal.span_singleton_prime hp'.ne_zero).mpr hp').isMaximal hI
  obtain ⟨P, hP, hPI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) I
  let w : 𝓞 K := ⟨x, IsIntegral.of_pow (n := 3) (by decide) (hx ▸ isIntegral_natCast _)⟩
  have hw : w ^ 3 = (p : 𝓞 K) := by
    apply RingOfIntegers.ext
    push_cast
    exact hx
  have hP' := Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hI P) hP.isPrime
  have he := hu.ramificationIdx_eq_one hPI
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P
    (Ideal.map_ne_bot_of_ne_bot hI)] at he
  simp only [I, Ideal.map_span, Set.image_singleton, map_natCast, ← hw,
    ← Ideal.span_singleton_pow, multiplicity_pow hP'] at he
  omega

/-- If the ratio of two cubes is constant, so is the ratio of their roots. -/
private theorem cube_ratio {k L : Type*} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {a : k} {x y : L} (hy : y ≠ 0) (h : x ^ 3 = algebraMap k L a * y ^ 3) :
    ∃ d : k, x = algebraMap k L d * y ∧ d ^ 3 = a := by
  have he : (x / y) ^ 3 = algebraMap k L a := by
    rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
  have hi : IsIntegral k (x / y) := IsIntegral.of_pow (n := 3) (by decide)
    (he.symm ▸ isIntegral_algebraMap)
  obtain ⟨d, hd⟩ := hi.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
  refine ⟨d, by rw [hd, div_mul_cancel₀ x hy], (algebraMap k L).injective ?_⟩
  rw [map_pow, hd, he]

/-- If the lift of a scalar commutes with coefficient conjugation, then the ratio
`τ y / y` is fixed by every conjugation and gives a cube root in the ground field. -/
private theorem cube_of_commuting_lifts {H k T : Type*} [Field H] [Field k] [IsAlgClosed k]
    [Algebra H k] [IsGalois H k] [CommRing T] (hT : IsField T) (ι : k →+* T)
    (τ : T ≃+* T) (hτ : ∀ b, τ (ι b) = ι b) (y : T) (hy : y ≠ 0)
    (a : H) (ha : τ (y ^ 3) = ι (algebraMap H k a) * y ^ 3)
    (hcomm : ∀ σ : Gal(k/H), ∃ S : T →+* T, (∀ b, S (ι b) = ι (σ b)) ∧
      S (y ^ 3) = y ^ 3 ∧ Function.Commute S τ) :
    ∃ d : H, d ^ 3 = a := by
  let : Field T := hT.toField
  let : Algebra k T := ι.toAlgebra
  rw [map_pow] at ha
  obtain ⟨d, hd, hd3⟩ := cube_ratio (a := algebraMap H k a) hy ha
  change τ y = ι d * y at hd
  have hfix : d ∈ Set.range (algebraMap H k) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed d).mpr
    intro σ
    obtain ⟨S, hS, hSy, hc⟩ := hcomm σ
    obtain ⟨b, hb, _⟩ := cube_ratio (x := S y) (a := (1 : k)) hy
      (by rw [← map_pow, hSy, map_one, one_mul])
    change S y = ι b * y at hb
    have he := hc y
    rw [hd, map_mul, hS, hb, map_mul, hτ, hd, mul_left_comm (ι b), ← hb] at he
    exact ι.injective (mul_right_cancel₀ ((map_ne_zero S).mpr hy) he)
  obtain ⟨b, rfl⟩ := hfix
  exact ⟨b, (algebraMap H k).injective (by rw [map_pow, hd3])⟩

end CubicDescent

section TensorConjugation

/-- Coefficient conjugation fixes the parameter and commutes with rational scaling. -/
private theorem horizontal_conjugation {H k : Type u} [Field H] [Field k]
    [Algebra ℚ H] [Algebra ℚ k] [Algebra H k] [IsScalarTower ℚ H k]
    (σ : Gal(k/H)) (a : ℚˣ) :
    letI : Algebra (HorizontalField H) (HorizontalField k) :=
      (HorizontalField.map (algebraMap H k)).toAlgebra
    ∃ s : HorizontalField k →ₐ[HorizontalField H] HorizontalField k,
      (∀ b, s (algebraMap k (HorizontalField k) b) = algebraMap k (HorizontalField k) (σ b)) ∧
      s (HorizontalField.ofPowerSeries k PowerSeries.X) =
        HorizontalField.ofPowerSeries k PowerSeries.X ∧
      Function.Commute s (zScaleEquiv (Units.map (algebraMap ℚ k).toMonoidHom a)) := by
  let _ : Algebra (HorizontalField H) (HorizontalField k) :=
    (HorizontalField.map (algebraMap H k)).toAlgebra
  let s : HorizontalField k →ₐ[HorizontalField H] HorizontalField k :=
    { HorizontalField.map σ.toRingHom with
      commutes' := fun f ↦ by
        apply (HorizontalField.toLaurentSeries k).injective
        ext i
        exact σ.commutes ((HorizontalField.toLaurentSeries H f).coeff i) }
  have hs (f : HorizontalField k) : HorizontalField.toLaurentSeries k (s f) =
      (HorizontalField.toLaurentSeries k f).map σ.toRingHom := rfl
  refine ⟨s, fun b ↦ ?_, ?_, fun f ↦ ?_⟩
  · apply (HorizontalField.toLaurentSeries k).injective
    simp only [hs, HorizontalField.algebraMap_eq, HorizontalField.toLaurentSeries_ofPowerSeries,
      HahnSeries.ofPowerSeries_C, HahnSeries.map_C]
    rfl
  · apply (HorizontalField.toLaurentSeries k).injective
    rw [hs, HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_X]
    exact (HahnSeries.map_single σ.toRingHom.toZeroHom).trans
      (congrArg (HahnSeries.single (1 : ℤ)) (map_one σ))
  · let b := Units.map (algebraMap ℚ k).toMonoidHom a
    have hb : Units.map σ.toRingHom.toMonoidHom b = b :=
      Units.ext ((σ.restrictScalars ℚ).commutes (a : ℚ))
    apply (HorizontalField.toLaurentSeries k).injective
    ext i
    change σ (((b ^ i : kˣ) : k) * (HorizontalField.toLaurentSeries k f).coeff i) =
      ((b ^ i : kˣ) : k) * σ ((HorizontalField.toLaurentSeries k f).coeff i)
    rw [map_mul]
    exact congrArg (· * _) (congrArg Units.val
      ((map_zpow (Units.map σ.toRingHom.toMonoidHom) b i).trans (by rw [hb])))

/-- Extend a commuting coefficient map by the identity on the second factor. -/
private theorem tensor_conjugation {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (τ : A ⊗[R] B ≃+* A ⊗[R] B) (s : A → A) (t : B → B)
    (hτ : ∀ x y, τ (x ⊗ₜ[R] y) = s x ⊗ₜ[R] t y)
    (φ : A →ₐ[R] A) (hs : Function.Commute φ s) :
    ∃ S : A ⊗[R] B →+* A ⊗[R] B,
      (∀ f, S (algebraMap A _ f) = algebraMap A _ (φ f)) ∧ Function.Commute S τ := by
  let S := (Algebra.TensorProduct.map φ (AlgHom.id R B)).toRingHom
  have hS (x : A) (y : B) : S (x ⊗ₜ[R] y) = φ x ⊗ₜ[R] y := rfl
  refine ⟨S, fun f ↦ hS f 1, fun z ↦ ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [hτ, hS, hS, hτ, hs x]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end TensorConjugation

section CubicObstruction

/-- In an equivariant cover over H, if the scalar extension to k is a field
containing a cube root of the parameter, then every rational prime is a cube in H. -/
private theorem prime_cube_of_base_change {H k : Type} [Field H] [Field k]
    [Algebra ℚ H] [Algebra ℚ k] [Algebra H k] [IsScalarTower ℚ H k]
    [IsAlgClosed k] [IsGalois H k] (E : EquivariantGenericCover ℚ H)
    {p : ℕ} (hp : p.Prime) :
    letI : Algebra (HorizontalField H) (HorizontalField k) :=
      (HorizontalField.map (algebraMap H k)).toAlgebra
    let T := HorizontalField k ⊗[HorizontalField H] E.alg.obj
    IsField T → ∀ y : T,
      y ^ 3 = algebraMap (HorizontalField k) T (HorizontalField.ofPowerSeries k PowerSeries.X) →
      ∃ d : H, d ^ 3 = p := by
  let _ : Algebra (HorizontalField H) (HorizontalField k) :=
    (HorizontalField.map (algebraMap H k)).toAlgebra
  intro T hT y hy
  have : Nontrivial T := hT.nontrivial
  let a := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  let b := Units.map (algebraMap ℚ k).toMonoidHom a
  have hb : (b : k) = algebraMap H k (p : H) := by
    change algebraMap ℚ k (p : ℚ) = _
    rw [map_natCast, map_natCast]
  -- On pure tensors the scalar acts separately on each factor. This is what lets
  -- conjugation of the first factor commute with the lift.
  obtain ⟨τ, hτ⟩ := (existsUnique_genericBaseChangeAct ℚ (K₂ := k) E a).exists
  let j := algebraMap (HorizontalField k) T
  have hj (f : HorizontalField k) : τ (j f) = j (zScaleEquiv b f) :=
    (hτ f 1).trans (by rw [map_one]; rfl)
  have hy0 : y ≠ 0 := by
    intro h
    have hz : HorizontalField.ofPowerSeries k PowerSeries.X ≠ 0 := by
      apply (map_ne_zero (HorizontalField.toLaurentSeries k)).mp
      rw [HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_X]
      exact HahnSeries.single_ne_zero one_ne_zero
    exact (map_ne_zero j).mpr hz (hy.symm.trans (by rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)]))
  refine cube_of_commuting_lifts hT (j.comp (algebraMap k (HorizontalField k))) τ
    (fun c ↦ (hj _).trans (congrArg j ((zScaleEquiv b).commutes c))) y hy0 (p : H) ?_ ?_
  · rw [hy, hj, zScaleEquiv_X, Algebra.smul_def, hb, map_mul]
    rfl
  · intro σ
    obtain ⟨φ, hφ, hX, hc⟩ := horizontal_conjugation σ a
    obtain ⟨S, hS, hc'⟩ := tensor_conjugation τ (zScaleEquiv b) (E.act a) hτ φ hc
    exact ⟨S, fun c ↦ (hS _).trans (congrArg j (hφ c)),
      by rw [hy, hS, hX], hc'⟩

/-- An isomorphism with a base change would transport both the field structure
and the parameter root to the tensor product. -/
private theorem no_descent_of_parameter_cube {k : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [IsGalois ℚ k] (E : EquivariantGenericCover ℚ k)
    (hE : IsField E.alg.obj) (y : E.alg.obj)
    (hy : y ^ 3 = algebraMap (HorizontalField k) E.alg.obj
      (HorizontalField.ofPowerSeries k PowerSeries.X))
    (H : IntermediateField ℚ k) [FiniteDimensional ℚ H] (E' : EquivariantGenericCover ℚ H) :
    IsEmpty ((genericCoverBaseChange ℚ H k).obj E' ≅ E) := by
  refine ⟨fun i ↦ ?_⟩
  have : NumberField H := NumberField.of_module_finite ℚ H
  have : IsGalois H k := IsGalois.tower_top_of_isGalois ℚ H k
  let e := AlgEquiv.ofAlgHom i.hom.toAlgHom i.inv.toAlgHom
    (congrArg EquivariantGenericCover.Hom.toAlgHom i.hom_inv_id)
    (congrArg EquivariantGenericCover.Hom.toAlgHom i.inv_hom_id)
  obtain ⟨p, hp, hx⟩ := exists_prime_not_cube H
  have he := (MulEquiv.isField_congr e.toMulEquiv).mp hE
  have hey : (e y) ^ 3 = algebraMap (HorizontalField k) _
      (HorizontalField.ofPowerSeries k PowerSeries.X) := by
    rw [← map_pow, hy, e.commutes]
  obtain ⟨d, hd⟩ := prime_cube_of_base_change (k := k) E' hp he (e y) hey
  exact hx d hd

end CubicObstruction

section ParameterBinomial

open Polynomial

private theorem parameter_binomial_irreducible (k : Type u) [Field k] (n : ℕ+) :
    Irreducible (X ^ (n : ℕ) - C (HorizontalField.ofPowerSeries k PowerSeries.X)) := by
  apply (MulEquiv.irreducible_iff (Polynomial.mapEquiv (HorizontalField.toLaurentSeries k))).mp
  change Irreducible ((X ^ (n : ℕ) - C (HorizontalField.ofPowerSeries k PowerSeries.X)).map
    (HorizontalField.toLaurentSeries k).toRingHom)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  change Irreducible (X ^ (n : ℕ) - C
    (HorizontalField.toLaurentSeries k (HorizontalField.ofPowerSeries k PowerSeries.X)))
  rw [HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_X]
  exact TauCeti.LaurentSeries.irreducible_X_pow_sub_C_single k n

private theorem zScale_mul_apply {k : Type u} [Field k] (a b : kˣ) (x : HorizontalField k) :
    zScaleEquiv (a * b) x = zScaleEquiv b (zScaleEquiv a x) := by
  apply (HorizontalField.toLaurentSeries k).injective
  ext i
  rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, mul_zpow, Units.val_mul]
  ac_rfl

private theorem zScale_one_apply {k : Type u} [Field k] (x : HorizontalField k) :
    zScaleEquiv (1 : kˣ) x = x := by
  apply (HorizontalField.toLaurentSeries k).injective
  ext i
  rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]

end ParameterBinomial

/-- Paper: Complete IV.1.2.3, p. 381. For any cube-root homomorphism `c : ℚˣ → ℚ̄ˣ`, the Kummer
equation `z = y^3` with `a ∈ ℚˣ` acting by `y ↦ c(a) · y` defines a `ℚˣ`-equivariant finite étale
cover of `T_{ℚ̄}` whose defining equation is over `ℚ`, yet which cannot descend to any finite
extension `H'/ℚ` in `ℚ̄` (since by Proposition IV.1.2.2.1 covers over number fields are unramified
in the parameter `z`). -/
theorem ratCubeRootCover_no_numberField_descent (c : ℚˣ →* (AlgebraicClosure ℚ)ˣ)
    (hc : ∀ a : ℚˣ, c a ^ 3 = Units.map (algebraMap ℚ (AlgebraicClosure ℚ)).toMonoidHom a) :
    let k := AlgebraicClosure ℚ
    let z : HorizontalField k := HorizontalField.ofPowerSeries k PowerSeries.X
    let f : Polynomial (HorizontalField k) := Polynomial.X ^ 3 - Polynomial.C z
    ∃ (E : EquivariantGenericCover ℚ k)
      (e : E.alg.obj ≃ₐ[HorizontalField k] AdjoinRoot f),
      (∀ a : ℚˣ,
        e (E.act a (e.symm (AdjoinRoot.root f))) =
          algebraMap (HorizontalField k) (AdjoinRoot f)
            (algebraMap k (HorizontalField k) (c a : k)) * AdjoinRoot.root f) ∧
      ∀ (H' : IntermediateField ℚ k) [FiniteDimensional ℚ H']
        (E' : EquivariantGenericCover ℚ H'),
        IsEmpty ((genericCoverBaseChange ℚ H' k).obj E' ≅ E) := by
  intro k z f
  let B := HorizontalField k
  have : Fact (Irreducible f) := ⟨parameter_binomial_irreducible k 3⟩
  have : Module.Finite B (AdjoinRoot f) :=
    (Polynomial.monic_X_pow_sub_C z (n := 3) (by decide)).finite_adjoinRoot
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  have : Algebra.Etale B (AdjoinRoot f) := ⟨Algebra.FormallyEtale.of_isSeparable _ _, inferInstance⟩
  let ι := AdjoinRoot.of f
  let y := AdjoinRoot.root f
  have hy : y ^ 3 = ι z := AdjoinRoot.root_X_pow_sub_C_pow 3 z
  let s (a : ℚˣ) := zScaleEquiv (Units.map (algebraMap ℚ k).toMonoidHom a)
  let d (a : ℚˣ) := algebraMap k B (c a : k)
  have hd (a : ℚˣ) : d a ^ 3 = algebraMap k B
      (↑(Units.map (algebraMap ℚ k).toMonoidHom a) : k) := by
    change algebraMap k B (c a : k) ^ 3 = _
    rw [← map_pow]
    exact congrArg (algebraMap k B) (congrArg Units.val (hc a))
  let τ (a : ℚˣ) : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (ι.comp (s a).toRingHom) (ι (d a) * y) (by
      simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, RingHom.comp_apply, mul_pow, ← map_pow, hy, hd, ← map_mul]
      exact sub_eq_zero.mpr (congrArg ι ((zScaleEquiv_X _).trans (Algebra.smul_def _ _)).symm))
  have hι (a : ℚˣ) (x : B) : τ a (ι x) = ι (s a x) := AdjoinRoot.lift_of _
  have hτ (a : ℚˣ) : τ a y = ι (d a) * y := AdjoinRoot.lift_root _
  have h_one : τ 1 = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ ?_) ?_
    · change τ 1 (ι x) = ι x
      simp only [hι, s, map_one, zScale_one_apply]
    · change τ 1 y = y
      simp only [hτ, d, map_one, Units.val_one, one_mul]
  have h_mul (a b : ℚˣ) : τ (a * b) = (τ b).comp (τ a) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ ?_) ?_
    · change τ (a * b) (ι x) = τ b (τ a (ι x))
      simp only [hι, s, map_mul, zScale_mul_apply]
    · change τ (a * b) y = τ b (τ a y)
      simp only [hτ, map_mul, hι, d, Units.val_mul, mul_assoc]
      rw [(s b).commutes]
  let E : EquivariantGenericCover ℚ k :=
    { alg := CommAlgCat.FiniteEtale.of B (AdjoinRoot f)
      act := fun a ↦ RingEquiv.ofRingHom (τ a) (τ a⁻¹)
        (by rw [← h_mul, inv_mul_cancel, h_one]) (by rw [← h_mul, mul_inv_cancel, h_one])
      act_algebraMap := hι
      act_one := RingHom.congr_fun h_one
      act_mul := fun a b ↦ RingHom.congr_fun (h_mul a b) }
  exact ⟨E, AlgEquiv.refl, hτ, no_descent_of_parameter_cube E (Field.toIsField (AdjoinRoot f)) y hy⟩

end RationalCubeRootExample

/-! ### IV.1.2.3 (part 2): The group of lifts `\widetilde{D}`, inertia `I_z`, and `L` (p. 381) -/

section ScalarLiftsAndInertia

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Canonical field embedding `F →+* AlgebraicClosure H` via `F → H → H̄`. -/
@[expose] def groundToAlgClosure : F →+* AlgebraicClosure H :=
  (algebraMap H (AlgebraicClosure H)).comp (algebraMap F H)

/-- Paper: Complete IV.1.2.3, eq. (IV.1.2.3.1) (`iv:genlifts`), p. 381. The group `\widetilde{D}`
of compatible lifts of scalars `a ∈ D = Fˣ` to all roots `z^{1/n}` simultaneously:
`\widetilde{D} = { (c_n)_{n ≥ 1} ∈ ∏_{n ≥ 1} kˣ : c_1 ∈ D, c_{nr}^r = c_n (n, r ≥ 1) }`. -/
@[ext]
structure ScalarLift : Type u where
  scalar : Fˣ
  coord : ℕ+ → (AlgebraicClosure H)ˣ
  coord_one : coord 1 = Units.map (groundToAlgClosure F H).toMonoidHom scalar
  coord_pow : ∀ n r : ℕ+, coord (n * r) ^ (r : ℕ) = coord n

instance instCommGroupScalarLift : CommGroup (ScalarLift F H) where
  mul x y :=
    { scalar := x.scalar * y.scalar
      coord n := x.coord n * y.coord n
      coord_one := by rw [x.coord_one, y.coord_one, map_mul]
      coord_pow n r := by rw [mul_pow, x.coord_pow, y.coord_pow] }
  one :=
    { scalar := 1
      coord _ := 1
      coord_one := by rw [map_one]
      coord_pow _ _ := one_pow _ }
  inv x :=
    { scalar := x.scalar⁻¹
      coord n := (x.coord n)⁻¹
      coord_one := by rw [x.coord_one, map_inv]
      coord_pow n r := by rw [inv_pow, x.coord_pow] }
  mul_assoc _ _ _ := ScalarLift.ext (mul_assoc _ _ _) (funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := ScalarLift.ext (one_mul _) (funext fun _ ↦ one_mul _)
  mul_one _ := ScalarLift.ext (mul_one _) (funext fun _ ↦ mul_one _)
  inv_mul_cancel _ := ScalarLift.ext (inv_mul_cancel _) (funext fun _ ↦ inv_mul_cancel _)
  mul_comm _ _ := ScalarLift.ext (mul_comm _ _) (funext fun _ ↦ mul_comm _ _)

/-- Paper: Complete IV.1.2.3, p. 381. Topology on `\widetilde{D}` induced from the product
`∏_{n ≥ 1} kˣ` where each factor `kˣ` carries the discrete topology. -/
instance instTopologicalSpaceScalarLift : TopologicalSpace (ScalarLift F H) :=
  TopologicalSpace.induced ScalarLift.coord
    (@Pi.topologicalSpace ℕ+ (fun _ ↦ (AlgebraicClosure H)ˣ) (fun _ ↦ ⊥))

instance instIsTopologicalGroupScalarLift : IsTopologicalGroup (ScalarLift F H) := by
  let _ : TopologicalSpace (AlgebraicClosure H)ˣ := ⊥
  have _ : DiscreteTopology (AlgebraicClosure H)ˣ := ⟨rfl⟩
  have _ : IsTopologicalGroup (ℕ+ → (AlgebraicClosure H)ˣ) := inferInstance
  refine
    { continuous_mul := by
        rw [continuous_induced_rng]
        exact (continuous_induced_dom.comp continuous_fst).mul
          (continuous_induced_dom.comp continuous_snd)
      continuous_inv := by
        rw [continuous_induced_rng]
        exact continuous_induced_dom.inv }

/-- Paper: Complete IV.1.2.3, p. 381. The projection `\widetilde{D} → D = Fˣ` sending
`(c_n)_{n ≥ 1}` to `c_1 ∈ D`. -/
@[expose] def ScalarLift.proj : ScalarLift F H →* Fˣ where
  toFun c := c.scalar
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Paper: Complete IV.1.2.3, p. 381. Projection `\widetilde{D} → D` is surjective (by choosing
successive roots at the indices `n!`). -/
theorem ScalarLift.proj_surjective : Function.Surjective (ScalarLift.proj F H) := by
  classical
  intro a
  let K := AlgebraicClosure H
  let a₀ := Units.map (groundToAlgClosure F H).toMonoidHom a
  have hroot (m : ℕ) (x : Kˣ) : ∃ y : Kˣ, y ^ (m + 1) = x := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (Nat.succ_pos m)
    have hy₀ : y ≠ 0 := by
      rintro rfl
      exact x.ne_zero (hy.symm.trans (zero_pow (Nat.succ_ne_zero m)))
    exact ⟨Units.mk0 y hy₀, Units.ext hy⟩
  choose root hroot using hroot
  let b : ℕ → Kˣ := Nat.rec a₀ root
  have hb (m : ℕ) : b (m + 1) ^ (m + 1) = b m := hroot m (b m)
  let c (n : ℕ+) := b n ^ ((n : ℕ).factorial / (n : ℕ))
  have stable (n : ℕ+) (m : ℕ) (hm : (n : ℕ) ≤ m) :
      b m ^ (m.factorial / (n : ℕ)) = c n := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial n.pos hm),
        pow_mul, hb, ih]
  refine ⟨⟨a, c, ?_, ?_⟩, rfl⟩
  · change b 1 ^ (Nat.factorial 1 / 1) = a₀
    rw [Nat.factorial_one, Nat.div_one]
    exact hb 0
  · intro n r
    let m : ℕ := (n : ℕ) * (r : ℕ)
    have hm : (n : ℕ) ≤ m := Nat.le_mul_of_pos_right _ r.pos
    have he : (m.factorial / m) * (r : ℕ) = m.factorial / (n : ℕ) := by
      calc
        _ = (m * (m.factorial / m)) / (n : ℕ) := by
          change _ = (((n : ℕ) * (r : ℕ)) * (m.factorial / m)) / (n : ℕ)
          rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ n.pos, Nat.mul_comm]
        _ = _ := by rw [Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.lt_of_lt_of_le n.pos hm) le_rfl)]
    change (b m ^ (m.factorial / m)) ^ (r : ℕ) = c n
    rw [← pow_mul, he, stable n m hm]

/-- Paper: Complete IV.1.2.3, eq. (IV.1.2.3.2) (`iv:geninertia`), p. 381. The parameter inertia
group `I_z = \varprojlim_n \mu_n(k) = \widehat{ℤ}(1)`. -/
@[ext]
structure ParameterInertia (H : Type u) [Field H] [NumberField H] : Type u where
  coord : ∀ n : ℕ+, rootsOfUnity (n : ℕ) (AlgebraicClosure H)
  compat : ∀ n r : ℕ+, (coord (n * r) : (AlgebraicClosure H)ˣ) ^ (r : ℕ) = coord n

instance instCommGroupParameterInertia : CommGroup (ParameterInertia H) where
  mul x y :=
    { coord n := x.coord n * y.coord n
      compat n r := by
        change ((x.coord (n * r) : (AlgebraicClosure H)ˣ) *
            (y.coord (n * r) : (AlgebraicClosure H)ˣ)) ^ (r : ℕ) =
          (x.coord n : (AlgebraicClosure H)ˣ) * (y.coord n : (AlgebraicClosure H)ˣ)
        rw [mul_pow, x.compat, y.compat] }
  one :=
    { coord _ := 1
      compat _ _ := one_pow _ }
  inv x :=
    { coord n := (x.coord n)⁻¹
      compat n r := by
        change ((x.coord (n * r) : (AlgebraicClosure H)ˣ)⁻¹) ^ (r : ℕ) =
          (x.coord n : (AlgebraicClosure H)ˣ)⁻¹
        rw [inv_pow, x.compat] }
  mul_assoc _ _ _ := ParameterInertia.ext (funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := ParameterInertia.ext (funext fun _ ↦ one_mul _)
  mul_one _ := ParameterInertia.ext (funext fun _ ↦ mul_one _)
  inv_mul_cancel _ := ParameterInertia.ext (funext fun _ ↦ inv_mul_cancel _)
  mul_comm _ _ := ParameterInertia.ext (funext fun _ ↦ mul_comm _ _)

/-- Profinite product topology on `I_z = \varprojlim_n \mu_n(k)` induced from discrete factors. -/
instance instTopologicalSpaceParameterInertia : TopologicalSpace (ParameterInertia H) :=
  TopologicalSpace.induced (fun x n ↦ (x.coord n : (AlgebraicClosure H)ˣ))
    (@Pi.topologicalSpace ℕ+ (fun _ ↦ (AlgebraicClosure H)ˣ) (fun _ ↦ ⊥))

instance instIsTopologicalGroupParameterInertia : IsTopologicalGroup (ParameterInertia H) := by
  let _ : TopologicalSpace (AlgebraicClosure H)ˣ := ⊥
  have _ : DiscreteTopology (AlgebraicClosure H)ˣ := ⟨rfl⟩
  have _ : IsTopologicalGroup (ℕ+ → (AlgebraicClosure H)ˣ) := inferInstance
  have hdom : Continuous (fun x : ParameterInertia H ↦
      fun n : ℕ+ ↦ (x.coord n : (AlgebraicClosure H)ˣ)) :=
    continuous_induced_dom
  refine
    { continuous_mul := by
        rw [continuous_induced_rng]
        exact (hdom.comp continuous_fst).mul (hdom.comp continuous_snd)
      continuous_inv := by
        rw [continuous_induced_rng]
        exact hdom.inv }

section ParameterInertiaCoordinates

private theorem parameterInertia_coord_injective :
    Function.Injective (fun (x : ParameterInertia H) n ↦ (x.coord n : (AlgebraicClosure H)ˣ)) :=
  fun _ _ h ↦ ParameterInertia.ext (funext fun n ↦ Subtype.ext (congrFun h n))

end ParameterInertiaCoordinates

theorem parameterInertia_compactSpace : CompactSpace (ParameterInertia H) := by
  let _ : TopologicalSpace (AlgebraicClosure H)ˣ := ⊥
  have : DiscreteTopology (AlgebraicClosure H)ˣ := ⟨rfl⟩
  let incl (x : ParameterInertia H) (n : ℕ+) := (x.coord n : (AlgebraicClosure H)ˣ)
  have hi : Topology.IsInducing incl := ⟨rfl⟩
  let μ (n : ℕ+) : Set (AlgebraicClosure H)ˣ := rootsOfUnity (n : ℕ) (AlgebraicClosure H)
  let compat (n r : ℕ+) : Set (ℕ+ → (AlgebraicClosure H)ˣ) :=
    {x | x (n * r) ^ (r : ℕ) = x n}
  have hr : Set.range incl = Set.pi Set.univ μ ∩ ⋂ n, ⋂ r, compat n r := by
    ext x
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_iInter]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨fun n ↦ (y.coord n).property, y.compat⟩
    · rintro ⟨hx, hc⟩
      exact ⟨⟨fun n ↦ ⟨x n, hx n⟩, hc⟩, rfl⟩
  refine ⟨hi.isCompact_iff.mpr ?_⟩
  rw [Set.image_univ, hr]
  have hc : IsCompact (Set.pi Set.univ μ) := isCompact_univ_pi fun n ↦ by
    have : Finite (μ n) := inferInstanceAs (Finite (rootsOfUnity (n : ℕ) (AlgebraicClosure H)))
    exact (Set.toFinite (μ n)).isCompact
  refine hc.inter_right (isClosed_iInter fun n ↦ isClosed_iInter fun r ↦ ?_)
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := fun z : (AlgebraicClosure H)ˣ ↦ z ^ (r : ℕ))).comp
      (continuous_apply (n * r)))
    (continuous_apply n)

theorem parameterInertia_totallyDisconnectedSpace :
    TotallyDisconnectedSpace (ParameterInertia H) := by
  let _ : TopologicalSpace (AlgebraicClosure H)ˣ := ⊥
  have : DiscreteTopology (AlgebraicClosure H)ˣ := ⟨rfl⟩
  have hi : Topology.IsEmbedding
      (fun (x : ParameterInertia H) n ↦ (x.coord n : (AlgebraicClosure H)ˣ)) :=
    ⟨⟨rfl⟩, parameterInertia_coord_injective H⟩
  exact hi.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem parameterInertia_t2Space : T2Space (ParameterInertia H) := by
  let _ : TopologicalSpace (AlgebraicClosure H)ˣ := ⊥
  have : DiscreteTopology (AlgebraicClosure H)ˣ := ⟨rfl⟩
  have hi : Topology.IsEmbedding
      (fun (x : ParameterInertia H) n ↦ (x.coord n : (AlgebraicClosure H)ˣ)) :=
    ⟨⟨rfl⟩, parameterInertia_coord_injective H⟩
  exact hi.t2Space

instance instCompactSpaceParameterInertia : CompactSpace (ParameterInertia H) :=
  parameterInertia_compactSpace H

instance instTotallyDisconnectedSpaceParameterInertia :
    TotallyDisconnectedSpace (ParameterInertia H) :=
  parameterInertia_totallyDisconnectedSpace H

instance instT2SpaceParameterInertia : T2Space (ParameterInertia H) :=
  parameterInertia_t2Space H

/-- Paper: Complete IV.1.2.3, eq. (IV.1.2.3.2), p. 381. The canonical continuous inclusion
`I_z → \widetilde{D}`. -/
@[expose] def ParameterInertia.toScalarLift : ParameterInertia H →ₜ* ScalarLift F H where
  toFun x :=
    { scalar := 1
      coord n := (x.coord n : (AlgebraicClosure H)ˣ)
      coord_one := by
        have h1 : (x.coord 1 : (AlgebraicClosure H)ˣ) ^ (1 : ℕ) = 1 :=
          (mem_rootsOfUnity 1 _).mp (x.coord 1).property
        rw [pow_one] at h1
        rw [map_one, h1]
      coord_pow := x.compat }
  map_one' := ScalarLift.ext rfl (funext fun _ ↦ rfl)
  map_mul' _ _ := ScalarLift.ext (one_mul 1).symm (funext fun _ ↦ rfl)
  continuous_toFun := by
    rw [continuous_induced_rng]
    exact continuous_induced_dom

/-- Paper: Complete IV.1.2.3, eq. (IV.1.2.3.2), p. 381. `I_z → \widetilde{D}` is injective, its
image is the kernel of `\widetilde{D} → D`, and it is an open profinite subgroup of
`\widetilde{D}`. -/
theorem ParameterInertia.toScalarLift_spec :
    Function.Injective (ParameterInertia.toScalarLift F H) ∧
    (ParameterInertia.toScalarLift F H).toMonoidHom.range = (ScalarLift.proj F H).ker ∧
    IsOpen ((ParameterInertia.toScalarLift F H).toMonoidHom.range : Set (ScalarLift F H)) := by
  let _ : TopologicalSpace (AlgebraicClosure H)ˣ := ⊥
  have : DiscreteTopology (AlgebraicClosure H)ˣ := ⟨rfl⟩
  have hinj : Function.Injective (ParameterInertia.toScalarLift F H) := by
    intro x y h
    exact parameterInertia_coord_injective H (congrArg ScalarLift.coord h)
  have hrange :
      (ParameterInertia.toScalarLift F H).toMonoidHom.range = (ScalarLift.proj F H).ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      have hx₁ : x.coord 1 = 1 := by
        rw [x.coord_one]
        change x.scalar = 1 at hx
        rw [hx, map_one]
      let y : ParameterInertia H :=
        { coord := fun n ↦ ⟨x.coord n, (mem_rootsOfUnity _ _).mpr (by
            simpa only [one_mul, hx₁] using x.coord_pow 1 n)⟩
          compat := x.coord_pow }
      exact ⟨y, ScalarLift.ext (show 1 = x.scalar from hx.symm) rfl⟩
  refine ⟨hinj, hrange, ?_⟩
  rw [hrange]
  have hcont : Continuous (fun x : ScalarLift F H ↦ x.coord 1) :=
    (continuous_apply 1).comp continuous_induced_dom
  have hset : ((ScalarLift.proj F H).ker : Set (ScalarLift F H)) =
      (fun x : ScalarLift F H ↦ x.coord 1) ⁻¹' {1} := by
    ext x
    change x.scalar = 1 ↔ x.coord 1 = 1
    rw [x.coord_one, ← map_one (Units.map (groundToAlgClosure F H).toMonoidHom)]
    exact ((Units.map_injective (groundToAlgClosure F H).injective).eq_iff).symm
  rw [hset]
  exact (isOpen_discrete _).preimage hcont

/-- Paper: Complete IV.1.2.3, p. 381. The Puiseux field `L = ⋃_{n ≥ 1} k((z^{1/n}))` inside an
algebraically closed field `Ω` over `k((z))` with chosen compatible roots `r : CompatibleZRoots k Ω`. -/
@[expose] def puiseuxField {k Ω : Type u} [Field k] [Field Ω] [Algebra (HorizontalField k) Ω]
    (r : CompatibleZRoots k Ω) : IntermediateField (HorizontalField k) Ω :=
  ⨆ n : ℕ+, IntermediateField.adjoin (HorizontalField k) {r.root n}

section PuiseuxComparison

private theorem compatible_root_pow {k Ω : Type u} [Field k] [Field Ω]
    [Algebra (HorizontalField k) Ω] (r : CompatibleZRoots k Ω) (n : ℕ+) :
    r.root n ^ (n : ℕ) =
      algebraMap (HorizontalField k) Ω (HorizontalField.ofPowerSeries k PowerSeries.X) := by
  simpa only [one_mul, r.root_one] using r.root_pow 1 n

private theorem compatible_root_mem {k Ω : Type u} [Field k] [Field Ω]
    [Algebra (HorizontalField k) Ω] (r : CompatibleZRoots k Ω) (n : ℕ+) :
    r.root n ∈ puiseuxField r :=
  le_iSup (fun m : ℕ+ ↦ IntermediateField.adjoin (HorizontalField k) {r.root m}) n
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))

private theorem root_eq_const_mul {k K : Type u} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] {x y : K} (hy : y ≠ 0) (n : ℕ+) (hpow : x ^ (n : ℕ) = y ^ (n : ℕ)) :
    ∃ a : k, x = algebraMap k K a * y := by
  have hdiv : (x / y) ^ (n : ℕ) = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero _ hy)]
  have hint : IsIntegral k (x / y) := IsIntegral.of_pow n.pos (hdiv.symm ▸ isIntegral_one)
  let S := IntermediateField.adjoin k {x / y}
  have : Algebra.IsAlgebraic k S := IntermediateField.isAlgebraic_adjoin_simple hint
  let z : S := ⟨x / y, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2 z
  have hval := congrArg (fun t : S ↦ (t : K)) ha
  change algebraMap k K a = x / y at hval
  exact ⟨a, by rw [hval, div_mul_cancel₀ x hy]⟩

private theorem puiseux_comparison {k Ω : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Algebra (HorizontalField k) Ω] (r : CompatibleZRoots k Ω) :
    ∃ e : puiseuxField r ≃+* TauCeti.puiseuxField k, ∀ f : HorizontalField k,
      e (algebraMap (HorizontalField k) (puiseuxField r) f) =
        algebraMap (LaurentSeries k) (TauCeti.puiseuxField k) (HorizontalField.toLaurentSeries k f) := by
  let B := HorizontalField k
  let A := LaurentSeries k
  let L := puiseuxField r
  let P := TauCeti.puiseuxField k
  let eB := HorizontalField.toLaurentSeries k
  let z := HorizontalField.ofPowerSeries k PowerSeries.X
  let : Algebra A L := ((algebraMap B L).comp eB.symm.toRingHom).toAlgebra
  have hintegral : (algebraMap B L).IsIntegral := by
    have : Algebra.IsAlgebraic B L := IntermediateField.isAlgebraic_iSup fun n ↦
      IntermediateField.isAlgebraic_adjoin_simple (IsIntegral.of_pow n.pos
        ((compatible_root_pow r n).symm ▸ isIntegral_algebraMap))
    exact Algebra.IsIntegral.isIntegral
  have hcomp : (algebraMap A L).comp eB.toRingHom = algebraMap B L := by
    apply RingHom.ext
    intro f
    change algebraMap B L (eB.symm (eB f)) = algebraMap B L f
    rw [RingEquiv.symm_apply_apply]
  have hInt : Algebra.IsIntegral A L := ⟨RingHom.IsIntegral.tower_top eB.toRingHom
    (algebraMap A L) (hcomp.symm ▸ hintegral)⟩
  have : Algebra.IsAlgebraic A L := hInt.isAlgebraic
  let i : L →ₐ[A] P := IsAlgClosed.lift
  have hi (f : B) : i (algebraMap B L f) = algebraMap A P (eB f) := by
    have h := i.commutes (eB f)
    change i (algebraMap B L (eB.symm (eB f))) = _ at h
    rwa [RingEquiv.symm_apply_apply] at h
  have hsurj : Function.Surjective i := by
    have htop : i.fieldRange = ⊤ := by
      apply top_unique
      rw [← TauCeti.puiseuxField.iSup_level k, iSup_le_iff]
      intro n
      apply TauCeti.puiseuxField.level_le_of_levelPowerBasis_gen_mem
      let y : L := ⟨r.root n, compatible_root_mem r n⟩
      have hpow : y ^ (n : ℕ) = algebraMap B L z := Subtype.ext (compatible_root_pow r n)
      have hiy : i y ^ (n : ℕ) = algebraMap A P (HahnSeries.single 1 1) := by
        rw [← map_pow, hpow, hi]
        exact congrArg (algebraMap A P) (HahnSeries.ofPowerSeries_X (Γ := ℤ) (R := k))
      have hy : i y ≠ 0 := by
        intro hz
        rw [hz, zero_pow n.ne_zero, eq_comm, map_eq_zero] at hiy
        exact HahnSeries.single_ne_zero one_ne_zero hiy
      obtain ⟨a, ha⟩ := root_eq_const_mul (k := k) hy n
        ((TauCeti.puiseuxField.coe_levelParameter_pow k n).trans hiy.symm)
      have hamem : algebraMap k P a ∈ i.fieldRange :=
        ⟨algebraMap A L (algebraMap k A a), (i.commutes _).trans
          (IsScalarTower.algebraMap_apply k A P a).symm⟩
      change (TauCeti.puiseuxField.levelParameter k n : P) ∈ i.fieldRange
      rw [ha]
      exact i.fieldRange.mul_mem hamem ⟨y, rfl⟩
    intro x
    have hx : x ∈ i.fieldRange := htop.symm ▸ IntermediateField.mem_top
    exact hx
  exact ⟨(AlgEquiv.ofBijective i ⟨i.injective, hsurj⟩).toRingEquiv, hi⟩

end PuiseuxComparison

/-- Paper: Complete IV.1.2.3, p. 381. For `k` algebraically closed of characteristic zero, the
Puiseux field `L = ⋃_{n ≥ 1} k((z^{1/n}))` is algebraically closed (a separable closure of
`k((z))` inside `Ω`). -/
theorem puiseuxField_isAlgClosed {k Ω : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField k) Ω] (r : CompatibleZRoots k Ω) :
    IsAlgClosed (puiseuxField r) := by
  obtain ⟨e, _⟩ := puiseux_comparison r
  exact IsAlgClosed.of_ringEquiv _ _ e.symm

section PuiseuxScaling

private theorem twist_mem_puiseux {k : Type u} [Field k] (χ : Multiplicative ℚ →* kˣ)
    (x : TauCeti.puiseuxField k) :
    HahnSeries.twistEquiv χ (x : HahnSeries ℚ k) ∈ TauCeti.puiseuxField k := by
  rw [TauCeti.mem_puiseuxField_iff_exists_den_dvd,
    HahnSeries.support_twistEquiv]
  exact TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp x.property

private def puiseuxTwist {k : Type u} [Field k] (χ : Multiplicative ℚ →* kˣ) :
    TauCeti.puiseuxField k ≃ₐ[k] TauCeti.puiseuxField k :=
  AlgEquiv.ofCommutes
    { toFun x := ⟨HahnSeries.twistEquiv χ (x : HahnSeries ℚ k), twist_mem_puiseux χ x⟩
      invFun x := ⟨HahnSeries.twistEquiv χ⁻¹ (x : HahnSeries ℚ k), twist_mem_puiseux χ⁻¹ x⟩
      left_inv x := Subtype.ext (by
        change HahnSeries.twistEquiv χ⁻¹ (HahnSeries.twistEquiv χ (x : HahnSeries ℚ k)) = x
        rw [← HahnSeries.twistEquiv_symm, AlgEquiv.symm_apply_apply])
      right_inv x := Subtype.ext (by
        change HahnSeries.twistEquiv χ (HahnSeries.twistEquiv χ⁻¹ (x : HahnSeries ℚ k)) = x
        rw [← HahnSeries.twistEquiv_symm, AlgEquiv.apply_symm_apply])
      map_mul' x y := Subtype.ext (map_mul (HahnSeries.twistEquiv χ) (x : HahnSeries ℚ k) y)
      map_add' x y := Subtype.ext (map_add (HahnSeries.twistEquiv χ) (x : HahnSeries ℚ k) y) }
    (fun a ↦ by
      rw [TauCeti.puiseuxField.algebraMap_eq_single]
      apply Subtype.ext
      change HahnSeries.twistEquiv χ (↑(TauCeti.puiseuxField.single k 0 a) : HahnSeries ℚ k) =
        ↑(TauCeti.puiseuxField.single k 0 a)
      rw [TauCeti.puiseuxField.coe_single, HahnSeries.twistEquiv_single,
        show Multiplicative.ofAdd (0 : ℚ) = (1 : Multiplicative ℚ) from rfl,
        map_one, Units.val_one, one_smul])

private theorem puiseuxTwist_coe {k : Type u} [Field k] (χ : Multiplicative ℚ →* kˣ)
    (x : TauCeti.puiseuxField k) :
    (puiseuxTwist χ x : HahnSeries ℚ k) = HahnSeries.twistEquiv χ (x : HahnSeries ℚ k) :=
  rfl

private theorem puiseuxTwist_base {k : Type u} [Field k] (χ : Multiplicative ℚ →* kˣ)
    (a : kˣ) (hχ : ∀ m : ℤ, χ (Multiplicative.ofAdd (m : ℚ)) = a ^ m)
    (f : HorizontalField k) :
    puiseuxTwist χ (algebraMap (LaurentSeries k) (TauCeti.puiseuxField k)
      (HorizontalField.toLaurentSeries k f)) =
      algebraMap (LaurentSeries k) (TauCeti.puiseuxField k)
        (HorizontalField.toLaurentSeries k (zScaleEquiv a f)) := by
  apply Subtype.ext
  simp only [puiseuxTwist_coe, TauCeti.puiseuxField.coe_algebraMap_laurentSeries]
  ext q
  rw [HahnSeries.coeff_twistEquiv]
  by_cases hq : q.den ∣ (1 : ℕ)
  · have hden : q.den = 1 := Nat.dvd_one.mp hq
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ℚ) = q :=
      ⟨q.num, by simpa only [hden, Nat.cast_one, div_one] using Rat.num_div_den q⟩
    have hcoeff (g : LaurentSeries k) :
        (_root_.LaurentSeries.ramifiedEmbedding k 1 g).coeff (m : ℚ) = g.coeff m := by
      simpa only [PNat.one_coe, Nat.cast_one, div_one] using
        _root_.LaurentSeries.coeff_ramifiedEmbedding_intCast_div 1 g m
    rw [hcoeff, hcoeff, hχ, zScaleEquiv_coeff, smul_eq_mul]
  · rw [_root_.LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 _ hq,
      _root_.LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 _ hq, smul_zero]

private theorem puiseuxTwist_root {k : Type u} [Field k] (χ : Multiplicative ℚ →* kˣ)
    (n : ℕ+) (x : TauCeti.puiseuxField k)
    (hx : x ^ (n : ℕ) = algebraMap (LaurentSeries k) (TauCeti.puiseuxField k)
      (HahnSeries.single 1 1)) [IsAlgClosed k] :
    puiseuxTwist χ x =
      algebraMap k (TauCeti.puiseuxField k) (χ (Multiplicative.ofAdd (((n : ℕ) : ℚ)⁻¹)) : k) * x := by
  let y : TauCeti.puiseuxField k := TauCeti.puiseuxField.levelParameter k n
  obtain ⟨b, hb⟩ := root_eq_const_mul (k := k) (TauCeti.puiseuxField.levelPowerBasis_gen_ne_zero k n)
    n (hx.trans (TauCeti.puiseuxField.coe_levelParameter_pow k n).symm)
  have hy : puiseuxTwist χ y =
      algebraMap k (TauCeti.puiseuxField k) (χ (Multiplicative.ofAdd (((n : ℕ) : ℚ)⁻¹)) : k) * y := by
    have hmon : y = TauCeti.puiseuxField.single k (((n : ℕ) : ℚ)⁻¹) 1 :=
      Subtype.ext ((TauCeti.puiseuxField.coe_levelPowerBasis_gen k n).trans
        (TauCeti.puiseuxField.coe_single _ (1 : k)).symm)
    rw [hmon, TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
    apply Subtype.ext
    simp only [puiseuxTwist_coe, TauCeti.puiseuxField.coe_single,
      HahnSeries.twistEquiv_single, smul_eq_mul, mul_one]
  change x = algebraMap k _ b * y at hb
  rw [hb, map_mul, (puiseuxTwist χ).commutes, hy]
  exact mul_left_comm _ _ _

private theorem puiseux_ringHom_ext {k Ω K : Type u} [Field k] [Field Ω] [Field K]
    [Algebra (HorizontalField k) Ω] {r : CompatibleZRoots k Ω}
    {f g : puiseuxField r →+* K}
    (hbase : ∀ x : HorizontalField k, f (algebraMap _ _ x) = g (algebraMap _ _ x))
    (hroot : ∀ n : ℕ+, f ⟨r.root n, compatible_root_mem r n⟩ =
      g ⟨r.root n, compatible_root_mem r n⟩) : f = g := by
  let S : IntermediateField (HorizontalField k) (puiseuxField r) :=
    { f.eqLocusField g with algebraMap_mem' := hbase }
  have hS : puiseuxField r ≤ S.map (puiseuxField r).val := by
    change (⨆ n : ℕ+, IntermediateField.adjoin (HorizontalField k) {r.root n}) ≤ _
    refine iSup_le fun n ↦ IntermediateField.adjoin_le_iff.mpr ?_
    rw [Set.singleton_subset_iff]
    change r.root n ∈ S.map (puiseuxField r).val
    rw [IntermediateField.mem_map]
    exact ⟨⟨r.root n, compatible_root_mem r n⟩, hroot n, rfl⟩
  apply RingHom.ext
  intro x
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map S).mp (hS x.property)
  have he : y = x := Subtype.ext hyx
  exact he ▸ hy

end PuiseuxScaling

/-- Paper: Complete IV.1.2.3, p. 381. Every `γ = (c_n) ∈ \widetilde{D}` lifts uniquely to a
`k`-algebra automorphism of the Puiseux field `L = ⋃_{n ≥ 1} k((z^{1/n}))` extending
`z ↦ c_1 · z` on `k((z))` and sending `z^{1/n} ↦ c_n · z^{1/n}` for every `n ≥ 1`. -/
theorem existsUnique_puiseuxAut {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) (γ : ScalarLift F H) :
    let k := AlgebraicClosure H
    ∃! φ : puiseuxField r ≃+* puiseuxField r,
      (∀ f : HorizontalField k,
        φ (algebraMap (HorizontalField k) (puiseuxField r) f) =
          algebraMap (HorizontalField k) (puiseuxField r)
            (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar) f)) ∧
      (∀ n : ℕ+,
        (φ ⟨r.root n, le_iSup (fun m : ℕ+ ↦ IntermediateField.adjoin (HorizontalField k) {r.root m}) n
            (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩ : Ω) =
          algebraMap (HorizontalField k) Ω (algebraMap k (HorizontalField k) (γ.coord n : k)) *
            r.root n) := by
  let k := AlgebraicClosure H
  let B := HorizontalField k
  let L := puiseuxField r
  let P := TauCeti.puiseuxField k
  obtain ⟨e, he⟩ := puiseux_comparison r
  have hc (m n : ℕ+) : γ.coord (m * n) ^ (m : ℕ) = γ.coord n :=
    mul_comm n m ▸ γ.coord_pow n m
  let χ := TauCeti.ratHomOfCompatibleRoots γ.coord hc
  let a := Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar
  have hχ (m : ℤ) : χ (Multiplicative.ofAdd (m : ℚ)) = a ^ m := by
    simpa only [PNat.one_coe, Nat.cast_one, div_one, γ.coord_one] using
      TauCeti.ratHomOfCompatibleRoots_ofAdd_intCast_div γ.coord hc 1 m
  let φ : L ≃+* L := (e.trans (puiseuxTwist χ).toRingEquiv).trans e.symm
  have hbase (f : B) : φ (algebraMap B L f) = algebraMap B L (zScaleEquiv a f) := by
    apply e.injective
    change e (e.symm (puiseuxTwist χ (e (algebraMap B L f)))) =
      e (algebraMap B L (zScaleEquiv a f))
    rw [RingEquiv.apply_symm_apply, he, he, puiseuxTwist_base χ a hχ]
  have hroot (n : ℕ+) :
      φ (⟨r.root n, compatible_root_mem r n⟩ : L) =
        algebraMap B L (algebraMap k B (γ.coord n : k)) * ⟨r.root n, compatible_root_mem r n⟩ := by
    let x : L := ⟨r.root n, compatible_root_mem r n⟩
    have hx : (e x) ^ (n : ℕ) = algebraMap (LaurentSeries k) P (HahnSeries.single 1 1) := by
      rw [← map_pow, show x ^ (n : ℕ) = algebraMap B L
        (HorizontalField.ofPowerSeries k PowerSeries.X) from Subtype.ext (compatible_root_pow r n),
        he, HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_X]
    have he_const (b : k) : e (algebraMap B L (algebraMap k B b)) = algebraMap k P b := by
      rw [he, IsScalarTower.algebraMap_apply k (LaurentSeries k) P, HorizontalField.algebraMap_eq,
        HorizontalField.toLaurentSeries_ofPowerSeries, HahnSeries.ofPowerSeries_C]
      exact congrArg (algebraMap (LaurentSeries k) P) (_root_.LaurentSeries.algebraMap_apply k b).symm
    apply e.injective
    change e (e.symm (puiseuxTwist χ (e x))) = e (algebraMap B L (algebraMap k B (γ.coord n : k)) * x)
    rw [RingEquiv.apply_symm_apply, map_mul, he_const, puiseuxTwist_root χ n (e x) hx]
    rw [TauCeti.ratHomOfCompatibleRoots_ofAdd_inv_natCast]
  refine ⟨φ, ⟨hbase, fun n ↦ congrArg (fun x : L ↦ (x : Ω)) (hroot n)⟩, ?_⟩
  rintro ψ ⟨hψbase, hψroot⟩
  apply RingEquiv.toRingHom_injective
  apply puiseux_ringHom_ext
  · intro f
    exact (hψbase f).trans (hbase f).symm
  · intro n
    exact Subtype.ext ((hψroot n).trans (congrArg (fun x : L ↦ (x : Ω)) (hroot n)).symm)

/-- The unique `k`-automorphism of `puiseuxField r` attached to `γ ∈ \widetilde{D}`. -/
def puiseuxAut {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) (γ : ScalarLift F H) :
    puiseuxField r ≃+* puiseuxField r :=
  (existsUnique_puiseuxAut F H r γ).exists.choose

/-- Characterization of `puiseuxAut` on `k((z))` and `z^{1/n}`. -/
theorem puiseuxAut_spec {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) (γ : ScalarLift F H) :
    (∀ f : HorizontalField (AlgebraicClosure H),
      puiseuxAut F H r γ (algebraMap (HorizontalField (AlgebraicClosure H)) (puiseuxField r) f) =
        algebraMap (HorizontalField (AlgebraicClosure H)) (puiseuxField r)
          (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar) f)) ∧
    (∀ n : ℕ+,
      (puiseuxAut F H r γ
        ⟨r.root n, le_iSup (fun m : ℕ+ ↦
            IntermediateField.adjoin (HorizontalField (AlgebraicClosure H)) {r.root m}) n
          (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩ : Ω) =
        algebraMap (HorizontalField (AlgebraicClosure H)) Ω
          (algebraMap (AlgebraicClosure H) (HorizontalField (AlgebraicClosure H))
            (γ.coord n : AlgebraicClosure H)) * r.root n) :=
  (existsUnique_puiseuxAut F H r γ).exists.choose_spec

end ScalarLiftsAndInertia

end Masullo.PartIV.Chapter1
