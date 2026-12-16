module

public import Masullo.AppendixB.BoundedTowers
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Masullo.AppendixB.TupleRings_Imports

/-! Complete, Appendix B, §B.3.1, pp. 605–606 (TeX lines 52246–52333).
Completed ray class algebras `B_n = R(𝔣_n) ⊗_A D`, the augmentation ideal `J_n`,
the index map on `S_n = DR(𝔣_n)`, the tuple ring cut out by Dwork's congruences
`a_i - a_{i-1} ∈ p^i D`, and Lemma B.3.1.1 (`B:lem:tuples`). -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

/-! ### Section B.3.1: Completed ray class algebras and augmentations -/

section

open HeightOneSpectrum
open scoped AdicCompletionExtension

private theorem primesOver_eq_finrank_of_splits {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (hsplit : RationalPrimeSplitsCompletelyInNormalClosure K p) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℤ (𝓞 K) := by
  obtain ⟨_, _, hs⟩ := hsplit
  let M := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have : NumberField M := ⟨⟩
  let j : K →ₐ[ℚ] M := (Algebra.ofId K (AlgebraicClosure K)).restrictScalars ℚ |>.codRestrict
    M.toSubalgebra fun x ↦ AlgHom.fieldRange_le_normalClosure
      ((Algebra.ofId K (AlgebraicClosure K)).restrictScalars ℚ) ⟨x, rfl⟩
  let : Algebra K M := j.toRingHom.toAlgebra
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
    (Nat.prime_iff_prime_int.mp hp)
  have : IsScalarTower ℤ (𝓞 K) (𝓞 M) := IsScalarTower.of_algebraMap_eq fun x ↦
    (map_intCast (algebraMap (𝓞 K) (𝓞 M)) x).symm
  refine Ideal.ncard_primesOver_eq_finrank_tower_bot (S := 𝓞 K) (T := 𝓞 M) P ?_
  exact hs.trans (RingOfIntegers.rank (K := M)).symm

private theorem completedLocalRing_iso_of_split_primes {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℤ (𝓞 K)) :
    Nonempty (v.adicCompletionIntegers K ≃+* ℤ_[p]) := by
  have := hv
  obtain ⟨he, hf⟩ :=
    Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (Ideal.span {(p : ℤ)}) v.asIdeal hsplit
  let q : Nat.Primes := ⟨p, Fact.out⟩
  let w := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm q
  have hspan := Rat.HeightOneSpectrum.span_natGenerator w
  have hgen : Rat.HeightOneSpectrum.natGenerator w = p :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q)
  change Ideal.span {(Rat.HeightOneSpectrum.natGenerator w : ℤ)} =
    Ideal.map (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom w.asIdeal at hspan
  rw [hgen, show (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom = RingHom.id ℤ
    from Subsingleton.elim _ _, Ideal.map_id] at hspan
  have : v.asIdeal.LiesOver w.asIdeal := hspan ▸ hv
  have hdeg : Module.finrank (w.adicCompletion ℚ) (v.adicCompletion K) = 1 := by
    rw [finrank_adicCompletion_of_finite, he, hf, mul_one]
  let e := RingEquiv.ofBijective (adicCompletionIntegersExtension ℚ K w v)
    ⟨adicCompletionIntegersExtension_injective ℚ K w v,
      adicCompletionIntegersExtension_surjective_of_surjective ℚ K w v
        (adicCompletionExtension_bijective_of_finrank_eq_one w v hdeg).2⟩
  exact ⟨e.symm.trans (PadicInt.adicCompletionIntegersEquiv (R := ℤ) q).toRingEquiv.symm⟩

private theorem completedIntegers_iso_pi {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (v : HeightOneSpectrum (𝓞 K))
    (hsplit : (v.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank (𝓞 K) (𝓞 L)) :
    Nonempty ((v.adicCompletionIntegers K ⊗[𝓞 K] 𝓞 L) ≃ₐ[v.adicCompletionIntegers K]
      (Fin (Module.finrank K L) → v.adicCompletionIntegers K)) := by
  let D := v.adicCompletionIntegers K
  let W := {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  let over : W ≃ v.asIdeal.primesOver (𝓞 L) := liesOverEquivPrimesOver (𝓞 L) v
  have hcard : Nat.card W = Module.finrank K L := by
    rw [Nat.card_congr over, Nat.card_coe_set_eq, hsplit, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  let coord (w : W) : w.val.adicCompletionIntegers L ≃ₐ[D] D := by
    have := w.property
    obtain ⟨he, hf⟩ :=
      Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        v.asIdeal w.val.asIdeal hsplit
    have hr : Module.finrank (v.adicCompletion K) (w.val.adicCompletion L) = 1 := by
      rw [finrank_adicCompletion_of_finite, he, hf, mul_one]
    have hbij : Function.Bijective (algebraMap D (w.val.adicCompletionIntegers L)) := by
      rw [algebraMap_adicCompletionIntegersExtensionAlgebra]
      exact ⟨adicCompletionIntegersExtension_injective K L v w.val,
        adicCompletionIntegersExtension_surjective_of_surjective K L v w.val
          (adicCompletionExtension_bijective_of_finrank_eq_one v w.val hr).2⟩
    exact (AlgEquiv.ofBijective (Algebra.ofId D _) hbij).symm
  let index : W ≃ Fin (Module.finrank K L) := Finite.equivFinOfCardEq hcard
  exact ⟨(v.adicCompletionIntegersSemilocalEquiv K (𝓞 L) L).trans
    ((AlgEquiv.piCongrRight coord).trans (AlgEquiv.piCongrLeft' D (fun _ ↦ D) index))⟩

private theorem tensorConormal_ker {A B C : Type*} (D : Type*)
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Module.Flat A D]
    (f : B →ₐ[A] C) (hf : Function.Surjective f) :
    Nonempty ((D ⊗[A] (RingHom.ker f.toRingHom).Cotangent) ≃ₗ[D]
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A D) f).toRingHom).Cotangent) := by
  have hker : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A D) f).toRingHom =
      (RingHom.ker f.toRingHom).map
        (Algebra.TensorProduct.includeRight : B →ₐ[A] D ⊗[A] B).toRingHom :=
    Algebra.TensorProduct.lTensor_ker (A := D) f hf
  rw [hker]
  exact ⟨(RingHom.ker f.toRingHom).tensorCotangentEquiv A D⟩

end

section CompletedRayClassAlgebras

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. Base change of an `A`-algebra homomorphism
`B →ₐ[A] B'` along `A → D = Â_𝔭` to a `D`-algebra homomorphism `D ⊗_A B →ₐ[D] D ⊗_A B'`. -/
@[expose] def baseChangeLocalAlgHom {B B' : Type u} [CommRing B] [CommRing B']
    [Algebra (𝓞 F) B] [Algebra (𝓞 F) B'] (v : HeightOneSpectrum (𝓞 F))
    (φ : B →ₐ[𝓞 F] B') :
    (v.adicCompletionIntegers F ⊗[𝓞 F] B) →ₐ[v.adicCompletionIntegers F]
      (v.adicCompletionIntegers F ⊗[𝓞 F] B') where
  toRingHom :=
    (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (v.adicCompletionIntegers F)) φ).toRingHom
  commutes' c := by
    change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (v.adicCompletionIntegers F)) φ
      (c ⊗ₜ[𝓞 F] (1 : B)) = c ⊗ₜ[𝓞 F] (1 : B')
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. The completed ray class algebra
`B_n = D ⊗_A R(𝔣_n) ≃ R(𝔣_n) ⊗_A D` at level `𝔣_n = 𝔯𝔭^n`, where `D = Â_𝔭`. -/
@[expose] def CompletedRayClassAlgebra (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Type u :=
  v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S

instance instCommRingCompletedRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    CommRing (CompletedRayClassAlgebra F Ω S v n) :=
  inferInstanceAs
    (CommRing (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S))

instance instAlgebraLocalCompletedRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Algebra (v.adicCompletionIntegers F) (CompletedRayClassAlgebra F Ω S v n) :=
  inferInstanceAs
    (Algebra (v.adicCompletionIntegers F)
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S))

instance instAlgebraACompletedRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Algebra (𝓞 F) (CompletedRayClassAlgebra F Ω S v n) :=
  inferInstanceAs
    (Algebra (𝓞 F)
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S))

instance instIsScalarTowerCompletedRayClassAlgebraAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) (CompletedRayClassAlgebra F Ω S v n) :=
  inferInstanceAs
    (IsScalarTower (𝓞 F) (v.adicCompletionIntegers F)
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S))

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. Characterizing lemma: `CompletedRayClassAlgebra` is
`D ⊗_A R(𝔣_n)`. -/
theorem completedRayClassAlgebra_def (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    CompletedRayClassAlgebra F Ω S v n =
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S) :=
  rfl

/-- Paper: Complete B.3.1, p. 605. If a rational prime `p` splits completely in the normal closure
of `F/ℚ` and `𝔭 ∣ p`, then the completion `D = Â_𝔭` is isomorphic to `ℤ_p`. -/
theorem completedLocalRing_iso_padicInt (p : ℕ) (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    have : Fact p.Prime := ⟨hp⟩
    Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]) := by
  have : Fact p.Prime := ⟨hp⟩
  exact completedLocalRing_iso_of_split_primes v hv (primesOver_eq_finrank_of_splits hp hsplit)

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. The completed augmentation
`α_{𝔭^n} ⊗_A D : B_n →ₐ[D] B_0` from `B_n = D ⊗_A R(𝔯𝔭^n)` to `B_0 = D ⊗_A R(𝔯)`. -/
@[expose] def completedAugmentation (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    CompletedRayClassAlgebra F Ω S v n →ₐ[v.adicCompletionIntegers F]
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω 1 S) :=
  baseChangeLocalAlgHom F v (integralRayClassAugmentation F Ω (towerModulus v n) S)

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. The completed augmentation ideal
`J_n = ker(α_{𝔭^n} ⊗_A D : B_n → B_0)`. -/
@[expose] def completedAugmentationIdeal (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Ideal (CompletedRayClassAlgebra F Ω S v n) :=
  RingHom.ker (completedAugmentation F Ω S v n).toRingHom

/-- Paper: Complete B.3.1, p. 605. The completed augmentation `B_n → B_0` is surjective. -/
theorem completedAugmentation_surjective (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Function.Surjective (completedAugmentation F Ω S v n) := by
  exact Algebra.TensorProduct.map_surjective (AlgHom.id (𝓞 F) (v.adicCompletionIntegers F))
    (integralRayClassAugmentation F Ω (towerModulus v n) S) Function.surjective_id
    (integralRayClassAugmentation_surjective F Ω (towerModulus v n) S)

/-- Paper: Complete B.3.1, (B.3.1.1), p. 605. When `p` splits completely in the normal closure of
`H/ℚ` (where `H = F(𝔯)` and `h = [H : F]`) and `𝔭 ∣ p`, the completed level-zero algebra
`B_0 = D ⊗_A R(𝔯) ≃ D ⊗_A 𝓞_H` splits as a product of `h` copies of `D`. -/
theorem completedBase_iso_pi (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    Nonempty ((v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω 1 S)
      ≃ₐ[v.adicCompletionIntegers F]
      (Fin (Module.finrank F (rayClassFieldReal F Ω S)) → v.adicCompletionIntegers F)) := by
  let H := rayClassFieldReal F Ω S
  have : FiniteDimensional F H := (rayClassField_spec F Ω 1 S).1
  have : NumberField H := NumberField.of_module_finite F H
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv
  have : IsScalarTower ℤ (𝓞 F) (𝓞 H) := IsScalarTower.of_algebraMap_eq fun x ↦
    (map_intCast (algebraMap (𝓞 F) (𝓞 H)) x).symm
  have hs : (v.asIdeal.primesOver (𝓞 H)).ncard = Module.finrank (𝓞 F) (𝓞 H) :=
    Ideal.ncard_primesOver_eq_finrank_tower_top (Ideal.span {(p : ℤ)}) v.asIdeal
      (primesOver_eq_finrank_of_splits hp hsplit)
  obtain ⟨e⟩ := integralRayClassAlgebra_unit_iso F Ω S
  obtain ⟨e'⟩ := completedIntegers_iso_pi v hs
  exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl : v.adicCompletionIntegers F ≃ₐ[
    v.adicCompletionIntegers F] v.adicCompletionIntegers F) e).trans e'⟩

/-- Paper: Complete B.3.1, p. 605. Flat base change to `D = Â_𝔭` identifies the completed
conormal module `D ⊗_A (I_{𝔭^n} / I_{𝔭^n}^2)` with `J_n / J_n^2`. -/
theorem completedConormal_iso (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Nonempty ((v.adicCompletionIntegers F ⊗[𝓞 F]
        (augmentationIdeal F Ω S (towerModulus v n)).Cotangent)
      ≃ₗ[v.adicCompletionIntegers F]
      (completedAugmentationIdeal F Ω S v n).Cotangent) := by
  exact tensorConormal_ker (v.adicCompletionIntegers F)
    (integralRayClassAugmentation F Ω (towerModulus v n) S)
    (integralRayClassAugmentation_surjective F Ω (towerModulus v n) S)

end CompletedRayClassAlgebras

/-! ### Section B.3.1: The index on `S_n = DR(𝔣_n)` and characteristic functions `e_i` -/

section DeligneRibetIndex

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.1, p. 605. The `𝔭`-adic valuation `ord_𝔭(𝔞)` of a nonzero integral
ideal `𝔞` of `A = 𝓞_F`. -/
@[expose] def idealOrd {F : Type u} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : (Ideal (𝓞 F))⁰) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk a.val).factors

section

private theorem index_sup_tower (v : HeightOneSpectrum (𝓞 F))
    (a : (Ideal (𝓞 F))⁰) (n : ℕ) :
    a.val ⊔ (towerModulus v n).val = v.asIdeal ^ min (idealOrd v a) n := by
  have ha : a.val ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  simpa only [towerModulus, SubmonoidClass.coe_pow, primeIdeal, idealOrd,
    Ideal.count_associates_factors_eq_multiplicity, Ideal.count_normalizedFactors_eq_multiplicity,
    sup_comm] using Ideal.irreducible_pow_sup ha v.prime.irreducible n

end

/-- Paper: Complete B.3.1, p. 605. The truncated `𝔭`-adic valuation `min(ord_𝔭(𝔞), n)` depends
only on the Deligne–Ribet class `[𝔞] ∈ DR(𝔯𝔭^n)`. -/
theorem drIndex_wellDefined (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) {a b : (Ideal (𝓞 F))⁰}
    (hab : DeligneRibetRel (towerModulus v n) S a b) :
    min (idealOrd v a) n = min (idealOrd v b) n := by
  obtain ⟨_, _, _, _, ha, hb, _⟩ := hab
  exact (v.asIdeal.pow_right_strictAnti v.ne_bot v.isPrime.ne_top).injective
    ((index_sup_tower F v a n).symm.trans (ha.symm.trans (hb.trans (index_sup_tower F v b n))))

/-- Paper: Complete B.3.1, p. 605. The index `min(ord_𝔭(𝔞), n) ∈ {0, ..., n}` of an element
`s = [𝔞] ∈ S_n = DR(𝔯𝔭^n)`. -/
@[expose] def drIndex (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (s : DeligneRibet (towerModulus v n) S) : Fin (n + 1) :=
  ⟨min (idealOrd v (DeligneRibet.mk_surjective (towerModulus v n) S s).choose) n,
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Paper: Complete B.3.1, p. 605. Characterizing lemma: the index of `[𝔞] ∈ S_n` equals
`min(ord_𝔭(𝔞), n)`. -/
theorem drIndex_mk (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : (Ideal (𝓞 F))⁰) :
    (drIndex F S v n (DeligneRibet.mk (towerModulus v n) S a)).val = min (idealOrd v a) n := by
  exact drIndex_wellDefined F S v n
    ((DeligneRibet.mk_eq_mk_iff (towerModulus v n) S _ _).mp
      (DeligneRibet.mk_surjective (towerModulus v n) S _).choose_spec)

section

private theorem idealOrd_mul (v : HeightOneSpectrum (𝓞 F)) (a b : (Ideal (𝓞 F))⁰) :
    idealOrd v (a * b) = idealOrd v a + idealOrd v b := by
  simp only [idealOrd, Submonoid.coe_mul, Ideal.count_associates_factors_eq_multiplicity]
  exact multiplicity_mul v.prime
    (FiniteMultiplicity.of_prime_left v.prime (mem_nonZeroDivisors_iff_ne_zero.mp (a * b).property))

private theorem idealOrd_prime_pow (v : HeightOneSpectrum (𝓞 F)) (i : ℕ) :
    idealOrd v (primeIdeal v ^ i) = i := by
  simpa only [idealOrd, SubmonoidClass.coe_pow, primeIdeal,
    Ideal.count_associates_factors_eq_multiplicity] using multiplicity_pow_self_of_prime v.prime i

private theorem drIndex_mul_mk (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : (Ideal (𝓞 F))⁰)
    (s : DeligneRibet (towerModulus v n) S) :
    (drIndex F S v n (DeligneRibet.mk (towerModulus v n) S a * s)).val =
      min (idealOrd v a + (drIndex F S v n s).val) n := by
  obtain ⟨b, rfl⟩ := DeligneRibet.mk_surjective (towerModulus v n) S s
  rw [← map_mul, drIndex_mk, drIndex_mk, idealOrd_mul F]
  omega

end

/-- Paper: Complete B.3.1, p. 605. Multiplication by `[𝔭]` increases the index by one until it
reaches `n`. -/
theorem drIndex_mul_prime (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (s : DeligneRibet (towerModulus v n) S) :
    (drIndex F S v n (DeligneRibet.mk (towerModulus v n) S (primeIdeal v) * s)).val =
      min ((drIndex F S v n s).val + 1) n := by
  have hprime := idealOrd_prime_pow F v 1
  rw [pow_one] at hprime
  rw [drIndex_mul_mk, hprime, Nat.add_comm]

section

private theorem idealOrd_eq_zero_of_coprime (v : HeightOneSpectrum (𝓞 F))
    {a : (Ideal (𝓞 F))⁰} (ha : IsCoprime a.val v.asIdeal) : idealOrd v a = 0 := by
  have ha0 : a.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
  by_contra h
  have hd : v.asIdeal ∣ a.val := (Associates.count_ne_zero_iff_dvd ha0 v.prime.irreducible).mp h
  have hg : v.asIdeal ∣ gcd a.val v.asIdeal := dvd_gcd hd (dvd_refl _)
  rw [Ideal.isCoprime_iff_gcd.mp ha] at hg
  exact v.prime.not_dvd_one hg

private theorem drIndex_unit_mul (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (u : (DeligneRibet (towerModulus v n) S)ˣ)
    (s : DeligneRibet (towerModulus v n) S) :
    drIndex F S v n ((u : DeligneRibet (towerModulus v n) S) * s) = drIndex F S v n s := by
  let mk := DeligneRibet.mk (towerModulus v n) S
  obtain ⟨a, ha⟩ := DeligneRibet.mk_surjective (towerModulus v n) S u.val
  have hone : (drIndex F S v n (1 : DeligneRibet (towerModulus v n) S)).val = 0 := by
    rw [← map_one mk, drIndex_mk]
    simpa only [pow_zero, Nat.zero_min] using congrArg (fun k ↦ min k n) (idealOrd_prime_pow F v 0)
  have hz := drIndex_mul_mk F S v n a (↑u⁻¹)
  rw [ha, ← Units.val_mul, mul_inv_cancel, Units.val_one, hone] at hz
  apply Fin.ext
  rw [← ha, drIndex_mul_mk]
  have hi := (drIndex F S v n s).isLt
  omega

private theorem exists_coprime_rayRepresentative_at_one
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (a m : (Ideal (𝓞 F))⁰) :
    ∃ c : (Ideal (𝓞 F))⁰, IsCoprime c.val m.val ∧
      IsRayPrincipal 1 S (FractionalIdeal.mk0 F a / FractionalIdeal.mk0 F c) := by
  obtain ⟨y, J, hy0, hypos, hy, _⟩ := exists_isTotallyPositive_span_eq_mul_isCoprime a m
  obtain ⟨z, c, hz0, hzpos, hz, hc⟩ := exists_isTotallyPositive_span_eq_mul_isCoprime J m
  let y' : Fˣ := Units.mk0 (y : F) (RingOfIntegers.coe_ne_zero_iff.mpr hy0)
  let z' : Fˣ := Units.mk0 (z : F) (RingOfIntegers.coe_ne_zero_iff.mpr hz0)
  have hprincipal {x : 𝓞 F} (hx : x ≠ 0) {I : (Ideal (𝓞 F))⁰}
      (hI : I.val = Ideal.span {x}) :
      toPrincipalIdeal (𝓞 F) F (Units.mk0 (x : F) (RingOfIntegers.coe_ne_zero_iff.mpr hx)) =
        FractionalIdeal.mk0 F I := by
    rw [toPrincipalIdeal_eq_iff, FractionalIdeal.coe_mk0, hI, FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hy' : toPrincipalIdeal (𝓞 F) F y' = FractionalIdeal.mk0 F (a * J) := hprincipal hy0 hy.symm
  have hz' : toPrincipalIdeal (𝓞 F) F z' = FractionalIdeal.mk0 F (J * c) := hprincipal hz0 hz.symm
  refine ⟨c, hc, y' / z', ?_, ?_, y, z, hz0, ?_, ?_, ?_⟩
  · rw [map_div, hy', hz', map_mul, map_mul,
      mul_comm (FractionalIdeal.mk0 F a), mul_div_mul_left_eq_div]
  · intro τ _
    rw [Units.val_div_eq_div_val, map_div₀]
    exact div_pos (isTotallyPositive_iff.mp hypos τ.val τ.property)
      (isTotallyPositive_iff.mp hzpos τ.val τ.property)
  · have : Subsingleton (𝓞 F ⧸ (1 : (Ideal (𝓞 F))⁰).val) := by
      rw [Submonoid.coe_one, Ideal.one_eq_top]
      infer_instance
    exact isUnit_of_subsingleton _
  · rw [Units.val_div_eq_div_val]
    exact (div_mul_cancel₀ (y : F) (RingOfIntegers.coe_ne_zero_iff.mpr hz0)).symm
  · rw [Submonoid.coe_one, Ideal.one_eq_top]; exact Submodule.mem_top

end

/-- Paper: Complete B.3.1, p. 605. An element `s ∈ S_n` has index `i` if and only if it is
`[𝔭]^i` times a unit of `S_n`. -/
theorem drIndex_eq_iff_exists_unit (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (s : DeligneRibet (towerModulus v n) S)
    (i : Fin (n + 1)) :
    drIndex F S v n s = i ↔
      ∃ u : (DeligneRibet (towerModulus v n) S)ˣ,
        s = DeligneRibet.mk (towerModulus v n) S (primeIdeal v) ^ i.val *
          (u : DeligneRibet (towerModulus v n) S) := by
  let mk := DeligneRibet.mk (towerModulus v n) S
  constructor
  · obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective (towerModulus v n) S s
    intro hi
    have hi' : min (idealOrd v a) n = i.val := (drIndex_mk F S v n a).symm.trans
      (congrArg Fin.val hi)
    have := v.isMaximal
    obtain ⟨b, hb, hab⟩ := Ideal.eq_prime_pow_mul_coprime
      (mem_nonZeroDivisors_iff_ne_zero.mp a.property) v.asIdeal
    have hb0 : b ≠ 0 := by
      intro hz
      exact (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (by rw [hab, hz, mul_zero])
    let c : (Ideal (𝓞 F))⁰ := ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb0⟩
    have hc : IsCoprime c.val v.asIdeal := Ideal.isCoprime_iff_sup_eq.mpr ((sup_comm _ _).trans hb)
    have hfac : a = primeIdeal v ^ idealOrd v a * c := by
      apply Subtype.ext
      simpa only [Submonoid.coe_mul, SubmonoidClass.coe_pow, primeIdeal, idealOrd,
        Ideal.count_associates_factors_eq_multiplicity, Ideal.count_normalizedFactors_eq_multiplicity]
        using hab
    obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits F (towerModulus v n) S
    suffices h : ∃ b : (Ideal (𝓞 F))⁰, IsCoprime b.val v.asIdeal ∧
        mk a = mk (primeIdeal v ^ i.val * b) by
      obtain ⟨b, hb, hab⟩ := h
      have hcop : IsCoprime b.val (towerModulus v n).val := hb.pow_right
      refine ⟨e (RayClassGroup.mk (towerModulus v n) S ⟨FractionalIdeal.mk0 F b,
        Subgroup.subset_closure ⟨b, hcop, rfl⟩⟩), ?_⟩
      rw [he b hcop, hab, map_mul, map_pow]
    by_cases hle : idealOrd v a ≤ n
    · rw [Nat.min_eq_left hle] at hi'
      exact ⟨c, hc, congrArg mk (hfac.trans (congrArg (fun j ↦ primeIdeal v ^ j * c) hi'))⟩
    · have hin : i.val = n := hi'.symm.trans (Nat.min_eq_right (by omega))
      let d := primeIdeal v ^ (idealOrd v a - n) * c
      have had : a = towerModulus v n * d := by
        rw [hfac, towerModulus, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      obtain ⟨b, hb, hr⟩ := exists_coprime_rayRepresentative_at_one F S d (primeIdeal v)
      have hb' : idealOrd v (primeIdeal v ^ n * b) = n := by
        rw [idealOrd_mul F, idealOrd_prime_pow F, idealOrd_eq_zero_of_coprime F v hb, add_zero]
      rw [hin]
      refine ⟨b, hb, (DeligneRibet.mk_eq_mk_iff (towerModulus v n) S _ _).mpr
        ⟨towerModulus v n, 1, d, b, ?_, ?_, (mul_one _).symm, had, rfl, hr⟩⟩
      · rw [index_sup_tower F, hi', hin]
        exact SubmonoidClass.coe_pow _ _
      · rw [index_sup_tower F, hb', min_self]
        exact SubmonoidClass.coe_pow _ _
  · rintro ⟨u, rfl⟩
    rw [mul_comm, drIndex_unit_mul, ← map_pow]
    apply Fin.ext
    rw [drIndex_mk, idealOrd_prime_pow F, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]

/-- Paper: Complete B.3.1, proof of Lemma B.3.1.1, p. 606. The index map on `S_n = DR(𝔯𝔭^n)` is
invariant under the Galois action of `G_F`. -/
theorem drIndex_galois_invariant (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (σ : Gal(Ω/F)) (s : DeligneRibet (towerModulus v n) S) :
    drIndex F S v n
        ((deligneRibetGaloisHom F Ω (towerModulus v n) S σ :
          DeligneRibet (towerModulus v n) S) * s) =
      drIndex F S v n s := by
  exact drIndex_unit_mul F S v n (deligneRibetGaloisHom F Ω (towerModulus v n) S σ) s

/-- Paper: Complete B.3.1, p. 605. The characteristic function `e_i` of the subset of `S_n` of
index `i` (`0 ≤ i ≤ n`), viewed as an element of the generic ray class algebra `E(𝔣_n)`. -/
@[expose] def indexIdempotent (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (i : Fin (n + 1)) : GenericRayClassAlgebra F Ω (towerModulus v n) S :=
  (⟨fun s ↦ if drIndex F S v n s = i then (1 : Ω) else 0, fun σ s ↦ by
    dsimp only
    rw [drIndex_galois_invariant F Ω S v n σ s]
    split_ifs <;> simp⟩ :
      genericRayClassSubalgebra F Ω (towerModulus v n) S)

/-- Paper: Complete B.3.1, p. 605. The characteristic functions `e_i` are pairwise orthogonal
idempotents in `E(𝔣_n)`. -/
theorem indexIdempotent_mul (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (i j : Fin (n + 1)) :
    indexIdempotent F Ω S v n i * indexIdempotent F Ω S v n j =
      if i = j then indexIdempotent F Ω S v n i else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    apply Subtype.ext
    funext s
    change (if drIndex F S v n s = i then (1 : Ω) else 0) *
        (if drIndex F S v n s = i then (1 : Ω) else 0) =
      if drIndex F S v n s = i then (1 : Ω) else 0
    split_ifs <;> simp
  · simp only [hij, ↓reduceIte]
    apply Subtype.ext
    funext s
    change (if drIndex F S v n s = i then (1 : Ω) else 0) *
        (if drIndex F S v n s = j then (1 : Ω) else 0) = 0
    split_ifs with hi hj
    · exact absurd (hi.symm.trans hj) hij
    · simp
    · simp
    · simp

/-- Paper: Complete B.3.1, p. 605. The characteristic functions `e_0, ..., e_n` sum to `1`
in `E(𝔣_n)`. -/
theorem sum_indexIdempotent (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    ∑ i : Fin (n + 1), indexIdempotent F Ω S v n i = 1 := by
  apply Subtype.ext
  funext s
  have hsum : ∀ (t : Finset (Fin (n + 1))),
      (∑ i ∈ t, indexIdempotent F Ω S v n i).val s =
        ∑ i ∈ t, (indexIdempotent F Ω S v n i).val s := by
    intro t
    induction t using Finset.cons_induction with
    | empty => rfl
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((indexIdempotent F Ω S v n a).val s + ·) ih
  rw [hsum Finset.univ]
  change ∑ i : Fin (n + 1), (if drIndex F S v n s = i then (1 : Ω) else 0) = 1
  simp

/-- Paper: Complete B.3.1, p. 605. The canonical `D`-algebra map `B_n → D ⊗_A E(𝔣_n)` induced by
the inclusion `R(𝔣_n) ↪ E(𝔣_n)`. -/
@[expose] def completedToGeneric (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    CompletedRayClassAlgebra F Ω S v n →ₐ[v.adicCompletionIntegers F]
      (v.adicCompletionIntegers F ⊗[𝓞 F] GenericRayClassAlgebra F Ω (towerModulus v n) S) :=
  baseChangeLocalAlgHom F v (integralRayClassOrder F Ω (towerModulus v n) S).val

/-- Paper: Complete B.3.1, p. 605. By flatness of `D = Â_𝔭` over `A = 𝓞_F`, the map
`B_n → D ⊗_A E(𝔣_n)` is injective, identifying `B_n` with a `D`-subalgebra of `D ⊗_A E(𝔣_n)`. -/
theorem completedToGeneric_injective (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Function.Injective (completedToGeneric F Ω S v n) := by
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := v.adicCompletionIntegers F)
    (integralRayClassOrder F Ω (towerModulus v n) S).val.toLinearMap Subtype.val_injective

section

private theorem baseChange_ker_iff_mul_zero {A R₁ R₀ E₁ E₀ : Type*} (D : Type*)
    [CommRing A] [CommRing D] [CommRing R₁] [CommRing R₀] [CommRing E₁] [CommRing E₀]
    [Algebra A D] [Algebra A R₁] [Algebra A R₀] [Algebra A E₁] [Algebra A E₀] [Module.Flat A D]
    (α : R₁ →ₐ[A] R₀) (β : E₁ →ₐ[A] E₀) (j₁ : R₁ →ₐ[A] E₁) (j₀ : R₀ →ₐ[A] E₀)
    (hcomm : j₀.comp α = β.comp j₁) (hinj : Function.Injective j₀)
    (e : E₁) (he : ∀ x, β x = 0 ↔ x * e = 0) (x : D ⊗[A] R₁) :
    Algebra.TensorProduct.map (AlgHom.id A D) α x = 0 ↔
      Algebra.TensorProduct.map (AlgHom.id A D) j₁ x * ((1 : D) ⊗ₜ[A] e) = 0 := by
  let mulE := LinearMap.mulRight A e
  have hk : LinearMap.ker β.toLinearMap = LinearMap.ker mulE := Submodule.ext he
  have hmul : mulE.baseChange D = LinearMap.mulRight D ((1 : D) ⊗ₜ[A] e) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a b
    rw [LinearMap.baseChange_tmul, LinearMap.mulRight_apply, LinearMap.mulRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hzero (y : D ⊗[A] E₁) :
      Algebra.TensorProduct.map (AlgHom.id A D) β y = 0 ↔ y * ((1 : D) ⊗ₜ[A] e) = 0 := by
    change y ∈ LinearMap.ker (β.toLinearMap.baseChange D) ↔
      y ∈ LinearMap.ker (LinearMap.mulRight D ((1 : D) ⊗ₜ[A] e))
    rw [← hmul, LinearMap.ker_baseChange, LinearMap.ker_baseChange, hk]
  have ht := congrArg (Algebra.TensorProduct.map (AlgHom.id A D)) hcomm
  rw [Algebra.TensorProduct.map_id_comp, Algebra.TensorProduct.map_id_comp] at ht
  have hi : Function.Injective (Algebra.TensorProduct.map (AlgHom.id A D) j₀) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := D) j₀.toLinearMap hinj
  rw [← hi.eq_iff, map_zero, ← AlgHom.comp_apply, ht, AlgHom.comp_apply]
  exact hzero _

private theorem mem_augmentation_stratum_iff (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (s : DeligneRibet (towerModulus v n) S) :
    s ∈ Set.range (deligneRibetMulMap F (unitIdeal_dvd (towerModulus v n)) S) ↔
      drIndex F S v n s = Fin.last n := by
  let mk := DeligneRibet.mk (towerModulus v n) S
  let h := unitIdeal_dvd (towerModulus v n)
  have hcofactor : idealDiv (towerModulus v n) 1 h = towerModulus v n :=
    (one_mul _).symm.trans (mul_idealDiv (towerModulus v n) 1 h)
  have hmk (a : (Ideal (𝓞 F))⁰) :
      deligneRibetMulMap F h S (DeligneRibet.mk 1 S a) = mk (towerModulus v n * a) := by
    rw [deligneRibetMulMap_mk, hcofactor]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective 1 S t
    rw [hmk]
    apply Fin.ext
    rw [drIndex_mk, idealOrd_mul F]
    have hpow : idealOrd v (towerModulus v n) = n := idealOrd_prime_pow F v n
    rw [hpow, Nat.min_eq_right (Nat.le_add_right _ _)]
    rfl
  · intro hs
    obtain ⟨u, hu⟩ := (drIndex_eq_iff_exists_unit F S v n s (Fin.last n)).mp hs
    obtain ⟨a, ha⟩ := DeligneRibet.mk_surjective (towerModulus v n) S u.val
    refine ⟨DeligneRibet.mk 1 S a, ?_⟩
    rw [hmk, hu, ← ha]
    exact (map_mul mk _ _).trans (congrArg (· * mk a) (map_pow mk (primeIdeal v) n))

private theorem genericAugmentation_eq_zero_iff (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (x : GenericRayClassAlgebra F Ω (towerModulus v n) S) :
    genericRayClassTransition F Ω (unitIdeal_dvd (towerModulus v n)) S x = 0 ↔
      x * indexIdempotent F Ω S v n (Fin.last n) = 0 := by
  constructor
  · intro hx
    apply Subtype.ext
    funext s
    change x.toFun s * (if drIndex F S v n s = Fin.last n then (1 : Ω) else 0) = 0
    by_cases hs : drIndex F S v n s = Fin.last n
    · obtain ⟨t, rfl⟩ := (mem_augmentation_stratum_iff F S v n s).mpr hs
      rw [ite_eq_left hs, mul_one]
      exact congrArg (fun y : GenericRayClassAlgebra F Ω 1 S ↦ y.toFun t) hx
    · rw [ite_eq_right hs, mul_zero]
  · intro hx
    apply Subtype.ext
    funext s
    let t := deligneRibetMulMap F (unitIdeal_dvd (towerModulus v n)) S s
    have ht := (mem_augmentation_stratum_iff F S v n t).mp ⟨s, rfl⟩
    have h := congrArg (fun y : GenericRayClassAlgebra F Ω (towerModulus v n) S ↦ y.toFun t) hx
    change x.toFun t * (if drIndex F S v n t = Fin.last n then (1 : Ω) else 0) = 0 at h
    rw [ite_eq_left ht, mul_one] at h
    exact h

end

/-- Paper: Complete B.3.1, p. 605. An element of `B_n` belongs to `J_n` exactly when it vanishes
on the entire stratum of index `n`. In the base-changed generic algebra this is equivalent to
its product with the characteristic idempotent `1 ⊗ e_n` being zero. -/
theorem mem_completedAugmentationIdeal_iff_mul_last_eq_zero
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (x : CompletedRayClassAlgebra F Ω S v n) :
    x ∈ completedAugmentationIdeal F Ω S v n ↔
      completedToGeneric F Ω S v n x *
        ((1 : v.adicCompletionIntegers F) ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n (Fin.last n)) = 0 := by
  let g := genericRayClassTransition F Ω (unitIdeal_dvd (towerModulus v n)) S
  exact baseChange_ker_iff_mul_zero (v.adicCompletionIntegers F)
    (integralRayClassAugmentation F Ω (towerModulus v n) S) (g.restrictScalars (𝓞 F))
    (integralRayClassOrder F Ω (towerModulus v n) S).val (integralRayClassOrder F Ω 1 S).val
    (AlgHom.ext fun _ ↦ rfl) Subtype.val_injective
    (indexIdempotent F Ω S v n (Fin.last n)) (genericAugmentation_eq_zero_iff F Ω S v n) x

/-- Paper: Complete B.3.1, Lemma B.3.1.1, p. 606. The `D`-algebra homomorphism embedding tuples
`a : Fin (n + 1) → D` as functions `∑_i a_i e_i ∈ D ⊗_A E(𝔣_n)` depending only on the index. -/
@[expose] def indexTupleElem (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    (Fin (n + 1) → v.adicCompletionIntegers F) →ₐ[v.adicCompletionIntegers F]
      (v.adicCompletionIntegers F ⊗[𝓞 F] GenericRayClassAlgebra F Ω (towerModulus v n) S) where
  toFun a := ∑ i : Fin (n + 1), a i ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i
  map_one' := by
    simp only [Pi.one_apply, ← TensorProduct.tmul_sum, sum_indexIdempotent]
    rfl
  map_mul' a b := by
    simp only [Pi.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ j : Fin (n + 1),
        (if i = j then (a i * b j) ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i else 0)
    · rw [Finset.sum_ite_eq]
      simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, indexIdempotent_mul]
      split_ifs <;> simp
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  commutes' c := by
    change ∑ i : Fin (n + 1), c ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i =
      c ⊗ₜ[𝓞 F] (1 : GenericRayClassAlgebra F Ω (towerModulus v n) S)
    rw [← TensorProduct.tmul_sum, sum_indexIdempotent]

/-- Paper: Complete B.3.1, p. 605–606. Since every index `0 ≤ i ≤ n` is realized by `[𝔭^i] ∈ S_n`,
the map `indexTupleElem` embeds `D^{n+1}` injectively into `D ⊗_A E(𝔣_n)`. -/
theorem indexTupleElem_injective (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Function.Injective (indexTupleElem F Ω S v n) := by
  let A := 𝓞 F
  let D := v.adicCompletionIntegers F
  let I := towerModulus v n
  intro a b hab
  funext i
  let s := DeligneRibet.mk I S (primeIdeal v ^ i.val)
  have hs : drIndex F S v n s = i := by
    apply Fin.ext
    rw [drIndex_mk, idealOrd_prime_pow F, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]
  let evalF : GenericRayClassAlgebra F Ω I S →ₐ[F] Ω :=
    (Pi.evalAlgHom F (fun _ : DeligneRibet I S ↦ Ω) s).comp (genericRayClassSubalgebra F Ω I S).val
  let eval := evalF.restrictScalars A
  let ev := Algebra.TensorProduct.map (AlgHom.id A D) eval
  have he (j : Fin (n + 1)) :
      eval (indexIdempotent F Ω S v n j) = if i = j then 1 else 0 := by
    change (if drIndex F S v n s = j then (1 : Ω) else 0) = _
    rw [hs]
  have hcoord (c : Fin (n + 1) → D) :
      ev (indexTupleElem F Ω S v n c) = (c i) ⊗ₜ[A] (1 : Ω) := by
    change ev (∑ j : Fin (n + 1), c j ⊗ₜ[A] indexIdempotent F Ω S v n j) = _
    simp only [ev, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he,
      TensorProduct.tmul_ite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h := congrArg ev hab
  rw [hcoord, hcoord] at h
  exact Algebra.TensorProduct.includeLeft_injective (S := D)
    (FaithfulSMul.algebraMap_injective A Ω) h

end DeligneRibetIndex

/-! ### Section B.3.1: The tuple ring and Lemma B.3.1.1 (`B:lem:tuples`) -/

section TupleRingsSection

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.1, proof of Lemma B.3.1.1, p. 606. Over `A = 𝓞_F`, the `A`-subalgebra of
`A^{n+1}` consisting of tuples satisfying `a_i - a_{i-1} ∈ 𝔭^i` for `1 ≤ i ≤ n`. -/
@[expose] def IntegralTupleSubalgebra (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Subalgebra (𝓞 F) (Fin (n + 1) → 𝓞 F) where
  carrier := { a | ∀ i : Fin n, a i.succ - a i.castSucc ∈ v.asIdeal ^ (i.val + 1) }
  mul_mem' {a b} ha hb i := by
    change a i.succ * b i.succ - a i.castSucc * b i.castSucc ∈ v.asIdeal ^ (i.val + 1)
    have hEq : a i.succ * b i.succ - a i.castSucc * b i.castSucc =
        (a i.succ - a i.castSucc) * b i.succ + a i.castSucc * (b i.succ - b i.castSucc) := by ring
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ha i)) (Ideal.mul_mem_left _ _ (hb i))
  one_mem' i := by
    change (1 : 𝓞 F) - 1 ∈ v.asIdeal ^ (i.val + 1)
    rw [sub_self]
    exact Ideal.zero_mem _
  add_mem' {a b} ha hb i := by
    change (a i.succ + b i.succ) - (a i.castSucc + b i.castSucc) ∈ v.asIdeal ^ (i.val + 1)
    have hEq : (a i.succ + b i.succ) - (a i.castSucc + b i.castSucc) =
        (a i.succ - a i.castSucc) + (b i.succ - b i.castSucc) := by ring
    rw [hEq]
    exact Ideal.add_mem _ (ha i) (hb i)
  zero_mem' i := by
    change (0 : 𝓞 F) - 0 ∈ v.asIdeal ^ (i.val + 1)
    rw [sub_self]
    exact Ideal.zero_mem _
  algebraMap_mem' c i := by
    change c - c ∈ v.asIdeal ^ (i.val + 1)
    rw [sub_self]
    exact Ideal.zero_mem _

/-- Paper: Complete B.3.1, Lemma B.3.1.1, (B.3.1.2), p. 606. Over `D = Â_𝔭`, the `D`-subalgebra
of `D^{n+1}` consisting of tuples satisfying `a_i - a_{i-1} ∈ p^i D` for `1 ≤ i ≤ n`. -/
@[expose] def LocalTupleSubalgebra (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    Subalgebra (v.adicCompletionIntegers F) (Fin (n + 1) → v.adicCompletionIntegers F) where
  carrier := { a | ∀ i : Fin n,
    ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ (a i.succ - a i.castSucc) }
  mul_mem' {a b} ha hb i := by
    change ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣
      (a i.succ * b i.succ - a i.castSucc * b i.castSucc)
    have hEq : a i.succ * b i.succ - a i.castSucc * b i.castSucc =
        (a i.succ - a i.castSucc) * b i.succ + a i.castSucc * (b i.succ - b i.castSucc) := by ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left (ha i) _) (dvd_mul_of_dvd_right (hb i) _)
  one_mem' i := by
    change ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ ((1 : v.adicCompletionIntegers F) - 1)
    rw [sub_self]
    exact dvd_zero _
  add_mem' {a b} ha hb i := by
    change ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣
      ((a i.succ + b i.succ) - (a i.castSucc + b i.castSucc))
    have hEq : (a i.succ + b i.succ) - (a i.castSucc + b i.castSucc) =
        (a i.succ - a i.castSucc) + (b i.succ - b i.castSucc) := by ring
    rw [hEq]
    exact dvd_add (ha i) (hb i)
  zero_mem' i := by
    change ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ ((0 : v.adicCompletionIntegers F) - 0)
    rw [sub_self]
    exact dvd_zero _
  algebraMap_mem' c i := by
    change ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ (c - c)
    rw [sub_self]
    exact dvd_zero _

/-- Paper: Complete B.3.1, Lemma B.3.1.1, (B.3.1.2), p. 606. The completed tuple ring cut out
inside `D^{n+1}` by Dwork's congruences `a_i - a_{i-1} ∈ p^i D` (`1 ≤ i ≤ n`). -/
@[expose] def LocalTupleRing (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) : Type u :=
  LocalTupleSubalgebra F v p n

instance instCommRingLocalTupleRingAppendixB (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    CommRing (LocalTupleRing F v p n) :=
  inferInstanceAs (CommRing (LocalTupleSubalgebra F v p n))

instance instAlgebraLocalTupleRingAppendixB (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    Algebra (v.adicCompletionIntegers F) (LocalTupleRing F v p n) :=
  inferInstanceAs (Algebra (v.adicCompletionIntegers F) (LocalTupleSubalgebra F v p n))

/-- Paper: Complete B.3.1, Lemma B.3.1.1, (B.3.1.2), p. 606. Characterizing lemma: membership in
`LocalTupleSubalgebra`. -/
theorem mem_localTupleSubalgebra_iff (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (a : Fin (n + 1) → v.adicCompletionIntegers F) :
    a ∈ LocalTupleSubalgebra F v p n ↔
      ∀ i : Fin n, ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ (a i.succ - a i.castSucc) :=
  Iff.rfl

/-- Paper: Complete B.3.1, proof of Lemma B.3.1.1, (B.3.1.3), p. 606. The Frobenius shift
endomorphism `ψ(a)_i = a_{min(i + 1, n)}` on `LocalTupleRing`. -/
@[expose] def localTupleShift (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    LocalTupleRing F v p n →ₐ[v.adicCompletionIntegers F] LocalTupleRing F v p n where
  toFun a :=
    (⟨fun j ↦ a.val ⟨min (j.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, fun i ↦ by
      dsimp only
      by_cases hlt : i.val + 1 < n
      · have h1 : (⟨min (i.succ.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
            Fin (n + 1)) = (⟨i.val + 1, hlt⟩ : Fin n).succ := by
          ext
          simp only [Fin.val_succ]
          exact Nat.min_eq_left (Nat.succ_le_of_lt hlt)
        have h2 : (⟨min (i.castSucc.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
            Fin (n + 1)) = (⟨i.val + 1, hlt⟩ : Fin n).castSucc := by
          ext
          simp only [Fin.val_castSucc]
          exact Nat.min_eq_left (le_of_lt hlt)
        rw [h1, h2]
        have hdvd := a.property ⟨i.val + 1, hlt⟩
        exact dvd_trans (pow_dvd_pow (p : v.adicCompletionIntegers F) (Nat.le_succ _)) hdvd
      · have hge : n ≤ i.val + 1 := Nat.le_of_not_lt hlt
        have h1 : min (i.succ.val + 1) n = n := Nat.min_eq_right (Nat.le_succ_of_le hge)
        have h2 : min (i.castSucc.val + 1) n = n := Nat.min_eq_right hge
        have heq : (⟨min (i.succ.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
            Fin (n + 1)) =
            ⟨min (i.castSucc.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
          ext; dsimp only; rw [h1, h2]
        rw [heq, sub_self]
        exact dvd_zero _⟩ : LocalTupleSubalgebra F v p n)
  map_one' := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  commutes' _ := Subtype.ext (funext fun _ ↦ rfl)

section

private theorem padic_nat_dvd_sub_pow {D : Type*} [CommRing D] {p : ℕ} [Fact p.Prime]
    (e : D ≃+* ℤ_[p]) (x : D) : (p : D) ∣ x - x ^ p := by
  have h : (p : ℤ_[p]) ∣ e x - e x ^ p := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  obtain ⟨y, hy⟩ := h
  refine ⟨e.symm y, e.injective ?_⟩
  rw [map_sub, map_pow, map_mul, map_natCast, e.apply_symm_apply, hy]

private theorem pow_succ_dvd_pow_sub_pow {D : Type*} [CommRing D] (p i : ℕ) {x y : D}
    (h : (p : D) ^ (i + 1) ∣ x - y) : (p : D) ^ (i + 2) ∣ x ^ p - y ^ p := by
  rw [← geom_sum₂_mul, pow_succ']
  apply mul_dvd_mul _ h
  exact dvd_geom_sum₂_self (by
    rw [← pow_one (p : D)]
    exact (pow_dvd_pow (p : D) (Nat.succ_le_succ (Nat.zero_le i))).trans h)

private theorem localTupleShift_sub_dvd (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (a : LocalTupleRing F v p n) (j : Fin (n + 1)) :
    (p : v.adicCompletionIntegers F) ^ (j.val + 1) ∣
      (localTupleShift F v p n a).val j - a.val j := by
  change _ ∣ a.val ⟨min (j.val + 1) n, _⟩ - a.val j
  by_cases h : j.val < n
  · let i : Fin n := ⟨j.val, h⟩
    have hs : (⟨min (j.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (n + 1)) = i.succ :=
      Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt h))
    have hc : j = i.castSucc := Fin.ext rfl
    rw [hs]
    exact hc ▸ a.property i
  · have hval : min (j.val + 1) n = j.val := by have := j.isLt; omega
    rw [show (⟨min (j.val + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
      Fin (n + 1)) = j from Fin.ext hval, sub_self]
    exact dvd_zero _

end

/-- Paper: Complete B.3.1, proof of Lemma B.3.1.1, (B.3.1.3), p. 606. Dwork's congruence for the
shift on `LocalTupleRing`: when `Â_𝔭 ≃ ℤ_p`, `ψ a - a^p` lies in `p` times `LocalTupleRing`. -/
theorem localTupleShift_dwork_congruence (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (a : LocalTupleRing F v p n) :
    ∃ δa : LocalTupleRing F v p n,
      localTupleShift F v p n a - a ^ p = (p : v.adicCompletionIntegers F) • δa := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := hD
  let D := v.adicCompletionIntegers F
  let b := localTupleShift F v p n a
  let g (j : Fin (n + 1)) := b.val j - a.val j ^ p
  have hg (j : Fin (n + 1)) : (p : D) ∣ g j := by
    have hstep := (pow_dvd_pow (p : D) (Nat.succ_le_succ (Nat.zero_le j.val))).trans
      (localTupleShift_sub_dvd F v p n a j)
    rw [pow_one] at hstep
    simpa only [g, sub_add_sub_cancel] using dvd_add hstep (padic_nat_dvd_sub_pow e (a.val j))
  choose δ hδ using hg
  have hpnz : (p : D) ∈ D⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hδmem : δ ∈ LocalTupleSubalgebra F v p n := by
    intro i
    apply (dvd_cancel_left_mem_nonZeroDivisors hpnz).mp
    rw [← pow_succ', mul_sub, ← hδ i.succ, ← hδ i.castSucc]
    have hs : b.val i.castSucc = a.val i.succ :=
      congrArg a.val (Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)))
    have hd : g i.succ - g i.castSucc =
        (b.val i.succ - a.val i.succ) - (a.val i.succ ^ p - a.val i.castSucc ^ p) := by
      dsimp only [g]
      rw [hs]
      ring
    rw [hd]
    exact dvd_sub (localTupleShift_sub_dvd F v p n a i.succ)
      (pow_succ_dvd_pow_sub_pow p i.val (a.property i))
  exact ⟨⟨δ, hδmem⟩, Subtype.ext (funext hδ)⟩

section

private def tupleStep {R : Type*} [Zero R] {n : ℕ} (i : Fin n) (c : R) (j : Fin (n + 1)) : R :=
  if i.val < j.val then c else 0

private theorem tupleStep_sub {R : Type*} [AddGroup R] {n : ℕ}
    (i j : Fin n) (c : R) :
    tupleStep i c j.succ - tupleStep i c j.castSucc = if i = j then c else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [tupleStep, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_self, lt_irrefl,
      ↓reduceIte, sub_zero]
  · have hne := Fin.val_ne_of_ne hij
    have hlt : (i.val < j.val + 1) ↔ (i.val < j.val) := by omega
    simp only [tupleStep, Fin.val_succ, Fin.val_castSucc, hlt, sub_self, hij, ↓reduceIte]

private theorem tuple_eq_sum_steps {R : Type*} [AddCommGroup R] {n : ℕ}
    (a : Fin (n + 1) → R) (j : Fin (n + 1)) :
    a j = a 0 + ∑ i : Fin n, tupleStep i (a i.succ - a i.castSucc) j := by
  let b (j : Fin (n + 1)) := a 0 + ∑ i : Fin n, tupleStep i (a i.succ - a i.castSucc) j
  have hb0 : a 0 = b 0 := by
    simp only [b, tupleStep, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
  have hbd (i : Fin n) : b i.succ - b i.castSucc = a i.succ - a i.castSucc := by
    dsimp only [b]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [tupleStep_sub, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  induction j using Fin.induction with
  | zero => exact hb0
  | succ i ih =>
    have hi := hbd i
    change a i.castSucc = b i.castSucc at ih
    rw [← ih] at hi
    exact (sub_left_inj.mp hi).symm

private def integralTupleStep (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (i : Fin n) :
    (v.asIdeal ^ (i.val + 1) : Ideal (𝓞 F)) →ₗ[𝓞 F] IntegralTupleSubalgebra F v n where
  toFun c := ⟨tupleStep i c.val, fun j ↦ by
    rw [tupleStep_sub]
    split_ifs with h
    · subst j
      exact c.property
    · exact Ideal.zero_mem _⟩
  map_add' a b := Subtype.ext (funext fun j ↦ by
    change tupleStep i (a.val + b.val) j = tupleStep i a.val j + tupleStep i b.val j
    by_cases h : i.val < j.val <;> simp only [tupleStep, h, ↓reduceIte, add_zero])
  map_smul' c a := Subtype.ext (funext fun j ↦ by
    change tupleStep i (c * a.val) j = c * tupleStep i a.val j
    by_cases h : i.val < j.val <;> simp only [tupleStep, h, ↓reduceIte, mul_zero])

private theorem step_mem_mapped_ideal (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (w : Ideal (𝓞 F)) (i : Fin n) (c : (v.asIdeal ^ (i.val + 1) : Ideal (𝓞 F)))
    (hc : c.val ∈ w * v.asIdeal ^ (i.val + 1)) :
    integralTupleStep F v n i c ∈ w.map (algebraMap (𝓞 F) (IntegralTupleSubalgebra F v n)) := by
  let J : Ideal (𝓞 F) := v.asIdeal ^ (i.val + 1)
  let O := IntegralTupleSubalgebra F v n
  let K := w.map (algebraMap (𝓞 F) O)
  let f := integralTupleStep F v n i
  have hm : c.val ∈ (w • (⊤ : Submodule (𝓞 F) J)).map J.subtype := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    exact hc
  obtain ⟨b, hb, he⟩ := hm
  have hs : w • (⊤ : Submodule (𝓞 F) J) ≤ (K.restrictScalars (𝓞 F)).comap f := by
    refine Submodule.smul_le.mpr fun r hr t _ ↦ ?_
    change f (r • t) ∈ K
    rw [map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
  have hbc : b = c := Subtype.ext he
  subst b
  exact hs hb

private theorem integralTuple_mem_mapped_ideal (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (w : Ideal (𝓞 F)) (a : IntegralTupleSubalgebra F v n)
    (h0 : a.val 0 ∈ w)
    (hd : ∀ i : Fin n, a.val i.succ - a.val i.castSucc ∈ w * v.asIdeal ^ (i.val + 1)) :
    a ∈ w.map (algebraMap (𝓞 F) (IntegralTupleSubalgebra F v n)) := by
  let c (i : Fin n) : (v.asIdeal ^ (i.val + 1) : Ideal (𝓞 F)) :=
    ⟨a.val i.succ - a.val i.castSucc, a.property i⟩
  let O := IntegralTupleSubalgebra F v n
  have ha : a = algebraMap (𝓞 F) O (a.val 0) + ∑ i : Fin n, integralTupleStep F v n i (c i) := by
    apply Subtype.ext
    funext j
    have hsum := congrArg (fun g : Fin (n + 1) → 𝓞 F ↦ g j)
      (map_sum O.val (fun i : Fin n ↦ integralTupleStep F v n i (c i)) Finset.univ)
    change a.val j = a.val 0 + O.val (∑ i : Fin n, integralTupleStep F v n i (c i)) j
    rw [hsum, Finset.sum_apply]
    exact tuple_eq_sum_steps a.val j
  rw [ha]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ h0)
    (Ideal.sum_mem _ fun i _ ↦ step_mem_mapped_ideal F v n w i (c i) (hd i))

private def tupleShiftIndex (n k : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨min (k + i.val) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem integralTupleShift_sub_mem (v : HeightOneSpectrum (𝓞 F)) (n k : ℕ)
    (a : IntegralTupleSubalgebra F v n) (i : Fin n) :
    a.val (tupleShiftIndex n k i.succ) - a.val (tupleShiftIndex n k i.castSucc) ∈
      v.asIdeal ^ (k + i.val + 1) := by
  by_cases h : k + i.val < n
  · let j : Fin n := ⟨k + i.val, h⟩
    have hs : tupleShiftIndex n k i.succ = j.succ := by
      apply Fin.ext
      simp only [tupleShiftIndex, Fin.val_succ, j, ← Nat.add_assoc]
      exact Nat.min_eq_left (Nat.succ_le_of_lt h)
    have hc : tupleShiftIndex n k i.castSucc = j.castSucc :=
      Fin.ext (Nat.min_eq_left h.le)
    rw [hs, hc]
    exact a.property j
  · have he : tupleShiftIndex n k i.succ = tupleShiftIndex n k i.castSucc := by
      apply Fin.ext
      simp only [tupleShiftIndex, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [he, sub_self]
    exact Ideal.zero_mem _

private def integralTupleShift (v : HeightOneSpectrum (𝓞 F)) (n k : ℕ) :
    IntegralTupleSubalgebra F v n →ₐ[𝓞 F] IntegralTupleSubalgebra F v n where
  toFun a := ⟨fun j ↦ a.val (tupleShiftIndex n k j), fun i ↦
    Ideal.pow_le_pow_right (by omega) (integralTupleShift_sub_mem F v n k a i)⟩
  map_one' := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  commutes' _ := Subtype.ext (funext fun _ ↦ rfl)

private theorem integralTuple_shift_one_sub_mem (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (a : IntegralTupleSubalgebra F v n) (j : Fin (n + 1)) :
    (integralTupleShift F v n 1 a).val j - a.val j ∈ v.asIdeal := by
  change a.val (tupleShiftIndex n 1 j) - a.val j ∈ _
  by_cases h : j.val < n
  · let i : Fin n := ⟨j.val, h⟩
    have hs : tupleShiftIndex n 1 j = i.succ := by
      apply Fin.ext
      simp only [tupleShiftIndex, Fin.val_succ, i, Nat.one_add]
      exact Nat.min_eq_left (Nat.succ_le_of_lt h)
    have hc : j = i.castSucc := Fin.ext rfl
    rw [hs, hc]
    exact Ideal.pow_le_self (Nat.succ_ne_zero _) (a.property i)
  · have he : tupleShiftIndex n 1 j = j := by
      apply Fin.ext
      have := j.isLt
      dsimp only [tupleShiftIndex]
      omega
    rw [he, sub_self]
    exact Ideal.zero_mem _

private theorem sub_pow_absNorm_mem (w : HeightOneSpectrum (𝓞 F)) (x : 𝓞 F) :
    x - x ^ w.asIdeal.absNorm ∈ w.asIdeal := by
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Ideal.absNorm_eq_natCard,
    Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]

private theorem pow_absNorm_sub_mem (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (i : ℕ)
    (h : x - y ∈ v.asIdeal ^ (i + 1)) :
    x ^ v.asIdeal.absNorm - y ^ v.asIdeal.absNorm ∈ v.asIdeal * v.asIdeal ^ (i + 1) := by
  have hxy := Ideal.Quotient.eq.mpr (Ideal.pow_le_self (Nat.succ_ne_zero _) h)
  rw [← geom_sum₂_mul]
  refine Ideal.mul_mem_mul ?_ h
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_geom_sum₂, hxy, geom_sum₂_self,
    Ideal.absNorm_eq_index, Ideal.Quotient.index_eq_zero, zero_mul]

private theorem integralTuple_frobenius_at_v (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (a : IntegralTupleSubalgebra F v n) :
    integralTupleShift F v n 1 a - a ^ v.asIdeal.absNorm ∈
      v.asIdeal.map (algebraMap (𝓞 F) (IntegralTupleSubalgebra F v n)) := by
  let b := integralTupleShift F v n 1 a
  apply integralTuple_mem_mapped_ideal F v n v.asIdeal
  · change b.val 0 - a.val 0 ^ v.asIdeal.absNorm ∈ _
    rw [← sub_add_sub_cancel (b.val 0) (a.val 0)]
    exact Ideal.add_mem _ (integralTuple_shift_one_sub_mem F v n a 0)
      (sub_pow_absNorm_mem F v (a.val 0))
  · intro i
    have h₁ : b.val i.succ - b.val i.castSucc ∈ v.asIdeal * v.asIdeal ^ (i.val + 1) := by
      rw [← pow_succ', show i.val + 1 + 1 = 1 + i.val + 1 by omega]
      exact integralTupleShift_sub_mem F v n 1 a i
    have h₂ := pow_absNorm_sub_mem F v i.val (a.property i)
    change (b.val i.succ - a.val i.succ ^ v.asIdeal.absNorm) -
      (b.val i.castSucc - a.val i.castSucc ^ v.asIdeal.absNorm) ∈ _
    convert Ideal.sub_mem _ h₁ h₂ using 1
    ring

private theorem integralTuple_frobenius_away (v w : HeightOneSpectrum (𝓞 F)) (hw : w ≠ v)
    (n : ℕ) (a : IntegralTupleSubalgebra F v n) :
    a - a ^ w.asIdeal.absNorm ∈ w.asIdeal.map (algebraMap (𝓞 F) (IntegralTupleSubalgebra F v n)) := by
  let b := a - a ^ w.asIdeal.absNorm
  apply integralTuple_mem_mapped_ideal F v n w.asIdeal
  · exact sub_pow_absNorm_mem F w (a.val 0)
  · intro i
    rw [Ideal.mul_eq_inf_of_isCoprime (w.isCoprime_of_ne v hw).pow_right]
    exact ⟨Ideal.sub_mem _ (sub_pow_absNorm_mem F w (a.val i.succ))
      (sub_pow_absNorm_mem F w (a.val i.castSucc)), b.property i⟩

private theorem integralTupleShift_zero (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    integralTupleShift F v n 0 = 1 := by
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  funext i
  change a.val (tupleShiftIndex n 0 i) = a.val i
  exact congrArg a.val (Fin.ext (by
    simp only [tupleShiftIndex, Nat.zero_add, Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)]))

private def integralTuplePsi (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    (Ideal (𝓞 F))⁰ →* (IntegralTupleSubalgebra F v n →ₐ[𝓞 F] IntegralTupleSubalgebra F v n) where
  toFun a := integralTupleShift F v n (idealOrd v a)
  map_one' := by
    have h := idealOrd_prime_pow F v 0
    rw [pow_zero] at h
    rw [h, integralTupleShift_zero F v n]
  map_mul' := by
    intro a b
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    funext i
    change x.val (tupleShiftIndex n (idealOrd v (a * b)) i) =
      x.val (tupleShiftIndex n (idealOrd v b) (tupleShiftIndex n (idealOrd v a) i))
    apply congrArg x.val
    apply Fin.ext
    simp only [idealOrd_mul F, tupleShiftIndex]
    omega

private theorem integralTuple_frobenius (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (w : HeightOneSpectrum (𝓞 F)) (a : IntegralTupleSubalgebra F v n) :
    integralTuplePsi F v n (primeIdeal w) a - a ^ w.asIdeal.absNorm ∈
      w.asIdeal.map (algebraMap (𝓞 F) (IntegralTupleSubalgebra F v n)) := by
  change integralTupleShift F v n (idealOrd v (primeIdeal w)) a - a ^ w.asIdeal.absNorm ∈ _
  by_cases hw : w = v
  · subst w
    have h := idealOrd_prime_pow F v 1
    rw [pow_one] at h
    rw [h]
    exact integralTuple_frobenius_at_v F v n a
  · have hc : IsCoprime (primeIdeal w).val v.asIdeal := w.isCoprime_of_ne v hw
    rw [idealOrd_eq_zero_of_coprime F v hc, integralTupleShift_zero F v n]
    exact integralTuple_frobenius_away F v w hw n a

private def integralTupleLambda (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    LambdaAStructure F (IntegralTupleSubalgebra F v n) :=
  ⟨integralTuplePsi F v n, integralTuple_frobenius F v n⟩

private def integralTuplePullback (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    IntegralTupleSubalgebra F v n →ₐ[𝓞 F] GenericRayClassAlgebra F Ω (towerModulus v n) S where
  toFun a := (⟨fun s ↦ algebraMap (𝓞 F) Ω (a.val (drIndex F S v n s)), fun σ s ↦ by
    dsimp only
    rw [drIndex_galois_invariant, IsScalarTower.algebraMap_apply (𝓞 F) F Ω, AlgEquiv.commutes]⟩ :
      genericRayClassSubalgebra F Ω (towerModulus v n) S)
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' a b := Subtype.ext (funext fun s ↦
    map_mul (algebraMap (𝓞 F) Ω) (a.val (drIndex F S v n s)) (b.val (drIndex F S v n s)))
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' a b := Subtype.ext (funext fun s ↦
    map_add (algebraMap (𝓞 F) Ω) (a.val (drIndex F S v n s)) (b.val (drIndex F S v n s)))
  commutes' c := Subtype.ext (funext fun _ ↦ IsScalarTower.algebraMap_apply (𝓞 F) F Ω c)

private theorem integralTuplePullback_mem_order (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : IntegralTupleSubalgebra F v n) :
    integralTuplePullback F Ω S v n a ∈ integralRayClassOrder F Ω (towerModulus v n) S := by
  let O := IntegralTupleSubalgebra F v n
  let ψ := genericRayClassPsi F Ω (towerModulus v n) S
  let L := integralTupleLambda F v n
  let f := integralTuplePullback F Ω S v n
  let g := f.rangeRestrict
  have hψ (c : (Ideal (𝓞 F))⁰) (a' : O) : f (L.psi c a') = ψ c (f a') := by
    apply Subtype.ext
    funext s
    change algebraMap (𝓞 F) Ω (a'.val (tupleShiftIndex n (idealOrd v c) (drIndex F S v n s))) =
      algebraMap (𝓞 F) Ω (a'.val (drIndex F S v n (DeligneRibet.mk (towerModulus v n) S c * s)))
    exact congrArg (fun i ↦ algebraMap (𝓞 F) Ω (a'.val i))
      (Fin.ext (drIndex_mul_mk F S v n c s).symm)
  let φ (c : (Ideal (𝓞 F))⁰) : f.range →ₐ[𝓞 F] f.range :=
    ((ψ c).restrictScalars (𝓞 F) |>.comp f.range.val).codRestrict f.range fun x ↦ by
      obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective x
      exact ⟨L.psi c y, hψ c y⟩
  have hO : IsIntegralLambdaSubring F ψ f.range := by
    refine ⟨?_, ⟨{ toFun := φ, map_one' := ?_, map_mul' := ?_ }, ?_⟩, fun _ _ ↦ rfl⟩
    · have : Module.Finite (𝓞 F) O :=
        Module.Finite.of_injective O.val.toLinearMap Subtype.val_injective
      rintro _ ⟨x, rfl⟩
      exact (IsIntegral.of_finite (𝓞 F) x).map f
    · exact AlgHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_one ψ) x.val)
    · exact fun c d ↦ AlgHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun (map_mul ψ c d) x.val)
    · intro w x
      obtain ⟨y, rfl⟩ := f.rangeRestrict_surjective x
      have he : g.toRingHom (L.psi (primeIdeal w) y) = φ (primeIdeal w) (g y) :=
        Subtype.ext (hψ _ y)
      have hm := Ideal.mem_map_of_mem g.toRingHom (L.frobenius w y)
      rw [Ideal.map_map, show g.toRingHom.comp (algebraMap (𝓞 F) O) = algebraMap (𝓞 F) f.range
        from RingHom.ext g.commutes, map_sub, map_pow, he] at hm
      exact hm
  exact (integralRayClassOrder_spec F Ω (towerModulus v n) S).2.2 f.range hO ⟨a, rfl⟩

private theorem integralTuplePullback_tmul (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : IntegralTupleSubalgebra F v n) :
    (1 : v.adicCompletionIntegers F) ⊗ₜ[𝓞 F] integralTuplePullback F Ω S v n a =
      indexTupleElem F Ω S v n (fun j ↦ algebraMap (𝓞 F) (v.adicCompletionIntegers F) (a.val j)) := by
  let E := GenericRayClassAlgebra F Ω (towerModulus v n) S
  let e := indexIdempotent F Ω S v n
  have hs : integralTuplePullback F Ω S v n a = ∑ j : Fin (n + 1), a.val j • e j := by
    apply Subtype.ext
    funext s
    let incl : E →ₐ[F] (DeligneRibet (towerModulus v n) S → Ω) :=
      (genericRayClassSubalgebra F Ω (towerModulus v n) S).val
    change algebraMap (𝓞 F) Ω (a.val (drIndex F S v n s)) =
      incl (∑ j : Fin (n + 1), a.val j • e j) s
    rw [map_sum, Finset.sum_apply]
    have happly (j : Fin (n + 1)) : incl (a.val j • e j) s =
        algebraMap (𝓞 F) Ω (a.val j) * (if drIndex F S v n s = j then 1 else 0) := by
      rw [Algebra.smul_def, map_mul, Pi.mul_apply]
      change (algebraMap F Ω (algebraMap (𝓞 F) F (a.val j))) *
        (if drIndex F S v n s = j then 1 else 0) = _
      rw [← IsScalarTower.algebraMap_apply]
    simp only [happly, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change _ = ∑ j : Fin (n + 1),
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) (a.val j) ⊗ₜ[𝓞 F] e j
  rw [hs, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

end

/-- Paper: Complete Lemma B.3.1.1 (`B:lem:tuples`, first assertion), (B.3.1.2), p. 606.
When `D = Â_𝔭 ≃ ℤ_p`, the completed ray class algebra `B_n` contains the functions with values
`a_i ∈ D` on the subsets of index `i` satisfying `a_i - a_{i-1} ∈ p^i D` for `1 ≤ i ≤ n`.
This local generalization uses the degree-one completion at `𝔭` and allows `p = 2`.
The paper version assumes an odd `p` splitting completely in the normal closure of `H/ℚ`. -/
theorem completedRayClassAlgebra_contains_localTuple (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (a : LocalTupleRing F v p n) :
    ∃ x : CompletedRayClassAlgebra F Ω S v n,
      completedToGeneric F Ω S v n x = indexTupleElem F Ω S v n a.val := by
  clear hD hp
  let A := 𝓞 F
  let D := v.adicCompletionIntegers F
  let g := completedToGeneric F Ω S v n
  let f := indexTupleElem F Ω S v n
  let P := g.range.comap f
  have hpv : (p : A) ∈ v.asIdeal := by
    have := hv
    have h := (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    simpa only [map_natCast] using h
  have hstep (i : Fin n) : tupleStep i ((p : D) ^ (i.val + 1)) ∈ P := by
    let b := integralTupleStep F v n i ⟨(p : A) ^ (i.val + 1), Ideal.pow_mem_pow hpv _⟩
    let z : IntegralRayClassAlgebra F Ω (towerModulus v n) S :=
      ⟨integralTuplePullback F Ω S v n b, integralTuplePullback_mem_order F Ω S v n b⟩
    refine ⟨(1 : D) ⊗ₜ[A] z, ?_⟩
    change Algebra.TensorProduct.map (AlgHom.id A D)
      (integralRayClassOrder F Ω (towerModulus v n) S).val ((1 : D) ⊗ₜ[A] z) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    have heq (j : Fin (n + 1)) : algebraMap A D (b.val j) =
        tupleStep i ((p : D) ^ (i.val + 1)) j := by
      change algebraMap A D (tupleStep i ((p : A) ^ (i.val + 1)) j) = _
      by_cases h : i.val < j.val <;>
        simp only [tupleStep, h, ↓reduceIte, map_pow, map_natCast, map_zero]
    change (1 : D) ⊗ₜ[A] integralTuplePullback F Ω S v n b =
      f (tupleStep i ((p : D) ^ (i.val + 1)))
    rw [← funext heq]
    exact integralTuplePullback_tmul F Ω S v n b
  have hterm (i : Fin n) : tupleStep i (a.val i.succ - a.val i.castSucc) ∈ P := by
    obtain ⟨c, hc⟩ := a.property i
    have he : tupleStep i (a.val i.succ - a.val i.castSucc) =
        algebraMap D (Fin (n + 1) → D) c * tupleStep i ((p : D) ^ (i.val + 1)) := by
      funext j
      change tupleStep i (a.val i.succ - a.val i.castSucc) j = c *
        tupleStep i ((p : D) ^ (i.val + 1)) j
      by_cases h : i.val < j.val <;> simp only [tupleStep, h, ↓reduceIte, hc, mul_comm, mul_zero]
    rw [he]
    exact P.mul_mem (P.algebraMap_mem c) (hstep i)
  have ha : a.val = algebraMap D (Fin (n + 1) → D) (a.val 0) +
      ∑ i : Fin n, tupleStep i (a.val i.succ - a.val i.castSucc) := by
    funext j
    rw [Pi.add_apply, Finset.sum_apply]
    exact tuple_eq_sum_steps a.val j
  have hm : a.val ∈ P := ha ▸ P.add_mem (P.algebraMap_mem (a.val 0)) (P.sum_mem fun i _ ↦ hterm i)
  exact hm

section

private theorem completedLocalRing_iso_of_rayClassField_split (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    have : Fact p.Prime := ⟨hp⟩
    Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]) := by
  let H := rayClassFieldReal F Ω S
  have : FiniteDimensional F H := (rayClassField_spec F Ω 1 S).1
  have : NumberField H := NumberField.of_module_finite F H
  have : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := (Ideal.span_singleton_prime (Nat.prime_iff_prime_int.mp hp).ne_zero).mpr
    (Nat.prime_iff_prime_int.mp hp)
  have : IsScalarTower ℤ (𝓞 F) (𝓞 H) := IsScalarTower.of_algebraMap_eq fun x ↦
    (map_intCast (algebraMap (𝓞 F) (𝓞 H)) x).symm
  apply completedLocalRing_iso_of_split_primes v hv
  exact Ideal.ncard_primesOver_eq_finrank_tower_bot (S := 𝓞 F) (T := 𝓞 H) P
    (primesOver_eq_finrank_of_splits hp hsplit)

end

/-- Paper: Complete Lemma B.3.1.1 (`B:lem:tuples`, first assertion), (B.3.1.2), p. 606.
Under the standing splitting and oddness hypotheses of §B.3, every tuple satisfying the
successive congruences represents an element of `B_n` via its values on the index strata. -/
theorem completedRayClassAlgebra_contains_localTuple_paper
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (a : LocalTupleRing F v p n) :
    ∃ x : CompletedRayClassAlgebra F Ω S v n,
      completedToGeneric F Ω S v n x = indexTupleElem F Ω S v n a.val := by
  exact completedRayClassAlgebra_contains_localTuple F Ω S v p n hp hv
    (completedLocalRing_iso_of_rayClassField_split F Ω S v p hp hsplit hv) a

section

private theorem indexTupleElem_single (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (i : Fin (n + 1)) (c : v.adicCompletionIntegers F) :
    indexTupleElem F Ω S v n (fun j ↦ if j = i then c else 0) =
      c ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i := by
  change (∑ j : Fin (n + 1),
    (if j = i then c else 0) ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n j) = _
  simp only [TensorProduct.ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end

/-- Paper: Complete Lemma B.3.1.1 (`B:lem:tuples`, second assertion, part 1), p. 606.
For `0 ≤ i < n`, the function `p^{i+1} e_i` belongs to the completed augmentation ideal `J_n`.
This local generalization assumes `Â_𝔭 ≃ ℤ_p` at the chosen prime and allows `p = 2`. -/
theorem localTuple_single_mem_completedAugmentationIdeal (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (i : Fin n) :
    ∃ x ∈ completedAugmentationIdeal F Ω S v n,
      completedToGeneric F Ω S v n x =
        ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ⊗ₜ[𝓞 F]
          indexIdempotent F Ω S v n i.castSucc := by
  let D := v.adicCompletionIntegers F
  let c := (p : D) ^ (i.val + 1)
  let a (j : Fin (n + 1)) : D := if j = i.castSucc then c else 0
  have hcoord (j : Fin n) (k : Fin (n + 1)) (hjk : j.val ≤ k.val) :
      (p : D) ^ (j.val + 1) ∣ a k := by
    dsimp only [a]
    split_ifs with h
    · subst k
      exact pow_dvd_pow (p : D) (Nat.succ_le_succ hjk)
    · exact dvd_zero _
  have ha : a ∈ LocalTupleSubalgebra F v p n := fun j ↦
    dvd_sub (hcoord j j.succ (Nat.le_succ _)) (hcoord j j.castSucc le_rfl)
  obtain ⟨x, hx⟩ := completedRayClassAlgebra_contains_localTuple F Ω S v p n hp hv hD ⟨a, ha⟩
  have hx' : completedToGeneric F Ω S v n x =
      c ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i.castSucc :=
    hx.trans (indexTupleElem_single F Ω S v n i.castSucc c)
  refine ⟨x, (mem_completedAugmentationIdeal_iff_mul_last_eq_zero F Ω S v n x).mpr ?_, hx'⟩
  rw [hx', Algebra.TensorProduct.tmul_mul_tmul, indexIdempotent_mul,
    ite_eq_right i.castSucc_ne_last, TensorProduct.tmul_zero]

/-- Paper: Complete Lemma B.3.1.1 (`B:lem:tuples`, second assertion, part 1), p. 606.
For an odd prime `p` split completely in the normal closure of `H/ℚ` and `𝔭 ∣ p`,
the function `p^{i+1} e_i` belongs to `J_n` for each `0 ≤ i < n`. -/
theorem localTuple_single_mem_completedAugmentationIdeal_paper
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (i : Fin n) :
    ∃ x ∈ completedAugmentationIdeal F Ω S v n,
      completedToGeneric F Ω S v n x =
        ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ⊗ₜ[𝓞 F]
          indexIdempotent F Ω S v n i.castSucc := by
  exact localTuple_single_mem_completedAugmentationIdeal F Ω S v p n hp hv
    (completedLocalRing_iso_of_rayClassField_split F Ω S v p hp hsplit hv) i

/-- Paper: Complete Lemma B.3.1.1 (`B:lem:tuples`, second assertion, part 2), p. 606.
For `n ≥ 1`, the function `p^n (1 - e_n)` belongs to the completed augmentation ideal `J_n`.
This local generalization assumes `Â_𝔭 ≃ ℤ_p` at the chosen prime and allows `p = 2`. -/
theorem localTuple_one_sub_last_mem_completedAugmentationIdeal (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hn : 1 ≤ n) :
    ∃ x ∈ completedAugmentationIdeal F Ω S v n,
      completedToGeneric F Ω S v n x =
        ((p : v.adicCompletionIntegers F) ^ n) ⊗ₜ[𝓞 F]
          (1 - indexIdempotent F Ω S v n (Fin.last n)) := by
  let D := v.adicCompletionIntegers F
  let c := (p : D) ^ n
  let a : Fin (n + 1) → D :=
    algebraMap D (Fin (n + 1) → D) c - fun j ↦ if j = Fin.last n then c else 0
  have ha : a ∈ LocalTupleSubalgebra F v p n := by
    intro i
    have hcoord (j : Fin (n + 1)) : (p : D) ^ (i.val + 1) ∣ a j := by
      change _ ∣ c - (if j = Fin.last n then c else 0)
      split_ifs
      · rw [sub_self]
        exact dvd_zero _
      · rw [sub_zero]
        exact pow_dvd_pow (p : D) (Nat.succ_le_of_lt i.isLt)
    exact dvd_sub (hcoord i.succ) (hcoord i.castSucc)
  obtain ⟨x, hx⟩ := completedRayClassAlgebra_contains_localTuple F Ω S v p n hp hv hD ⟨a, ha⟩
  have hx' : completedToGeneric F Ω S v n x =
      c ⊗ₜ[𝓞 F] (1 - indexIdempotent F Ω S v n (Fin.last n)) := by
    rw [hx]
    change indexTupleElem F Ω S v n
      (algebraMap D (Fin (n + 1) → D) c - fun j ↦ if j = Fin.last n then c else 0) = _
    rw [map_sub, AlgHom.commutes, indexTupleElem_single, TensorProduct.tmul_sub]
    rfl
  refine ⟨x, (mem_completedAugmentationIdeal_iff_mul_last_eq_zero F Ω S v n x).mpr ?_, hx'⟩
  rw [hx', Algebra.TensorProduct.tmul_mul_tmul, sub_mul, one_mul, indexIdempotent_mul,
    ite_eq_left rfl, sub_self, TensorProduct.tmul_zero]

/-- Paper: Complete Lemma B.3.1.1 (`B:lem:tuples`, second assertion, part 2), p. 606.
For an odd prime `p` split completely in the normal closure of `H/ℚ` and `𝔭 ∣ p`,
the function `p^n (1 - e_n)` belongs to `J_n` for `n ≥ 1`. -/
theorem localTuple_one_sub_last_mem_completedAugmentationIdeal_paper
    (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hn : 1 ≤ n) :
    ∃ x ∈ completedAugmentationIdeal F Ω S v n,
      completedToGeneric F Ω S v n x =
        ((p : v.adicCompletionIntegers F) ^ n) ⊗ₜ[𝓞 F]
          (1 - indexIdempotent F Ω S v n (Fin.last n)) := by
  exact localTuple_one_sub_last_mem_completedAugmentationIdeal F Ω S v p n hp hv
    (completedLocalRing_iso_of_rayClassField_split F Ω S v p hp hsplit hv) hn

end TupleRingsSection

/-! ### Non-vacuity and nontriviality witness for §B.3.1 -/

section TupleRingWitness

/-- Paper: Complete B.3.1, Lemma B.3.1.1, (B.3.1.2), p. 606, and Remark B.3.3.4, (B.3.3.5), p. 609.
Zero-sorry joint non-vacuity and nontriviality witness for `LocalTupleSubalgebra`,
`LocalTupleRing`, and `localTupleShift`: over `ℚ` at the prime `v` above `p = 7`, `Â_v ≃ ℤ_7`,
the nonzero tuple `(0, 7, 7)` lies in `LocalTupleSubalgebra ℚ v 7 2` and is moved nontrivially by
`localTupleShift`, the tuple `(0, 1, 0)` does not lie in `LocalTupleSubalgebra ℚ v 7 2`, and the
tuple `(0, 7)` lies in `LocalTupleSubalgebra ℚ v 7 1` without being the right shift `(a_1, a_2)`
of any element of `LocalTupleSubalgebra ℚ v 7 2`. -/
theorem localTupleRing_rational_seven_witness :
    ∃ v : HeightOneSpectrum (𝓞 ℚ),
      have : Fact (Nat.Prime 7) := ⟨by decide⟩
      Nonempty (v.adicCompletionIntegers ℚ ≃+* ℤ_[7]) ∧
      let D := v.adicCompletionIntegers ℚ
      let t₂ : Fin 3 → D := ![0, (7 : D), (7 : D)]
      let bad : Fin 3 → D := ![0, (1 : D), 0]
      let t₁ : Fin 2 → D := ![0, (7 : D)]
      (∃ ht₂ : t₂ ∈ LocalTupleSubalgebra ℚ v 7 2,
        localTupleShift ℚ v 7 2 ⟨t₂, ht₂⟩ ≠ ⟨t₂, ht₂⟩) ∧
      bad ∉ LocalTupleSubalgebra ℚ v 7 2 ∧
      t₁ ∈ LocalTupleSubalgebra ℚ v 7 1 ∧
      (∀ a ∈ LocalTupleSubalgebra ℚ v 7 2, (fun i : Fin 2 ↦ a i.succ) ≠ t₁) := by
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  let p7 : Nat.Primes := ⟨7, hp7⟩
  let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p7
  let e : ℤ_[7] ≃+* v.adicCompletionIntegers ℚ :=
    (PadicInt.adicCompletionIntegersEquiv (R := 𝓞 ℚ) p7).toRingEquiv
  have h7_ne_zero : (7 : v.adicCompletionIntegers ℚ) ≠ 0 := by
    intro h0
    have h1 : e.symm (7 : v.adicCompletionIntegers ℚ) = 0 := by rw [h0, map_zero]
    rw [map_ofNat] at h1
    exact (by norm_num : (7 : ℤ_[7]) ≠ 0) h1
  have h7_not_unit : ¬ IsUnit (7 : ℤ_[7]) := by
    rw [PadicInt.isUnit_iff]
    change ¬ ‖((7 : ℕ) : ℤ_[7])‖ = 1
    rw [PadicInt.norm_p]
    norm_num
  have h7_not_dvd_one : ¬ ((7 : v.adicCompletionIntegers ℚ) ∣ 1) := by
    rintro ⟨c, hc⟩
    have hc' : (1 : ℤ_[7]) = (7 : ℤ_[7]) * e.symm c := by
      have h := congrArg e.symm hc
      rw [map_one, map_mul, map_ofNat] at h
      exact h
    exact h7_not_unit (isUnit_iff_dvd_one.mpr ⟨e.symm c, hc'⟩)
  have h49_not_dvd_7 : ¬ ((7 : v.adicCompletionIntegers ℚ) ^ 2 ∣ (7 : v.adicCompletionIntegers ℚ)) := by
    rintro ⟨c, hc⟩
    have hc' : (7 : ℤ_[7]) = (7 : ℤ_[7]) ^ 2 * e.symm c := by
      have h := congrArg e.symm hc
      rw [map_mul, map_pow, map_ofNat] at h
      exact h
    have hmul : (7 : ℤ_[7]) * (1 - 7 * e.symm c) = 0 := by
      calc
        (7 : ℤ_[7]) * (1 - 7 * e.symm c) = (7 : ℤ_[7]) - (7 : ℤ_[7]) ^ 2 * e.symm c := by ring
        _ = 0 := sub_eq_zero.mpr hc'
    have hzero : 1 - (7 : ℤ_[7]) * e.symm c = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    exact h7_not_unit (isUnit_iff_dvd_one.mpr ⟨e.symm c, sub_eq_zero.mp hzero⟩)
  refine ⟨v, ⟨e.symm⟩, ?_, ?_, ?_, ?_⟩
  · have ht₂ : (![0, (7 : v.adicCompletionIntegers ℚ), (7 : v.adicCompletionIntegers ℚ)] :
        Fin 3 → v.adicCompletionIntegers ℚ) ∈ LocalTupleSubalgebra ℚ v 7 2 := by
      intro i
      fin_cases i
      · simp
      · simp
    refine ⟨ht₂, fun hEq ↦ ?_⟩
    have h0 := congrArg (fun x : LocalTupleRing ℚ v 7 2 ↦ x.val 0) hEq
    change (7 : v.adicCompletionIntegers ℚ) = 0 at h0
    exact h7_ne_zero h0
  · intro hbad
    have h0 := hbad 0
    simp only [Fin.val_zero, zero_add, pow_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at h0
    exact h7_not_dvd_one h0
  · intro i
    fin_cases i
    simp
  · intro a ha hEq
    have h1 := ha 1
    have hsucc0 : a (1 : Fin 3) = 0 := by
      have := congrFun hEq 0
      simpa using this
    have hsucc1 : a (2 : Fin 3) = (7 : v.adicCompletionIntegers ℚ) := by
      have := congrFun hEq 1
      simpa using this
    change ((7 : v.adicCompletionIntegers ℚ) ^ 2) ∣ (a 2 - a 1) at h1
    rw [hsucc1, hsucc0, sub_zero] at h1
    exact h49_not_dvd_7 h1

end TupleRingWitness

end Masullo.AppendixB
