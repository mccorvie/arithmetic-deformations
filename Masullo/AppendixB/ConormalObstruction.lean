module

public import Masullo.AppendixB.TupleRings
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Masullo.AppendixB.ConormalObstruction_Imports

/-! Complete, Appendix B, §§B.3.2–B.3.3, pp. 606–610 (TeX lines 52335–52615).
The linear lower bound for the conormal dimension and failure of (Q7) in positive unit rank
(Theorem B.3.2.1), the exact calculation when all ray class groups are trivial
(Proposition B.3.3.1), the concrete towers over `ℚ(√2)` and `ℚ(√5)` (Examples B.3.3.2–B.3.3.3),
the non-surjectivity of integral tower transitions and single-tower inverse limit
(Remark B.3.3.4), and the simultaneous failure of (Q2), (Q3), and (Q7) (Corollary B.3.3.5). -/

public section

noncomputable section

namespace Masullo.AppendixB

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open Masullo.ADIII
open scoped AlgebraicGeometry nonZeroDivisors TensorProduct

universe u

section ConormalFibreSumHelpers

/-- Above a completely split prime every ramification index and residue degree is one. -/
private theorem coB_split_each {M : Type*} [Field M] [NumberField M] {p : ℕ} (hp : p.Prime)
    (h : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)).ncard = Module.finrank ℚ M)
    (w : Ideal (𝓞 M)) [w.IsPrime] [hw : w.LiesOver (Ideal.span {(p : ℤ)})] :
    w.ramificationIdx ℤ = 1 ∧ w.inertiaDeg ℤ = 1 := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpp : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hpI.ne_zero).mpr hpI
  have hpm : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hpp.isMaximal
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hpI.ne_zero)
  have hfin : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)).Finite :=
    IsDedekindDomain.primesOver_finite _ _
  let _ : Fintype ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)) := hfin.fintype
  have hs := Ideal.sum_ramification_inertia_eq_finrank (p := (Ideal.span {(p : ℤ)} : Ideal ℤ))
    (S := 𝓞 M)
  rw [RingOfIntegers.rank, ← h, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_ones] at hs
  have hpos : ∀ q ∈ (Finset.univ : Finset ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M))),
      1 ≤ q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ := by
    intro q _
    have := q.property.1
    have h2 := q.property.2
    exact Nat.mul_pos (Ideal.ramificationIdx_pos ℤ q.val) (Ideal.inertiaDeg_pos q.val ℤ)
  have h1 := (Finset.sum_eq_sum_iff_of_le hpos).mp hs.symm ⟨w, ‹_›, hw⟩ (Finset.mem_univ _)
  exact ⟨Nat.eq_one_of_mul_eq_one_right h1.symm, Nat.eq_one_of_mul_eq_one_left h1.symm⟩

/-- A prime of `F` above a completely split `p` is unramified with residue field of `p` elements. -/
private theorem coB_split_prime_facts {F H : Type u} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] {p : ℕ} (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure H p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    (p : 𝓞 F) ∈ v.asIdeal ∧ (p : 𝓞 F) ∉ v.asIdeal ^ 2 ∧ Nat.card (𝓞 F ⧸ v.asIdeal) = p := by
  obtain ⟨-, -, hs⟩ := hsplit
  let M := IntermediateField.normalClosure ℚ H (AlgebraicClosure H)
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ H (AlgebraicClosure H)
  have : NumberField M := ⟨⟩
  let j₀ : H →ₐ[ℚ] M := (Algebra.ofId H (AlgebraicClosure H)).restrictScalars ℚ |>.codRestrict
    M.toSubalgebra fun x ↦ AlgHom.fieldRange_le_normalClosure
      ((Algebra.ofId H (AlgebraicClosure H)).restrictScalars ℚ) ⟨x, rfl⟩
  let j : F →ₐ[ℚ] M := j₀.comp (algebraMap F H).toRatAlgHom
  let _ : Algebra F M := j.toRingHom.toAlgebra
  obtain ⟨w, hw1, hw2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 M) v.asIdeal
  have : w.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans w v.asIdeal _
  have hw := coB_split_each hp hs w
  rw [Ideal.ramificationIdx_tower (R := ℤ) (q := v.asIdeal),
    Ideal.inertiaDeg_tower (R := ℤ) (q := v.asIdeal)] at hw
  have he := Nat.eq_one_of_mul_eq_one_right hw.1
  have hf := Nat.eq_one_of_mul_eq_one_right hw.2
  have hmem : (p : 𝓞 F) ∈ v.asIdeal := by
    have := (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    simpa using this
  refine ⟨hmem, fun h2 ↦ ?_, ?_⟩
  · have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
      rw [Ideal.map_span, Set.image_singleton]; simp
    have hp0 : (Ideal.span {(p : 𝓞 F)}) ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast hp.ne_zero
    have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (p := Ideal.span {(p : ℤ)}) (q := v.asIdeal)
      (by rw [hmap]; exact hp0)
    rw [he, hmap] at hm
    have hfm : FiniteMultiplicity v.asIdeal (Ideal.span {(p : 𝓞 F)}) :=
      FiniteMultiplicity.of_prime_left v.prime hp0
    have := hfm.not_pow_dvd_of_multiplicity_lt (m := 2) (by omega)
    exact this (Ideal.dvd_span_singleton.mpr h2)
  · have := Ideal.pow_inertiaDeg (R := 𝓞 F) p v.asIdeal
    rw [hf, pow_one] at this
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact this.symm

/-- A finite module over a local ring killed by `x` has length at most the number of generators
times the length of `D / x`. -/
private theorem coB_length_le {D M : Type*} [CommRing D] [IsLocalRing D] [AddCommGroup M]
    [Module D M] [Module.Finite D M] (x : D) (hx : ∀ m : M, x • m = 0) :
    Module.length D M ≤ (Module.finrank (IsLocalRing.ResidueField D)
      (IsLocalRing.ResidueField D ⊗[D] M) : ℕ∞) * Ring.ord D x := by
  have hfg : (⊤ : Submodule D M).FG := Module.Finite.fg_top
  have hr : Module.finrank (IsLocalRing.ResidueField D) (IsLocalRing.ResidueField D ⊗[D] M) =
      (⊤ : Submodule D M).spanFinrank := by
    rw [← TensorProduct.spanFinrank_top_eq_of_residueField _ hfg,
      ← Module.finrank_eq_spanFinrank_of_free]
    exact ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _)
      Submodule.topEquiv).finrank_eq).symm
  rw [hr]
  classical
  obtain ⟨s, hs₁, hs₂⟩ := (⊤ : Submodule D M).exists_span_set_card_eq_spanRank
  have hsf : s.Finite := Cardinal.mk_lt_aleph0_iff.mp (by
    rw [hs₁]; exact Submodule.spanRank_finite_iff_fg.mpr hfg)
  have : Fintype s := hsf.fintype
  have hcard : Fintype.card s = (⊤ : Submodule D M).spanFinrank := by
    rw [Submodule.spanFinrank, ← hs₁, Cardinal.mk_fintype, Cardinal.toNat_natCast]
  let f : (s → D ⧸ Ideal.span {x}) →ₗ[D] M :=
    ∑ i : s, ((Submodule.liftQ _ (LinearMap.toSpanSingleton D M i.val) (by
      rw [Ideal.span, Submodule.span_le]
      rintro _ rfl
      exact hx i.val)) : (D ⧸ Ideal.span {x}) →ₗ[D] M) ∘ₗ LinearMap.proj i
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hs₂, Submodule.span_le]
    intro m hm
    refine ⟨Pi.single ⟨m, hm⟩ (Ideal.Quotient.mk _ 1), ?_⟩
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · rw [Pi.single_eq_same]
      exact one_smul D m
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine (Module.length_le_of_surjective f hf).trans ?_
  rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rfl

/-- A prime of residue degree one and ramification one stays a uniformizer in the completion. -/
private theorem coB_ord {F : Type u} [Field F] [NumberField F] {p : ℕ}
    (v : HeightOneSpectrum (𝓞 F)) (h1 : (p : 𝓞 F) ∈ v.asIdeal) (h2 : (p : 𝓞 F) ∉ v.asIdeal ^ 2)
    (n : ℕ) : Ring.ord (v.adicCompletionIntegers F) ((p : v.adicCompletionIntegers F) ^ n) = n := by
  have hm (k : ℕ) : (p : v.adicCompletionIntegers F) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ k ↔ (p : 𝓞 F) ∈ v.asIdeal ^ k := by
    rw [← v.under_maximalIdeal_pow_adicCompletionIntegers (K := F), Ideal.under_def,
      Ideal.mem_comap, map_natCast]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers F)
  have hmax := hπ.maximalIdeal_eq
  have hp1 := (hm 1).mpr (by rwa [pow_one])
  rw [pow_one, hmax, Ideal.mem_span_singleton] at hp1
  obtain ⟨c, hc⟩ := hp1
  have hcu : IsUnit c := by
    by_contra hcu
    have hc' : c ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := hcu
    rw [hmax, Ideal.mem_span_singleton] at hc'
    obtain ⟨d, hd⟩ := hc'
    refine h2 ((hm 2).mp ?_)
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨d, by rw [hc, hd]; ring⟩
  have hirr : Irreducible (p : v.adicCompletionIntegers F) := by
    rw [hc]
    exact (irreducible_mul_isUnit hcu).mpr hπ
  rw [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hirr.ne_zero), Ring.ord_of_irreducible hirr,
    nsmul_one]

/-- The integral ray class algebra is a finite module over the base ring of integers. -/
private theorem coB_moduleFinite {F : Type u} [Field F] [NumberField F] (Ω : Type u) [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (a : (Ideal (𝓞 F))⁰) : Module.Finite (𝓞 F) (IntegralRayClassAlgebra F Ω a S) := by
  let R := IntegralRayClassAlgebra F Ω a S
  let E := GenericRayClassAlgebra F Ω a S
  let O := integralRayClassOrder F Ω a S
  let j : R →ₐ[𝓞 F] E := O.val
  let i : R →ₐ[𝓞 F] F ⊗[𝓞 F] R := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i := by
    let f := AlgHom.liftEquiv (𝓞 F) F R E j
    have hj (z : R) : f ((1 : F) ⊗ₜ[𝓞 F] z) = j z :=
      (AlgHom.liftEquiv_tmul j (1 : F) z).trans (one_smul F (j z))
    intro x y hxy
    exact Subtype.ext ((hj x).symm.trans ((congrArg f hxy).trans (hj y)))
  obtain ⟨e⟩ := integralRayClassAlgebra_generic_decomp F Ω a S
  let K (d : IdealDivisor a) := rayClassField F Ω (idealDiv a d.val d.property) S
  let f : R →ₐ[𝓞 F] ∀ d, K d := (e.toAlgHom.restrictScalars (𝓞 F)).comp i
  have hf : Function.Injective f := e.injective.comp hi
  let fd (d : IdealDivisor a) := (Pi.evalAlgHom (𝓞 F) (fun d ↦ ↥(K d)) d).comp f
  let g : R →ₐ[𝓞 F] ∀ d, integralClosure (𝓞 F) (K d) :=
    AlgHom.pi fun d ↦ (fd d).codRestrict _ fun x ↦ by
      have hx : IsIntegral (𝓞 F) x := (isIntegral_algHom_iff j Subtype.val_injective).mp
        ((integralRayClassOrder_spec F Ω a S).1.1 x.toGeneric x.property)
      exact IsIntegral.map_of_comp_eq (RingHom.id (𝓞 F)) (fd d).toRingHom
        ((RingHom.comp_id _).trans (fd d).comp_algebraMap.symm) hx
  have hg : Function.Injective g := by
    intro x y hxy
    apply hf
    exact funext fun d ↦ congrArg (fun z : ∀ d, integralClosure (𝓞 F) (K d) ↦ (z d : K d)) hxy
  have : Finite (IdealDivisor a) := idealDivisor_finite a
  have (d : IdealDivisor a) : FiniteDimensional F (K d) :=
    (rayClassField_spec F Ω (idealDiv a d.val d.property) S).1
  have (d : IdealDivisor a) : IsNoetherian (𝓞 F) (integralClosure (𝓞 F) (K d)) :=
    IsIntegralClosure.isNoetherian (𝓞 F) F (K d) _
  have := isNoetherian_of_injective g.toLinearMap hg
  exact Module.IsNoetherian.finite (𝓞 F) R

/-- The completed conormal module is finite over the completed local ring. -/
private theorem coB_cotangentFinite {F : Type u} [Field F] [NumberField F] (Ω : Type u) [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    Module.Finite (v.adicCompletionIntegers F) (CompletedRayClassAlgebra F Ω S v n) ∧
    Module.Finite (v.adicCompletionIntegers F)
      (completedAugmentationIdeal F Ω S v n).Cotangent := by
  have := coB_moduleFinite Ω S (towerModulus v n)
  have h1 : Module.Finite (v.adicCompletionIntegers F) (CompletedRayClassAlgebra F Ω S v n) :=
    inferInstanceAs (Module.Finite (v.adicCompletionIntegers F)
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v n) S))
  have h2 : IsNoetherian (v.adicCompletionIntegers F) (CompletedRayClassAlgebra F Ω S v n) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  refine ⟨h1, ?_⟩
  have h3 : IsNoetherianRing (CompletedRayClassAlgebra F Ω S v n) :=
    isNoetherian_of_tower (v.adicCompletionIntegers F) h2
  have h4 : Module.Finite (CompletedRayClassAlgebra F Ω S v n)
      (completedAugmentationIdeal F Ω S v n).Cotangent := inferInstance
  exact Module.Finite.trans (CompletedRayClassAlgebra F Ω S v n) _

/-- The arithmetic behind the linear bound. -/
private theorem coB_arith (c n h d : ℕ) (hh : 1 ≤ h)
    (hle : ∑ i ∈ Finset.range n, (i - (2 * c + 1)) ≤ n * (h * d)) :
    (n : ℚ) / (2 * (h : ℚ)) - (2 * c + 2 : ℚ) ≤ (d : ℚ) := by
  have hsum : ∀ m : ℕ, (m : ℚ) * (m - 1) / 2 - (2 * c + 1) * m ≤
      ((∑ i ∈ Finset.range m, (i - (2 * c + 1)) : ℕ) : ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have : (m : ℚ) - (2 * c + 1) ≤ ((m - (2 * c + 1) : ℕ) : ℚ) := by
        rcases le_total (2 * c + 1) m with h | h
        · rw [Nat.cast_sub h]; push_cast; linarith
        · have h' : (m : ℚ) ≤ 2 * c + 1 := by exact_mod_cast h
          have : (0 : ℚ) ≤ ((m - (2 * c + 1) : ℕ) : ℚ) := Nat.cast_nonneg _
          linarith
      have hs : ((m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) - 1) / 2 - (2 * c + 1) * ((m + 1 : ℕ) : ℚ) =
          ((m : ℚ) * (m - 1) / 2 - (2 * c + 1) * m) + ((m : ℚ) - (2 * c + 1)) := by
        push_cast; ring
      rw [hs, Nat.cast_add]
      exact add_le_add ih this
  have hhq : (1 : ℚ) ≤ h := by exact_mod_cast hh
  have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_div]
    linarith
  · have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have h1 : ((∑ i ∈ Finset.range n, (i - (2 * c + 1)) : ℕ) : ℚ) ≤ n * (h * d) := by
      exact_mod_cast hle
    have h2 := (hsum n).trans h1
    have h3 : ((n : ℚ) - 1) / 2 - (2 * c + 1) ≤ h * d := by
      refine le_of_mul_le_mul_left (a := (n : ℚ)) ?_ (by linarith)
      calc (n : ℚ) * (((n : ℚ) - 1) / 2 - (2 * c + 1)) =
          (n : ℚ) * (n - 1) / 2 - (2 * c + 1) * n := by ring
        _ ≤ _ := h2
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    have h4 : (2 * (c : ℚ) + 2) ≤ (2 * c + 2) * h := by
      refine le_mul_of_one_le_right (by linarith) hhq
    calc (n : ℚ) ≤ 2 * (h * d) + 2 * (2 * c + 2) := by linarith
      _ ≤ 2 * (h * d) + 2 * ((2 * c + 2) * h) := by linarith
      _ = (d + (2 * c + 2)) * (2 * h) := by ring

/-- Transport of the residue-fibre dimension of a conormal module along a ring automorphism. -/
private theorem coB_finrank_transport {A R K₁ K₂ M : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [Field K₁] [Field K₂] [Algebra R K₁] [Algebra R K₂] [AddCommGroup M] [Module R M]
    (θ : R ≃+* R) (i : K₂ ≃+* K₁) (τ : M ≃+ M)
    (hi : ∀ r, i (algebraMap R K₂ r) = algebraMap R K₁ (θ r))
    (hτ : ∀ (r : R) (m : M), τ (r • m) = θ r • τ m) :
    Module.finrank K₂ (K₂ ⊗[R] M) = Module.finrank K₁ (K₁ ⊗[R] M) := by
  have hi' (r : R) : i.symm (algebraMap R K₁ r) = algebraMap R K₂ (θ.symm r) := by
    rw [RingEquiv.symm_apply_eq, hi, RingEquiv.apply_symm_apply]
  have hτ' (r : R) (m : M) : τ.symm (r • m) = θ.symm r • τ.symm m := by
    rw [AddEquiv.symm_apply_eq, hτ, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let f : K₂ ⊗[R] M →+ K₁ ⊗[R] M := TensorProduct.liftAddHom
    { toFun := fun k ↦ ((TensorProduct.mk R K₁ M (i k)).toAddMonoidHom).comp τ.toAddMonoidHom
      map_zero' := by ext m; simp
      map_add' := fun a b ↦ by ext m; simp }
    (fun r k m ↦ by
      change i (r • k) ⊗ₜ[R] τ m = i k ⊗ₜ[R] τ (r • m)
      rw [hτ, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        Algebra.smul_def, map_mul, hi])
  let g : K₁ ⊗[R] M →+ K₂ ⊗[R] M := TensorProduct.liftAddHom
    { toFun := fun k ↦
        ((TensorProduct.mk R K₂ M (i.symm k)).toAddMonoidHom).comp τ.symm.toAddMonoidHom
      map_zero' := by ext m; simp
      map_add' := fun a b ↦ by ext m; simp }
    (fun r k m ↦ by
      change i.symm (r • k) ⊗ₜ[R] τ.symm m = i.symm k ⊗ₜ[R] τ.symm (r • m)
      rw [hτ', TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        Algebra.smul_def, map_mul, hi'])
  have hf (k : K₂) (m : M) : f (k ⊗ₜ m) = i k ⊗ₜ τ m := rfl
  have hg (k : K₁) (m : M) : g (k ⊗ₜ m) = i.symm k ⊗ₜ τ.symm m := rfl
  let e : K₂ ⊗[R] M ≃+ K₁ ⊗[R] M :=
    { f with
      invFun := g
      left_inv := fun x ↦ by
        change g (f x) = x
        induction x with
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul k m => rw [hf, hg, RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      right_inv := fun x ↦ by
        change f (g x) = x
        induction x with
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul k m => rw [hg, hf, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }
  have h1 := lift_rank_eq_of_equiv_equiv i e i.bijective (fun r x ↦ by
    change f (r • x) = i r • f x
    induction x with
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | tmul k m =>
      rw [TensorProduct.smul_tmul', hf, hf, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        map_mul])
  have h2 := congrArg Cardinal.toNat h1
  rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at h2

/-- A ring automorphism preserving an ideal acts on its conormal module. -/
private theorem coB_cotangent_equiv {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (I : Ideal R) (θ : R ≃ₐ[A] R) (hθ : ∀ x, x ∈ I ↔ θ x ∈ I) :
    ∃ τ : I.Cotangent ≃+ I.Cotangent, ∀ (r : R) (m : I.Cotangent), τ (r • m) = θ r • τ m := by
  have h1 : I ≤ I.comap θ.toAlgHom := fun x hx ↦ (hθ x).mp hx
  have h2 : I ≤ I.comap θ.symm.toAlgHom := fun x hx ↦ (hθ _).mpr (by
    change θ (θ.symm x) ∈ I
    rwa [AlgEquiv.apply_symm_apply])
  let f := Ideal.mapCotangent I I θ.toAlgHom h1
  let g := Ideal.mapCotangent I I θ.symm.toAlgHom h2
  refine ⟨{ f.toAddMonoidHom with
      invFun := g
      left_inv := fun x ↦ ?_
      right_inv := fun x ↦ ?_ }, fun r m ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    change g (f _) = _
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
    exact congrArg _ (Subtype.ext (θ.symm_apply_apply x.val))
  · obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    change f (g _) = _
    rw [Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent]
    exact congrArg _ (Subtype.ext (θ.apply_symm_apply x.val))
  · obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ m
    change f (r • I.toCotangent x) = θ r • f (I.toCotangent x)
    rw [← map_smul, Ideal.mapCotangent_toCotangent, Ideal.mapCotangent_toCotangent, ← map_smul]
    exact congrArg _ (Subtype.ext (map_mul θ r x.val))

/-- Splitting the special fibre over a product of copies of a local ring. -/
private theorem coB_split {D B M ι : Type*} [CommRing D] [IsLocalRing D] [CommRing B]
    [Algebra D B] [AddCommGroup M] [Module D M] [Module B M] [IsScalarTower D B M]
    [Module.Finite D M] [Fintype ι]
    (π : B →ₐ[D] (ι → D)) (hπ : Function.Surjective π) (hker : ∀ b, π b = 0 → ∀ m : M, b • m = 0)
    (K : ι → Type*) [∀ i, Field (K i)] [∀ i, Algebra B (K i)]
    (hsurj : ∀ i, Function.Surjective (algebraMap B (K i)))
    (hzero : ∀ i b, algebraMap B (K i) b = 0 ↔ π b i ∈ IsLocalRing.maximalIdeal D) :
    Module.finrank (IsLocalRing.ResidueField D) (IsLocalRing.ResidueField D ⊗[D] M) =
      ∑ i, Module.finrank (K i) (K i ⊗[B] M) := by
  classical
  have hfB : Module.Finite B M := Module.Finite.of_restrictScalars_finite D B M
  let 𝔫 (i : ι) : Ideal B := RingHom.ker (algebraMap B (K i))
  have hcop : Pairwise (Function.onFun IsCoprime 𝔫) := by
    intro i j hij
    obtain ⟨b, hb⟩ := hπ (Pi.single i 1)
    refine Ideal.isCoprime_iff_exists.mpr ⟨1 - b, ?_, b, ?_, by ring⟩
    · rw [RingHom.mem_ker, hzero, map_sub, map_one, hb, Pi.sub_apply, Pi.single_eq_same,
        Pi.one_apply, sub_self]
      exact zero_mem _
    · rw [RingHom.mem_ker, hzero, hb, Pi.single_eq_of_ne hij.symm]
      exact zero_mem _
  let φ := LinearMap.pi fun i ↦ TensorProduct.mk B (B ⧸ 𝔫 i) M 1
  have hφs : Function.Surjective φ := Ideal.pi_tensorProductMk_quotient_surjective M 𝔫 hcop
  have hφk : LinearMap.ker φ = (⨅ i, 𝔫 i) • (⊤ : Submodule B M) :=
    Ideal.ker_tensorProductMk_quotient M 𝔫 hcop
  let φD := φ.restrictScalars D
  have hkD : LinearMap.ker φD = IsLocalRing.maximalIdeal D • (⊤ : Submodule D M) := by
    have hk' : ∀ m, m ∈ LinearMap.ker φD ↔ m ∈ (⨅ i, 𝔫 i) • (⊤ : Submodule B M) := by
      intro m; rw [← hφk]; rfl
    apply le_antisymm
    · intro m hm
      refine Submodule.smul_induction_on ((hk' m).mp hm) (fun b hb m _ ↦ ?_)
        (fun x y hx hy ↦ add_mem hx hy)
      choose c hc using fun i : ι ↦ hπ (Pi.single i 1)
      have h0 : π (b - ∑ i, (π b i) • c i) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        simp only [map_smul, hc]
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · intro i _ hij
          rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 := hker _ h0 m
      rw [sub_smul, sub_eq_zero] at h1
      rw [h1, Finset.sum_smul]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [smul_assoc]
      refine Submodule.smul_mem_smul ?_ trivial
      exact (hzero i b).mp ((Ideal.mem_iInf.mp hb) i)
    · refine Submodule.smul_le.mpr fun d hd m _ ↦ ?_
      rw [hk', ← algebraMap_smul B d m]
      refine Submodule.smul_mem_smul (Ideal.mem_iInf.mpr fun i ↦ ?_) trivial
      rw [RingHom.mem_ker, hzero, AlgHom.commutes]
      exact hd
  let eq := (Submodule.quotEquivOfEq _ _ hkD).symm.trans (φD.quotKerEquivOfSurjective hφs)
  let ek : IsLocalRing.ResidueField D ⊗[D] M ≃ₗ[D]
      M ⧸ (IsLocalRing.maximalIdeal D • (⊤ : Submodule D M)) :=
    TensorProduct.quotTensorEquivQuotSMul M (IsLocalRing.maximalIdeal D)
  have hlen := (ek.trans eq).length_eq
  rw [Module.length_eq_of_surjective (R := IsLocalRing.ResidueField D)
    IsLocalRing.residue_surjective, Module.length_eq_finrank, Module.length_pi_of_fintype] at hlen
  have hterm (i : ι) : Module.length D ((B ⧸ 𝔫 i) ⊗[B] M) =
      (Module.finrank (K i) (K i ⊗[B] M) : ℕ∞) := by
    let : Algebra D (K i) := ((algebraMap B (K i)).comp (algebraMap D B)).toAlgebra
    have : IsScalarTower D B (K i) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hDs : Function.Surjective (algebraMap D (K i)) := by
      intro x
      obtain ⟨b, rfl⟩ := hsurj i x
      refine ⟨π b i, ?_⟩
      change algebraMap B (K i) (algebraMap D B (π b i)) = _
      rw [← sub_eq_zero, ← map_sub, hzero, map_sub, AlgHom.commutes, Pi.sub_apply]
      change π b i - π b i ∈ _
      rw [sub_self]
      exact zero_mem _
    let e₁ : (B ⧸ 𝔫 i) ≃ₐ[B] K i :=
      Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B (K i)) (hsurj i)
    let e₂ : (B ⧸ 𝔫 i) ⊗[B] M ≃ₗ[B] K i ⊗[B] M :=
      TensorProduct.congr e₁.toLinearEquiv (LinearEquiv.refl B M)
    rw [(e₂.restrictScalars D).length_eq, Module.length_eq_of_surjective (R := K i) hDs,
      Module.length_eq_finrank]
  simp only [hterm] at hlen
  exact_mod_cast hlen

section TransitivityHelpers

variable {F : Type u} [Field F] [NumberField F] (Ω : Type u) [Field Ω] [Algebra F Ω]
  [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})

/-- The Frobenius lifts on the order, as functions on the Deligne–Ribet monoid. -/
private theorem coB_psi_apply (I : (Ideal (𝓞 F))⁰) (a : (Ideal (𝓞 F))⁰)
    (y : IntegralRayClassAlgebra F Ω I S) (x : DeligneRibet I S) :
    ((integralRayClassLambda F Ω I S).psi a y).toGeneric.toFun x =
      y.toGeneric.toFun (DeligneRibet.mk I S a * x) := by
  have h : ((integralRayClassLambda F Ω I S).psi a y).toGeneric =
      genericRayClassPsi F Ω I S a y.toGeneric :=
    (integralRayClassOrder_spec F Ω I S).1.2.choose_spec a y
  rw [h]
  rfl

private theorem coB_ext {I : (Ideal (𝓞 F))⁰} {x y : IntegralRayClassAlgebra F Ω I S}
    (h : ∀ s, x.toGeneric.toFun s = y.toGeneric.toFun s) : x = y :=
  Subtype.ext (Subtype.ext (funext h))

/-- A class prime to the modulus acts by an automorphism. -/
private theorem coB_psi_equiv (I : (Ideal (𝓞 F))⁰) (J : (Ideal (𝓞 F))⁰)
    (hJ : IsUnit (DeligneRibet.mk I S J)) :
    ∃ θ : IntegralRayClassAlgebra F Ω I S ≃ₐ[𝓞 F] IntegralRayClassAlgebra F Ω I S,
      ∀ x, θ x = (integralRayClassLambda F Ω I S).psi J x := by
  obtain ⟨u, hu⟩ := hJ
  obtain ⟨b, hb⟩ := DeligneRibet.mk_surjective I S (↑(u⁻¹) : DeligneRibet I S)
  refine ⟨AlgEquiv.ofAlgHom ((integralRayClassLambda F Ω I S).psi J)
    ((integralRayClassLambda F Ω I S).psi b) ?_ ?_, fun _ ↦ rfl⟩
  · refine AlgHom.ext fun x ↦ coB_ext Ω S fun s ↦ ?_
    rw [AlgHom.comp_apply, coB_psi_apply, coB_psi_apply, hb, ← hu, Units.inv_mul_cancel_left]
    rfl
  · refine AlgHom.ext fun x ↦ coB_ext Ω S fun s ↦ ?_
    rw [AlgHom.comp_apply, coB_psi_apply, coB_psi_apply, hb, ← hu, Units.mul_inv_cancel_left]
    rfl

/-- An ideal prime to the modulus has invertible class. -/
private theorem coB_isUnit_mk (I J : (Ideal (𝓞 F))⁰) (hJ : IsCoprime J.val I.val) :
    IsUnit (DeligneRibet.mk I S J) := by
  obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits F I S
  exact ⟨_, he J hJ⟩

/-- An element of `a` outside `a v`, positive at every real place. -/
private theorem coB_exists_positive (v : HeightOneSpectrum (𝓞 F)) (a : (Ideal (𝓞 F))⁰) :
    ∃ x : 𝓞 F, x ∈ a.val ∧ x ∉ a.val * v.asIdeal ∧
      ∀ τ : {τ : InfinitePlace F // τ.IsReal},
        0 < InfinitePlace.embedding_of_isReal τ.property (x : F) := by
  classical
  have ha0 : a.val ≠ 0 := nonZeroDivisors.ne_zero a.property
  obtain ⟨π, hπa, hπv⟩ : ∃ π ∈ a.val, π ∉ a.val * v.asIdeal := by
    by_contra! h
    have h1 : a.val * 1 = a.val * v.asIdeal := by
      rw [mul_one]
      exact le_antisymm h Ideal.mul_le_left
    exact v.isPrime.ne_top ((mul_left_cancel₀ ha0 h1).symm.trans Ideal.one_eq_top)
  obtain ⟨N, hN, hNmem⟩ : ∃ N : ℕ, 0 < N ∧ (N : 𝓞 F) ∈ a.val * v.asIdeal :=
    ⟨_, Ideal.absNorm_pos_of_nonZeroDivisors (a * primeIdeal v),
      Ideal.absNorm_mem (a * primeIdeal v).val⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ τ : {τ : InfinitePlace F // τ.IsReal},
      |InfinitePlace.embedding_of_isReal τ.property (π : F)| < t := by
    refine ⟨∑ τ : {τ : InfinitePlace F // τ.IsReal},
      ⌈|InfinitePlace.embedding_of_isReal τ.property (π : F)|⌉₊ + 1, fun τ ↦ ?_⟩
    refine (Nat.le_ceil _).trans_lt ?_
    have := Finset.single_le_sum (f := fun τ : {τ : InfinitePlace F // τ.IsReal} ↦
      ⌈|InfinitePlace.embedding_of_isReal τ.property (π : F)|⌉₊) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ τ)
    exact_mod_cast Nat.lt_succ_of_le this
  refine ⟨π + t * N, add_mem hπa (Ideal.mul_mem_left _ _ (Ideal.mul_le_left hNmem)), fun h ↦ hπv ?_,
    fun τ ↦ ?_⟩
  · have := sub_mem h (Ideal.mul_mem_left _ (t : 𝓞 F) hNmem)
    rwa [add_sub_cancel_right] at this
  · have h1 : ((π + t * N : 𝓞 F) : F) = (π : F) + t * N :=
      (map_add (algebraMap (𝓞 F) F) _ _).trans (by rw [map_mul, map_natCast, map_natCast])
    have h3 : (t : ℝ) ≤ t * N := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hN)
    have h4 := neg_abs_le (InfinitePlace.embedding_of_isReal τ.property (π : F))
    have h5 := ht τ
    rw [h1, map_add, map_mul, map_natCast, map_natCast]
    linarith

/-- A principal ideal with a positive generator has trivial class at finite modulus one. -/
private theorem coB_mk_eq_one (b : (Ideal (𝓞 F))⁰) (x : 𝓞 F) (hx0 : x ≠ 0)
    (hb : Ideal.span {x} = b.val)
    (hx : ∀ τ : {τ : InfinitePlace F // τ.IsReal},
      0 < InfinitePlace.embedding_of_isReal τ.property (x : F)) :
    DeligneRibet.mk 1 S b = 1 := by
  rw [← map_one (DeligneRibet.mk 1 S), DeligneRibet.mk_eq_mk_iff]
  have htop : (1 : (Ideal (𝓞 F))⁰).val = ⊤ := Ideal.one_eq_top
  have hxF : (x : F) ≠ 0 := fun h ↦ hx0 (RingOfIntegers.coe_eq_zero_iff.mp h)
  have hray : IsRayPrincipal 1 S (FractionalIdeal.mk0 F b / FractionalIdeal.mk0 F 1) := by
    refine ⟨Units.mk0 (x : F) hxF, ?_, fun τ _ ↦ hx τ, x, 1, one_ne_zero, ?_, ?_, ?_⟩
    · rw [map_one, div_one, toPrincipalIdeal_eq_iff, Units.val_mk0, FractionalIdeal.coe_mk0,
        ← FractionalIdeal.coeIdeal_span_singleton, hb]
    · rw [map_one]; exact isUnit_one
    · rw [Units.val_mk0]; exact (mul_one _).symm
    · rw [htop]; exact Submodule.mem_top
  exact ⟨1, 1, b, 1, by rw [htop, sup_top_eq], by rw [htop, sup_top_eq],
    (one_mul _).symm, (one_mul _).symm, (one_mul _).symm, hray⟩

/-- Every class at finite modulus one is inverse to the class of an ideal prime to `v`. -/
private theorem coB_exists_coprime (v : HeightOneSpectrum (𝓞 F)) (a : (Ideal (𝓞 F))⁰) :
    ∃ J : (Ideal (𝓞 F))⁰, IsCoprime J.val v.asIdeal ∧ DeligneRibet.mk 1 S (a * J) = 1 := by
  obtain ⟨x, hxa, hxv, hpos⟩ := coB_exists_positive v a
  have hx0 : x ≠ 0 := fun h ↦ hxv (h ▸ zero_mem _)
  obtain ⟨c, hc⟩ := Ideal.dvd_span_singleton.mpr hxa
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hc
    exact hx0 hc
  have hcv : ¬ c ≤ v.asIdeal := fun h ↦ hxv (Ideal.mul_mono_right h
    (hc ▸ Ideal.mem_span_singleton_self x))
  refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_, coB_mk_eq_one S _ x hx0 hc hpos⟩
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  exact hcv (le_sup_left.trans (v.isMaximal.eq_of_le h le_sup_right).ge)

/-- The classes prime to `v` act transitively on the primes above `v` at finite modulus one. -/
private theorem coB_transitive (v : HeightOneSpectrum (𝓞 F))
    (q₁ q₂ : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q₁.IsMaximal] [q₂.IsMaximal]
    (hq₁ : q₁.LiesOver v.asIdeal) (hq₂ : q₂.LiesOver v.asIdeal) :
    ∃ J : (Ideal (𝓞 F))⁰, IsCoprime J.val v.asIdeal ∧
      ∀ x, x ∈ q₂ ↔ (integralRayClassLambda F Ω 1 S).psi J x ∈ q₁ := by
  let R := IntegralRayClassAlgebra F Ω 1 S
  let G := (DeligneRibet 1 S)ˣ
  let L := integralRayClassLambda F Ω 1 S
  have hrep (g : G) : ∃ a, DeligneRibet.mk 1 S a = (g : DeligneRibet 1 S) :=
    DeligneRibet.mk_surjective 1 S _
  choose r hr using hrep
  have happ (g : G) (x : R) (s : DeligneRibet 1 S) :
      (L.psi (r g) x).toGeneric.toFun s = x.toGeneric.toFun (g * s) := by
    rw [coB_psi_apply, hr]
  let _ : MulSemiringAction G R :=
    { smul := fun g x ↦ L.psi (r g) x
      one_smul := fun x ↦ coB_ext Ω S fun s ↦ (happ 1 x s).trans (by rw [Units.val_one, one_mul])
      mul_smul := fun g h x ↦ coB_ext Ω S fun s ↦ by
        refine (happ (g * h) x s).trans (((happ g (L.psi (r h) x) s).trans (happ h x _)).trans
          ?_).symm
        rw [Units.val_mul, mul_assoc, mul_left_comm]
      smul_zero := fun g ↦ map_zero (L.psi (r g))
      smul_add := fun g ↦ map_add (L.psi (r g))
      smul_one := fun g ↦ map_one (L.psi (r g))
      smul_mul := fun g ↦ map_mul (L.psi (r g)) }
  have hsmul (g : G) (x : R) : g • x = L.psi (r g) x := rfl
  have : SMulCommClass G (𝓞 F) R := ⟨fun g c x ↦ map_smul (L.psi (r g)) c x⟩
  have hfin : Finite G := by
    obtain ⟨e, -⟩ := exists_rayClassGroupEquivDeligneRibetUnits F 1 S
    have hfd : FiniteDimensional F (rayClassField F Ω 1 S) := (rayClassField_spec F Ω 1 S).1
    have : Finite (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S) := Nat.finite_of_card_ne_zero (by
      rw [← rayClassField_finrank_eq_card F Ω 1 S]
      exact Module.finrank_pos.ne')
    exact Finite.of_equiv _ e.toEquiv
  have hunit (s : DeligneRibet 1 S) : IsUnit s := by
    obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective 1 S s
    exact coB_isUnit_mk S 1 a isCoprime_one_right
  have : CharZero F := inferInstance
  have hgal : IsGalois F Ω := by
    have : Normal F Ω := IsAlgClosure.normal F Ω
    have : Algebra.IsAlgebraic F Ω := IsAlgClosure.isAlgebraic
    exact ⟨⟩
  have hinv : Algebra.IsInvariant (𝓞 F) R G := ⟨fun x hx ↦ by
    have hconst (s : DeligneRibet 1 S) : x.toGeneric.toFun s = x.toGeneric.toFun 1 := by
      obtain ⟨g, rfl⟩ := hunit s
      have h := congrArg (fun y : R ↦ y.toGeneric.toFun 1) (hx g)
      refine Eq.trans ?_ h
      rw [hsmul, happ, mul_one]
    have hfix (σ : Gal(Ω/F)) : σ (x.toGeneric.toFun 1) = x.toGeneric.toFun 1 := by
      exact (x.toGeneric.property σ 1).symm.trans
        (hconst ((deligneRibetGaloisHom F Ω 1 S σ : DeligneRibet 1 S) * 1))
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    have hxy : x.toGeneric = algebraMap F (GenericRayClassAlgebra F Ω 1 S) y :=
      Subtype.ext (funext fun s ↦ (hconst s).trans hy.symm)
    have hint : IsIntegral (𝓞 F) y := by
      have h1 := (integralRayClassOrder_spec F Ω 1 S).1.1 x.toGeneric x.property
      rw [hxy] at h1
      have : Nontrivial (GenericRayClassAlgebra F Ω 1 S) :=
        ⟨0, 1, fun h ↦ zero_ne_one (α := Ω)
          (congrArg (fun f : GenericRayClassAlgebra F Ω 1 S ↦ f.toFun 1) h)⟩
      exact (isIntegral_algHom_iff
        (IsScalarTower.toAlgHom (𝓞 F) F (GenericRayClassAlgebra F Ω 1 S))
        (algebraMap F (GenericRayClassAlgebra F Ω 1 S)).injective).mp h1
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨a, Subtype.ext ?_⟩
    refine Eq.trans ?_ hxy.symm
    rw [← ha]
    rfl⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) R G q₁ q₂
    (hq₁.over.symm.trans hq₂.over)
  obtain ⟨J, hJv, hJ⟩ := coB_exists_coprime S v (r g)
  refine ⟨J, hJv, fun x ↦ ?_⟩
  have hJx : L.psi J x = g⁻¹ • x := coB_ext Ω S fun s ↦ by
    rw [coB_psi_apply, hsmul, happ]
    rw [map_mul, hr] at hJ
    rw [← Units.inv_eq_of_mul_eq_one_right hJ]
  rw [hJx, hg]
  exact Ideal.mem_pointwise_smul_iff_inv_smul_mem

end TransitivityHelpers

end ConormalFibreSumHelpers

section CompletedResidueHelpers

/-- An `A`-algebra map out of the completed local ring into a quotient by an ideal over `v` is
determined by its values on `A`. -/
private theorem coA_algHom_unique {F : Type u} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {k : Type*} [CommRing k] [Algebra (𝓞 F) k]
    (hk : ∀ a ∈ v.asIdeal, algebraMap (𝓞 F) k a = 0)
    (φ ψ : v.adicCompletionIntegers F →ₐ[𝓞 F] k) : φ = ψ := by
  have hker (χ : v.adicCompletionIntegers F →ₐ[𝓞 F] k) (y : v.adicCompletionIntegers F)
      (hy : y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) : χ y = 0 := by
    rw [← v.map_asIdeal_adicCompletionIntegers (K := F)] at hy
    have hle : v.asIdeal.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) ≤
        RingHom.ker χ.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact (χ.commutes a).trans (hk a ha)
    exact hle hy
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨a, ha⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F) x 1
  rw [pow_one] at ha
  have h1 := hker φ _ ha
  have h2 := hker ψ _ ha
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h1 h2
  exact h1.symm.trans h2

/-- Reduction of the completed local ring to a ring in which `v` dies. -/
private theorem coA_algHom_exists {F : Type u} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {k : Type*} [CommRing k] [Algebra (𝓞 F) k]
    (hk : ∀ a ∈ v.asIdeal, algebraMap (𝓞 F) k a = 0) :
    Nonempty (v.adicCompletionIntegers F →ₐ[𝓞 F] k) := by
  let e := v.residueFieldEquivAdicCompletionIntegers (K := F)
  let f : (𝓞 F ⧸ v.asIdeal) →+* k := Ideal.Quotient.lift v.asIdeal (algebraMap (𝓞 F) k) hk
  let g : v.adicCompletionIntegers F →+* k := (f.comp e.symm.toRingHom).comp
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)))
  refine ⟨{ g with commutes' := fun a ↦ ?_ }⟩
  have h : e.symm (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
      (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a)) =
      Ideal.Quotient.mk v.asIdeal a := by
    rw [RingEquiv.symm_apply_eq]
    exact (v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := F) a).symm
  exact (congrArg f h).trans (Ideal.Quotient.lift_mk _ _ _)

/-- A prime of `K` above a completely split `p` has residue field of `p` elements. -/
private theorem coA_split_card {K : Type u} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure K p)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    Nat.card (𝓞 K ⧸ Q) = p := by
  obtain ⟨-, -, hs⟩ := hsplit
  let M := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have : FiniteDimensional ℚ M := normalClosure.is_finiteDimensional ℚ K (AlgebraicClosure K)
  have : NumberField M := ⟨⟩
  let j : K →ₐ[ℚ] M := (Algebra.ofId K (AlgebraicClosure K)).restrictScalars ℚ |>.codRestrict
    M.toSubalgebra fun x ↦ AlgHom.fieldRange_le_normalClosure
      ((Algebra.ofId K (AlgebraicClosure K)).restrictScalars ℚ) ⟨x, rfl⟩
  let _ : Algebra K M := j.toRingHom.toAlgebra
  obtain ⟨w, hw1, hw2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) Q
  have : w.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans w Q _
  have hw := (coB_split_each hp hs w).2
  rw [Ideal.inertiaDeg_tower (R := ℤ) (q := Q)] at hw
  have hf := Nat.eq_one_of_mul_eq_one_right hw
  have := Ideal.pow_inertiaDeg (R := 𝓞 K) p Q
  rw [hf, pow_one] at this
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact this.symm

/-- Flat base change of the conormal module: extending scalars to a field through a flat algebra
commutes with passing to `I / I²`. -/
private theorem coA_finrank_cotangent {R B κ : Type*} [CommRing R] [CommRing B] [Field κ]
    [Algebra R B] [Algebra B κ] [Algebra R κ] [IsScalarTower R B κ] [Module.Flat R B]
    (I : Ideal R) (J : Ideal B) (hJ : J = I.map (algebraMap R B)) :
    Module.finrank κ (κ ⊗[R] I.Cotangent) = Module.finrank κ (κ ⊗[B] J.Cotangent) := by
  have hle : I ≤ J.comap (Algebra.ofId R B) := fun x hx ↦ by
    rw [hJ]
    exact Ideal.mem_map_of_mem _ hx
  let f : B ⊗[R] I.Cotangent →ₗ[B] J.Cotangent :=
    LinearMap.liftBaseChange B (Ideal.mapCotangent I J (Algebra.ofId R B) hle)
  have hf (b : B) (i : I) : f (b ⊗ₜ[R] I.toCotangent i) =
      b • J.toCotangent ⟨algebraMap R B i, hle i.property⟩ := rfl
  let g : B ⊗[R] I →ₗ[B] B :=
    LinearMap.liftBaseChange B ((Algebra.linearMap R B).comp I.subtype)
  have hg (b : B) (i : I) : g (b ⊗ₜ[R] i) = b * algebraMap R B i := rfl
  have hginj : Function.Injective g := by
    have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := B) I.subtype
      I.injective_subtype
    have h2 : (g : B ⊗[R] I → B) = (TensorProduct.rid R B) ∘ (I.subtype.lTensor B) := by
      funext t
      induction t with
      | add x y hx hy => rw [map_add, hx, hy]; simp
      | tmul b i =>
        rw [hg, Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          Algebra.smul_def, mul_comm, Submodule.subtype_apply]
    rw [h2]
    exact (TensorProduct.rid R B).injective.comp h1
  have hgrange : LinearMap.range g = J := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      induction t with
      | add x y hx hy => rw [map_add]; exact J.add_mem hx hy
      | tmul b i => rw [hg]; exact J.mul_mem_left _ (hle i.property)
    · rw [hJ]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨1 ⊗ₜ[R] ⟨i, hi⟩, by rw [hg, one_mul]⟩
  let e : (B ⊗[R] I) ≃ₗ[B] J := (LinearEquiv.ofInjective g hginj).trans (LinearEquiv.ofEq _ _ hgrange)
  have he (t : B ⊗[R] I) : ((e t : J) : B) = g t := rfl
  let h : J →ₗ[B] B ⊗[R] I.Cotangent := (I.toCotangent.baseChange B).comp e.symm.toLinearMap
  have hkill (x : B) (hx : x ∈ J) (t : B ⊗[R] I.Cotangent) : x • t = 0 := by
    rw [hJ] at hx
    have hann : I.map (algebraMap R B) ≤ Module.annihilator B (B ⊗[R] I.Cotangent) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      refine Module.mem_annihilator.mpr fun t ↦ ?_
      rw [algebraMap_smul]
      induction t with
      | add x y hx hy => rw [smul_add, hx, hy, add_zero]
      | tmul b c =>
        rw [← TensorProduct.tmul_smul, Ideal.Cotangent.smul_eq_zero_of_mem hi,
          TensorProduct.tmul_zero]
    exact Module.mem_annihilator.mp (hann hx) t
  let h' : J.Cotangent →ₗ[B] B ⊗[R] I.Cotangent := Ideal.Cotangent.lift h fun x y ↦ by
    have hxy : x * y = (x : B) • y := rfl
    rw [hxy, map_smul]
    exact hkill x x.property _
  have hh' (t : B ⊗[R] I) : h' (J.toCotangent (e t)) = I.toCotangent.baseChange B t := by
    rw [Ideal.Cotangent.lift_toCotangent]
    exact congrArg (I.toCotangent.baseChange B) (e.symm_apply_apply t)
  have hfe (t : B ⊗[R] I) : f (I.toCotangent.baseChange B t) = J.toCotangent (e t) := by
    induction t with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul b i =>
      rw [LinearMap.baseChange_tmul, hf, ← map_smul]
      exact congrArg J.toCotangent (Subtype.ext rfl)
  have hsurj : Function.Surjective (I.toCotangent.baseChange B) :=
    LinearMap.lTensor_surjective B I.toCotangent_surjective
  let E : (B ⊗[R] I.Cotangent) ≃ₗ[B] J.Cotangent := LinearEquiv.ofLinearMap f h'
    (LinearMap.ext fun z ↦ by
      obtain ⟨y, rfl⟩ := J.toCotangent_surjective z
      obtain ⟨t, rfl⟩ := e.surjective y
      rw [LinearMap.comp_apply, hh', hfe, LinearMap.id_apply])
    (LinearMap.ext fun z ↦ by
      obtain ⟨t, rfl⟩ := hsurj z
      rw [LinearMap.comp_apply, hfe, hh', LinearMap.id_apply])
  exact ((TensorProduct.AlgebraTensorModule.cancelBaseChange R B κ κ I.Cotangent).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl κ κ) E)).finrank_eq

/-- Completed form of `coA_finrank_cotangent` for the kernel of a surjection `α : R → R₀` after
base change along a flat algebra `A → D`. -/
private theorem coA_finrank_completed {A D R R₀ κ : Type*} [CommRing A] [CommRing D] [CommRing R]
    [CommRing R₀] [Algebra A D] [Algebra A R] [Algebra A R₀] [Module.Flat A D] [Field κ]
    (α : R →ₐ[A] R₀) (hα : Function.Surjective α) (π : R₀ →+* κ) (β : (D ⊗[A] R₀) →+* κ)
    (hβ : ∀ x, β (1 ⊗ₜ[A] x) = π x) :
    letI : Algebra R κ := (π.comp α.toRingHom).toAlgebra
    letI : Algebra (D ⊗[A] R) κ :=
      (β.comp (Algebra.TensorProduct.map (AlgHom.id A D) α).toRingHom).toAlgebra
    Module.finrank κ (κ ⊗[R] (RingHom.ker α.toRingHom).Cotangent) =
      Module.finrank κ (κ ⊗[D ⊗[A] R]
        (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A D) α).toRingHom).Cotangent) := by
  let _ : Algebra R κ := (π.comp α.toRingHom).toAlgebra
  let _ : Algebra (D ⊗[A] R) κ :=
    (β.comp (Algebra.TensorProduct.map (AlgHom.id A D) α).toRingHom).toAlgebra
  let _ : Algebra R (D ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
  have hflat : Module.Flat R (D ⊗[A] R) := by
    let E : (R ⊗[A] D) ≃ₗ[R] (D ⊗[A] R) :=
      (AlgEquiv.ofCommutes (Algebra.TensorProduct.comm A R D).toRingEquiv
        fun r ↦ Algebra.TensorProduct.comm_tmul A r (1 : D)).toLinearEquiv
    exact Module.Flat.of_linearEquiv E.symm
  have htower : IsScalarTower R (D ⊗[A] R) κ := IsScalarTower.of_algebraMap_eq fun x ↦
    ((congrArg β (Algebra.TensorProduct.map_tmul (AlgHom.id A D) α 1 x)).trans (hβ (α x))).symm
  exact coA_finrank_cotangent _ _ (Algebra.TensorProduct.lTensor_ker α hα)

end CompletedResidueHelpers

section CoprimeRetractionHelpers

section
variable {K E : Type u} [Field K] [NumberField K] [Field E] [Algebra K E] [IsAlgClosure K E]

/-- An arithmetic Frobenius in the integral closure over the base is also a Frobenius
on the absolute ring of integers. -/
private theorem coC_frobeniusOnIntegers {v : HeightOneSpectrum (𝓞 K)} {τ : Gal(E/K)}
    (hτ : IsFrobeniusAbove τ v) :
    ∃ Q : Ideal (𝓞 E), Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧
      (RingOfIntegers.mapAlgEquiv τ).toAlgHom.IsArithFrobAt Q := by
  obtain ⟨P, hP, hPv, hτP⟩ := hτ
  let j : 𝓞 E →+* integralClosure (𝓞 K) E :=
    (algebraMap (𝓞 E) E).codRestrict (integralClosure (𝓞 K) E) fun x ↦
      x.isIntegral_coe.tower_top
  have hunder : (P.comap j).under (𝓞 K) = P.under (𝓞 K) := by
    ext a
    exact Iff.rfl
  refine ⟨P.comap j, hP.comap j, ⟨hPv.over.trans hunder.symm⟩, fun x ↦ ?_⟩
  rw [hunder, Ideal.mem_comap, map_sub, map_pow]
  exact hτP (j x)

/-- The actions at two levels can simultaneously be computed using an unramified
Frobenius in the compositum of the two ray fields. -/
private theorem coC_galoisActions_eq_prime (I I' : (Ideal (𝓞 K))⁰)
    (h : I.val ∣ I'.val) (S : Set {τ : InfinitePlace K // τ.IsReal}) (σ : Gal(E/K)) :
    ∃ v : HeightOneSpectrum (𝓞 K),
      (deligneRibetGaloisHom K E I S σ : DeligneRibet I S) = DeligneRibet.mk I S (primeIdeal v) ∧
      (deligneRibetGaloisHom K E I' S σ : DeligneRibet I' S) =
        DeligneRibet.mk I' S (primeIdeal v) := by
  classical
  let L := rayClassField K E I S
  let L' := rayClassField K E I' S
  have : FiniteDimensional K L := (rayClassField_spec K E I S).1
  have : FiniteDimensional K L' := (rayClassField_spec K E I' S).1
  have : IsAbelianGalois K L := (rayClassField_spec K E I S).2.1
  have : IsAbelianGalois K L' := (rayClassField_spec K E I' S).2.1
  let M : IntermediateField K E := L ⊔ L'
  have : FiniteDimensional K M := inferInstanceAs (FiniteDimensional K (↥(L ⊔ L') : Type u))
  have : IsAbelianGalois K M := inferInstanceAs (IsAbelianGalois K (↥(L ⊔ L') : Type u))
  have : NumberField M := NumberField.of_module_finite K M
  let T := {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ I'.val}
  have hT : T.Finite := Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I')
  obtain ⟨v, hv, hvT⟩ := ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K M
    (ConjClasses.mk (AlgEquiv.restrictNormalHom M σ))).sdiff hT).nonempty
  obtain ⟨τ, hτ⟩ := exists_isFrobeniusAbove (Ω := E) v
  obtain ⟨Q, hQ, hQv, hτQ⟩ := coC_frobeniusOnIntegers hτ
  have hQ'M : (Q.under (𝓞 M)).LiesOver v.asIdeal :=
    ⟨hQv.over.trans (Ideal.under_under (A := 𝓞 K) (B := 𝓞 M) Q).symm⟩
  have hur : ∀ (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) P := fun P _ _ ↦
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv P
  have hτM : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom M τ) (Q.under (𝓞 M)) :=
    IsArithFrobAt.restrictNormal (M := M) hτQ
  have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur _ hτM
  have hclass : ConjClasses.mk (AlgEquiv.restrictNormalHom M τ) =
      ConjClasses.mk (AlgEquiv.restrictNormalHom M σ) := by
    by_contra hne
    exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem hv
  have heq : AlgEquiv.restrictNormalHom M τ = AlgEquiv.restrictNormalHom M σ := by
    obtain ⟨γ, hγ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
    rw [← hγ, mul_comm' γ, mul_inv_cancel_right]
  have hker : σ⁻¹ * τ ∈ M.fixingSubgroup :=
    M.restrictNormalHom_ker ▸ (MonoidHom.eq_iff _).mp heq
  have action (J : (Ideal (𝓞 K))⁰) (hJ : rayClassField K E J S ≤ M)
      (hvJ : ¬ v.asIdeal ∣ J.val) :
      (deligneRibetGaloisHom K E J S σ : DeligneRibet J S) =
        DeligneRibet.mk J S (primeIdeal v) := by
    have hs := (existsUnique_deligneRibetGaloisHom K E J S).exists.choose_spec
    have hfix : σ⁻¹ * τ ∈ (rayClassField K E J S).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone hJ hker
    have he : deligneRibetGaloisHom K E J S τ = deligneRibetGaloisHom K E J S σ :=
      (MonoidHom.eq_iff _).mpr (hs.1.symm ▸ hfix)
    rw [← he]
    exact hs.2 v hvJ Q hQ hQv τ hτQ
  exact ⟨v, action I le_sup_left (fun hvI ↦ hvT (hvI.trans h)), action I' le_sup_right hvT⟩
end

section
variable (F : Type u) [Field F] [NumberField F]

/-- The image of an integral lambda subring under a map commuting with the lifts
inherits the lambda structure. The Frobenius congruence maps down along the
surjection onto the image. -/
private theorem coC_isIntegralLambdaSubring_range {A B : Type u} [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [Algebra (𝓞 F) A] [Algebra (𝓞 F) B]
    [IsScalarTower (𝓞 F) F A] [IsScalarTower (𝓞 F) F B]
    (ψA : (Ideal (𝓞 F))⁰ →* (A →ₐ[F] A)) (ψB : (Ideal (𝓞 F))⁰ →* (B →ₐ[F] B))
    (O : Subalgebra (𝓞 F) A) (hO : IsIntegralLambdaSubring F ψA O) (φ : A →ₐ[F] B)
    (hφ : ∀ a x, φ (ψA a x) = ψB a (φ x)) :
    IsIntegralLambdaSubring F ψB ((φ.restrictScalars (𝓞 F)).comp O.val).range := by
  obtain ⟨hint, L, hL⟩ := hO
  let f := (φ.restrictScalars (𝓞 F)).comp O.val
  let g := f.rangeRestrict
  have hg (a : (Ideal (𝓞 F))⁰) (x : O) :
      (g (L.psi a x) : B) = ψB a (g x : B) := (congrArg φ (hL a x)).trans (hφ a x)
  let ψ (a : (Ideal (𝓞 F))⁰) : f.range →ₐ[𝓞 F] f.range :=
    ((ψB a).restrictScalars (𝓞 F) |>.comp f.range.val).codRestrict f.range fun y ↦ by
      obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
      exact ⟨L.psi a x, hg a x⟩
  refine ⟨?_, ⟨{ toFun := ψ, map_one' := ?_, map_mul' := ?_ }, ?_⟩, fun _ _ ↦ rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact (hint x x.property).map (φ.restrictScalars (𝓞 F))
  · exact AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_one ψB) (y : B))
  · exact fun a b ↦ AlgHom.ext fun y ↦ Subtype.ext (DFunLike.congr_fun (map_mul ψB a b) (y : B))
  · intro v y
    obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective y
    have he : g (L.psi (primeIdeal v) x) = ψ (primeIdeal v) (g x) :=
      Subtype.ext (hg _ x)
    have hm := Ideal.mem_map_of_mem g.toRingHom (L.frobenius v x)
    have hcomp : g.toRingHom.comp (algebraMap (𝓞 F) O) = algebraMap (𝓞 F) f.range :=
      RingHom.ext g.commutes
    rw [Ideal.map_map] at hm
    have hm' : g.toRingHom (L.psi (primeIdeal v) x - x ^ Ideal.absNorm v.asIdeal) ∈
        v.asIdeal.map (algebraMap (𝓞 F) f.range) := hcomp ▸ hm
    show ψ (primeIdeal v) (g x) - g x ^ Ideal.absNorm v.asIdeal ∈
      v.asIdeal.map (algebraMap (𝓞 F) f.range)
    rw [← he, ← map_pow, ← map_sub]
    exact hm'

/-- The Deligne–Ribet relation passes to a divisor of the finite modulus. -/
private theorem coC_rel_of_dvd {I I' a b : (Ideal (𝓞 F))⁰}
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (hI : I.val ∣ I'.val)
    (h : DeligneRibetRel I' S a b) : DeligneRibetRel I S a b := by
  obtain ⟨D, J, a', b', hDa, hDb, hDJ, ha, hb, hp⟩ := h
  have hle : I'.val ≤ I.val := Ideal.le_of_dvd hI
  have hE0 : D.val ⊔ I.val ≠ 0 := fun h0 ↦
    nonZeroDivisors.coe_ne_zero D (le_bot_iff.mp (le_sup_left.trans h0.le))
  let E : (Ideal (𝓞 F))⁰ := ⟨D.val ⊔ I.val, mem_nonZeroDivisors_iff_ne_zero.mpr hE0⟩
  have hEa : E.val = a.val ⊔ I.val := by
    change D.val ⊔ I.val = _
    rw [hDa, sup_assoc, sup_eq_right.mpr hle]
  have hEb : E.val = b.val ⊔ I.val := by
    change D.val ⊔ I.val = _
    rw [hDb, sup_assoc, sup_eq_right.mpr hle]
  have hEI : E.val ∣ I.val := Ideal.dvd_iff_le.mpr le_sup_right
  have hED : E.val ∣ D.val := Ideal.dvd_iff_le.mpr le_sup_left
  have hEa' : E.val ∣ a.val := Ideal.dvd_iff_le.mpr (hEa ▸ le_sup_left)
  have hEb' : E.val ∣ b.val := Ideal.dvd_iff_le.mpr (hEb ▸ le_sup_left)
  let K := idealDiv I E hEI
  let D₁ := idealDiv D E hED
  have hK : E * K = I := mul_idealDiv I E hEI
  have hD₁ : E * D₁ = D := mul_idealDiv D E hED
  have hKv : E.val * K.val = I.val := congrArg Subtype.val hK
  have hDv : E.val * D₁.val = D.val := congrArg Subtype.val hD₁
  have hcop : D₁.val ⊔ K.val = ⊤ := by
    apply mul_left_cancel₀ hE0
    change E.val * (D₁.val ⊔ K.val) = E.val * ⊤
    rw [Ideal.mul_sup, hKv, hDv, Ideal.mul_top]
  have hDJK : D₁.val * J.val ≤ K.val := by
    have h1 : E.val * K.val ∣ E.val * (D₁.val * J.val) := by
      rw [← mul_assoc, hKv, hDv]
      exact hI.trans (dvd_of_eq (congrArg Subtype.val hDJ))
    exact Ideal.le_of_dvd ((mul_dvd_mul_iff_left hE0).mp h1)
  have hJK : J.val ≤ K.val := by
    calc J.val = (D₁.val ⊔ K.val) * J.val := by rw [hcop, Ideal.top_mul]
      _ = D₁.val * J.val ⊔ K.val * J.val := Ideal.sup_mul _ _ _
      _ ≤ K.val := sup_le hDJK Ideal.mul_le_left
  refine ⟨E, K, idealDiv a E hEa', idealDiv b E hEb', hEa, hEb, hK.symm,
    (mul_idealDiv a E hEa').symm, (mul_idealDiv b E hEb').symm, ?_⟩
  have hq : FractionalIdeal.mk0 F (idealDiv a E hEa') / FractionalIdeal.mk0 F (idealDiv b E hEb') =
      FractionalIdeal.mk0 F a' / FractionalIdeal.mk0 F b' := by
    rw [← mul_div_mul_left_eq_div _ _ (FractionalIdeal.mk0 F E), ← map_mul, ← map_mul,
      mul_idealDiv, mul_idealDiv, ha, hb, map_mul, map_mul, mul_div_mul_left_eq_div]
  rw [hq]
  obtain ⟨z, hz, hsign, n, d, hd, hu, hn, hnd⟩ := hp
  have hu' := hu.map (Ideal.Quotient.factor hJK)
  rw [Ideal.Quotient.factor_mk] at hu'
  exact ⟨z, hz, hsign, n, d, hd, hu', hn, hJK hnd⟩

/-- The projection of Deligne–Ribet monoids to a divisor of the finite modulus. -/
private theorem coC_exists_projection {I I' : (Ideal (𝓞 F))⁰}
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (hI : I.val ∣ I'.val) :
    ∃ π : DeligneRibet I' S → DeligneRibet I S,
      ∀ a, π (DeligneRibet.mk I' S a) = DeligneRibet.mk I S a :=
  ⟨fun x ↦ DeligneRibet.mk I S (DeligneRibet.mk_surjective I' S x).choose, fun _ ↦
    (DeligneRibet.mk_eq_mk_iff I S _ _).mpr (coC_rel_of_dvd F S hI
      ((DeligneRibet.mk_eq_mk_iff I' S _ _).mp (DeligneRibet.mk_surjective I' S _).choose_spec))⟩

private theorem coC_idealDiv_eq {I D J : (Ideal (𝓞 F))⁰} (hD : D.val ∣ I.val) (h : D * J = I) :
    idealDiv I D hD = J :=
  (existsUnique_idealDiv I D hD).unique (mul_idealDiv I D hD) h

private theorem coC_isCoprime_tower (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (b : (Ideal (𝓞 F))⁰)
    (hb : IsCoprime b.val v.asIdeal) : IsCoprime b.val (towerModulus v n).val := by
  change IsCoprime b.val (v.asIdeal ^ n)
  exact hb.pow_right

/-- The retraction of integral ray class algebras for a cofactor whose class is a unit. -/
private theorem coC_retract (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (I b : (Ideal (𝓞 F))⁰) (hb : IsCoprime b.val I.val) (h : I.val ∣ (b * I).val) :
    ∃ (u : (DeligneRibet I S)ˣ)
      (r : IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F]
        IntegralRayClassAlgebra F Ω (b * I) S),
      (u : DeligneRibet I S) = DeligneRibet.mk I S b ∧
      (∀ x a, (r x).toGeneric.toFun (DeligneRibet.mk (b * I) S a) =
        x.toGeneric.toFun ((↑(u⁻¹) : DeligneRibet I S) * DeligneRibet.mk I S a)) := by
  obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits F I S
  obtain ⟨π, hπ⟩ := coC_exists_projection F S h
  let u := e (RayClassGroup.mk I S ⟨FractionalIdeal.mk0 F b, Subgroup.subset_closure ⟨b, hb, rfl⟩⟩)
  have hu : (u : DeligneRibet I S) = DeligneRibet.mk I S b := he b hb
  let r (x : DeligneRibet (b * I) S) := (↑(u⁻¹) : DeligneRibet I S) * π x
  have hr (c : (Ideal (𝓞 F))⁰) (x : DeligneRibet (b * I) S) :
      r (DeligneRibet.mk (b * I) S c * x) = DeligneRibet.mk I S c * r x := by
    obtain ⟨d, rfl⟩ := DeligneRibet.mk_surjective (b * I) S x
    change (↑(u⁻¹) : DeligneRibet I S) * π (DeligneRibet.mk (b * I) S c * _) =
      DeligneRibet.mk I S c * ((↑(u⁻¹) : DeligneRibet I S) * π _)
    rw [← map_mul, hπ, hπ, map_mul, mul_left_comm]
  have hrGalois (σ : Gal(Ω/F)) (x : DeligneRibet (b * I) S) :
      r ((deligneRibetGaloisHom F Ω (b * I) S σ : DeligneRibet (b * I) S) * x) =
        (deligneRibetGaloisHom F Ω I S σ : DeligneRibet I S) * r x := by
    obtain ⟨v, hv, hv'⟩ := coC_galoisActions_eq_prime I (b * I) h S σ
    rw [hv, hv', hr]
  let φ : GenericRayClassAlgebra F Ω I S →ₐ[F] GenericRayClassAlgebra F Ω (b * I) S :=
    { toFun := fun f ↦ (⟨fun x ↦ f.toFun (r x), fun σ x ↦
        (congrArg f.toFun (hrGalois σ x)).trans (f.property σ (r x))⟩ :
          genericRayClassSubalgebra F Ω (b * I) S)
      map_one' := Subtype.ext (funext fun _ ↦ rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      map_zero' := Subtype.ext (funext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      commutes' := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have himage := coC_isIntegralLambdaSubring_range F (genericRayClassPsi F Ω I S)
    (genericRayClassPsi F Ω (b * I) S) _ (integralRayClassOrder_spec F Ω I S).1 φ
    (fun c f ↦ Subtype.ext (funext fun x ↦ congrArg f.toFun (hr c x).symm))
  let ρ : IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F] IntegralRayClassAlgebra F Ω (b * I) S :=
    { toFun := fun x ↦ (⟨φ x.toGeneric, (integralRayClassOrder_spec F Ω (b * I) S).2.2 _ himage
        ⟨x, rfl⟩⟩ : integralRayClassOrder F Ω (b * I) S)
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.toGeneric y.toGeneric)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.toGeneric y.toGeneric)
      commutes' := fun c ↦ Subtype.ext (φ.commutes (algebraMap (𝓞 F) F c)) }
  refine ⟨u, ρ, hu, fun x a ↦ ?_⟩
  change x.toGeneric.toFun ((↑(u⁻¹) : DeligneRibet I S) * π (DeligneRibet.mk (b * I) S a)) = _
  rw [hπ]

/-- Two elements of an integral ray class algebra agree when they agree on all ideal classes. -/
private theorem coC_ext (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) {I : (Ideal (𝓞 F))⁰}
    {x y : IntegralRayClassAlgebra F Ω I S}
    (h : ∀ a, x.toGeneric.toFun (DeligneRibet.mk I S a) =
      y.toGeneric.toFun (DeligneRibet.mk I S a)) : x = y := by
  refine Subtype.ext (Subtype.ext (funext fun s ↦ ?_))
  obtain ⟨a, rfl⟩ := DeligneRibet.mk_surjective I S s
  exact h a

private theorem coC_transition_apply (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal}) {I I' c : (Ideal (𝓞 F))⁰}
    (h : I.val ∣ I'.val) (hc : I * c = I') (x : IntegralRayClassAlgebra F Ω I' S)
    (a : (Ideal (𝓞 F))⁰) :
    (integralRayClassTransition F Ω h S x).toGeneric.toFun (DeligneRibet.mk I S a) =
      x.toGeneric.toFun (DeligneRibet.mk I' S (c * a)) := by
  change x.toGeneric.toFun (deligneRibetMulMap F h S (DeligneRibet.mk I S a)) = _
  rw [deligneRibetMulMap_mk, coC_idealDiv_eq F h hc]

end

section
variable {A B k : Type*} [CommRing A] [CommRing B] [Field k] [Algebra A k] [Algebra B k]

/-- A ring homomorphism over `k` induces a map on conormal fibres. -/
private theorem coC_cotangentMap (f : A →+* B) (hf : ∀ a, algebraMap B k (f a) = algebraMap A k a)
    (I : Ideal A) (J : Ideal B) (h : ∀ x ∈ I, f x ∈ J) :
    ∃ φ : (k ⊗[A] I.Cotangent) →ₗ[k] (k ⊗[B] J.Cotangent), ∀ (c : k) (x : I),
      φ (c ⊗ₜ[A] I.toCotangent x) = c ⊗ₜ[B] J.toCotangent ⟨f x, h x x.2⟩ := by
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower A B k := IsScalarTower.of_algebraMap_eq fun a ↦ (hf a).symm
  let g : I.Cotangent →ₗ[A] J.Cotangent := Ideal.mapCotangent I J (Algebra.ofId A B) h
  let m : k →ₗ[k] I.Cotangent →ₗ[A] k ⊗[B] J.Cotangent :=
    { toFun := fun c ↦ ((TensorProduct.mk B k J.Cotangent c).restrictScalars A).comp g
      map_add' := fun c d ↦ LinearMap.ext fun x ↦ TensorProduct.add_tmul c d (g x)
      map_smul' := fun c d ↦ LinearMap.ext fun x ↦ rfl }
  exact ⟨TensorProduct.AlgebraTensorModule.lift m, fun c x ↦ rfl⟩

/-- A retract of augmented rings has the smaller conormal fibre. -/
private theorem coC_finrank_le (r : A →+* B) (j : B →+* A)
    (hr : ∀ a, algebraMap B k (r a) = algebraMap A k a)
    (hj : ∀ b, algebraMap A k (j b) = algebraMap B k b) (hjr : ∀ a, j (r a) = a)
    (I : Ideal A) (J : Ideal B) (hrI : ∀ x ∈ I, r x ∈ J) (hjJ : ∀ x ∈ J, j x ∈ I)
    (hfin : FiniteDimensional k (k ⊗[B] J.Cotangent)) :
    Module.finrank k (k ⊗[A] I.Cotangent) ≤ Module.finrank k (k ⊗[B] J.Cotangent) := by
  obtain ⟨φ, hφ⟩ := coC_cotangentMap r hr I J hrI
  obtain ⟨ψ, hψ⟩ := coC_cotangentMap j hj J I hjJ
  refine LinearMap.finrank_le_finrank_of_injective (f := φ)
    (Function.LeftInverse.injective (g := ψ) fun t ↦ ?_)
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c x =>
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    rw [hφ, hψ]
    exact congrArg (fun z ↦ c ⊗ₜ[A] I.toCotangent z) (Subtype.ext (hjr x))

end

end CoprimeRetractionHelpers

/-! ### Section B.3.2: A lower bound for the conormal dimension and Theorem B.3.2.1 -/

section LowerBound

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.2, (B.3.2.1), p. 606. For a maximal ideal `𝔮 ∣ 𝔭` of `R(𝔯)`, there is a
unique `A`-algebra homomorphism from the completed local ring `D = Â_𝔭` to the residue field
`R(𝔯)/𝔮` (killing `𝔭 D` and matching `A → A/𝔭 ↪ R(𝔯)/𝔮`). -/
theorem existsUnique_completedLocalToResidue (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) :
    ∃! _φ : v.adicCompletionIntegers F →ₐ[𝓞 F] (IntegralRayClassAlgebra F Ω 1 S ⧸ q), True := by
  have hk : ∀ a ∈ v.asIdeal, algebraMap (𝓞 F) (IntegralRayClassAlgebra F Ω 1 S ⧸ q) a = 0 :=
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mem_of_liesOver q v.asIdeal a).mp ha)
  obtain ⟨φ⟩ := coA_algHom_exists v hk
  exact ⟨φ, trivial, fun ψ _ ↦ coA_algHom_unique v hk ψ φ⟩

/-- Paper: Complete B.3.2, (B.3.2.1), p. 606. The canonical `A`-algebra homomorphism
`B_0 = D ⊗_A R(𝔯) → R(𝔯)/𝔮` induced by `D → R(𝔯)/𝔮` and reduction modulo `𝔮`. -/
@[expose] def completedBaseToResidue (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) :
    (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω 1 S) →ₐ[𝓞 F]
      (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
  Algebra.TensorProduct.lift
    (existsUnique_completedLocalToResidue F Ω S v q hq).exists.choose
    (Ideal.Quotient.mkₐ (𝓞 F) q)
    (fun _ _ ↦ mul_comm _ _)

/-- Paper: Complete B.3.2, (B.3.2.1), p. 606. When `p` splits completely in the normal closure of
`H/ℚ` and `𝔮 ∣ 𝔭 ∣ p`, the residue field `R(𝔯)/𝔮 ≃ 𝓞_H/𝔮` is isomorphic to `𝔽_p = ZMod p`. -/
theorem residueField_iso_zmod (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) :
    have : Fact p.Prime := ⟨hp⟩
    Nonempty ((IntegralRayClassAlgebra F Ω 1 S ⧸ q) ≃+* ZMod p) := by
  intro hpf
  have hfin : FiniteDimensional F (rayClassField F Ω 1 S) := (rayClassField_spec F Ω 1 S).1
  have : NumberField (rayClassField F Ω 1 S) := NumberField.of_module_finite F _
  obtain ⟨e⟩ := integralRayClassAlgebra_unit_iso F Ω S
  let Q : Ideal (𝓞 (rayClassField F Ω 1 S)) := q.comap e.symm.toRingEquiv
  have hQ : Q.IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm.toRingEquiv
  have hQp : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    rw [hv.over, hq.over]
    ext x
    rw [Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
      Ideal.mem_comap, Ideal.mem_comap, eq_intCast, eq_intCast, map_intCast, map_intCast]
  have hsplit' : RationalPrimeSplitsCompletelyInNormalClosure (rayClassField F Ω 1 S) p := hsplit
  have hcard := coA_split_card hp hsplit' Q
  have hfinQ : Finite (𝓞 (rayClassField F Ω 1 S) ⧸ Q) :=
    Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let _ : Fintype (𝓞 (rayClassField F Ω 1 S) ⧸ Q) := Fintype.ofFinite _
  have hcard' : Fintype.card (𝓞 (rayClassField F Ω 1 S) ⧸ Q) = p := by
    rw [← Nat.card_eq_fintype_card, hcard]
  let e₁ : (𝓞 (rayClassField F Ω 1 S) ⧸ Q) ≃+* (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
    Ideal.quotientEquiv Q q e.symm.toRingEquiv
      (Ideal.map_comap_of_surjective _ e.symm.toRingEquiv.surjective q).symm
  exact ⟨e₁.symm.trans (ZMod.ringEquivOfPrime _ hp hcard').symm⟩

/-- Paper: Complete B.3.2, (B.3.2.1), p. 606. After completion at `𝔭`, the conormal dimension
`d_𝔮(𝔭^n)` at any maximal ideal `𝔮 ∣ 𝔭` of `R(𝔯)` is computed from the completed augmentation
ideal `J_n = ker(B_n → B_0)`: `d_𝔮(𝔭^n) = dim_{R(𝔯)/𝔮} ((R(𝔯)/𝔮) ⊗_{B_n} J_n/J_n²)`. -/
theorem conormalDim_eq_completed (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) (n : ℕ) :
    letI : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q) := Ideal.Quotient.field q
    letI : Algebra (CompletedRayClassAlgebra F Ω S v n) (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
      ((completedBaseToResidue F Ω S v q hq).toRingHom.comp
        (completedAugmentation F Ω S v n).toRingHom).toAlgebra
    conormalDim F Ω S q (towerModulus v n) =
      Module.finrank (IntegralRayClassAlgebra F Ω 1 S ⧸ q)
        ((IntegralRayClassAlgebra F Ω 1 S ⧸ q) ⊗[CompletedRayClassAlgebra F Ω S v n]
          (completedAugmentationIdeal F Ω S v n).Cotangent) := by
  let _ : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q) := Ideal.Quotient.field q
  have hβ (x : IntegralRayClassAlgebra F Ω 1 S) :
      completedBaseToResidue F Ω S v q hq (1 ⊗ₜ[𝓞 F] x) = Ideal.Quotient.mk q x := by
    have h := Algebra.TensorProduct.lift_tmul
      (existsUnique_completedLocalToResidue F Ω S v q hq).exists.choose
      (Ideal.Quotient.mkₐ (𝓞 F) q) (fun _ _ ↦ mul_comm _ _) 1 x
    refine h.trans ?_
    rw [map_one, one_mul]
    rfl
  exact coA_finrank_completed (D := v.adicCompletionIntegers F)
    (integralRayClassAugmentation F Ω (towerModulus v n) S)
    (integralRayClassAugmentation_surjective F Ω (towerModulus v n) S) (Ideal.Quotient.mk q)
    (completedBaseToResidue F Ω S v q hq).toRingHom hβ

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, (B.3.2.3), p. 607. The valuation lower-bound
recursion `t_0 = 1/e_K`, `t_{i+1} = min(p t_i, 1 + t_i)`. Its arithmetic input `e_K` is a
positive absolute ramification index, as required in `valuationRecursion_linear_lower`. -/
@[expose] def valuationRecursion (p eK : ℕ) : ℕ → ℚ
  | 0 => (1 : ℚ) / (eK : ℚ)
  | i + 1 => min ((p : ℚ) * valuationRecursion p eK i) (1 + valuationRecursion p eK i)

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, p. 607. For `p ≥ 2` and `e_K ≥ 1`, the
recursion `t_i` is eventually increased by `1` at every step, so there exists `c : ℕ` with
`t_i ≥ i - c` for all `i`. -/
theorem valuationRecursion_linear_lower (p eK : ℕ) (hp : 2 ≤ p) (heK : 1 ≤ eK) :
    ∃ c : ℕ, ∀ i : ℕ, (i : ℚ) - (c : ℚ) ≤ valuationRecursion p eK i := by
  have heK' : (0 : ℚ) < eK := by exact_mod_cast heK
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  -- the recursion stays at least `1 / eK`, and gains at least `1 / eK` at each step
  have hstep : ∀ i, (1 : ℚ) / eK ≤ valuationRecursion p eK i ∧
      min (1 : ℚ) ((i + 1 : ℚ) / eK) ≤ valuationRecursion p eK i := by
    intro i
    induction i with
    | zero => exact ⟨le_rfl, (min_le_right _ _).trans (by simp [valuationRecursion])⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih
      have hpos : (0 : ℚ) < 1 / eK := by positivity
      have hdiv : ((i + 1 : ℕ) + 1 : ℚ) / eK = (i + 1 : ℚ) / eK + 1 / eK := by
        push_cast; ring
      refine ⟨le_min (by nlinarith) (by linarith), le_min ?_ ?_⟩
      · rcases min_cases (1 : ℚ) ((i + 1 : ℚ) / eK) with ⟨h, _⟩ | ⟨h, _⟩
        · exact (min_le_left _ _).trans (by nlinarith)
        · refine (min_le_right _ _).trans ?_
          rw [hdiv]; nlinarith
      · exact (min_le_left _ _).trans (by linarith)
  have hone : ∀ i, eK ≤ i + 1 → 1 ≤ valuationRecursion p eK i := fun i hi ↦ by
    refine le_trans (le_min le_rfl ?_) (hstep i).2
    rw [le_div_iff₀ heK', one_mul]
    exact_mod_cast hi
  refine ⟨eK, fun i ↦ ?_⟩
  induction i with
  | zero =>
    have := (hstep 0).1
    have hpos : (0 : ℚ) < 1 / eK := by positivity
    push_cast; linarith
  | succ i ih =>
    by_cases hi : eK ≤ i + 1
    · have h1 := hone i hi
      refine le_min ?_ ?_ <;> push_cast <;> nlinarith
    · have hpos : (0 : ℚ) < 1 / eK := by positivity
      have h1 := (hstep (i + 1)).1
      have : ((i + 1 : ℕ) : ℚ) ≤ eK := by exact_mod_cast (by omega : i + 1 ≤ eK)
      linarith

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, p. 607. Since `p^n(1 - e_n) ∈ J_n` acts on
`J_n` as multiplication by `p^n`, we have `p^n J_n ⊆ J_n²`. -/
theorem completedAugmentationIdeal_pow_annihil (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (hp : p.Prime) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hn : 1 ≤ n) :
    ∀ x ∈ completedAugmentationIdeal F Ω S v n,
      ((p : CompletedRayClassAlgebra F Ω S v n) ^ n) * x ∈
        completedAugmentationIdeal F Ω S v n ^ 2 := by
  intro x hx
  obtain ⟨y, hy, hyg⟩ :=
    localTuple_one_sub_last_mem_completedAugmentationIdeal F Ω S v p n hp hv hD hn
  have hxe := (mem_completedAugmentationIdeal_iff_mul_last_eq_zero F Ω S v n x).mp hx
  have hmul : (p : CompletedRayClassAlgebra F Ω S v n) ^ n * x = y * x := by
    apply completedToGeneric_injective F Ω S v n
    rw [map_mul, map_mul, hyg, map_pow, map_natCast]
    have hp' : ((p : v.adicCompletionIntegers F) ^ n) ⊗ₜ[𝓞 F]
        (1 - indexIdempotent F Ω S v n (Fin.last n)) =
        (p : v.adicCompletionIntegers F ⊗[𝓞 F]
          GenericRayClassAlgebra F Ω (towerModulus v n) S) ^ n *
        (1 - (1 : v.adicCompletionIntegers F) ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n (Fin.last n)) := by
      have h1 : (p : v.adicCompletionIntegers F ⊗[𝓞 F]
          GenericRayClassAlgebra F Ω (towerModulus v n) S) ^ n =
          ((p : v.adicCompletionIntegers F) ^ n) ⊗ₜ[𝓞 F]
            (1 : GenericRayClassAlgebra F Ω (towerModulus v n) S) := by
        have := map_pow (algebraMap (v.adicCompletionIntegers F) (v.adicCompletionIntegers F ⊗[𝓞 F]
          GenericRayClassAlgebra F Ω (towerModulus v n) S)) (p : v.adicCompletionIntegers F) n
        rw [map_natCast] at this
        exact this.symm
      rw [h1, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hxe' := (mul_comm _ _).trans hxe
    rw [hp', mul_assoc, sub_mul, one_mul, hxe', sub_zero]
  rw [hmul, pow_two]
  exact Ideal.mul_mem_mul hy hx

end LowerBound

section ConormalLengthSplit

/-- Complete splitting descends to a subextension. -/
private theorem coF_split_sub {E M : Type*} [Field E] [NumberField E] [Field M] [NumberField M]
    [Algebra E M] {p : ℕ} (hp : p.Prime)
    (h : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 M)).ncard = Module.finrank ℚ M) :
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E)).ncard = Module.finrank ℚ E := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpp : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hpI.ne_zero).mpr hpI
  have hpm : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hpp.isMaximal
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hpI.ne_zero)
  have hfin : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E)).Finite :=
    IsDedekindDomain.primesOver_finite _ _
  let _ : Fintype ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E)) := hfin.fintype
  have hs := Ideal.sum_ramification_inertia_eq_finrank (p := (Ideal.span {(p : ℤ)} : Ideal ℤ))
    (S := 𝓞 E)
  rw [RingOfIntegers.rank] at hs
  rw [← hs, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have := q.property.1
  have h2 : q.val.LiesOver (Ideal.span {(p : ℤ)}) := q.property.2
  have hqm : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val (Ideal.span {(p : ℤ)})
  obtain ⟨w, hw1, hw2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q.val
  have : w.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans w q.val _
  have hw := coB_split_each hp h w
  rw [Ideal.ramificationIdx_tower (R := ℤ) (q := q.val),
    Ideal.inertiaDeg_tower (R := ℤ) (q := q.val)] at hw
  rw [Nat.eq_one_of_mul_eq_one_right hw.1, Nat.eq_one_of_mul_eq_one_right hw.2]

/-- Complete splitting in the normal closure of an extension implies complete splitting in the
normal closure of the base field. -/
private theorem coF_split_base (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {p : ℕ} (hs : RationalPrimeSplitsCompletelyInNormalClosure L p) :
    RationalPrimeSplitsCompletelyInNormalClosure K p := by
  let C := AlgebraicClosure L
  let C' := AlgebraicClosure K
  obtain ⟨hp, hfL, hL⟩ := hs
  have halg : Algebra.IsAlgebraic ℚ C := Algebra.IsAlgebraic.trans ℚ L _
  have : IsAlgClosure ℚ C := ⟨inferInstance, inferInstance⟩
  have hnC : Normal ℚ C := IsAlgClosure.normal ℚ _
  have halg' : Algebra.IsAlgebraic ℚ C' := Algebra.IsAlgebraic.trans ℚ K _
  have : IsAlgClosure ℚ C' := ⟨inferInstance, inferInstance⟩
  have hnC' : Normal ℚ C' := IsAlgClosure.normal ℚ _
  let i : K →ₐ[ℚ] L := (algebraMap K L).toRatAlgHom
  let j : L →ₐ[ℚ] C := (algebraMap L C).toRatAlgHom
  have : Nonempty (K →ₐ[ℚ] C) := ⟨j.comp i⟩
  have : Nonempty (L →ₐ[ℚ] C) := ⟨j⟩
  have : Nonempty (K →ₐ[ℚ] C') := ⟨(algebraMap K C').toRatAlgHom⟩
  have hle : IntermediateField.normalClosure ℚ K C ≤ IntermediateField.normalClosure ℚ L C := by
    rw [normalClosure_eq_iSup_adjoin' ℚ K C, normalClosure_eq_iSup_adjoin' ℚ L C]
    refine iSup_le fun x ↦ ?_
    rw [← minpoly.algHom_eq i i.injective x]
    exact le_iSup (fun y : L ↦ IntermediateField.adjoin ℚ ((minpoly ℚ y).rootSet C)) (i x)
  let N := IntermediateField.normalClosure ℚ L C
  let E := IntermediateField.normalClosure ℚ K C'
  let E₁ := IntermediateField.normalClosure ℚ K C
  have hN : NumberField N := ⟨⟩
  have hE : NumberField E := ⟨⟩
  let e : E ≃ₐ[ℚ] E₁ := IsNormalClosure.equiv (K := K)
  let f : E →+* N := (IntermediateField.inclusion hle).toRingHom.comp e.toRingEquiv.toRingHom
  let _ : Algebra E N := f.toAlgebra
  exact ⟨hp, inferInstance, coF_split_sub (E := E) (M := N) hp hL⟩

end ConormalLengthSplit

section ConormalLengthNumerics

/-- The valuation recursion scaled by the ramification index. -/
private def coF_m (P e : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => min (P * coF_m P e i) (e + coF_m P e i)

private theorem coF_m_eq (P e : ℕ) (he : 1 ≤ e) (i : ℕ) :
    (coF_m P e i : ℚ) = e * valuationRecursion P e i := by
  have he' : (0 : ℚ) < e := by exact_mod_cast he
  induction i with
  | zero =>
    show ((1 : ℕ) : ℚ) = e * (1 / e)
    rw [Nat.cast_one, mul_one_div_cancel he'.ne']
  | succ i ih =>
    show ((min (P * coF_m P e i) (e + coF_m P e i) : ℕ) : ℚ) =
      e * min ((P : ℚ) * valuationRecursion P e i) (1 + valuationRecursion P e i)
    rw [Nat.cast_min, Nat.cast_mul, Nat.cast_add, ih, mul_min_of_nonneg _ _ he'.le]
    congr 1 <;> ring

private theorem coF_m_lower (P e : ℕ) (hP : 2 ≤ P) (he : 1 ≤ e) :
    ∃ c : ℕ, ∀ i : ℕ, e * (i - c) ≤ coF_m P e i := by
  obtain ⟨c, hc⟩ := valuationRecursion_linear_lower P e hP he
  refine ⟨c, fun i ↦ ?_⟩
  rcases le_total i c with h | h
  · rw [Nat.sub_eq_zero_of_le h, mul_zero]
    exact Nat.zero_le _
  · have h1 : ((e * (i - c) : ℕ) : ℚ) ≤ (coF_m P e i : ℚ) := by
      rw [coF_m_eq P e he, Nat.cast_mul, Nat.cast_sub h]
      exact mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg e)
    exact_mod_cast h1

end ConormalLengthNumerics

section ConormalLengthLength

/-- A module receiving a map from `D ^ n` whose kernel consists of tuples with `i`th entry
divisible by `π ^ k i` has length at least `∑ k i`. -/
private theorem coF_length {D M : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [AddCommGroup M] [Module D M] {n : ℕ} (k : Fin n → ℕ) (g : (Fin n → D) →ₗ[D] M)
    (hg : ∀ d, g d = 0 → ∀ i, d i ∈ IsLocalRing.maximalIdeal D ^ k i) :
    ((∑ i, k i : ℕ) : ℕ∞) ≤ Module.length D M := by
  let q : (Fin n → D) →ₗ[D] (∀ i, D ⧸ IsLocalRing.maximalIdeal D ^ k i) :=
    LinearMap.pi fun i ↦ (Submodule.mkQ _).comp (LinearMap.proj i)
  have hq : Function.Surjective q := fun y ↦ by
    choose d hd using fun i ↦ Submodule.mkQ_surjective _ (y i)
    exact ⟨d, funext hd⟩
  have hker : LinearMap.ker g ≤ LinearMap.ker q := fun d hd ↦
    LinearMap.mem_ker.mpr (funext fun i ↦ (Submodule.Quotient.mk_eq_zero _).mpr
      (hg d (LinearMap.mem_ker.mp hd) i))
  have h1 := Module.length_le_of_surjective ((LinearMap.ker g).liftQ q hker) (fun y ↦ by
    obtain ⟨d, hd⟩ := hq y
    exact ⟨Submodule.Quotient.mk d, hd⟩)
  have h2 := Module.length_le_of_injective ((LinearMap.ker g).liftQ g le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have h3 : Module.length D (∀ i, D ⧸ IsLocalRing.maximalIdeal D ^ k i) =
      ((∑ i, k i : ℕ) : ℕ∞) := by
    rw [Module.length_pi_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal _ _
  exact h3 ▸ h1.trans h2

end ConormalLengthLength

section ConormalLengthLocal

variable {F : Type u} [Field F] [NumberField F]

/-- Reduction of the completed local ring into `B / w ^ k` for an ideal `w` over `v`. -/
private theorem coF_exists_reduction (v : HeightOneSpectrum (𝓞 F)) {B : Type*} [CommRing B]
    [Algebra (𝓞 F) B] (w : Ideal B) (hw : v.asIdeal.map (algebraMap (𝓞 F) B) ≤ w) (k : ℕ) :
    ∃ ρ : v.adicCompletionIntegers F →ₐ[𝓞 F] B ⧸ w ^ k,
      ∀ r ≤ k, (∀ a : 𝓞 F, algebraMap (𝓞 F) B a ∈ w ^ k → a ∈ v.asIdeal ^ r) →
        ∀ d, ρ d = 0 →
          d ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ r := by
  let D := v.adicCompletionIntegers F
  let m := IsLocalRing.maximalIdeal D
  have hcomap (j : ℕ) : (m ^ j).comap (algebraMap (𝓞 F) D) = v.asIdeal ^ j :=
    v.under_maximalIdeal_pow_adicCompletionIntegers (K := F) j
  let e := RingEquiv.ofBijective _ (v.quotientMap_maximalIdeal_pow_bijective (K := F) k)
  have hvw : v.asIdeal ^ k ≤ (w ^ k).comap (algebraMap (𝓞 F) B) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hw k
  let f : 𝓞 F ⧸ v.asIdeal ^ k →+* B ⧸ w ^ k := Ideal.quotientMap _ (algebraMap (𝓞 F) B) hvw
  let g : D →+* B ⧸ w ^ k := f.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk (m ^ k)))
  have hg (a : 𝓞 F) : g (algebraMap (𝓞 F) D a) = algebraMap (𝓞 F) (B ⧸ w ^ k) a := by
    have h1 : e.symm (Ideal.Quotient.mk (m ^ k) (algebraMap (𝓞 F) D a)) =
        Ideal.Quotient.mk (v.asIdeal ^ k) a := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    show f (e.symm (Ideal.Quotient.mk (m ^ k) (algebraMap (𝓞 F) D a))) = _
    rw [h1]
    rfl
  refine ⟨{ g with commutes' := hg }, fun r hr ha d hd ↦ ?_⟩
  obtain ⟨a, had⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F) d k
  have hd0 : g d = 0 := hd
  have hga : g (algebraMap (𝓞 F) D a) = 0 := by
    have h2 : g (algebraMap (𝓞 F) D a - d) = 0 := by
      show f (e.symm (Ideal.Quotient.mk (m ^ k) _)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr had, map_zero, map_zero]
    rwa [map_sub, hd0, sub_zero] at h2
  rw [hg] at hga
  have ha' := ha a (Ideal.Quotient.eq_zero_iff_mem.mp hga)
  rw [← hcomap r] at ha'
  have := sub_mem (Ideal.mem_comap.mp ha') (Ideal.pow_le_pow_right hr had)
  rwa [sub_sub_cancel] at this

/-- Order comparison along a prime `w ∣ v` of ramification index `e`. -/
private theorem coF_ramification {L : Type u} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ e : ℕ, 1 ≤ e ∧ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≤ w.asIdeal ^ e ∧
      ∀ (a : 𝓞 F) (r k : ℕ), e * r ≤ k → algebraMap (𝓞 F) (𝓞 L) a ∈ w.asIdeal ^ k →
        a ∈ v.asIdeal ^ r := by
  let e := w.asIdeal.ramificationIdx (𝓞 F)
  have he : 0 < e := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  have hval (x : 𝓞 F) : v.intValuation x ^ e = w.intValuation (algebraMap (𝓞 F) (𝓞 L) x) :=
    HeightOneSpectrum.intValuation_liesOver v w x
  have hexp (j : ℕ) : WithZero.exp (-(j : ℤ)) ^ e = WithZero.exp (-((e * j : ℕ) : ℤ)) := by
    rw [← WithZero.exp_nsmul]
    congr 1
    push_cast
    ring
  refine ⟨e, he, Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_, fun a r k hk ha ↦ ?_⟩
  · rw [Ideal.mem_comap, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← hval]
    have h1 := (v.intValuation_le_pow_iff_mem a 1).mpr (by rwa [pow_one])
    have h2 := pow_le_pow_left₀ zero_le h1 e
    rwa [hexp, mul_one] at h2
  · rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem]
    have h1 := (w.intValuation_le_pow_iff_mem _ (e * r)).mpr (Ideal.pow_le_pow_right hk ha)
    rw [← hval, ← hexp] at h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le he.ne').mp h1

end ConormalLengthLocal

section ConormalLengthEval

variable {F : Type u} [Field F] [NumberField F]

private theorem coF_value_mem (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (f : GenericRayClassAlgebra F Ω I S) (s : DeligneRibet I S) :
    f.toFun s ∈ rayClassField F Ω I S := by
  have : IsGalois F Ω := ⟨⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (rayClassField F Ω I S),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hk := (existsUnique_deligneRibetGaloisHom F Ω I S).exists.choose_spec.1
  have h1 : deligneRibetGaloisHom F Ω I S σ = 1 := by
    rw [← MonoidHom.mem_ker]
    exact hk ▸ hσ
  have h2 : f.toFun ((deligneRibetGaloisHom F Ω I S σ : DeligneRibet I S) * s) = σ (f.toFun s) :=
    f.property σ s
  rw [h1, Units.val_one, one_mul] at h2
  exact h2.symm

/-- Evaluation of the generic ray class algebra at a point, with values in a field containing
the ray class field. -/
private def coF_evE (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    (hL : rayClassField F Ω I S ≤ L) (s : DeligneRibet I S) :
    GenericRayClassAlgebra F Ω I S →ₐ[F] L where
  toFun f := ⟨f.toFun s, hL (coF_value_mem Ω I S f s)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem coF_evE_isIntegral (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    (hL : rayClassField F Ω I S ≤ L) (s : DeligneRibet I S) (x : IntegralRayClassAlgebra F Ω I S) :
    IsIntegral ℤ (coF_evE Ω I S L hL s x.toGeneric) := by
  have h1 : IsIntegral (𝓞 F) (x.toGeneric.toFun s : Ω) :=
    ((integralRayClassOrder_spec F Ω I S).1.1 x.toGeneric x.property).map
      (L.val.comp (coF_evE Ω I S L hL s))
  have h2 : IsIntegral ℤ (x.toGeneric.toFun s : Ω) := isIntegral_trans (A := 𝓞 F) _ h1
  exact (isIntegral_algHom_iff (L.val.toRingHom.toIntAlgHom) L.val.injective).mp h2

/-- Evaluation of the integral ray class algebra at a point. -/
private def coF_evR (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    (hL : rayClassField F Ω I S ≤ L) (s : DeligneRibet I S) :
    IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F] 𝓞 L where
  toFun x := ⟨coF_evE Ω I S L hL s x.toGeneric, coF_evE_isIntegral Ω I S L hL s x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem coF_evR_coe (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    (hL : rayClassField F Ω I S ≤ L) (s : DeligneRibet I S) (x : IntegralRayClassAlgebra F Ω I S) :
    (coF_evR Ω I S L hL s x : L) = coF_evE Ω I S L hL s x.toGeneric := rfl

private theorem coF_evR_psi (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    (hL : rayClassField F Ω I S ≤ L) (s : DeligneRibet I S) (a : (Ideal (𝓞 F))⁰)
    (x : IntegralRayClassAlgebra F Ω I S) :
    coF_evR Ω I S L hL s ((integralRayClassLambda F Ω I S).psi a x) =
      coF_evR Ω I S L hL (DeligneRibet.mk I S a * s) x := by
  have h : ((integralRayClassLambda F Ω I S).psi a x).toGeneric =
      genericRayClassPsi F Ω I S a x.toGeneric :=
    (integralRayClassOrder_spec F Ω I S).1.2.choose_spec a x
  apply RingOfIntegers.ext
  rw [coF_evR_coe, coF_evR_coe, h]
  rfl

/-- Elements of the augmentation ideal vanish on classes divisible by the whole modulus. -/
private theorem coF_evR_vanish (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (L : IntermediateField F Ω)
    (hL : rayClassField F Ω I S ≤ L) (c : (Ideal (𝓞 F))⁰) (x : IntegralRayClassAlgebra F Ω I S)
    (hx : x ∈ augmentationIdeal F Ω S I) :
    coF_evR Ω I S L hL (DeligneRibet.mk I S (I * c)) x = 0 := by
  have hx' : integralRayClassAugmentation F Ω I S x = 0 := hx
  have hcof : idealDiv I 1 (unitIdeal_dvd I) = I := by
    simpa only [one_mul] using mul_idealDiv I 1 (unitIdeal_dvd I)
  have h1 : x.toGeneric.toFun (deligneRibetMulMap F (unitIdeal_dvd I) S (DeligneRibet.mk 1 S c)) =
      0 := congrArg (fun y : IntegralRayClassAlgebra F Ω 1 S ↦
        y.toGeneric.toFun (DeligneRibet.mk 1 S c)) hx'
  rw [deligneRibetMulMap_mk, hcof] at h1
  apply RingOfIntegers.ext
  apply Subtype.ext
  exact h1

/-- The correction term in Dwork's congruence, up to an element prime to `v`, is a uniformizer
times an element of the augmentation ideal. -/
private theorem coF_delta (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F))
    (π b : 𝓞 F) (hπ : π ≠ 0) (hb : ∀ a ∈ v.asIdeal, π ∣ b * a)
    (x : IntegralRayClassAlgebra F Ω I S) (hx : x ∈ augmentationIdeal F Ω S I) :
    ∃ z ∈ augmentationIdeal F Ω S I,
      algebraMap (𝓞 F) _ b * ((integralRayClassLambda F Ω I S).psi (primeIdeal v) x -
        x ^ Ideal.absNorm v.asIdeal) = algebraMap (𝓞 F) _ π * z := by
  let R := IntegralRayClassAlgebra F Ω I S
  have hx' : integralRayClassAugmentation F Ω I S x = 0 := hx
  have hP : Ideal.absNorm v.asIdeal ≠ 0 := by
    have h0 : 0 < Ideal.absNorm v.asIdeal := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    exact h0.ne'
  have hy := (integralRayClassLambda F Ω I S).frobenius v x
  have key : ∀ y ∈ v.asIdeal.map (algebraMap (𝓞 F) R), algebraMap (𝓞 F) R b * y ∈
      Ideal.span {algebraMap (𝓞 F) R π} := by
    intro y hy
    have h1 : v.asIdeal.map (algebraMap (𝓞 F) R) ≤
        Submodule.comap (LinearMap.mulLeft R (algebraMap (𝓞 F) R b))
          (Ideal.span {algebraMap (𝓞 F) R π}) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ := hb a ha
      refine Ideal.mem_span_singleton.mpr ⟨algebraMap (𝓞 F) R c, ?_⟩
      show algebraMap (𝓞 F) R b * algebraMap (𝓞 F) R a = _
      rw [← map_mul, hc, map_mul]
    exact h1 hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (key _ hy)
  refine ⟨z, ?_, hz⟩
  have h2 := congrArg (integralRayClassAugmentation F Ω I S) hz
  have h3 : integralRayClassAugmentation F Ω I S
      ((integralRayClassLambda F Ω I S).psi (primeIdeal v) x) = 0 := by
    refine (integralRayClassTransition_psi F Ω (unitIdeal_dvd I) S (primeIdeal v) x).trans ?_
    refine (congrArg _ hx').trans (map_zero _)
  rw [map_mul, map_mul, map_sub, map_pow, h3, hx', zero_pow hP, sub_zero, mul_zero,
    AlgHom.commutes] at h2
  show integralRayClassAugmentation F Ω I S z = 0
  apply Subtype.ext
  refine Subtype.ext (funext fun s ↦ ?_)
  have h4 : (0 : Ω) = algebraMap F Ω (π : F) *
      (integralRayClassAugmentation F Ω I S z).toGeneric.toFun s :=
    congrArg (fun y : IntegralRayClassAlgebra F Ω 1 S ↦ y.toGeneric.toFun s) h2
  refine (mul_eq_zero.mp h4.symm).resolve_left ?_
  exact (map_ne_zero (algebraMap F Ω)).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hπ)

end ConormalLengthEval

section ConormalLengthRecursion

variable {F : Type u} [Field F] [NumberField F]

private theorem coF_exists_uniformizer (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π b : 𝓞 F, π ≠ 0 ∧ π ∈ v.asIdeal ∧ b ∉ v.asIdeal ∧ ∀ a ∈ v.asIdeal, π ∣ b * a := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hπv : π ∈ v.asIdeal := by
    have := (v.intValuation_le_pow_iff_mem π 1).mp (by rw [hπ]; exact le_rfl)
    rwa [pow_one] at this
  have hπ2 : π ∉ v.asIdeal ^ 2 := fun h ↦ by
    have := (v.intValuation_le_pow_iff_mem π 2).mpr h
    rw [hπ, WithZero.exp_le_exp] at this
    norm_num at this
  obtain ⟨c, hc⟩ := Ideal.dvd_span_singleton.mpr hπv
  have hcv : ¬ c ≤ v.asIdeal := fun h ↦ hπ2 (by
    have h1 : π ∈ v.asIdeal * c := hc ▸ Ideal.mem_span_singleton_self π
    rw [pow_two]
    exact Ideal.mul_mono_right h h1)
  obtain ⟨b, hbc, hbv⟩ := Set.not_subset.mp hcv
  refine ⟨π, b, hπ0, hπv, hbv, fun a ha ↦ Ideal.mem_span_singleton.mp ?_⟩
  rw [hc, mul_comm b a]
  exact Ideal.mul_mem_mul ha hbc

/-- The valuation estimate (B.3.2.3) at the class of `𝔭 ^ i`, written with powers of a prime of
the stable tower field. -/
private theorem coF_recursion (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (L : IntermediateField F Ω) [NumberField L] (hL : rayClassField F Ω (towerModulus v n) S ≤ L)
    (w : HeightOneSpectrum (𝓞 L)) [hwv : w.asIdeal.LiesOver v.asIdeal] (e : ℕ) (he : 1 ≤ e)
    (hve : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≤ w.asIdeal ^ e) (i : ℕ) :
    ∀ x ∈ augmentationIdeal F Ω S (towerModulus v n),
      coF_evR Ω (towerModulus v n) S L hL (DeligneRibet.mk _ S (primeIdeal v) ^ i) x ∈
        w.asIdeal ^ coF_m (Ideal.absNorm v.asIdeal) e i := by
  let I := towerModulus v n
  let P := Ideal.absNorm v.asIdeal
  let ev := coF_evR Ω I S L hL
  let q := DeligneRibet.mk I S (primeIdeal v)
  have hP : P ≠ 0 := by
    have h0 : 0 < P := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    exact h0.ne'
  have hvw : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≤ w.asIdeal :=
    hve.trans (Ideal.pow_le_self (by omega))
  have hdown (s : DeligneRibet I S) (x : IntegralRayClassAlgebra F Ω I S)
      (h : ev (q * s) x ∈ w.asIdeal) : ev s x ∈ w.asIdeal := by
    have h1 := Ideal.mem_map_of_mem (ev s).toRingHom
      ((integralRayClassLambda F Ω I S).frobenius v x)
    have hc : (ev s).toRingHom.comp (algebraMap (𝓞 F) _) = algebraMap (𝓞 F) (𝓞 L) :=
      RingHom.ext (ev s).commutes
    rw [Ideal.map_map, hc] at h1
    have h2 : ev s ((integralRayClassLambda F Ω I S).psi (primeIdeal v) x - x ^ P) ∈ w.asIdeal :=
      hvw h1
    rw [map_sub, map_pow, coF_evR_psi] at h2
    have h3 := sub_mem h h2
    rw [sub_sub_cancel] at h3
    exact w.isPrime.mem_of_pow_mem _ h3
  have hdown' (j : ℕ) (s : DeligneRibet I S) (x : IntegralRayClassAlgebra F Ω I S)
      (h : ev (q ^ j * s) x ∈ w.asIdeal) : ev s x ∈ w.asIdeal := by
    induction j with
    | zero => rwa [pow_zero, one_mul] at h
    | succ j ih => exact ih (hdown _ x (by rwa [pow_succ', mul_assoc] at h))
  induction i with
  | zero =>
    intro x hx
    show ev (q ^ 0) x ∈ w.asIdeal ^ 1
    rw [pow_one, pow_zero]
    refine hdown' n 1 x ?_
    have h1 : q ^ n * 1 = DeligneRibet.mk I S (I * 1) := by
      rw [mul_one, mul_one, ← map_pow]
      rfl
    rw [h1]
    exact (coF_evR_vanish Ω I S L hL 1 x hx) ▸ w.asIdeal.zero_mem
  | succ i ih =>
    intro x hx
    obtain ⟨π, b, hπ0, hπv, hbv, hπb⟩ := coF_exists_uniformizer v
    obtain ⟨z, hz, hzx⟩ := coF_delta Ω I S v π b hπ0 hπb x hx
    have h1 := congrArg (ev (q ^ i)) hzx
    rw [map_mul, map_mul, map_sub, map_pow, coF_evR_psi, AlgHom.commutes, AlgHom.commutes] at h1
    have h2 : algebraMap (𝓞 F) (𝓞 L) π * ev (q ^ i) z ∈ w.asIdeal ^ (e + coF_m P e i) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (hve (Ideal.mem_map_of_mem _ hπv)) (ih z hz)
    have hbw : algebraMap (𝓞 F) (𝓞 L) b ∉ w.asIdeal := fun h ↦
      hbv ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal b).mpr h)
    have h3 : ev (q * q ^ i) x - ev (q ^ i) x ^ P ∈ w.asIdeal ^ (e + coF_m P e i) := by
      rw [← h1, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
        HeightOneSpectrum.intValuation_eq_one_iff.mpr hbw, one_mul,
        HeightOneSpectrum.intValuation_le_pow_iff_mem] at h2
      exact h2
    have h4 : ev (q ^ i) x ^ P ∈ w.asIdeal ^ (P * coF_m P e i) := by
      rw [mul_comm, pow_mul]
      exact Ideal.pow_mem_pow (ih x hx) P
    have h5 := add_mem (Ideal.pow_le_pow_right (min_le_right (P * coF_m P e i) _) h3)
      (Ideal.pow_le_pow_right (min_le_left _ (e + coF_m P e i)) h4)
    rw [sub_add_cancel, ← pow_succ'] at h5
    exact h5

end ConormalLengthRecursion

section ConormalLengthTensor

variable {F : Type u} [Field F] [NumberField F]

/-- Evaluation of the completed algebra in a quotient of `𝓞 L`. -/
private def coF_phi (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    {B Q : Type u} [CommRing B] [Algebra (𝓞 F) B] [CommRing Q] [Algebra (𝓞 F) Q]
    (ρ : v.adicCompletionIntegers F →ₐ[𝓞 F] Q) (m : B →ₐ[𝓞 F] Q)
    (φ : IntegralRayClassAlgebra F Ω (towerModulus v n) S →ₐ[𝓞 F] B) :
    CompletedRayClassAlgebra F Ω S v n →ₐ[𝓞 F] Q :=
  Algebra.TensorProduct.lift ρ (m.comp φ) (fun _ _ ↦ mul_comm _ _)

private theorem coF_map_sq {T B : Type*} [CommRing T] [CommRing B] (w : Ideal B) (j : ℕ)
    (Φ : T →+* B ⧸ w ^ (2 * j)) (J : Ideal T)
    (h : J ≤ ((w ^ j).map (Ideal.Quotient.mk (w ^ (2 * j)))).comap Φ) (x : T) (hx : x ∈ J ^ 2) :
    Φ x = 0 := by
  have h4 := Ideal.le_comap_pow Φ 2 (Ideal.pow_right_mono h 2 hx)
  rw [← Ideal.map_pow, ← pow_mul, mul_comm j 2, Ideal.map_quotient_self] at h4
  exact h4

private theorem coF_ker_map {A D R R₀ T : Type*} [CommRing A] [CommRing D] [CommRing R]
    [CommRing R₀] [CommRing T] [Algebra A D] [Algebra A R] [Algebra A R₀] (g : R →ₐ[A] R₀)
    (hg : Function.Surjective g) (Φ : D ⊗[A] R →+* T) (K : Ideal T)
    (h : ∀ y, g y = 0 → Φ ((1 : D) ⊗ₜ[A] y) ∈ K) (x : D ⊗[A] R)
    (hx : Algebra.TensorProduct.map (AlgHom.id A D) g x = 0) : Φ x ∈ K := by
  have h1 : x ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A D) g) := hx
  rw [Algebra.TensorProduct.lTensor_ker _ hg] at h1
  have h2 : (RingHom.ker g).map (Algebra.TensorProduct.includeRight : R →ₐ[A] D ⊗[A] R) ≤
      K.comap Φ := Ideal.map_le_iff_le_comap.mpr fun y hy ↦ h y hy
  exact h2 h1

private theorem coF_phi_sq (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    {B : Type u} [CommRing B] [Algebra (𝓞 F) B] (w : Ideal B) (j : ℕ)
    (φ : IntegralRayClassAlgebra F Ω (towerModulus v n) S →ₐ[𝓞 F] B)
    (hφ : ∀ x ∈ augmentationIdeal F Ω S (towerModulus v n), φ x ∈ w ^ j)
    (ρ : v.adicCompletionIntegers F →ₐ[𝓞 F] B ⧸ w ^ (2 * j))
    (x : CompletedRayClassAlgebra F Ω S v n) (hx : x ∈ completedAugmentationIdeal F Ω S v n ^ 2) :
    coF_phi Ω S v n ρ (Ideal.Quotient.mkₐ (𝓞 F) (w ^ (2 * j))) φ x = 0 := by
  let m := Ideal.Quotient.mkₐ (𝓞 F) (w ^ (2 * j))
  let Φ := coF_phi Ω S v n ρ m φ
  refine coF_map_sq w j Φ.toRingHom _ (fun z hz ↦ ?_) x hx
  refine Ideal.mem_comap.mpr (coF_ker_map (integralRayClassAugmentation F Ω (towerModulus v n) S)
    (integralRayClassAugmentation_surjective F Ω _ S) Φ.toRingHom
    ((w ^ j).map (Ideal.Quotient.mk (w ^ (2 * j)))) (fun y hy ↦ ?_) z hz)
  have h2 : Φ ((1 : v.adicCompletionIntegers F) ⊗ₜ[𝓞 F] y) = m (φ y) := by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    rfl
  exact h2 ▸ Ideal.mem_map_of_mem _ (hφ y hy)

/-- Evaluation of the generic algebra at a point, over `𝓞 F`. -/
private def coF_evΩ (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal}) (s : DeligneRibet I S) :
    GenericRayClassAlgebra F Ω I S →ₐ[𝓞 F] Ω where
  toFun f := f.toFun s
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def coF_incl {Ω : Type u} [Field Ω] [Algebra F Ω] (L : IntermediateField F Ω) :
    𝓞 L →ₐ[𝓞 F] Ω where
  toFun x := ((x : L) : Ω)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- On an element represented by an index tuple the evaluation at `𝔭 ^ i` is the reduction of
the `i`th entry. -/
private theorem coF_phi_tuple (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (L : IntermediateField F Ω) (hL : rayClassField F Ω (towerModulus v n) S ≤ L)
    {Q : Type u} [CommRing Q] [Algebra (𝓞 F) Q]
    (ρ : v.adicCompletionIntegers F →ₐ[𝓞 F] Q) (m : 𝓞 L →ₐ[𝓞 F] Q) (i : Fin (n + 1))
    (a : Fin (n + 1) → v.adicCompletionIntegers F) (x : CompletedRayClassAlgebra F Ω S v n)
    (hx : completedToGeneric F Ω S v n x = indexTupleElem F Ω S v n a) :
    coF_phi Ω S v n ρ m (coF_evR Ω (towerModulus v n) S L hL
      (DeligneRibet.mk _ S (primeIdeal v) ^ i.val)) x = ρ (a i) := by
  let I := towerModulus v n
  let D := v.adicCompletionIntegers F
  let s := DeligneRibet.mk I S (primeIdeal v) ^ i.val
  let ev := coF_evR Ω I S L hL s
  let θ : D ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F] D ⊗[𝓞 F] 𝓞 L :=
    Algebra.TensorProduct.map (AlgHom.id (𝓞 F) D) ev
  let ι : D ⊗[𝓞 F] 𝓞 L →ₐ[𝓞 F] D ⊗[𝓞 F] Ω :=
    Algebra.TensorProduct.map (AlgHom.id (𝓞 F) D) (coF_incl L)
  let ε : D ⊗[𝓞 F] GenericRayClassAlgebra F Ω I S →ₐ[𝓞 F] D ⊗[𝓞 F] Ω :=
    Algebra.TensorProduct.map (AlgHom.id (𝓞 F) D) (coF_evΩ Ω I S s)
  let κ : D ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F]
      D ⊗[𝓞 F] GenericRayClassAlgebra F Ω I S :=
    Algebra.TensorProduct.map (AlgHom.id (𝓞 F) D) (integralRayClassOrder F Ω I S).val
  have hι : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := D) (coF_incl L).toLinearMap
      (fun y z h ↦ RingOfIntegers.ext (Subtype.ext h))
  have hcomm : ι.comp θ = ε.comp κ := by
    apply Algebra.TensorProduct.ext'
    intro d r
    rfl
  have hs (j : Fin (n + 1)) : coF_evΩ Ω I S s (indexIdempotent F Ω S v n j) =
      if i = j then 1 else 0 := by
    have hi : drIndex F S v n s = i :=
      (drIndex_eq_iff_exists_unit F S v n s i).mpr ⟨1, (mul_one _).symm⟩
    show (if drIndex F S v n s = j then (1 : Ω) else 0) = _
    rw [hi]
  have h1 : θ x = a i ⊗ₜ[𝓞 F] (1 : 𝓞 L) := by
    apply hι
    have h2 : ι (θ x) = ε (κ x) := DFunLike.congr_fun hcomm x
    have h3 : κ x = ∑ j : Fin (n + 1), a j ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n j := hx
    rw [h2, h3, map_sum]
    have h4 (j : Fin (n + 1)) : ε (a j ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n j) =
        if i = j then a j ⊗ₜ[𝓞 F] (1 : Ω) else 0 := by
      refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
      rw [hs j, AlgHom.id_apply]
      split_ifs
      · rfl
      · rw [TensorProduct.tmul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ h4 j, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    refine ((Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_).symm
    rw [map_one, AlgHom.id_apply]
  have h5 : (Algebra.TensorProduct.lift ρ m (fun _ _ ↦ mul_comm _ _)).comp θ =
      coF_phi Ω S v n ρ m ev := by
    apply Algebra.TensorProduct.ext'
    intro d r
    rfl
  have h7 : Algebra.TensorProduct.lift ρ m (fun _ _ ↦ mul_comm _ _) (θ x) = ρ (a i) := by
    refine (congrArg _ h1).trans ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_)
    rw [map_one, mul_one]
  exact (DFunLike.congr_fun h5 x).symm.trans h7

end ConormalLengthTensor


section ConormalLengthMain

variable {F : Type u} [Field F] [NumberField F]

/-- All the tower fields lie in one field. -/
private theorem coF_tower_bound (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ L : IntermediateField F Ω, NumberField L ∧
      ∀ n, rayClassField F Ω (towerModulus v n) S ≤ L := by
  obtain ⟨N, hN⟩ := boundedTower_eventually_constant F Ω hrank S p hp hp_odd hsplit v hv
  have hfin : FiniteDimensional F (towerField F Ω S v N) := (rayClassField_spec F Ω _ S).1
  refine ⟨towerField F Ω S v N, NumberField.of_module_finite F _, fun n ↦ ?_⟩
  rcases le_total n N with h | h
  · exact monotone_nat_of_le_succ (fun k ↦ boundedTower_mono F Ω S v k) h
  · exact (hN n h).le

/-- The valuation estimate turned into a divisibility statement for the entries of a tuple
representing an element of the square of the augmentation ideal. -/
private theorem coF_entry_mem (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F) (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure F p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ c : ℕ, ∀ (n : ℕ) (a : Fin (n + 1) → v.adicCompletionIntegers F)
      (x : CompletedRayClassAlgebra F Ω S v n), x ∈ completedAugmentationIdeal F Ω S v n ^ 2 →
      completedToGeneric F Ω S v n x = indexTupleElem F Ω S v n a → ∀ i : Fin (n + 1),
        a i ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ (2 * (i.val - c)) := by
  obtain ⟨L, hLn, hL⟩ := coF_tower_bound Ω hrank S p hp hp_odd hsplit v hv
  have := v.isMaximal
  obtain ⟨w₀, hw₀, hwv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨w₀, hw₀.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot w₀⟩
  have : w.asIdeal.LiesOver v.asIdeal := hwv
  obtain ⟨e, he, hve, hcontr⟩ := coF_ramification v w
  have hP : 2 ≤ Ideal.absNorm v.asIdeal := by
    have h0 : 0 < Ideal.absNorm v.asIdeal := Ideal.absNorm_pos_of_nonZeroDivisors (primeIdeal v)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h ↦
      v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  obtain ⟨c, hc⟩ := coF_m_lower (Ideal.absNorm v.asIdeal) e hP he
  refine ⟨c, fun n a x hx hxa i ↦ ?_⟩
  let j := coF_m (Ideal.absNorm v.asIdeal) e i.val
  have hj : e * (2 * (i.val - c)) ≤ 2 * j := by
    have := hc i.val
    show e * (2 * (i.val - c)) ≤ 2 * coF_m (Ideal.absNorm v.asIdeal) e i.val
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 2 this
  obtain ⟨ρ, hρ⟩ := coF_exists_reduction v w.asIdeal
    (hve.trans (Ideal.pow_le_self (by omega))) (2 * j)
  refine hρ (2 * (i.val - c)) ((Nat.le_mul_of_pos_left _ he).trans hj)
    (fun b hb ↦ hcontr b _ _ hj hb) (a i) ?_
  rw [← coF_phi_tuple Ω S v n L (hL n) ρ (Ideal.Quotient.mkₐ (𝓞 F) (w.asIdeal ^ (2 * j))) i a x hxa]
  exact coF_phi_sq Ω S v n w.asIdeal j _ (coF_recursion Ω S v n L (hL n) w e he hve i.val) ρ x hx

/-- Cancelling `p ^ (i + 1)` in the discrete valuation ring `D`. -/
private theorem coF_cancel {D : Type*} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    {p : D} (hp : Irreducible p) (d : D) (i c : ℕ)
    (h : d * p ^ (i + 1) ∈ IsLocalRing.maximalIdeal D ^ (2 * (i - c))) :
    d ∈ IsLocalRing.maximalIdeal D ^ (i - (2 * c + 1)) := by
  rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  rcases Nat.lt_or_ge (2 * c + 1) i with hi | hi
  · have h1 : 2 * (i - c) = (i - (2 * c + 1)) + (i + 1) := by omega
    rw [h1, pow_add] at h
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ hp.ne_zero)).mp h
  · rw [Nat.sub_eq_zero_of_le hi, pow_zero]
    exact one_dvd d

end ConormalLengthMain

section LowerBound

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, (B.3.2.5), p. 607. The two inequalities
give the endpoint bound `ℓ_D(J_n / J_n²) ≥ ∑_{i=0}^{n-1} (i - 2c - 1)_+` with `c` independent
of `n`. The bound uses the valuation estimate on the intermediate quotient
`U_n / (U_n ∩ J_n²)`. Truncated subtraction in `ℕ` represents the positive part. -/
theorem completedConormal_length_lower (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ c : ℕ, ∀ n : ℕ,
      ((∑ i ∈ Finset.range n, (i - (2 * c + 1)) : ℕ) : ℕ∞) ≤
        Module.length (v.adicCompletionIntegers F)
          (completedAugmentationIdeal F Ω S v n).Cotangent := by
  let D := v.adicCompletionIntegers F
  have hfin : FiniteDimensional F (rayClassFieldReal F Ω S) := (rayClassField_spec F Ω 1 S).1
  have : NumberField (rayClassFieldReal F Ω S) := NumberField.of_module_finite F _
  have hsplitF := coF_split_base F (rayClassFieldReal F Ω S) hsplit
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨eD⟩ := completedLocalRing_iso_padicInt F p hp hsplitF v hv
  have hpD : Irreducible (p : D) := by
    have h := (MulEquiv.irreducible_iff eD.symm.toMulEquiv).mpr (PadicInt.irreducible_p (p := p))
    have h1 : eD.symm (p : ℤ_[p]) = (p : D) := map_natCast eD.symm p
    exact h1 ▸ h
  obtain ⟨c, hc⟩ := coF_entry_mem Ω hrank S p hp hp_odd hsplitF v hv
  refine ⟨c, fun n ↦ ?_⟩
  let J := completedAugmentationIdeal F Ω S v n
  choose u huJ hu using fun i : Fin n ↦
    localTuple_single_mem_completedAugmentationIdeal_paper F Ω S v p n hp hp_odd hsplit hv i
  let y : (Fin n → D) →ₗ[D] J := Fintype.linearCombination D fun i ↦ (⟨u i, huJ i⟩ : J)
  let g : (Fin n → D) →ₗ[D] J.Cotangent := (J.toCotangent.restrictScalars D).comp y
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ i - (2 * c + 1)) n]
  refine coF_length (fun i : Fin n ↦ i.val - (2 * c + 1)) g fun d hd i ↦ ?_
  have h1 : (y d : CompletedRayClassAlgebra F Ω S v n) ∈ J ^ 2 := J.toCotangent_eq_zero _ |>.mp hd
  have h2 : (y d : CompletedRayClassAlgebra F Ω S v n) = ∑ j, d j • u j := by
    show ((Fintype.linearCombination D (fun i ↦ (⟨u i, huJ i⟩ : J)) d : J) :
      CompletedRayClassAlgebra F Ω S v n) = _
    rw [Fintype.linearCombination_apply, Submodule.coe_sum]
    rfl
  have h3 : completedToGeneric F Ω S v n (y d) = indexTupleElem F Ω S v n
      (Fin.snoc (α := fun _ ↦ D) (fun j : Fin n ↦ d j * (p : D) ^ (j.val + 1)) 0) := by
    rw [h2, map_sum]
    show _ = ∑ k : Fin (n + 1), _ ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n k
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, TensorProduct.zero_tmul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hu j, Fin.snoc_castSucc, TensorProduct.smul_tmul', smul_eq_mul]
  have h4 := hc n _ _ h1 h3 i.castSucc
  rw [Fin.snoc_castSucc] at h4
  exact coF_cancel hpD (d i) i.val c h4

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, p. 607. The class group `Cl_𝔯(F)` lifts to
units of `DR(𝔣_n)` acting transitively on the `h = [H : F]` primes of `R(𝔯)` above `𝔭`, so all
`𝔮 ∣ 𝔭` have the same conormal dimension `d_𝔮(𝔭^n)`. This equality applies at any unit rank. -/
theorem conormalDim_eq_of_liesOver (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (q₁ q₂ : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q₁.IsMaximal] [q₂.IsMaximal]
    (hq₁ : q₁.LiesOver v.asIdeal) (hq₂ : q₂.LiesOver v.asIdeal) (n : ℕ) :
    conormalDim F Ω S q₁ (towerModulus v n) = conormalDim F Ω S q₂ (towerModulus v n) := by
  obtain ⟨J, hJv, hJ⟩ := coB_transitive Ω S v q₁ q₂ hq₁ hq₂
  obtain ⟨θ, hθ⟩ := coB_psi_equiv Ω S (towerModulus v n) J
    (coB_isUnit_mk S _ J (IsCoprime.pow_right hJv))
  obtain ⟨θ₀, hθ₀⟩ := coB_psi_equiv Ω S 1 J (coB_isUnit_mk S _ J isCoprime_one_right)
  have hcomm (x) : integralRayClassAugmentation F Ω (towerModulus v n) S (θ x) =
      θ₀ (integralRayClassAugmentation F Ω (towerModulus v n) S x) := by
    rw [hθ, hθ₀]
    exact integralRayClassTransition_psi F Ω (unitIdeal_dvd (towerModulus v n)) S J x
  have hmem (x) : x ∈ augmentationIdeal F Ω S (towerModulus v n) ↔
      θ x ∈ augmentationIdeal F Ω S (towerModulus v n) := by
    change integralRayClassAugmentation F Ω (towerModulus v n) S x = 0 ↔
      integralRayClassAugmentation F Ω (towerModulus v n) S (θ x) = 0
    rw [hcomm, map_eq_zero_iff θ₀ θ₀.injective]
  obtain ⟨τ, hτ⟩ := coB_cotangent_equiv _ θ hmem
  have hq : q₁ = q₂.map (θ₀.toRingEquiv :
      IntegralRayClassAlgebra F Ω 1 S →+* IntegralRayClassAlgebra F Ω 1 S) := by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
    · have h1 : θ₀.symm x ∈ q₂ := (hJ _).mpr (by rwa [← hθ₀, AlgEquiv.apply_symm_apply])
      have h2 := Ideal.mem_map_of_mem
        (θ₀.toRingEquiv :
        IntegralRayClassAlgebra F Ω 1 S →+* IntegralRayClassAlgebra F Ω 1 S) h1
      exact (θ₀.apply_symm_apply x) ▸ h2
    · change θ₀ x ∈ q₁
      rw [hθ₀]
      exact (hJ x).mp hx
  let _ : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q₁) := Ideal.Quotient.field q₁
  let _ : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q₂) := Ideal.Quotient.field q₂
  let _ : Algebra (IntegralRayClassAlgebra F Ω (towerModulus v n) S)
      (IntegralRayClassAlgebra F Ω 1 S ⧸ q₁) :=
    ((Ideal.Quotient.mk q₁).comp
      (integralRayClassAugmentation F Ω (towerModulus v n) S).toRingHom).toAlgebra
  let _ : Algebra (IntegralRayClassAlgebra F Ω (towerModulus v n) S)
      (IntegralRayClassAlgebra F Ω 1 S ⧸ q₂) :=
    ((Ideal.Quotient.mk q₂).comp
      (integralRayClassAugmentation F Ω (towerModulus v n) S).toRingHom).toAlgebra
  exact (coB_finrank_transport (A := 𝓞 F) θ.toRingEquiv
    (Ideal.quotientEquiv q₂ q₁ θ₀.toRingEquiv hq) τ
    (fun r ↦ congrArg (Ideal.Quotient.mk q₁) (hcomm r).symm) hτ).symm

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, (B.3.2.6), p. 607. The equality in
(B.3.2.6) uses transitivity to write the sum over `𝔮 ∣ 𝔭` as `h d_𝔮(𝔭^n)`, which equals
`dim_{𝔽_p} J_n / (J_n² + p J_n)`. This equality applies at any unit rank and includes level
zero, where both dimensions vanish. The subsequent length bound divided by `n` uses `n ≥ 1`. -/
theorem sum_conormalDim_eq_mod_p (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) (n : ℕ) :
    Module.finrank F (rayClassFieldReal F Ω S) * conormalDim F Ω S q (towerModulus v n) =
      Module.finrank (IsLocalRing.ResidueField (v.adicCompletionIntegers F))
        (IsLocalRing.ResidueField (v.adicCompletionIntegers F) ⊗[v.adicCompletionIntegers F]
          (completedAugmentationIdeal F Ω S v n).Cotangent) := by
  obtain ⟨ε⟩ := completedBase_iso_pi F Ω S p hp hsplit v hv
  let h := Module.finrank F (rayClassFieldReal F Ω S)
  let D := v.adicCompletionIntegers F
  let R := IntegralRayClassAlgebra F Ω 1 S
  let k := IsLocalRing.ResidueField D
  let inc : R →ₐ[𝓞 F] (D ⊗[𝓞 F] R) := Algebra.TensorProduct.includeRight
  let χ (i : Fin h) : R →+* k := ((IsLocalRing.residue D).comp (Pi.evalRingHom (fun _ ↦ D) i)).comp
    (ε.toRingEquiv.toRingHom.comp inc.toRingHom)
  let Q (i : Fin h) : Ideal R := RingHom.ker (χ i)
  have hχA (i : Fin h) (a : 𝓞 F) : χ i (algebraMap (𝓞 F) R a) =
      IsLocalRing.residue D (algebraMap (𝓞 F) D a) := by
    change IsLocalRing.residue D (ε (inc (algebraMap (𝓞 F) R a)) i) = _
    rw [inc.commutes, IsScalarTower.algebraMap_apply (𝓞 F) D (D ⊗[𝓞 F] R), ε.commutes]
    rfl
  have hQp (i : Fin h) : (Q i).IsPrime := RingHom.ker_isPrime _
  have hQu (i : Fin h) : (Q i).LiesOver v.asIdeal := ⟨by
    ext a
    rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, hχA, IsLocalRing.residue_eq_zero_iff,
      ← Ideal.mem_comap, ← Ideal.under_def, v.under_maximalIdeal_adicCompletionIntegers]⟩
  have hRfin : Module.Finite (𝓞 F) R := coB_moduleFinite Ω S 1
  have hQm (i : Fin h) : (Q i).IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap (𝓞 F) R)
      (algebraMap_isIntegral_iff.mpr inferInstance) (Q i)
      ((show v.asIdeal = (Q i).comap (algebraMap (𝓞 F) R) from (hQu i).over) ▸ v.isMaximal)
  have hterm (i : Fin h) := conormalDim_eq_completed F Ω S v (Q i) (hQu i) n
  let _ (i : Fin h) : Field (R ⧸ Q i) := Ideal.Quotient.field (Q i)
  let _ (i : Fin h) : Algebra (CompletedRayClassAlgebra F Ω S v n) (R ⧸ Q i) :=
    ((completedBaseToResidue F Ω S v (Q i) (hQu i)).toRingHom.comp
      (completedAugmentation F Ω S v n).toRingHom).toAlgebra
  let π : CompletedRayClassAlgebra F Ω S v n →ₐ[D] (Fin h → D) :=
    ε.toAlgHom.comp (completedAugmentation F Ω S v n)
  have hψ (i : Fin h) (r : R) :
      completedBaseToResidue F Ω S v (Q i) (hQu i) (inc r) = Ideal.Quotient.mk (Q i) r := by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ (1 : D) r).trans ?_
    rw [map_one, one_mul]
    rfl
  have hred (i : Fin h) (x : D ⊗[𝓞 F] R) : ∃ r : R,
      completedBaseToResidue F Ω S v (Q i) (hQu i) x = Ideal.Quotient.mk (Q i) r ∧
      IsLocalRing.residue D (ε x i) = χ i r := by
    induction x with
    | add x y hx hy =>
      obtain ⟨r, hr, hr'⟩ := hx
      obtain ⟨s, hs, hs'⟩ := hy
      refine ⟨r + s, by rw [map_add, map_add, hr, hs], ?_⟩
      rw [map_add, Pi.add_apply, map_add, map_add, hr', hs']
    | tmul d r =>
      obtain ⟨a, ha⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F) d 1
      rw [pow_one] at ha
      let ψ := completedBaseToResidue F Ω S v (Q i) (hQu i)
      let φ : D →+* R ⧸ Q i := ψ.toRingHom.comp (algebraMap D (D ⊗[𝓞 F] R))
      have hφA (c : 𝓞 F) : φ (algebraMap (𝓞 F) D c) = algebraMap (𝓞 F) (R ⧸ Q i) c := by
        change ψ (algebraMap D (D ⊗[𝓞 F] R) (algebraMap (𝓞 F) D c)) = _
        rw [← IsScalarTower.algebraMap_apply, ψ.commutes]
      have hφ : IsLocalRing.maximalIdeal D ≤ RingHom.ker φ := by
        rw [← v.map_asIdeal_adicCompletionIntegers (K := F), Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, RingHom.mem_ker, hφA]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
        rw [(hQu i).over] at hc
        exact hc
      have hdr : d ⊗ₜ[𝓞 F] r = algebraMap D (D ⊗[𝓞 F] R) d * inc r := by
        change _ = d ⊗ₜ[𝓞 F] (1 : R) * (1 : D) ⊗ₜ[𝓞 F] r
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      refine ⟨algebraMap (𝓞 F) R a * r, ?_, ?_⟩
      · have h1 : φ d = φ (algebraMap (𝓞 F) D a) := by
          have := hφ ha
          rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
          exact this.symm
        rw [hdr, map_mul, hψ, map_mul]
        refine congrArg (· * _) ?_
        exact h1.trans (hφA a)
      · have h1 : IsLocalRing.residue D d = IsLocalRing.residue D (algebraMap (𝓞 F) D a) := by
          have := (IsLocalRing.residue_eq_zero_iff _).mpr ha
          rw [map_sub, sub_eq_zero] at this
          exact this.symm
        rw [hdr, map_mul, map_mul, hχA, ε.commutes, Pi.mul_apply, map_mul, ← h1]
        rfl
  have hfin := (coB_cotangentFinite Ω S v n).2
  have key := coB_split (M := (completedAugmentationIdeal F Ω S v n).Cotangent) π
    (ε.surjective.comp (completedAugmentation_surjective F Ω S v n))
    (fun b hb m ↦ by
      have hb' : b ∈ completedAugmentationIdeal F Ω S v n :=
        (map_eq_zero_iff ε ε.injective).mp hb
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ m
      rw [← map_smul, Ideal.toCotangent_eq_zero, pow_two]
      exact Ideal.mul_mem_mul hb' x.property)
    (fun i ↦ R ⧸ Q i)
    (fun i y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨b, hb⟩ := completedAugmentation_surjective F Ω S v n (inc r)
      refine ⟨b, ?_⟩
      rw [← hψ, ← hb]
      rfl)
    (fun i b ↦ by
      obtain ⟨r, hr, hr'⟩ := hred i (completedAugmentation F Ω S v n b)
      change completedBaseToResidue F Ω S v (Q i) (hQu i) (completedAugmentation F Ω S v n b) = 0 ↔
        ε (completedAugmentation F Ω S v n b) i ∈ _
      rw [hr, Ideal.Quotient.eq_zero_iff_mem, ← IsLocalRing.residue_eq_zero_iff, hr']
      rfl)
  refine Eq.trans ?_ key.symm
  have hall (i : Fin h) : Module.finrank (R ⧸ Q i)
      ((R ⧸ Q i) ⊗[CompletedRayClassAlgebra F Ω S v n]
        (completedAugmentationIdeal F Ω S v n).Cotangent) =
      conormalDim F Ω S q (towerModulus v n) :=
    (hterm i).symm.trans
      (conormalDim_eq_of_liesOver F Ω S p hp hp_odd hsplit v hv (Q i) q (hQu i) hq n)
  rw [Finset.sum_congr rfl fun i _ ↦ hall i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Paper: Complete Theorem B.3.2.1 (`B:thm:q7`, first assertion), (B.3.2.2), p. 606.
For every number field `F` of positive unit rank, every real modulus `𝔯`, every odd rational prime
`p` split completely in the normal closure of `F(𝔯)/ℚ`, and every prime `𝔭 ∣ p` of `F`, there is
a constant `C` depending only on `F, 𝔯, 𝔭` such that every maximal ideal `𝔮 ∣ 𝔭` of `R(𝔯)`
satisfies `d_𝔮(𝔭^n) ≥ n / (2 [F(𝔯) : F]) - C` for all `n`. -/
theorem conormalDim_tower_linear_lower (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ∃ C : ℚ, ∀ (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal],
      q.LiesOver v.asIdeal → ∀ n : ℕ,
        (n : ℚ) / (2 * (Module.finrank F (rayClassFieldReal F Ω S) : ℚ)) - C ≤
          (conormalDim F Ω S q (towerModulus v n) : ℚ) := by
  obtain ⟨c, hc⟩ := completedConormal_length_lower F Ω hrank S p hp hp_odd hsplit v hv
  have hfd : FiniteDimensional F (rayClassFieldReal F Ω S) := (rayClassField_spec F Ω 1 S).1
  have : NumberField (rayClassFieldReal F Ω S) := NumberField.of_module_finite F _
  obtain ⟨hp1, hp2, -⟩ := coB_split_prime_facts hp hsplit v hv
  refine ⟨2 * c + 2, fun q _ hq n ↦ coB_arith c n _ _ (Module.finrank_pos) ?_⟩
  rw [sum_conormalDim_eq_mod_p F Ω S p hp hp_odd hsplit v hv q hq n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := (coB_cotangentFinite Ω S v n).2
  have hkill : ∀ m : (completedAugmentationIdeal F Ω S v n).Cotangent,
      ((p : v.adicCompletionIntegers F) ^ n) • m = 0 := by
    intro m
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ m
    obtain ⟨y, hy, hyg⟩ := localTuple_one_sub_last_mem_completedAugmentationIdeal_paper F Ω S v p n
      hp hp_odd hsplit hv hn
    have hmul : ((p : v.adicCompletionIntegers F) ^ n) • x = y * x := by
      apply completedToGeneric_injective F Ω S v n
      have h0 := (mem_completedAugmentationIdeal_iff_mul_last_eq_zero F Ω S v n x).mp hx
      rw [map_smul, map_mul, hyg, TensorProduct.tmul_sub, sub_mul]
      have h1 : ((p : v.adicCompletionIntegers F) ^ n) ⊗ₜ[𝓞 F]
          indexIdempotent F Ω S v n (Fin.last n) * completedToGeneric F Ω S v n x = 0 := by
        have : ((p : v.adicCompletionIntegers F) ^ n) ⊗ₜ[𝓞 F]
            indexIdempotent F Ω S v n (Fin.last n) =
            ((p : v.adicCompletionIntegers F) ^ n) •
              ((1 : v.adicCompletionIntegers F) ⊗ₜ[𝓞 F]
                indexIdempotent F Ω S v n (Fin.last n)) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this, smul_mul_assoc, mul_comm, h0, smul_zero]
      rw [h1, sub_zero, Algebra.smul_def]
      rfl
    rw [← LinearMap.map_smul_of_tower, Ideal.toCotangent_eq_zero]
    change ((p : v.adicCompletionIntegers F) ^ n) • x ∈ _
    rw [hmul, pow_two]
    exact Ideal.mul_mem_mul hy hx
  have h := (hc n).trans (coB_length_le _ hkill)
  rw [coB_ord v hp1 hp2 n] at h
  rw [mul_comm n]
  exact_mod_cast h

/-- Paper: Complete B.3.2, proof of Theorem B.3.2.1, (B.3.2.7), p. 608. For any nonzero integral
ideal `𝔟` prime to `𝔭`, the maps `ρ = [𝔟]⁻¹ π` and `j` on Deligne–Ribet monoids induce a
retraction `R(𝔣_n) →^{ρ^*} R(𝔟 𝔣_n) →^{j^*} R(𝔣_n)` commuting with the augmentations to `R(𝔯)`. -/
theorem integralRayClass_retract_of_coprime (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (b : (Ideal (𝓞 F))⁰)
    (hb : IsCoprime b.val v.asIdeal) :
    let I := towerModulus v n
    let h : I.val ∣ (b * I).val := dvd_mul_left I.val b.val
    let j := integralRayClassTransition F Ω h S
    ∃ (u : (DeligneRibet I S)ˣ)
      (r : IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F]
        IntegralRayClassAlgebra F Ω (b * I) S),
      (u : DeligneRibet I S) = DeligneRibet.mk I S b ∧
      (∀ x a, (r x).toGeneric.toFun (DeligneRibet.mk (b * I) S a) =
        x.toGeneric.toFun ((↑(u⁻¹) : DeligneRibet I S) * DeligneRibet.mk I S a)) ∧
      j.comp r = AlgHom.id (𝓞 F) _ ∧
      (integralRayClassAugmentation F Ω (b * I) S).comp r =
        integralRayClassAugmentation F Ω I S ∧
      (integralRayClassAugmentation F Ω I S).comp j =
        integralRayClassAugmentation F Ω (b * I) S := by
  intro I h j
  obtain ⟨u, r, hu, hr⟩ := coC_retract F Ω S I b (coC_isCoprime_tower F v n b hb) h
  have hj := coC_transition_apply F Ω S h (mul_comm I b)
  have hα := coC_transition_apply F Ω S (unitIdeal_dvd I) (one_mul I)
  have hα' := coC_transition_apply F Ω S (unitIdeal_dvd (b * I)) (one_mul (b * I))
  refine ⟨u, r, hu, hr, AlgHom.ext fun x ↦ coC_ext F Ω S fun a ↦ ?_,
    AlgHom.ext fun x ↦ coC_ext F Ω S fun a ↦ ?_, AlgHom.ext fun x ↦ coC_ext F Ω S fun a ↦ ?_⟩
  · refine (hj (r x) a).trans ((hr x (b * a)).trans ?_)
    rw [map_mul, ← hu, Units.inv_mul_cancel_left]
    rfl
  · refine (hα' (r x) a).trans ((hr x (b * I * a)).trans (Eq.trans ?_ (hα x a).symm))
    rw [mul_assoc, map_mul, ← hu, Units.inv_mul_cancel_left]
  · refine (hα (j x) a).trans ((hj x (I * a)).trans (Eq.trans ?_ (hα' x a).symm))
    rw [mul_assoc]

/-- Paper: Complete Theorem B.3.2.1 (`B:thm:q7`, second assertion), p. 606. For every nonzero ideal
`𝔟` prime to `𝔭` and every maximal ideal `𝔮` of `R(𝔯)`, `d_𝔮(𝔟 𝔭^n) ≥ d_𝔮(𝔭^n)`.
The integral retraction gives this generalization at any unit rank and maximal ideal, without
a splitting or oddness hypothesis on the rational prime. -/
theorem conormalDim_mul_coprime_ge (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (b : (Ideal (𝓞 F))⁰) (hb : IsCoprime b.val v.asIdeal)
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal] :
    conormalDim F Ω S q (towerModulus v n) ≤ conormalDim F Ω S q (b * towerModulus v n) := by
  obtain ⟨u, r, -, -, hjr, hαr, hαj⟩ := integralRayClass_retract_of_coprime F Ω S v n b hb
  let : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q) := Ideal.Quotient.field q
  let : Algebra (IntegralRayClassAlgebra F Ω (towerModulus v n) S)
      (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
    ((Ideal.Quotient.mk q).comp
      (integralRayClassAugmentation F Ω (towerModulus v n) S).toRingHom).toAlgebra
  let : Algebra (IntegralRayClassAlgebra F Ω (b * towerModulus v n) S)
      (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
    ((Ideal.Quotient.mk q).comp
      (integralRayClassAugmentation F Ω (b * towerModulus v n) S).toRingHom).toAlgebra
  exact coC_finrank_le r.toRingHom _
    (fun a ↦ congrArg (Ideal.Quotient.mk q) (DFunLike.congr_fun hαr a))
    (fun a ↦ congrArg (Ideal.Quotient.mk q) (DFunLike.congr_fun hαj a))
    (fun a ↦ DFunLike.congr_fun hjr a) _ _
    (fun x hx ↦ (DFunLike.congr_fun hαr x).trans hx)
    (fun x hx ↦ (DFunLike.congr_fun hαj x).trans hx)
    (conormalFiber_finiteDimensional F Ω S q (b * towerModulus v n))

/-- Paper: Complete Theorem B.3.2.1 (`B:thm:q7`, second assertion), p. 606. For positive unit
rank, an odd prime `p` split completely in the normal closure of `H/ℚ`, and a fixed maximal
ideal `𝔮 ∣ 𝔭 ∣ p`, multiplying `𝔭^n` by a coprime ideal `𝔟` can only increase the conormal
dimension at `𝔮`. -/
theorem conormalDim_mul_coprime_ge_paper (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) (n : ℕ)
    (b : (Ideal (𝓞 F))⁰) (hb : IsCoprime b.val v.asIdeal) :
    conormalDim F Ω S q (towerModulus v n) ≤ conormalDim F Ω S q (b * towerModulus v n) :=
  conormalDim_mul_coprime_ge F Ω S v n b hb q

section CoprimeFactorHelper

/-- Every nonzero ideal is a power of `𝔭` times an ideal prime to `𝔭`. -/
private theorem co_exists_coprime_factor (v : HeightOneSpectrum (𝓞 F)) (a : (Ideal (𝓞 F))⁰) :
    ∃ (m : ℕ) (b : (Ideal (𝓞 F))⁰), IsCoprime b.val v.asIdeal ∧ a = b * towerModulus v m := by
  have ha0 : a.val ≠ 0 := nonZeroDivisors.ne_zero a.property
  have hfin : FiniteMultiplicity v.asIdeal a.val := FiniteMultiplicity.of_prime_left v.prime ha0
  obtain ⟨c, hc, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hc0 : c ≠ 0 := fun h ↦ ha0 (by rw [hc, h, mul_zero])
  refine ⟨multiplicity v.asIdeal a.val, ⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_, ?_⟩
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have h1 := v.isMaximal.eq_of_le h (le_sup_right : v.asIdeal ≤ c ⊔ v.asIdeal)
    exact hnd (Ideal.dvd_iff_le.mpr (le_sup_left.trans h1.symm.le))
  · apply Subtype.ext
    rw [Submonoid.coe_mul]
    exact hc.trans (mul_comm _ _)

end CoprimeFactorHelper

/-- Paper: Complete Theorem B.3.2.1 (`B:thm:q7`, third assertion), p. 606. For `F` of positive
unit rank, `p` odd and split completely in the normal closure of `F(𝔯)/ℚ`, `𝔭 ∣ p`, and fixed
maximal ideal `𝔮 ∣ 𝔭` of `R(𝔯)`, the conormal dimension `d_𝔮(𝔞)` is unbounded as `𝔞` runs over
multiples of any given nonzero ideal `𝔞₀`. -/
theorem conormalDim_unbounded_multiples (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) :
    ∀ (a₀ : (Ideal (𝓞 F))⁰) (M : ℕ),
      ∃ a : (Ideal (𝓞 F))⁰, a₀.val ∣ a.val ∧ M ≤ conormalDim F Ω S q a := by
  intro a₀ M
  obtain ⟨C, hC⟩ := conormalDim_tower_linear_lower F Ω hrank S p hp hp_odd hsplit v hv
  obtain ⟨m, b, hb, rfl⟩ := co_exists_coprime_factor F v a₀
  have hfd : FiniteDimensional F (rayClassFieldReal F Ω S) := (rayClassField_spec F Ω 1 S).1
  have hh : (0 : ℚ) < 2 * (Module.finrank F (rayClassFieldReal F Ω S) : ℚ) := by
    have : 0 < Module.finrank F (rayClassFieldReal F Ω S) := Module.finrank_pos
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (((M : ℚ) + C) *
    (2 * (Module.finrank F (rayClassFieldReal F Ω S) : ℚ)))
  have hn := hC q hq (max m N)
  have hle : (M : ℚ) + C ≤
      ((max m N : ℕ) : ℚ) / (2 * (Module.finrank F (rayClassFieldReal F Ω S) : ℚ)) := by
    rw [le_div_iff₀ hh]
    exact hN.trans (by exact_mod_cast le_max_right m N)
  refine ⟨b * towerModulus v (max m N), ?_, ?_⟩
  · rw [Submonoid.coe_mul, Submonoid.coe_mul]
    exact mul_dvd_mul_left _ (pow_dvd_pow v.asIdeal (le_max_left m N))
  · refine le_trans ?_ (conormalDim_mul_coprime_ge F Ω S v (max m N) b hb q)
    have : (M : ℚ) ≤ (conormalDim F Ω S q (towerModulus v (max m N)) : ℚ) := by linarith
    exact_mod_cast this

/-- Paper: Complete Theorem B.3.2.1 (`B:thm:q7`, failure of `(Q7)` at `𝔮`), p. 606. Under the
hypotheses of Theorem B.3.2.1, Question `(Q7)` (both eventual constancy and its suggested limiting
value `r_1 + r_2`) fails at every maximal ideal `𝔮 ∣ 𝔭` of `R(𝔯)`. -/
theorem questionQ7_false_at (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hsplit : RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal F Ω S) p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) :
    ¬ QuestionQ7 F Ω S q ∧ ¬ QuestionQ7SuggestedValue F Ω S q := by
  have key : ¬ QuestionQ7 F Ω S q := by
    rintro ⟨a₀, d, hd⟩
    obtain ⟨a, ha, hle⟩ :=
      conormalDim_unbounded_multiples F Ω hrank S p hp hp_odd hsplit v hv q hq a₀ (d + 1)
    rw [hd a ha] at hle
    omega
  exact ⟨key, fun ⟨a₀, h⟩ ↦ key ⟨a₀, _, h⟩⟩

/-- Paper: Complete Theorem B.3.2.1 (`B:thm:q7`, negative answer to `(Q7)`), p. 606. For every
number field `F` of positive unit rank and every product `𝔯` of real places, there exists a
maximal ideal `𝔮` of `R(𝔯)` (indeed all `𝔮 ∣ 𝔭 ∣ p` for the infinitely many odd primes `p` split
completely in the normal closure of `F(𝔯)/ℚ`) at which Question `(Q7)` fails. -/
theorem questionQ7_false (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ∃ (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) (_ : q.IsMaximal),
      ¬ QuestionQ7 F Ω S q := by
  obtain ⟨p, hp, hodd, -, hsplit⟩ :=
    (boundedTower_exists_split_prime_over_H F Ω hrank S).nonempty
  have hpZ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(p : ℤ)}) (by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero) P
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, hP.isPrime, hP0⟩
  obtain ⟨e⟩ := integralRayClassAlgebra_unit_iso F Ω S
  have hint : Algebra.IsIntegral (𝓞 F) (IntegralRayClassAlgebra F Ω 1 S) := ⟨fun y ↦
    (isIntegral_algHom_iff (integralRayClassOrder F Ω 1 S).val Subtype.val_injective).mp
      ((integralRayClassOrder_spec F Ω 1 S).1.1 y.toGeneric y.property)⟩
  have hinj : Function.Injective (algebraMap (𝓞 F) (IntegralRayClassAlgebra F Ω 1 S)) := by
    have h1 : Function.Injective (algebraMap (𝓞 F) (𝓞 (rayClassField F Ω 1 S))) :=
      FaithfulSMul.algebraMap_injective _ _
    intro x y hxy
    apply h1
    rw [← e.commutes, ← e.commutes, hxy]
  have hfs : FaithfulSMul (𝓞 F) (IntegralRayClassAlgebra F Ω 1 S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hPm : v.asIdeal.IsMaximal := hP
  obtain ⟨q, hq, hqv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := IntegralRayClassAlgebra F Ω 1 S) v.asIdeal
  exact ⟨q, hq, (questionQ7_false_at F Ω hrank S p hp hodd hsplit v hPp q hqv).1⟩

end LowerBound

section DensityHelpers

variable {F : Type u} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

private theorem coD_algebraMap_mem_iff (j : ℕ) (a : 𝓞 F) :
    algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ j ↔ a ∈ v.asIdeal ^ j := by
  rw [← v.under_maximalIdeal_pow_adicCompletionIntegers (K := F) j, Ideal.under_def,
    Ideal.mem_comap]

/-- A unit modulo `𝔭 ^ j` lifts to a unit of the completion. -/
private theorem coD_exists_unit_sub_mem (j : ℕ) (a : 𝓞 F)
    (ha : IsUnit (Ideal.Quotient.mk (v.asIdeal ^ j) a)) :
    ∃ d : (v.adicCompletionIntegers F)ˣ,
      (d : v.adicCompletionIntegers F) - algebraMap (𝓞 F) (v.adicCompletionIntegers F) a ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨1, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
  · have hav : a ∉ v.asIdeal := fun h ↦ by
      have h1 := ha.map (Ideal.Quotient.factor (Ideal.pow_le_self hj.ne'))
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr h] at h1
      exact v.isPrime.ne_top (Ideal.Quotient.zero_eq_one_iff.mp (isUnit_zero_iff.mp h1))
    have hu : IsUnit (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a) := by
      by_contra h
      have h1 := (IsLocalRing.mem_maximalIdeal _).mpr h
      rw [← pow_one (IsLocalRing.maximalIdeal _), coD_algebraMap_mem_iff, pow_one] at h1
      exact hav h1
    exact ⟨hu.unit, by rw [IsUnit.unit_spec, sub_self]; exact Ideal.zero_mem _⟩

/-- The congruence subsets modulo powers of the maximal ideal are open in the unit group. -/
private theorem coD_isOpen_units (j : ℕ) (a : v.adicCompletionIntegers F) :
    IsOpen {d : (v.adicCompletionIntegers F)ˣ | (d : v.adicCompletionIntegers F) - a ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ j} :=
  (v.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := F) j).preimage
    (Units.continuous_val.sub continuous_const)

/-- Congruence subsets form a basis of neighbourhoods of a unit. -/
private theorem coD_exists_pow_subset (d : (v.adicCompletionIntegers F)ˣ)
    {W : Set (v.adicCompletionIntegers F)ˣ} (hW : W ∈ nhds d) :
    ∃ j : ℕ, ∀ e : (v.adicCompletionIntegers F)ˣ, (e : v.adicCompletionIntegers F) - d ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ j → e ∈ W := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨T, hT, hTW⟩ := hW
  rw [Units.embedProduct_apply, nhds_prod_eq, Filter.mem_prod_iff] at hT
  obtain ⟨s, hs, t, ht, hst⟩ := hT
  have key (x : v.adicCompletionIntegers F) {s : Set (v.adicCompletionIntegers F)}
      (hs : s ∈ nhds x) : ∃ n : ℕ, ∀ y, y - x ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n → y ∈ s := by
    have h0 : (fun z ↦ z + x) ⁻¹' s ∈ nhds (0 : v.adicCompletionIntegers F) :=
      (continuous_add_const x).continuousAt.preimage_mem_nhds (by rwa [zero_add])
    obtain ⟨n, hn⟩ := v.exists_maximalIdeal_pow_subset_of_mem_nhds (K := F) h0
    refine ⟨n, fun y hy ↦ ?_⟩
    have := hn hy
    rwa [Set.mem_preimage, sub_add_cancel] at this
  obtain ⟨m, hm⟩ := key _ hs
  obtain ⟨n, hn⟩ := key _ (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds ht)
  refine ⟨max m n, fun e he ↦ hTW (hst ⟨hm _ (Ideal.pow_le_pow_right (le_max_left m n) he), ?_⟩)⟩
  refine hn _ ?_
  have h : ((e⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) -
      ((d⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) =
      -(((e⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) *
        ((d⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F)) *
        ((e : v.adicCompletionIntegers F) - d) := by
    have h1 := e.inv_mul
    have h2 := d.inv_mul
    linear_combination ((d⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) * h1 -
      ((e⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) * h2
  exact h ▸ Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (le_max_right m n) he)

end DensityHelpers

/-! ### Section B.3.3: The exact calculation when all ray class groups are trivial -/

section ExactCalculation

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.3, p. 608. The canonical homomorphism `E_𝔯 →* Dˣ` sending a signed unit
of `A = 𝓞_F` to its image in the units of the completion `D = Â_𝔭`. -/
@[expose] def signedUnitToLocalUnits (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) :
    signedUnitSubgroup F S →* (v.adicCompletionIntegers F)ˣ :=
  (Units.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)).toMonoidHom).comp
    (signedUnitSubgroup F S).subtype

/-- Paper: Complete B.3.3, p. 608. Density of the image of `E_𝔯` in `Dˣ = (Â_𝔭)ˣ` is equivalent
to surjectivity of `E_𝔯 → (A/𝔭^j)ˣ` for every `j`. -/
theorem denseRange_signedUnitToLocalUnits_iff_surjective_mod_pow
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) :
    DenseRange (signedUnitToLocalUnits F S v) ↔
      ∀ j : ℕ, Function.Surjective
        (fun u : signedUnitSubgroup F S ↦
          Units.map (Ideal.Quotient.mk (v.asIdeal ^ j)).toMonoidHom u.val) := by
  constructor
  · intro hd j b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b : 𝓞 F ⧸ v.asIdeal ^ j)
    obtain ⟨d, hda⟩ := coD_exists_unit_sub_mem v j a (ha ▸ b.isUnit)
    obtain ⟨_, he, u, rfl⟩ := hd.inter_open_nonempty _ (coD_isOpen_units v j _) ⟨d, hda⟩
    refine ⟨u, Units.ext ?_⟩
    have h1 : algebraMap (𝓞 F) (v.adicCompletionIntegers F) ((u.val : 𝓞 F) - a) ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ j := by
      rw [map_sub]
      exact he
    exact (Ideal.Quotient.eq.mpr ((coD_algebraMap_mem_iff v j _).mp h1)).trans ha
  · intro hs d
    refine mem_closure_iff_nhds.mpr fun W hW ↦ ?_
    obtain ⟨j, hj⟩ := coD_exists_pow_subset v d hW
    obtain ⟨a, ha⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F) d j
    obtain ⟨a', ha'⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := F)
      ((d⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F) j
    have h1 : a * a' - 1 ∈ v.asIdeal ^ j := by
      rw [← coD_algebraMap_mem_iff, map_sub, map_mul, map_one]
      have h : algebraMap (𝓞 F) (v.adicCompletionIntegers F) a *
            algebraMap (𝓞 F) (v.adicCompletionIntegers F) a' - 1 =
          algebraMap (𝓞 F) (v.adicCompletionIntegers F) a' *
            (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a - d) +
          d * (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a' -
            ((d⁻¹ : (v.adicCompletionIntegers F)ˣ) : v.adicCompletionIntegers F)) := by
        linear_combination d.mul_inv
      rw [h]
      exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')
    have h2 : Ideal.Quotient.mk (v.asIdeal ^ j) a * Ideal.Quotient.mk (v.asIdeal ^ j) a' = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (v.asIdeal ^ j))]
      exact Ideal.Quotient.eq.mpr h1
    obtain ⟨u, hu⟩ := hs j (Units.mkOfMulEqOne _ _ h2)
    refine ⟨signedUnitToLocalUnits F S v u, hj _ ?_, u, rfl⟩
    have h3 : (u.val : 𝓞 F) - a ∈ v.asIdeal ^ j :=
      Ideal.Quotient.eq.mp (congrArg Units.val hu)
    have h4 := (coD_algebraMap_mem_iff v j _).mpr h3
    rw [map_sub] at h4
    have h5 := add_mem h4 ha
    rw [sub_add_sub_cancel] at h5
    exact h5

/-- Paper: Complete B.3.3, proof of Proposition B.3.3.1, p. 608. If `Cl_𝔯(F) = 1` and `E_𝔯` has
dense image in `Dˣ`, then every ray class group `Cl_{𝔯𝔭^j}(F)` in the tower is trivial. -/
theorem rayClassGroup_tower_subsingleton_of_dense
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F))
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S))
    (hdense : DenseRange (signedUnitToLocalUnits F S v)) :
    ∀ j : ℕ, Subsingleton (RayClassGroup (towerModulus v j) S) := by
  intro j
  have hs := (denseRange_signedUnitToLocalUnits_iff_surjective_mod_pow F S v).mp hdense j
  have hC : Subsingleton (ClassGroup (𝓞 F)) := (rayForget_surjective 1 S).subsingleton
  refine ⟨fun x y ↦ ?_⟩
  suffices h : ∀ c : RayClassGroup (towerModulus v j) S, c = 1 from (h x).trans (h y).symm
  intro c
  have hc : c ∈ (rayDelta (towerModulus v j) S).range := by
    rw [rayDelta_range]
    exact Subsingleton.elim _ _
  obtain ⟨⟨b, s⟩, rfl⟩ := hc
  have h1 : ((1, s) : (𝓞 F ⧸ (1 : (Ideal (𝓞 F))⁰).val)ˣ × (S → SignTypeˣ)) ∈
      (signedUnitHom 1 S).range := by
    rw [← rayDelta_ker]
    exact Subsingleton.elim _ _
  obtain ⟨e, he⟩ := h1
  have hes : unitSignHom S e = s := congrArg Prod.snd he
  let r : (𝓞 F)ˣ →* (𝓞 F ⧸ (towerModulus v j).val)ˣ :=
    Units.map (Ideal.Quotient.mk (towerModulus v j).val).toMonoidHom
  obtain ⟨u, hu⟩ := hs (b * (r e)⁻¹)
  have hu' : r u.val = b * (r e)⁻¹ := hu
  have hus : unitSignHom S u.val = 1 :=
    MonoidHom.mem_ker.mp ((SetLike.ext_iff.mp (signedUnitSubgroup_eq_ker F S) u.val).mp u.property)
  rw [← MonoidHom.mem_ker, rayDelta_ker]
  refine ⟨u.val * e, Prod.ext ?_ ?_⟩
  · change r (u.val * e) = b
    rw [map_mul, hu', inv_mul_cancel_right]
  · change unitSignHom S (u.val * e) = s
    rw [map_mul, hus, hes, one_mul]

/-- Paper: Complete B.3.3, Proposition B.3.3.1, p. 608. The augmentation on `LocalTupleRing`
reading off the last coordinate `a ↦ a_n`. -/
@[expose] def localTupleAugmentation (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    LocalTupleRing F v p n →ₐ[v.adicCompletionIntegers F] v.adicCompletionIntegers F where
  toFun a := a.val (Fin.last n)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Paper: Complete B.3.3, Proposition B.3.3.1, (B.3.3.3), p. 608. The augmentation ideal of
`LocalTupleRing`, consisting of tuples whose last entry vanishes. -/
@[expose] def localTupleAugmentationIdeal (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    Ideal (LocalTupleRing F v p n) :=
  RingHom.ker (localTupleAugmentation F v p n).toRingHom

/-- Paper: Complete B.3.3, proof of Proposition B.3.3.1, (B.3.3.3), p. 608. Explicit description
of the tuple augmentation ideal: `J_n = pD × p²D × ⋯ × p^n D × 0`. -/
theorem mem_localTupleAugmentationIdeal_iff (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (a : LocalTupleRing F v p n) :
    a ∈ localTupleAugmentationIdeal F v p n ↔
      a.val (Fin.last n) = 0 ∧
        ∀ i : Fin n, ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ a.val i.castSucc := by
  refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
  have h0 : a.val (Fin.last n) = 0 := h
  have key : ∀ i : Fin (n + 1),
      ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ a.val i := by
    intro i
    induction i using Fin.reverseInduction with
    | last => rw [h0]; exact dvd_zero _
    | cast i ih =>
      have h1 := a.property i
      have h2 : ((p : v.adicCompletionIntegers F) ^ (i.val + 1)) ∣ a.val i.succ :=
        (pow_dvd_pow _ (by simp)).trans ih
      simpa using dvd_sub h2 h1
  exact fun i ↦ key i.castSucc

section TupleIdealHelpers

/-- The tuple supported at one index below the last, with value divisible by `p ^ (i + 1)`. -/
private def co_single (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) (i : Fin n)
    (b : v.adicCompletionIntegers F) : LocalTupleRing F v p n :=
  (⟨Pi.single i.castSucc ((p : v.adicCompletionIntegers F) ^ (i.val + 1) * b), fun j ↦ by
    refine dvd_sub ?_ ?_
    · by_cases h : j.succ = i.castSucc
      · rw [h, Pi.single_eq_same]
        have : j.val + 1 = i.val := by simpa using congrArg Fin.val h
        exact (pow_dvd_pow _ (by omega)).mul_right b
      · rw [Pi.single_eq_of_ne h]; exact dvd_zero _
    · by_cases h : j.castSucc = i.castSucc
      · rw [h, Pi.single_eq_same]
        have : j.val = i.val := by simpa using congrArg Fin.val h
        exact (pow_dvd_pow _ (by omega)).mul_right b
      · rw [Pi.single_eq_of_ne h]; exact dvd_zero _⟩ : LocalTupleSubalgebra F v p n)

private theorem co_single_val (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) (i : Fin n)
    (b : v.adicCompletionIntegers F) :
    (co_single F v p n i b).val =
      Pi.single i.castSucc ((p : v.adicCompletionIntegers F) ^ (i.val + 1) * b) := rfl

private theorem co_single_mem (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) (i : Fin n)
    (b : v.adicCompletionIntegers F) :
    co_single F v p n i b ∈ localTupleAugmentationIdeal F v p n := by
  change (co_single F v p n i b).val (Fin.last n) = 0
  rw [co_single_val, Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne']

end TupleIdealHelpers

/-- Paper: Complete B.3.3, proof of Proposition B.3.3.1, (B.3.3.3), p. 608. Explicit description
of the square of the tuple augmentation ideal: `J_n² = p²D × p⁴D × ⋯ × p^{2n} D × 0`. -/
theorem mem_localTupleAugmentationIdeal_sq_iff (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (a : LocalTupleRing F v p n) :
    a ∈ localTupleAugmentationIdeal F v p n ^ 2 ↔
      a.val (Fin.last n) = 0 ∧
        ∀ i : Fin n, ((p : v.adicCompletionIntegers F) ^ (2 * (i.val + 1))) ∣ a.val i.castSucc := by
  constructor
  · intro h
    rw [pow_two] at h
    refine Submodule.mul_induction_on h (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
    · have hx' := (mem_localTupleAugmentationIdeal_iff F v p n x).mp hx
      have hy' := (mem_localTupleAugmentationIdeal_iff F v p n y).mp hy
      refine ⟨?_, fun i ↦ ?_⟩
      · change x.val (Fin.last n) * y.val (Fin.last n) = 0
        rw [hx'.1, zero_mul]
      · change _ ∣ x.val i.castSucc * y.val i.castSucc
        rw [two_mul, pow_add]
        exact mul_dvd_mul (hx'.2 i) (hy'.2 i)
    · refine ⟨?_, fun i ↦ dvd_add (hx.2 i) (hy.2 i)⟩
      change x.val (Fin.last n) + y.val (Fin.last n) = 0
      rw [hx.1, hy.1, add_zero]
  · rintro ⟨h0, hd⟩
    choose b hb using hd
    have hsum : a = ∑ i : Fin n, co_single F v p n i 1 * co_single F v p n i (b i) := by
      apply Subtype.ext
      funext j
      have hcoe : (∑ i : Fin n, co_single F v p n i 1 * co_single F v p n i (b i)).val j =
          ∑ i : Fin n, (co_single F v p n i 1).val j * (co_single F v p n i (b i)).val j := by
        have h1 := map_sum ((Pi.evalRingHom (fun _ : Fin (n + 1) ↦ v.adicCompletionIntegers F) j).comp
          (LocalTupleSubalgebra F v p n).val.toRingHom)
          (fun i ↦ (co_single F v p n i 1 * co_single F v p n i (b i) :
            LocalTupleSubalgebra F v p n)) Finset.univ
        exact h1
      refine Eq.trans ?_ hcoe.symm
      simp only [co_single_val]
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [h0]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne', zero_mul]
      · rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, Pi.single_eq_same, hb j]; ring
        · intro i _ hij
          rw [Pi.single_eq_of_ne (fun h ↦ hij (Fin.castSucc_injective n h).symm), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
    rw [hsum, pow_two]
    exact Ideal.sum_mem _ fun i _ ↦
      Ideal.mul_mem_mul (co_single_mem F v p n i 1) (co_single_mem F v p n i (b i))

section ExactTupleHelpers

variable (F : Type u) [Field F] [NumberField F]

/-- If the ray class group is trivial, the unit group of the Deligne–Ribet monoid is trivial. -/
private theorem coE_units_subsingleton (I : (Ideal (𝓞 F))⁰)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (h : Subsingleton (RayClassGroup I S)) :
    Subsingleton (DeligneRibet I S)ˣ := by
  obtain ⟨e, -⟩ := exists_rayClassGroupEquivDeligneRibetUnits F I S
  exact e.symm.injective.subsingleton

/-- Values of elements of `R(𝔣)` lie in `A` when the Galois action is trivial. -/
private theorem coE_value_mem (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    [Subsingleton (DeligneRibet I S)ˣ] (f : IntegralRayClassAlgebra F Ω I S)
    (x : DeligneRibet I S) :
    ∃ a : 𝓞 F, algebraMap F Ω (a : F) = f.toGeneric.toFun x := by
  have : CharZero F := inferInstance
  have : IsGalois F Ω := inferInstance
  have hfix (σ : Gal(Ω/F)) : σ (f.toGeneric.toFun x) = f.toGeneric.toFun x := by
    have h := f.toGeneric.property σ x
    rw [Subsingleton.elim (deligneRibetGaloisHom F Ω I S σ) 1, Units.val_one, one_mul] at h
    exact h.symm
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) _).mpr hfix
  let ev : GenericRayClassAlgebra F Ω I S →+* Ω :=
    (Pi.evalRingHom (fun _ : DeligneRibet I S ↦ Ω) x).comp
      (genericRayClassSubalgebra F Ω I S).val.toRingHom
  have hint : IsIntegral (𝓞 F) (algebraMap F Ω a) := by
    rw [ha]
    refine IsIntegral.map_of_comp_eq (RingHom.id (𝓞 F)) ev ?_
      ((integralRayClassOrder_spec F Ω I S).1.1 f.toGeneric f.property)
    rfl
  have hint' : IsIntegral (𝓞 F) a :=
    isIntegral_algebraMap_iff.mp hint
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  exact ⟨b, by rw [← ha, ← hb]⟩

/-- Evaluation at a point of the Deligne–Ribet monoid, as a map `R(𝔣) → A`. -/
private def coE_ev (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    [Subsingleton (DeligneRibet I S)ˣ] (x : DeligneRibet I S) :
    IntegralRayClassAlgebra F Ω I S →ₐ[𝓞 F] 𝓞 F :=
  have hinj : Function.Injective ((algebraMap F Ω).comp (algebraMap (𝓞 F) F)) :=
    (algebraMap F Ω).injective.comp RingOfIntegers.coe_injective
  { toFun := fun f ↦ (coE_value_mem F Ω I S f x).choose
    map_one' := hinj (((coE_value_mem F Ω I S 1 x).choose_spec).trans
      (map_one ((algebraMap F Ω).comp (algebraMap (𝓞 F) F))).symm)
    map_zero' := hinj (((coE_value_mem F Ω I S 0 x).choose_spec).trans
      (map_zero ((algebraMap F Ω).comp (algebraMap (𝓞 F) F))).symm)
    map_mul' := fun f g ↦ hinj (((coE_value_mem F Ω I S (f * g) x).choose_spec).trans
      ((congrArg₂ (· * ·) (coE_value_mem F Ω I S f x).choose_spec
        (coE_value_mem F Ω I S g x).choose_spec).symm.trans
        (map_mul ((algebraMap F Ω).comp (algebraMap (𝓞 F) F)) _ _).symm))
    map_add' := fun f g ↦ hinj (((coE_value_mem F Ω I S (f + g) x).choose_spec).trans
      ((congrArg₂ (· + ·) (coE_value_mem F Ω I S f x).choose_spec
        (coE_value_mem F Ω I S g x).choose_spec).symm.trans
        (map_add ((algebraMap F Ω).comp (algebraMap (𝓞 F) F)) _ _).symm))
    commutes' := fun a ↦ hinj (coE_value_mem F Ω I S
      (algebraMap (𝓞 F) (IntegralRayClassAlgebra F Ω I S) a) x).choose_spec }

private theorem coE_ev_spec (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (I : (Ideal (𝓞 F))⁰) (S : Set {τ : InfinitePlace F // τ.IsReal})
    [Subsingleton (DeligneRibet I S)ˣ] (x : DeligneRibet I S)
    (f : IntegralRayClassAlgebra F Ω I S) :
    algebraMap F Ω (coE_ev F Ω I S x f : F) = f.toGeneric.toFun x :=
  (coE_value_mem F Ω I S f x).choose_spec

private theorem coE_ev_ext (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {I J : (Ideal (𝓞 F))⁰} (S : Set {τ : InfinitePlace F // τ.IsReal})
    [Subsingleton (DeligneRibet I S)ˣ] [Subsingleton (DeligneRibet J S)ˣ]
    (x : DeligneRibet I S) (y : DeligneRibet J S)
    (f : IntegralRayClassAlgebra F Ω I S) (g : IntegralRayClassAlgebra F Ω J S)
    (h : f.toGeneric.toFun x = g.toGeneric.toFun y) :
    coE_ev F Ω I S x f = coE_ev F Ω J S y g := by
  refine RingOfIntegers.coe_injective ((algebraMap F Ω).injective ?_)
  exact (coE_ev_spec F Ω I S x f).trans (h.trans (coE_ev_spec F Ω J S y g).symm)

section LocalFacts

variable (v : HeightOneSpectrum (𝓞 F)) (p : ℕ) [Fact p.Prime]
  (e : v.adicCompletionIntegers F ≃+* ℤ_[p])

include e

private theorem coE_dvd_of_not_isUnit {d : v.adicCompletionIntegers F} (h : ¬ IsUnit d) :
    (p : v.adicCompletionIntegers F) ∣ d := by
  have h1 : ¬ IsUnit (e d) := fun h' ↦ h ((MulEquiv.isUnit_map e).mp h')
  have h2 : e d ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).mpr h1
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨e.symm c, e.injective ?_⟩
  rw [hc, map_mul, map_natCast, e.apply_symm_apply]

private theorem coE_dvd_pow_sub (d : v.adicCompletionIntegers F) :
    (p : v.adicCompletionIntegers F) ∣ d - d ^ p := by
  have h2 : e d - e d ^ p ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨e.symm c, e.injective ?_⟩
  rw [map_sub, map_pow, hc, map_mul, map_natCast, e.apply_symm_apply]

private theorem coE_dvd_algebraMap {a : 𝓞 F} (ha : a ∈ v.asIdeal) :
    (p : v.adicCompletionIntegers F) ∣ algebraMap (𝓞 F) (v.adicCompletionIntegers F) a := by
  refine coE_dvd_of_not_isUnit F v p e fun h ↦ ?_
  have h1 := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h
  have h2 : Valued.v (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a).val =
      v.valuation F (algebraMap (𝓞 F) F a) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation v a
  rw [h2] at h1
  exact absurd h1 ((HeightOneSpectrum.valuation_lt_one_iff_mem v a).mpr ha).ne

private theorem coE_absNorm : Ideal.absNorm v.asIdeal = p := by
  let f : 𝓞 F →+* ZMod p := PadicInt.toZMod.comp
    (e.toRingHom.comp (algebraMap (𝓞 F) (v.adicCompletionIntegers F)))
  have hker : RingHom.ker f = v.asIdeal := by
    refine (v.isMaximal.eq_of_le (RingHom.ker_ne_top f) fun a ha ↦ ?_).symm
    obtain ⟨c, hc⟩ := coE_dvd_algebraMap F v p e ha
    rw [RingHom.mem_ker]
    change PadicInt.toZMod (e (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a)) = 0
    rw [hc, map_mul, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero, zero_mul]
  have hq : (𝓞 F ⧸ RingHom.ker f) ≃+* ZMod p :=
    RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hker, Nat.card_congr hq.toEquiv,
    Nat.card_zmod]

end LocalFacts


section Coordinates

variable (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F))

/-- The base change to `D` of evaluation at a point. -/
private def coE_coord (I : (Ideal (𝓞 F))⁰) [Subsingleton (DeligneRibet I S)ˣ]
    (x : DeligneRibet I S) :
    (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S)
      →ₐ[v.adicCompletionIntegers F] v.adicCompletionIntegers F :=
  Algebra.TensorProduct.lift (AlgHom.id _ _)
    ((Algebra.ofId (𝓞 F) (v.adicCompletionIntegers F)).comp (coE_ev F Ω I S x))
    fun _ _ ↦ Commute.all _ _

private theorem coE_coord_tmul (I : (Ideal (𝓞 F))⁰) [Subsingleton (DeligneRibet I S)ˣ]
    (x : DeligneRibet I S) (d : v.adicCompletionIntegers F)
    (r : IntegralRayClassAlgebra F Ω I S) :
    coE_coord F Ω S v I x (d ⊗ₜ[𝓞 F] r) =
      d * algebraMap (𝓞 F) (v.adicCompletionIntegers F) (coE_ev F Ω I S x r) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The base change to `D` of the Frobenius lift at `𝔭`. -/
private def coE_psi (I : (Ideal (𝓞 F))⁰) :
    (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S)
      →ₐ[v.adicCompletionIntegers F]
      (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S) :=
  Algebra.TensorProduct.map (AlgHom.id _ _) ((integralRayClassLambda F Ω I S).psi (primeIdeal v))

private theorem coE_coord_psi (I : (Ideal (𝓞 F))⁰) [Subsingleton (DeligneRibet I S)ˣ]
    (i : ℕ) (x : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S) :
    coE_coord F Ω S v I (DeligneRibet.mk I S (primeIdeal v) ^ i) (coE_psi F Ω S v I x) =
      coE_coord F Ω S v I (DeligneRibet.mk I S (primeIdeal v) ^ (i + 1)) x := by
  refine x.inductionOn (fun d r ↦ ?_) fun a b ha hb ↦ ?_
  · rw [coE_psi, Algebra.TensorProduct.map_tmul, coE_coord_tmul, coE_coord_tmul, AlgHom.id_apply]
    congr 2
    refine coE_ev_ext F Ω S _ _ _ _ ?_
    have h : ((integralRayClassLambda F Ω I S).psi (primeIdeal v) r).toGeneric =
        genericRayClassPsi F Ω I S (primeIdeal v) r.toGeneric :=
      (integralRayClassOrder_spec F Ω I S).1.2.choose_spec (primeIdeal v) r
    rw [h, pow_succ']
    rfl
  · rw [map_add, map_add, map_add, ha, hb]

private theorem coE_frobenius (p : ℕ) [hp : Fact p.Prime]
    (e : v.adicCompletionIntegers F ≃+* ℤ_[p]) (I : (Ideal (𝓞 F))⁰)
    (x : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S) :
    coE_psi F Ω S v I x - x ^ p ∈ Ideal.span
      {(p : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S)} := by
  let D := v.adicCompletionIntegers F
  let R := IntegralRayClassAlgebra F Ω I S
  let T := D ⊗[𝓞 F] R
  have hD {d : D} (hd : (p : D) ∣ d) : d ⊗ₜ[𝓞 F] (1 : R) ∈ Ideal.span {(p : T)} := by
    obtain ⟨c, rfl⟩ := hd
    refine Ideal.mem_span_singleton.mpr ⟨c ⊗ₜ[𝓞 F] (1 : R), ?_⟩
    have h := map_mul (algebraMap D T) (p : D) c
    rw [map_natCast] at h
    exact h
  have hR {r : R} (hr : r ∈ v.asIdeal.map (algebraMap (𝓞 F) R)) :
      (1 : D) ⊗ₜ[𝓞 F] r ∈ Ideal.span {(p : T)} := by
    have h := Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeRight : R →ₐ[𝓞 F] D ⊗[𝓞 F] R).toRingHom hr
    rw [Ideal.map_map] at h
    refine Ideal.map_le_iff_le_comap.mpr (fun a ha ↦ ?_) h
    have h1 : (1 : D) ⊗ₜ[𝓞 F] (algebraMap (𝓞 F) R a) =
        algebraMap (𝓞 F) D a ⊗ₜ[𝓞 F] (1 : R) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    change (1 : D) ⊗ₜ[𝓞 F] (algebraMap (𝓞 F) R a) ∈ Ideal.span {(p : T)}
    rw [h1]
    exact hD (coE_dvd_algebraMap F v p e ha)
  refine x.inductionOn (fun d r ↦ ?_) fun a b ha hb ↦ ?_
  · have hfrob := (integralRayClassLambda F Ω I S).frobenius v r
    rw [coE_absNorm F v p e] at hfrob
    rw [coE_psi, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_pow]
    have h : d ⊗ₜ[𝓞 F] (integralRayClassLambda F Ω I S).psi (primeIdeal v) r -
        (d ^ p) ⊗ₜ[𝓞 F] (r ^ p) =
        ((1 : D) ⊗ₜ[𝓞 F] (integralRayClassLambda F Ω I S).psi (primeIdeal v) r) *
          ((d - d ^ p) ⊗ₜ[𝓞 F] (1 : R)) +
        ((d ^ p) ⊗ₜ[𝓞 F] (1 : R)) *
          ((1 : D) ⊗ₜ[𝓞 F] ((integralRayClassLambda F Ω I S).psi (primeIdeal v) r - r ^ p)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        mul_one, one_mul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hD (coE_dvd_pow_sub F v p e d)))
      (Ideal.mul_mem_left _ _ (hR hfrob))
  · obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out a b
    have h : coE_psi F Ω S v I (a + b) - (a + b) ^ p =
        (coE_psi F Ω S v I a - a ^ p) + (coE_psi F Ω S v I b - b ^ p) - p * (a * b * r) := by
      rw [hr, map_add]
      ring
    rw [h]
    exact Ideal.sub_mem _ (Ideal.add_mem _ ha hb)
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

private theorem coE_congr (p : ℕ) [hp : Fact p.Prime]
    (e : v.adicCompletionIntegers F ≃+* ℤ_[p]) (I : (Ideal (𝓞 F))⁰)
    [Subsingleton (DeligneRibet I S)ˣ] (i : ℕ) :
    ∀ x : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S,
      (p : v.adicCompletionIntegers F) ^ (i + 1) ∣
        coE_coord F Ω S v I (DeligneRibet.mk I S (primeIdeal v) ^ (i + 1)) x -
          coE_coord F Ω S v I (DeligneRibet.mk I S (primeIdeal v) ^ i) x := by
  let E (j : ℕ) := coE_coord F Ω S v I (DeligneRibet.mk I S (primeIdeal v) ^ j)
  have hE (x : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω I S) :
      ∃ δ, ∀ j, E (j + 1) x - E j x ^ p = p * E j δ := by
    obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton.mp (coE_frobenius F Ω S v p e I x)
    refine ⟨δ, fun j ↦ ?_⟩
    have h := congrArg (E j) hδ
    rw [map_sub, map_pow, map_mul, map_natCast] at h
    rw [← h]
    exact congrArg (· - E j x ^ p) (coE_coord_psi F Ω S v I j x).symm
  induction i with
  | zero =>
    intro x
    obtain ⟨δ, hδ⟩ := hE x
    have h : E 1 x - E 0 x = p * E 0 δ - (E 0 x - E 0 x ^ p) := by
      rw [← hδ 0]
      ring
    change (p : v.adicCompletionIntegers F) ^ (0 + 1) ∣ E 1 x - E 0 x
    rw [h, zero_add, pow_one]
    exact dvd_sub (dvd_mul_right _ _) (coE_dvd_pow_sub F v p e _)
  | succ i ih =>
    intro x
    obtain ⟨δ, hδ⟩ := hE x
    have h : E (i + 1 + 1) x - E (i + 1) x =
        (E (i + 1) x ^ p - E i x ^ p) + p * (E (i + 1) δ - E i δ) := by
      linear_combination hδ (i + 1) - hδ i
    change (p : v.adicCompletionIntegers F) ^ (i + 1 + 1) ∣ E (i + 1 + 1) x - E (i + 1) x
    rw [h]
    refine dvd_add ?_ ?_
    · have hi : (p : v.adicCompletionIntegers F) ^ (i + 1) ∣ E (i + 1) x - E i x := ih x
      rw [← Commute.geom_sum₂_mul (Commute.all _ _), pow_succ']
      refine mul_dvd_mul ?_ hi
      exact (dvd_geom_sum₂_iff_of_dvd_sub ((dvd_pow_self _ (Nat.succ_ne_zero i)).trans hi)).mpr
        (dvd_mul_right _ _)
    · rw [pow_succ']
      exact mul_dvd_mul_left _ (ih δ)

end Coordinates


section Assembly

variable (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F))

/-- An element of `R(𝔣_n)` is the sum of its values on the index strata. -/
private theorem coE_toGeneric_eq_sum (n : ℕ) [Subsingleton (DeligneRibet (towerModulus v n) S)ˣ]
    (r : IntegralRayClassAlgebra F Ω (towerModulus v n) S) :
    r.toGeneric = ∑ i : Fin (n + 1),
      coE_ev F Ω (towerModulus v n) S
        (DeligneRibet.mk (towerModulus v n) S (primeIdeal v) ^ i.val) r •
        indexIdempotent F Ω S v n i := by
  refine Subtype.ext (funext fun s ↦ ?_)
  let ev : GenericRayClassAlgebra F Ω (towerModulus v n) S →ₐ[F] Ω :=
    (Pi.evalAlgHom F (fun _ : DeligneRibet (towerModulus v n) S ↦ Ω) s).comp
      (genericRayClassSubalgebra F Ω (towerModulus v n) S).val
  change ev r.toGeneric = ev _
  obtain ⟨u, hu⟩ := (drIndex_eq_iff_exists_unit F S v n s _).mp rfl
  rw [Subsingleton.elim u 1, Units.val_one, mul_one] at hu
  rw [map_sum, Finset.sum_eq_single (drIndex F S v n s)]
  · have h1 : ev (indexIdempotent F Ω S v n (drIndex F S v n s)) = 1 := ite_eq_left rfl
    rw [Algebra.smul_def, map_mul, h1, mul_one]
    have h2 := coE_ev_spec F Ω (towerModulus v n) S
      (DeligneRibet.mk (towerModulus v n) S (primeIdeal v) ^ (drIndex F S v n s).val) r
    rw [← hu] at h2 ⊢
    exact h2.symm.trans (ev.commutes _).symm
  · intro j _ hj
    have h1 : ev (indexIdempotent F Ω S v n j) = 0 := ite_eq_right (Ne.symm hj)
    rw [Algebra.smul_def, map_mul, h1, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private theorem coE_completedToGeneric_eq (n : ℕ)
    [Subsingleton (DeligneRibet (towerModulus v n) S)ˣ]
    (x : CompletedRayClassAlgebra F Ω S v n) :
    completedToGeneric F Ω S v n x = indexTupleElem F Ω S v n fun i ↦
      coE_coord F Ω S v (towerModulus v n)
        (DeligneRibet.mk (towerModulus v n) S (primeIdeal v) ^ i.val) x := by
  refine TensorProduct.inductionOn x (fun d r ↦ ?_) fun a b ha hb ↦ ?_
  · change d ⊗ₜ[𝓞 F] r.toGeneric = ∑ i : Fin (n + 1), _ ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i
    rw [coE_toGeneric_eq_sum F Ω S v n r, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coE_coord_tmul, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
  · refine ((completedToGeneric F Ω S v n).map_add a b).trans ((congrArg₂ _ ha hb).trans ?_)
    rw [← map_add]
    exact congrArg _ (funext fun i ↦ (map_add _ _ _).symm)

private theorem coE_unitLevel_eq_one [Subsingleton (DeligneRibet (1 : (Ideal (𝓞 F))⁰) S)ˣ]
    (s : DeligneRibet (1 : (Ideal (𝓞 F))⁰) S) : s = 1 := by
  obtain ⟨c, rfl⟩ := DeligneRibet.mk_surjective 1 S s
  obtain ⟨e, he⟩ := exists_rayClassGroupEquivDeligneRibetUnits F 1 S
  rw [← he c isCoprime_one_right, Subsingleton.elim (e _) 1, Units.val_one]

/-- With trivial ray class group, `R(𝔯) = A`. -/
private def coE_unitEquiv [Subsingleton (DeligneRibet (1 : (Ideal (𝓞 F))⁰) S)ˣ] :
    IntegralRayClassAlgebra F Ω 1 S ≃ₐ[𝓞 F] 𝓞 F :=
  AlgEquiv.ofBijective (coE_ev F Ω 1 S 1) ⟨fun f g h ↦ by
    refine Subtype.ext (Subtype.ext (funext fun s ↦ ?_))
    rw [coE_unitLevel_eq_one F S s]
    have h' := congrArg (fun a : 𝓞 F ↦ algebraMap F Ω (a : F)) h
    exact (coE_ev_spec F Ω 1 S 1 f).symm.trans (h'.trans (coE_ev_spec F Ω 1 S 1 g)),
    fun a ↦ ⟨algebraMap (𝓞 F) _ a, (coE_ev F Ω 1 S 1).commutes a⟩⟩

private def coE_baseEquiv [Subsingleton (DeligneRibet (1 : (Ideal (𝓞 F))⁰) S)ˣ] :
    (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω 1 S)
      ≃ₐ[v.adicCompletionIntegers F] v.adicCompletionIntegers F :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (coE_unitEquiv F Ω S)).trans
    (Algebra.TensorProduct.rid (𝓞 F) (v.adicCompletionIntegers F) (v.adicCompletionIntegers F))

private theorem coE_baseEquiv_augmentation (n : ℕ)
    [Subsingleton (DeligneRibet (1 : (Ideal (𝓞 F))⁰) S)ˣ]
    [Subsingleton (DeligneRibet (towerModulus v n) S)ˣ]
    (x : CompletedRayClassAlgebra F Ω S v n) :
    coE_baseEquiv F Ω S v (completedAugmentation F Ω S v n x) =
      coE_coord F Ω S v (towerModulus v n)
        (DeligneRibet.mk (towerModulus v n) S (primeIdeal v) ^ n) x := by
  refine TensorProduct.inductionOn x (fun d r ↦ ?_) fun a b ha hb ↦ ?_
  · rw [coE_coord_tmul, mul_comm, ← Algebra.smul_def]
    change coE_ev F Ω 1 S 1 (integralRayClassAugmentation F Ω (towerModulus v n) S r) • d = _
    congr 1
    refine coE_ev_ext F Ω S _ _ _ _ ?_
    change r.toGeneric.toFun (deligneRibetMulMap F (unitIdeal_dvd (towerModulus v n)) S 1) = _
    congr 1
    have hcof : idealDiv (towerModulus v n) 1 (unitIdeal_dvd (towerModulus v n)) =
        towerModulus v n := by
      simpa only [one_mul] using mul_idealDiv (towerModulus v n) 1 (unitIdeal_dvd _)
    rw [← map_one (DeligneRibet.mk 1 S), deligneRibetMulMap_mk, hcof, mul_one, towerModulus,
      map_pow]
  · refine (congrArg (coE_baseEquiv F Ω S v)
      ((completedAugmentation F Ω S v n).map_add a b)).trans ?_
    refine (map_add _ _ _).trans ((congrArg₂ _ ha hb).trans (map_add _ _ _).symm)

end Assembly

end ExactTupleHelpers

/-- Paper: Complete Proposition B.3.3.1 (`B:prop:exact`, first assertion), p. 608. Assuming
`Cl_𝔯(F) = 1`, `Â_𝔭 ≃ ℤ_p` with `p` odd, and `E_𝔯` dense in `Dˣ = ℤ_pˣ`, for every `n ≥ 1` the
completed ring `B_n` consists precisely of the tuples in `LocalTupleRing` (identifying `B_n` via
`completedToGeneric` with `indexTupleElem`), with augmentation given by the last entry `a ↦ a_n`. -/
theorem completedRayClassAlgebra_iso_localTupleRing (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S))
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits F S v)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : LocalTupleRing F v p n ≃ₐ[v.adicCompletionIntegers F]
        CompletedRayClassAlgebra F Ω S v n)
      (e₀ : (v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω 1 S)
        ≃ₐ[v.adicCompletionIntegers F] v.adicCompletionIntegers F),
      (∀ a : LocalTupleRing F v p n,
        completedToGeneric F Ω S v n (e a) = indexTupleElem F Ω S v n a.val) ∧
      (∀ a : LocalTupleRing F v p n,
        e₀ (completedAugmentation F Ω S v n (e a)) = localTupleAugmentation F v p n a) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ε⟩ := id hD
  have hu1 : Subsingleton (DeligneRibet (1 : (Ideal (𝓞 F))⁰) S)ˣ :=
    coE_units_subsingleton F 1 S hcl
  have hun : Subsingleton (DeligneRibet (towerModulus v n) S)ˣ :=
    coE_units_subsingleton F _ S (rayClassGroup_tower_subsingleton_of_dense F S v hcl hdense n)
  let E (i : ℕ) := coE_coord F Ω S v (towerModulus v n)
    (DeligneRibet.mk (towerModulus v n) S (primeIdeal v) ^ i)
  let g : CompletedRayClassAlgebra F Ω S v n →ₐ[v.adicCompletionIntegers F]
      LocalTupleRing F v p n :=
    { toFun := fun x ↦ (⟨fun i ↦ E i.val x, fun i ↦
        coE_congr F Ω S v p ε (towerModulus v n) i.val x⟩ : LocalTupleSubalgebra F v p n)
      map_one' := Subtype.ext (funext fun i ↦ map_one (E i.val))
      map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ map_mul (E i.val) x y)
      map_zero' := Subtype.ext (funext fun i ↦ map_zero (E i.val))
      map_add' := fun x y ↦ Subtype.ext (funext fun i ↦ map_add (E i.val) x y)
      commutes' := fun c ↦ Subtype.ext (funext fun i ↦ (E i.val).commutes c) }
  have hg (x : CompletedRayClassAlgebra F Ω S v n) :
      completedToGeneric F Ω S v n x = indexTupleElem F Ω S v n (g x).val :=
    coE_completedToGeneric_eq F Ω S v n x
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy ↦ completedToGeneric_injective F Ω S v n ?_, fun a ↦ ?_⟩
    · rw [hg, hg, hxy]
    · obtain ⟨x, hx⟩ := completedRayClassAlgebra_contains_localTuple F Ω S v p n hp hv hD a
      exact ⟨x, Subtype.ext (indexTupleElem_injective F Ω S v n ((hg x).symm.trans hx))⟩
  have hge (a : LocalTupleRing F v p n) : g ((AlgEquiv.ofBijective g hbij).symm a) = a :=
    (AlgEquiv.ofBijective g hbij).apply_symm_apply a
  refine ⟨(AlgEquiv.ofBijective g hbij).symm, coE_baseEquiv F Ω S v, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hg, hge]
  · rw [coE_baseEquiv_augmentation]
    exact congrArg (fun b : LocalTupleRing F v p n ↦ b.val (Fin.last n)) (hge a)

section ConormalAlgebraHelpers

/-- A parametrization of an ideal by tuples that detects its square computes the conormal
module. -/
private theorem coG_cotangent_equiv {D B : Type*} [CommRing D] [CommRing B] [Algebra D B]
    (p : D) (n : ℕ) (J : Ideal B) (s : (Fin n → D) →ₗ[D] B) (hs : ∀ b, s b ∈ J)
    (hsurj : ∀ x ∈ J, ∃ b, s b = x)
    (hsq : ∀ b, s b ∈ J ^ 2 ↔ ∀ i : Fin n, p ^ (i.val + 1) ∣ b i) :
    Nonempty (J.Cotangent ≃ₗ[D] (∀ i : Fin n, D ⧸ Ideal.span {p ^ (i.val + 1)})) := by
  let s' : (Fin n → D) →ₗ[D] J.restrictScalars D := s.codRestrict (J.restrictScalars D) hs
  let t : J.restrictScalars D →ₗ[D] J.Cotangent := J.toCotangent.restrictScalars D
  let g : (Fin n → D) →ₗ[D] J.Cotangent := t.comp s'
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := J.toCotangent_surjective y
    obtain ⟨b, rfl⟩ := hsurj x hx
    exact ⟨b, rfl⟩
  have hker : LinearMap.ker g =
      Submodule.pi Set.univ (fun i : Fin n ↦ Ideal.span {p ^ (i.val + 1)}) := by
    ext b
    rw [LinearMap.mem_ker]
    refine (J.toCotangent_eq_zero ⟨s b, hs b⟩).trans ((hsq b).trans ?_)
    rw [Submodule.mem_pi]
    exact ⟨fun h i _ ↦ Ideal.mem_span_singleton.mpr (h i),
      fun h i ↦ Ideal.mem_span_singleton.mp (h i trivial)⟩
  exact ⟨(g.quotKerEquivOfSurjective hg).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (Submodule.quotientPi fun i : Fin n ↦ Ideal.span {p ^ (i.val + 1)}))⟩

/-- The fibre of a module over a residue field, computed from a surjection onto a standard
vector space whose kernel lies in the maximal ideal times the module. -/
private theorem coG_finrank_fibre {B k M : Type*} [CommRing B] [Field k] [Algebra B k]
    [AddCommGroup M] [Module B M] (n : ℕ) (hk : Function.Surjective (algebraMap B k))
    (f : M →ₗ[B] (Fin n → k)) (hf : Function.Surjective f)
    (hker : ∀ m, f m = 0 → ∃ (c : B) (m' : M), algebraMap B k c = 0 ∧ m = c • m') :
    Module.finrank k (k ⊗[B] M) = n := by
  let g : k ⊗[B] M →ₗ[k] (Fin n → k) := f.liftBaseChange k
  have hg1 (m : M) : g ((1 : k) ⊗ₜ[B] m) = f m := by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  have hrep (x : k ⊗[B] M) : ∃ m : M, x = (1 : k) ⊗ₜ[B] m := by
    induction x using TensorProduct.inductionOn with
    | tmul c m =>
      obtain ⟨b, rfl⟩ := hk c
      exact ⟨b • m, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hy
      exact ⟨m + m', (TensorProduct.tmul_add _ _ _).symm⟩
  have hinj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_
    obtain ⟨m, rfl⟩ := hrep x
    rw [hg1] at hx
    obtain ⟨c, m', hc, rfl⟩ := hker m hx
    rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, hc, TensorProduct.zero_tmul]
  have hsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨m, rfl⟩ := hf y
    exact ⟨_, hg1 m⟩
  rw [(LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

end ConormalAlgebraHelpers

section TupleConormalHelpers

variable (F : Type u) [Field F] [NumberField F]

/-- The entries of the tuple `(p b_0, p² b_1, …, pⁿ b_{n-1}, 0)`. -/
private def coG_entry {D : Type*} [CommRing D] (p : D) (n : ℕ) (b : Fin n → D)
    (j : Fin (n + 1)) : D :=
  if h : j.val < n then p ^ (j.val + 1) * b ⟨j.val, h⟩ else 0

private theorem coG_entry_dvd {D : Type*} [CommRing D] (p : D) (n : ℕ) (b : Fin n → D)
    (j : Fin (n + 1)) (m : ℕ) (hm : m ≤ j.val + 1) : p ^ m ∣ coG_entry p n b j := by
  unfold coG_entry
  split_ifs with h
  · exact (pow_dvd_pow _ hm).trans (dvd_mul_right _ _)
  · exact dvd_zero _

/-- The tuple `(p b_0, p² b_1, …, pⁿ b_{n-1}, 0)`. -/
private def coG_tuple (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    (Fin n → v.adicCompletionIntegers F) →ₗ[v.adicCompletionIntegers F] LocalTupleRing F v p n where
  toFun b := (⟨coG_entry (p : v.adicCompletionIntegers F) n b, fun i ↦
      dvd_sub (coG_entry_dvd _ n b i.succ _ (Nat.le_succ _))
        (coG_entry_dvd _ n b i.castSucc _ le_rfl)⟩ : LocalTupleSubalgebra F v p n)
  map_add' b c := Subtype.ext <| funext fun j ↦ by
    change coG_entry _ n (b + c) j = coG_entry _ n b j + coG_entry _ n c j
    unfold coG_entry
    split_ifs
    · rw [Pi.add_apply, mul_add]
    · rw [add_zero]
  map_smul' c b := Subtype.ext <| funext fun j ↦ by
    change coG_entry _ n (c • b) j = c * coG_entry _ n b j
    unfold coG_entry
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · rw [mul_zero]

private theorem coG_tuple_castSucc (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (b : Fin n → v.adicCompletionIntegers F) (i : Fin n) :
    (coG_tuple F v p n b).val i.castSucc =
      (p : v.adicCompletionIntegers F) ^ (i.val + 1) * b i :=
  dite_eq_left i.isLt

private theorem coG_tuple_last (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (b : Fin n → v.adicCompletionIntegers F) :
    (coG_tuple F v p n b).val (Fin.last n) = 0 :=
  dite_eq_right (lt_irrefl n)

private theorem coG_natCast_ne_zero (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p])) :
    (p : v.adicCompletionIntegers F) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := hD
  intro h
  have := congrArg e h
  rw [map_natCast, map_zero] at this
  exact (PadicInt.prime_p (p := p)).ne_zero this

end TupleConormalHelpers

/-- Paper: Complete Proposition B.3.3.1 (`B:prop:exact`, second assertion), (B.3.3.1), p. 608.
Under the same hypotheses, for every `n ≥ 1`, `J_n / J_n² ≃ ⨁_{i=1}^n D / p^i D` as `D`-modules. -/
theorem completedConormal_iso_directSum_of_trivial_rayClass (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S))
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits F S v)) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((completedAugmentationIdeal F Ω S v n).Cotangent ≃ₗ[v.adicCompletionIntegers F]
      (∀ i : Fin n,
        v.adicCompletionIntegers F ⧸
          Ideal.span {((p : v.adicCompletionIntegers F) ^ (i.val + 1))})) := by
  obtain ⟨e, e₀, -, he₀⟩ := completedRayClassAlgebra_iso_localTupleRing F Ω S hcl p hp hp_odd v hv
    hD hdense n hn
  have hp0 := coG_natCast_ne_zero F v hp hD
  have hmem (a : LocalTupleRing F v p n) : e a ∈ completedAugmentationIdeal F Ω S v n ↔
      a ∈ localTupleAugmentationIdeal F v p n := by
    change completedAugmentation F Ω S v n (e a) = 0 ↔ localTupleAugmentation F v p n a = 0
    rw [← he₀, map_eq_zero_iff e₀ e₀.injective]
  have hcomap : (completedAugmentationIdeal F Ω S v n).comap e.toRingEquiv.toRingHom =
      localTupleAugmentationIdeal F v p n := Ideal.ext hmem
  have hJ : completedAugmentationIdeal F Ω S v n =
      (localTupleAugmentationIdeal F v p n).map e.toRingEquiv.toRingHom := by
    rw [← hcomap]
    exact (Ideal.map_comap_of_surjective e.toRingEquiv.toRingHom e.surjective _).symm
  have hsq (a : LocalTupleRing F v p n) : e a ∈ completedAugmentationIdeal F Ω S v n ^ 2 ↔
      a ∈ localTupleAugmentationIdeal F v p n ^ 2 := by
    rw [hJ, ← Ideal.map_pow]
    constructor
    · intro h
      obtain ⟨b, hb, hbe⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
      rwa [← e.injective hbe]
    · exact fun h ↦ Ideal.mem_map_of_mem e.toRingEquiv.toRingHom h
  refine coG_cotangent_equiv (p : v.adicCompletionIntegers F) n
    (completedAugmentationIdeal F Ω S v n) (e.toLinearMap.comp (coG_tuple F v p n))
    (fun b ↦ (hmem _).mpr ?_) (fun x hx ↦ ?_) (fun b ↦ (hsq _).trans ?_)
  · rw [mem_localTupleAugmentationIdeal_iff]
    exact ⟨coG_tuple_last F v p n b, fun i ↦ by
      rw [coG_tuple_castSucc]; exact dvd_mul_right _ _⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨h0, h1⟩ := (mem_localTupleAugmentationIdeal_iff F v p n a).mp ((hmem a).mp hx)
    choose b hb using h1
    refine ⟨b, congrArg e (Subtype.ext (funext fun j ↦ ?_))⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact (coG_tuple_last F v p n b).trans h0.symm
    · exact (coG_tuple_castSucc F v p n b i).trans (hb i).symm
  · rw [mem_localTupleAugmentationIdeal_sq_iff]
    have h (i : Fin n) : (p : v.adicCompletionIntegers F) ^ (2 * (i.val + 1)) ∣
        (coG_tuple F v p n b).val i.castSucc ↔ (p : v.adicCompletionIntegers F) ^ (i.val + 1) ∣ b i := by
      rw [coG_tuple_castSucc, two_mul, pow_add]
      exact mul_dvd_mul_iff_left (pow_ne_zero _ hp0)
    exact ⟨fun hb i ↦ (h i).mp (hb.2 i), fun hb ↦ ⟨coG_tuple_last F v p n b, fun i ↦ (h i).mpr (hb i)⟩⟩

section ConormalFibreHelpers

variable (F : Type u) [Field F] [NumberField F]

/-- A module over a ring acting through a residue field, with elementary divisors
`p, p², …, pⁿ` over the base, has `n`-dimensional fibre. -/
private theorem coG_finrank_of_equiv {D B k M : Type*} [CommRing D] [CommRing B] [Field k]
    [Algebra D B] [Algebra B k] [AddCommGroup M] [Module D M] [Module B M] [IsScalarTower D B M]
    (hdec : ∀ b : B, ∃ d : D, algebraMap B k b = algebraMap B k (algebraMap D B d) ∧
      ∀ m : M, b • m = d • m)
    (hk : ∀ c : k, ∃ d : D, algebraMap B k (algebraMap D B d) = c)
    (p : D) (hp : ∀ d : D, algebraMap B k (algebraMap D B d) = 0 ↔ p ∣ d) (n : ℕ)
    (E : M ≃ₗ[D] (∀ i : Fin n, D ⧸ Ideal.span {p ^ (i.val + 1)})) :
    Module.finrank k (k ⊗[B] M) = n := by
  let φ : D →+* k := (algebraMap B k).comp (algebraMap D B)
  have hφ (i : Fin n) (a : D) (ha : a ∈ Ideal.span {p ^ (i.val + 1)}) : φ a = 0 :=
    (hp a).mpr ((dvd_pow_self p (Nat.succ_ne_zero _)).trans (Ideal.mem_span_singleton.mp ha))
  let L (i : Fin n) : D ⧸ Ideal.span {p ^ (i.val + 1)} →+* k := Ideal.Quotient.lift _ φ (hφ i)
  have hL (i : Fin n) (d : D) (x : D ⧸ Ideal.span {p ^ (i.val + 1)}) :
      L i (d • x) = φ d * L i x := by
    rw [Algebra.smul_def, map_mul]
    rfl
  let f : M →ₗ[B] (Fin n → k) :=
    { toFun := fun m i ↦ L i (E m i)
      map_add' := fun m m' ↦ funext fun i ↦ by
        rw [map_add, Pi.add_apply, map_add, Pi.add_apply]
      map_smul' := fun b m ↦ funext fun i ↦ by
        obtain ⟨d, hd, hdm⟩ := hdec b
        rw [hdm, map_smul, Pi.smul_apply, hL, RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, hd]
        rfl }
  refine coG_finrank_fibre n (fun c ↦ ?_) f (fun y ↦ ?_) fun m hm ↦ ?_
  · obtain ⟨d, hd⟩ := hk c
    exact ⟨_, hd⟩
  · choose d hd using fun i ↦ hk (y i)
    refine ⟨E.symm fun i ↦ Ideal.Quotient.mk _ (d i), funext fun i ↦ ?_⟩
    change L i (E (E.symm _) i) = y i
    rw [E.apply_symm_apply]
    exact hd i
  · choose d hd using fun i ↦ Ideal.Quotient.mk_surjective (E m i)
    have h0 (i : Fin n) : p ∣ d i := by
      refine (hp _).mp ?_
      have h := congrFun hm i
      change L i (E m i) = 0 at h
      rw [← hd i] at h
      exact h
    choose c hc using h0
    refine ⟨algebraMap D B p, E.symm fun i ↦ Ideal.Quotient.mk _ (c i), (hp p).mpr dvd_rfl, ?_⟩
    rw [algebraMap_smul, ← map_smul, LinearEquiv.eq_symm_apply]
    funext i
    rw [← hd i, hc i, map_mul, Pi.smul_apply, Algebra.smul_def]
    rfl

/-- In a ring isomorphic to `ℤ_p`, every element outside `(p)` is a unit. -/
private theorem coG_isUnit (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (d : v.adicCompletionIntegers F) (hd : ¬ (p : v.adicCompletionIntegers F) ∣ d) : IsUnit d := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := hD
  by_contra hu
  have hu' : ¬ IsUnit (e d) := fun h ↦ hu ((MulEquiv.isUnit_map e).mp h)
  have hm : e d ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal _).mpr hu'
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  refine hd ⟨e.symm c, e.injective ?_⟩
  rw [hc, map_mul, map_natCast, e.apply_symm_apply]

end ConormalFibreHelpers

/-- Paper: Complete Proposition B.3.3.1 (`B:prop:exact`, third assertion), (B.3.3.1), p. 608.
Under the same hypotheses, for every `n ≥ 1` and the unique maximal ideal `𝔮` of `R(𝔯) ≃ A` lying
over `𝔭`, the conormal dimension is `d_𝔭(𝔭^n) = n`. -/
theorem conormalDim_eq_of_trivial_rayClass (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal})
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S))
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits F S v)) (n : ℕ) (hn : 1 ≤ n)
    (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) [q.IsMaximal]
    (hq : q.LiesOver v.asIdeal) :
    conormalDim F Ω S q (towerModulus v n) = n := by
  refine (conormalDim_eq_completed F Ω S v q hq n).trans ?_
  obtain ⟨E⟩ := completedConormal_iso_directSum_of_trivial_rayClass F Ω S hcl p hp hp_odd v hv hD
    hdense n hn
  obtain ⟨e, e₀, -, -⟩ := completedRayClassAlgebra_iso_localTupleRing F Ω S hcl p hp hp_odd v hv
    hD hdense n hn
  let : Field (IntegralRayClassAlgebra F Ω 1 S ⧸ q) := Ideal.Quotient.field q
  let : Algebra (CompletedRayClassAlgebra F Ω S v n) (IntegralRayClassAlgebra F Ω 1 S ⧸ q) :=
    ((completedBaseToResidue F Ω S v q hq).toRingHom.comp
      (completedAugmentation F Ω S v n).toRingHom).toAlgebra
  let π := completedBaseToResidue F Ω S v q hq
  have halg (b : CompletedRayClassAlgebra F Ω S v n) :
      algebraMap (CompletedRayClassAlgebra F Ω S v n) (IntegralRayClassAlgebra F Ω 1 S ⧸ q) b =
        π (completedAugmentation F Ω S v n b) := rfl
  have he₀ (y) : algebraMap (v.adicCompletionIntegers F) _ (e₀ y) = y :=
    e₀.injective (e₀.commutes (e₀ y))
  have halgD (d : v.adicCompletionIntegers F) :
      algebraMap (CompletedRayClassAlgebra F Ω S v n) (IntegralRayClassAlgebra F Ω 1 S ⧸ q)
        (algebraMap (v.adicCompletionIntegers F) _ d) =
        π (algebraMap (v.adicCompletionIntegers F) _ d) :=
    (halg _).trans (congrArg π ((completedAugmentation F Ω S v n).commutes d))
  have hp0 : algebraMap (CompletedRayClassAlgebra F Ω S v n)
      (IntegralRayClassAlgebra F Ω 1 S ⧸ q)
        (algebraMap (v.adicCompletionIntegers F) _ (p : v.adicCompletionIntegers F)) = 0 := by
    rw [map_natCast, map_natCast, ← map_natCast (Ideal.Quotient.mk q),
      Ideal.Quotient.eq_zero_iff_mem]
    have h1 : (p : 𝓞 F) ∈ v.asIdeal := by
      have := (Ideal.mem_of_liesOver v.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
        (Ideal.mem_span_singleton_self _)
      rwa [map_natCast] at this
    have h2 := (Ideal.mem_of_liesOver q v.asIdeal (p : 𝓞 F)).mp h1
    rwa [map_natCast] at h2
  refine coG_finrank_of_equiv (D := v.adicCompletionIntegers F) (fun b ↦ ?_) (fun c ↦ ?_)
    (p : v.adicCompletionIntegers F) (fun d ↦ ⟨fun h ↦ ?_, ?_⟩) n E
  · refine ⟨e₀ (completedAugmentation F Ω S v n b), ?_, fun m ↦ ?_⟩
    · rw [halgD, he₀, halg]
    · rw [← algebraMap_smul (CompletedRayClassAlgebra F Ω S v n)
        (e₀ (completedAugmentation F Ω S v n b)) m, ← sub_eq_zero, ← sub_smul]
      refine Ideal.Cotangent.smul_eq_zero_of_mem ?_ m
      change completedAugmentation F Ω S v n _ = 0
      rw [map_sub, AlgHom.commutes, he₀, sub_self]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨e₀ (1 ⊗ₜ[𝓞 F] x), ?_⟩
    rw [halgD, he₀]
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    rfl
  · by_contra hd
    have hu := ((coG_isUnit F v hp hD d hd).map (algebraMap (v.adicCompletionIntegers F)
      (CompletedRayClassAlgebra F Ω S v n))).map (algebraMap (CompletedRayClassAlgebra F Ω S v n)
        (IntegralRayClassAlgebra F Ω 1 S ⧸ q))
    exact hu.ne_zero h
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_mul, hp0, zero_mul]

section UnitPowerHelpers
variable {R : Type*} [CommRing R]

/-- First-order expansion: if `w ≡ 1` modulo `I` then `w ^ i ≡ 1 + i (w - 1)` modulo `I ^ 2`. -/
private theorem coH_pow_sub_mem (I : Ideal R) {w : R} (hw : w - 1 ∈ I) (i : ℕ) :
    w ^ i - 1 - i * (w - 1) ∈ I ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : w ^ (i + 1) - 1 - ((i + 1 : ℕ) : R) * (w - 1) =
        w * (w ^ i - 1 - i * (w - 1)) + i * ((w - 1) * (w - 1)) := by
      push_cast; ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul hw hw

/-- For odd `p ∈ I` and `w ≡ 1` modulo `I`, `1 + w + ⋯ + w ^ (p - 1) ≡ p` modulo `I ^ 2`. -/
private theorem coH_geom_sum_sub_mem (I : Ideal R) {p : ℕ} (hpo : Odd p) (hpI : (p : R) ∈ I) {w : R}
    (hw : w - 1 ∈ I) : (∑ i ∈ Finset.range p, w ^ i) - p ∈ I ^ 2 := by
  obtain ⟨k, hk⟩ := hpo
  have hs : (∑ i ∈ Finset.range p, (i : R)) = p * k := by
    rw [← Nat.cast_sum, ← Nat.cast_mul]
    congr 1
    have h := Finset.sum_range_id_mul_two p
    have h1 : p - 1 = 2 * k := by omega
    rw [h1] at h
    nlinarith
  have e : (∑ i ∈ Finset.range p, w ^ i) - p =
      (∑ i ∈ Finset.range p, (w ^ i - 1 - i * (w - 1))) + k * (p * (w - 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  rw [e]
  refine add_mem (Ideal.sum_mem _ fun i _ ↦ coH_pow_sub_mem I hw i) (Ideal.mul_mem_left _ _ ?_)
  rw [pow_two]
  exact Ideal.mul_mem_mul hpI hw

variable [IsDedekindDomain R] (P : Ideal R) [hP : P.IsPrime]

/-- The exact `P`-order of an element, read from the powers of `P` containing it. -/
private theorem coH_emult_iff (y : R) (m : ℕ) :
    emultiplicity P (Ideal.span {y}) = m ↔ y ∈ P ^ m ∧ y ∉ P ^ (m + 1) := by
  rw [emultiplicity_eq_coe, Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]

/-- Exact `P`-orders add under multiplication. -/
private theorem coH_mul_exact (hP0 : P ≠ ⊥) {a b : R} {m n : ℕ} (ha : a ∈ P ^ m ∧ a ∉ P ^ (m + 1))
    (hb : b ∈ P ^ n ∧ b ∉ P ^ (n + 1)) : a * b ∈ P ^ (m + n) ∧ a * b ∉ P ^ (m + n + 1) := by
  rw [← coH_emult_iff] at ha hb ⊢
  rw [← Ideal.span_singleton_mul_span_singleton,
    emultiplicity_mul (Ideal.prime_of_isPrime hP0 hP), ha, hb, Nat.cast_add]

/-- Every nonzero element has an exact `P`-order. -/
private theorem coH_exists_exact (hP0 : P ≠ ⊥) {y : R} (hy : y ≠ 0) :
    ∃ m : ℕ, y ∈ P ^ m ∧ y ∉ P ^ (m + 1) := by
  have hf : FiniteMultiplicity P (Ideal.span {y}) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP0 hP)
      (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
  exact ⟨multiplicity P (Ideal.span {y}), (coH_emult_iff P y _).mp hf.emultiplicity_eq_multiplicity⟩

/-- At an unramified odd prime, `w ↦ w ^ p` raises the order of `w - 1` by exactly one. -/
private theorem coH_pow_prime_exact (hP0 : P ≠ ⊥) {p : ℕ} (hpo : Odd p)
    (hp1 : (p : R) ∈ P) (hp2 : (p : R) ∉ P ^ 2)
    {w : R} {m : ℕ} (hm : 1 ≤ m) (hw : w - 1 ∈ P ^ m ∧ w - 1 ∉ P ^ (m + 1)) :
    w ^ p - 1 ∈ P ^ (m + 1) ∧ w ^ p - 1 ∉ P ^ (m + 1 + 1) := by
  have hwP : w - 1 ∈ P := Ideal.pow_le_self (by omega) hw.1
  have hs := coH_geom_sum_sub_mem P hpo hp1 hwP
  have hS : (∑ i ∈ Finset.range p, w ^ i) ∈ P ^ 1 ∧
      (∑ i ∈ Finset.range p, w ^ i) ∉ P ^ (1 + 1) := by
    constructor
    · rw [pow_one]
      have := add_mem (Ideal.pow_le_self two_ne_zero hs) hp1
      rwa [sub_add_cancel] at this
    · intro h
      apply hp2
      have := sub_mem h hs
      rwa [sub_sub_cancel] at this
  rw [← mul_geom_sum]
  exact coH_mul_exact P hP0 hw hS

/-- The order of `w ^ (p ^ k) - 1` is exactly `m + k`. -/
private theorem coH_pow_primePow_exact (hP0 : P ≠ ⊥) {p : ℕ} (hpo : Odd p)
    (hp1 : (p : R) ∈ P) (hp2 : (p : R) ∉ P ^ 2)
    {w : R} {m : ℕ} (hm : 1 ≤ m) (hw : w - 1 ∈ P ^ m ∧ w - 1 ∉ P ^ (m + 1)) (k : ℕ) :
    w ^ p ^ k - 1 ∈ P ^ (m + k) ∧ w ^ p ^ k - 1 ∉ P ^ (m + k + 1) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact coH_pow_prime_exact P hP0 hpo hp1 hp2 (hm.trans (Nat.le_add_right m k)) ih

/-- With prime residue field, an element of order `m` generates `P ^ m / P ^ (m + 1)`. -/
private theorem coH_exists_nat_correct (hP0 : P ≠ ⊥)
    (hsurj : ∀ d : R, ∃ j : ℕ, d + j ∈ P) {m : ℕ} {x y : R}
    (hx : x ∈ P ^ m) (hy : y ∈ P ^ m ∧ y ∉ P ^ (m + 1)) : ∃ j : ℕ, x + j * y ∈ P ^ (m + 1) := by
  obtain ⟨d, e, he, hde⟩ := Ideal.exists_mul_add_mem_pow_succ hP0 y x hy.1 hy.2 hx
  obtain ⟨j, hj⟩ := hsurj d
  refine ⟨j, ?_⟩
  rw [← hde, show y * d + e + j * y = y * (d + j) + e by ring]
  exact add_mem (by rw [pow_succ]; exact Ideal.mul_mem_mul hy.1 hj) he

/-- Every `a ≡ 1` modulo `P ^ m` is inverted by a power of `w` modulo each `P ^ (m + k)`. -/
private theorem coH_exists_pow_correct (hP0 : P ≠ ⊥) {p : ℕ} (hpo : Odd p)
    (hp1 : (p : R) ∈ P) (hp2 : (p : R) ∉ P ^ 2)
    (hsurj : ∀ d : R, ∃ j : ℕ, d + j ∈ P)
    {w : R} {m : ℕ} (hm : 1 ≤ m) (hw : w - 1 ∈ P ^ m ∧ w - 1 ∉ P ^ (m + 1))
    {a : R} (ha : a - 1 ∈ P ^ m) (k : ℕ) : ∃ j : ℕ, a * w ^ j - 1 ∈ P ^ (m + k) := by
  induction k with
  | zero => exact ⟨0, by simpa using ha⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    have hy := coH_pow_primePow_exact P hP0 hpo hp1 hp2 hm hw k
    obtain ⟨i, hi⟩ := coH_exists_nat_correct P hP0 hsurj hj hy
    refine ⟨j + p ^ k * i, ?_⟩
    have hle : (P ^ (m + k)) ^ 2 ≤ P ^ (m + k + 1) := by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega)
    have h1 := hle (coH_pow_sub_mem (P ^ (m + k)) hy.1 i)
    have h2 : (a * w ^ j - 1) * ((w ^ p ^ k) ^ i - 1) ∈ P ^ (m + k + 1) := by
      refine hle ?_
      rw [pow_two]
      refine Ideal.mul_mem_mul hj ?_
      obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one (w ^ p ^ k) i
      rw [hc]
      exact Ideal.mul_mem_right _ _ hy.1
    have e : a * w ^ (j + p ^ k * i) - 1 = (a * w ^ j - 1 + i * (w ^ p ^ k - 1)) +
        ((w ^ p ^ k) ^ i - 1 - i * (w ^ p ^ k - 1)) +
        (a * w ^ j - 1) * ((w ^ p ^ k) ^ i - 1) := by
      rw [pow_add, pow_mul]; ring
    rw [e, ← add_assoc m k 1]
    exact add_mem (add_mem hi h1) h2

end UnitPowerHelpers

section QuadraticFieldHelpers

variable {K : Type*} [Field K] [NumberField K]

/-- In a quadratic field, an integer `a` whose polynomial has fundamental discriminant generates
the ring of integers, and this discriminant is the discriminant of the field. -/
private theorem coH_basis (hd : Module.finrank ℚ K = 2) {a : 𝓞 K} {T N : ℤ}
    (ha : a ^ 2 = T * a + N) (hZ : ∀ n : ℤ, (n : 𝓞 K) ≠ a)
    (hy : ∀ y d : ℤ, y ^ 2 * d = T ^ 2 + 4 * N → d.IsFundamentalDiscr → y = 1 ∨ y = -1) :
    discr K = T ^ 2 + 4 * N ∧ (∀ z : 𝓞 K, ∃ m n : ℤ, z = m + n * a) ∧
      ∀ m n : ℤ, (m : 𝓞 K) + n * a = 0 → m = 0 ∧ n = 0 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  obtain ⟨A, B, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  have hdisc := NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr f.toRingEquiv
  have hD : discr K = B ^ 2 + 4 * A := hdisc.trans (QuadraticAlgebra.discr_def ..)
  have hf := congrArg f ha
  rw [map_pow, map_add, map_mul, map_intCast, map_intCast] at hf
  have hre := congrArg QuadraticAlgebra.re hf
  have him := congrArg QuadraticAlgebra.im hf
  simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
    Int.cast_id] at hre him
  set x := (f a).re
  set y := (f a).im
  have hy0 : y ≠ 0 := by
    intro h
    apply hZ x
    apply f.injective
    rw [map_intCast]
    exact QuadraticAlgebra.ext rfl h.symm
  have hT : 2 * x + B * y = T := by
    apply mul_right_cancel₀ hy0
    linarith
  have hrel : y ^ 2 * discr K = T ^ 2 + 4 * N := by
    rw [hD, ← hT]
    rw [← hT] at hre
    linarith
  have hy1 := hy y _ hrel (NumberField.QuadraticField.isFundamentalDiscr_discr K)
  have hyy : y * y = 1 := by rcases hy1 with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, fun z ↦ ?_, fun m n h ↦ ?_⟩
  · rw [← hrel, pow_two, hyy, one_mul]
  · refine ⟨(f z).re - (f z).im * y * x, (f z).im * y, ?_⟩
    apply f.injective
    rw [map_add, map_mul, map_intCast, map_intCast]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, Int.cast_id]
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, Int.cast_id]
      linear_combination (-(f z).im) * hyy
  · have h := congrArg f h
    rw [map_add, map_mul, map_intCast, map_intCast, map_zero] at h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] at h1 h2
    have hn : n * y = 0 := by linarith
    have hn0 : n = 0 := (mul_eq_zero.mp hn).resolve_right hy0
    refine ⟨?_, hn0⟩
    rw [hn0] at h1
    linarith

/-- Ring maps from the ring of integers to `ZMod q` prescribed by a root. -/
private theorem coH_exists_hom {a : 𝓞 K} {T N : ℤ} (ha : a ^ 2 = T * a + N)
    (hs : ∀ z : 𝓞 K, ∃ m n : ℤ, z = m + n * a)
    (hi : ∀ m n : ℤ, (m : 𝓞 K) + n * a = 0 → m = 0 ∧ n = 0)
    (q : ℕ) (c : ZMod q) (hc : c ^ 2 = T * c + N) :
    ∃ φ : 𝓞 K →+* ZMod q, φ a = c := by
  choose m n hmn using hs
  have key (z : 𝓞 K) (k l : ℤ) (h : z = k + l * a) : m z = k ∧ n z = l := by
    have h1 : ((m z - k : ℤ) : 𝓞 K) + ((n z - l : ℤ) : 𝓞 K) * a = 0 := by
      push_cast
      linear_combination h - hmn z
    obtain ⟨h2, h3⟩ := hi _ _ h1
    omega
  have hone := key 1 1 0 (by push_cast; ring)
  have hzero := key 0 0 0 (by push_cast; ring)
  refine ⟨{ toFun := fun z ↦ (m z : ZMod q) + n z * c
            map_one' := by rw [hone.1, hone.2]; push_cast; ring
            map_zero' := by rw [hzero.1, hzero.2]; push_cast; ring
            map_add' := fun z w ↦ ?_
            map_mul' := fun z w ↦ ?_ }, ?_⟩
  · obtain ⟨h1, h2⟩ := key (z * w) (m z * m w + n z * n w * N)
      (m z * n w + n z * m w + n z * n w * T) (by
        conv_lhs => rw [hmn z, hmn w]
        push_cast; linear_combination (n z * n w : 𝓞 K) * ha)
    rw [h1, h2]; push_cast; linear_combination (-(n z * n w : ZMod q)) * hc
  · obtain ⟨h1, h2⟩ := key (z + w) (m z + m w) (n z + n w) (by
      push_cast; linear_combination hmn z + hmn w)
    rw [h1, h2]; push_cast; ring
  · obtain ⟨h1, h2⟩ := key a 0 1 (by push_cast; ring)
    change (m a : ZMod q) + n a * c = c
    rw [h1, h2]; push_cast; ring


/-- The degree-one prime above `p` attached to a root `c` of the polynomial of `a` modulo `p`,
together with a lift of the root modulo `p ^ 2` detecting elements outside its square. -/
private theorem coH_prime {a : 𝓞 K} {T N : ℤ} (ha : a ^ 2 = T * a + N)
    (hs : ∀ z : 𝓞 K, ∃ m n : ℤ, z = m + n * a)
    (hi : ∀ m n : ℤ, (m : 𝓞 K) + n * a = 0 → m = 0 ∧ n = 0)
    (p : ℕ) (hp : p.Prime) (c c₂ : ℤ) (hc : (c : ZMod p) ^ 2 = T * c + N)
    (hc₂ : (c₂ : ZMod (p ^ 2)) ^ 2 = T * c₂ + N) (hcc : (p : ℤ) ∣ c₂ - c) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = Ideal.span {(p : 𝓞 K), a - c} ∧
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      ∃ (φ : 𝓞 K →+* ZMod p) (φ₂ : 𝓞 K →+* ZMod (p ^ 2)), φ a = c ∧ φ₂ a = c₂ ∧
        (∀ z, z ∈ v.asIdeal ↔ φ z = 0) ∧ ∀ z ∈ v.asIdeal ^ 2, φ₂ z = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ⟩ := coH_exists_hom ha hs hi p c hc
  obtain ⟨φ₂, hφ₂⟩ := coH_exists_hom ha hs hi (p ^ 2) c₂ hc₂
  have hker : RingHom.ker φ = Ideal.span {(p : 𝓞 K), a - c} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨m, n, rfl⟩ := hs z
      rw [RingHom.mem_ker, map_add, map_mul, map_intCast, map_intCast, hφ] at hz
      have h1 : ((m + n * c : ℤ) : ZMod p) = 0 := by push_cast; exact hz
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
      have h2 : (m : 𝓞 K) + n * a = k * p + n * (a - c) := by
        have h3 : ((m + n * c : ℤ) : 𝓞 K) = ((p * k : ℤ) : 𝓞 K) := congrArg _ hk
        push_cast at h3
        linear_combination h3
      rw [h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact (map_natCast φ p).trans (ZMod.natCast_self p)
      · change φ (a - c) = 0
        rw [map_sub, hφ, map_intCast, sub_self]
  have hover : (RingHom.ker φ).LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨Ideal.ext fun n ↦ ?_⟩
    rw [Ideal.mem_span_singleton, Ideal.mem_comap, RingHom.mem_ker, eq_intCast, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hbot : RingHom.ker φ ≠ ⊥ := by
    intro h
    have h1 : (p : 𝓞 K) ∈ RingHom.ker φ := (map_natCast φ p).trans (ZMod.natCast_self p)
    rw [h, Ideal.mem_bot] at h1
    exact hp.ne_zero (by exact_mod_cast h1)
  refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime φ, hbot⟩, hker, hover, φ, φ₂, hφ, hφ₂,
    fun z ↦ Iff.rfl, fun z hz ↦ ?_⟩
  have hle : RingHom.ker φ ≤ (Ideal.span {(p : ZMod (p ^ 2))}).comap φ₂ := by
    rw [hker, Ideal.span_le]
    rintro _ (rfl | rfl)
    · change φ₂ (p : 𝓞 K) ∈ Ideal.span {(p : ZMod (p ^ 2))}
      rw [map_natCast]
      exact Ideal.mem_span_singleton_self _
    · change φ₂ (a - c) ∈ Ideal.span {(p : ZMod (p ^ 2))}
      obtain ⟨k, hk⟩ := hcc
      have h3 : ((c₂ - c : ℤ) : ZMod (p ^ 2)) = ((p * k : ℤ) : ZMod (p ^ 2)) := congrArg _ hk
      rw [map_sub, hφ₂, map_intCast, ← Int.cast_sub, h3]
      push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h1 : φ₂ z ∈ Ideal.span {(p : ZMod (p ^ 2))} ^ 2 :=
    Ideal.le_comap_pow φ₂ 2 (Ideal.pow_right_mono hle 2 hz)
  rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.mem_span_singleton,
    zero_dvd_iff] at h1
  exact h1

private theorem coH_places (hd : Module.finrank ℚ K = 2) (hpos : 0 < discr K) :
    InfinitePlace.nrComplexPlaces K = 0 ∧ InfinitePlace.nrRealPlaces K = 2 := by
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h2 := NumberField.sign_discr K
  rw [hd] at h1
  rw [Int.sign_eq_one_of_pos hpos] at h2
  have h3 : InfinitePlace.nrComplexPlaces K ≠ 1 := by
    intro h
    rw [h] at h2
    norm_num at h2
  omega

private theorem coH_rank (hd : Module.finrank ℚ K = 2) (hpos : 0 < discr K) :
    NumberField.Units.rank K = 1 := by
  obtain ⟨h1, h2⟩ := coH_places hd hpos
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h1, h2]

private theorem coH_pid (hd : Module.finrank ℚ K = 2) (hpos : 0 < discr K)
    (hlt : discr K < 16) : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [(coH_places hd hpos).1, hd, abs_of_pos hpos]
  have h : (discr K : ℝ) < 16 := by exact_mod_cast hlt
  norm_num [Nat.factorial]
  exact h

/-- With trivial class group and empty modulus the ray class group is trivial. -/
private theorem coH_rayClass [IsPrincipalIdealRing (𝓞 K)] :
    Subsingleton (RayClassGroup (1 : (Ideal (𝓞 K))⁰)
      (∅ : Set {τ : InfinitePlace K // τ.IsReal})) := by
  have hC : Subsingleton (ClassGroup (𝓞 K)) :=
    Fintype.card_le_one_iff_subsingleton.mp
      (NumberField.classNumber_eq_one_iff (K := K).mpr inferInstance).le
  have hR : Subsingleton (𝓞 K ⧸ (1 : (Ideal (𝓞 K))⁰).val) :=
    Ideal.Quotient.subsingleton_iff.mpr Ideal.one_eq_top
  refine ⟨fun x y ↦ ?_⟩
  have key (x : RayClassGroup (1 : (Ideal (𝓞 K))⁰)
      (∅ : Set {τ : InfinitePlace K // τ.IsReal})) : x = 1 := by
    have hx : x ∈ (rayForget (1 : (Ideal (𝓞 K))⁰) ∅).ker := Subsingleton.elim _ _
    rw [← rayDelta_range] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [Subsingleton.elim y 1, map_one]
  rw [key x, key y]

/-- An element of exact order `n` has valuation `exp (-n)`. -/
private theorem coH_valuation (v : HeightOneSpectrum (𝓞 K)) {z : 𝓞 K} {n : ℕ}
    (h1 : z ∈ v.asIdeal ^ n) (h2 : z ∉ v.asIdeal ^ (n + 1)) :
    v.intValuation z = WithZero.exp (-(n : ℤ)) := by
  rw [← v.intValuation_le_pow_iff_mem] at h1 h2
  have hz : z ≠ 0 := by
    rintro rfl
    exact h2 (by rw [map_zero]; exact zero_le)
  rw [v.intValuation_if_neg hz] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  push_cast at h2
  omega

/-- Density of the units at a degree-one prime, from one unit generating the residue units
whose `(p - 1)`-st power is exactly one modulo the prime. -/
private theorem coH_dense (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) (hp_odd : Odd p)
    (hp1 : (p : 𝓞 K) ∈ v.asIdeal) (hp2 : (p : 𝓞 K) ∉ v.asIdeal ^ 2)
    (hsurj : ∀ d : 𝓞 K, ∃ j : ℕ, d + j ∈ v.asIdeal) (g : (𝓞 K)ˣ)
    (hgen : ∀ z : 𝓞 K, z ∉ v.asIdeal → ∃ i : ℕ, z * (g : 𝓞 K) ^ i - 1 ∈ v.asIdeal)
    (hw1 : (g : 𝓞 K) ^ (p - 1) - 1 ∈ v.asIdeal)
    (hw2 : (g : 𝓞 K) ^ (p - 1) - 1 ∉ v.asIdeal ^ 2) :
    DenseRange (signedUnitToLocalUnits K ∅ v) := by
  rw [denseRange_signedUnitToLocalUnits_iff_surjective_mod_pow]
  intro j x
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : Subsingleton (𝓞 K ⧸ v.asIdeal ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective x.val
  have hzv : z ∉ v.asIdeal := by
    intro h
    have h1 : IsUnit (Ideal.Quotient.mk v.asIdeal z) := by
      have h2 := x.isUnit.map (Ideal.Quotient.factor (Ideal.pow_le_self hj.ne'))
      rwa [← hz, Ideal.Quotient.factor_mk] at h2
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h] at h1
    exact v.isPrime.ne_top (Ideal.Quotient.zero_eq_one_iff.mp (isUnit_zero_iff.mp h1))
  obtain ⟨i, hi⟩ := hgen z hzv
  obtain ⟨k, hk⟩ := coH_exists_pow_correct v.asIdeal v.ne_bot hp_odd hp1 hp2 hsurj le_rfl
    (m := 1) (w := (g : 𝓞 K) ^ (p - 1)) ⟨by rwa [pow_one], hw2⟩ (by rwa [pow_one]) j
  let e : (𝓞 K)ˣ := g ^ i * (g ^ (p - 1)) ^ k
  have he : z * (e : 𝓞 K) - 1 ∈ v.asIdeal ^ j := by
    have h := Ideal.pow_le_pow_right (Nat.le_add_left j 1) hk
    rwa [mul_assoc] at h
  refine ⟨⟨e⁻¹, fun τ hτ ↦ absurd hτ (Set.notMem_empty τ)⟩, ?_⟩
  have h1 : x * Units.map (Ideal.Quotient.mk (v.asIdeal ^ j)).toMonoidHom e = 1 := by
    apply Units.ext
    change x.val * Ideal.Quotient.mk (v.asIdeal ^ j) (e : 𝓞 K) = 1
    rw [← hz, ← map_mul, ← map_one (Ideal.Quotient.mk (v.asIdeal ^ j))]
    exact Ideal.Quotient.eq.mpr he
  change Units.map (Ideal.Quotient.mk (v.asIdeal ^ j)).toMonoidHom e⁻¹ = x
  rw [map_inv]
  exact (eq_inv_of_mul_eq_one_left h1).symm

/-- Two distinct roots modulo `p` give two primes above `p`, so `p` splits. -/
private theorem coH_ncard (hd : Module.finrank ℚ K = 2) {a : 𝓞 K} {T N : ℤ}
    (ha : a ^ 2 = T * a + N) (hZ : ∀ n : ℤ, (n : 𝓞 K) ≠ a)
    (hy : ∀ y d : ℤ, y ^ 2 * d = T ^ 2 + 4 * N → d.IsFundamentalDiscr → y = 1 ∨ y = -1)
    (p : ℕ) (hp : p.Prime) (c c' : ℤ) (hc : (c : ZMod p) ^ 2 = T * c + N)
    (hc' : (c' : ZMod p) ^ 2 = T * c' + N) (hne : (c : ZMod p) ≠ c') :
    ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  obtain ⟨-, hs, hi⟩ := coH_basis hd ha hZ hy
  obtain ⟨φ, hφ⟩ := coH_exists_hom ha hs hi p c hc
  obtain ⟨φ', hφ'⟩ := coH_exists_hom ha hs hi p c' hc'
  have hover (ψ : 𝓞 K →+* ZMod p) : (RingHom.ker ψ).LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨Ideal.ext fun n ↦ ?_⟩
    rw [Ideal.mem_span_singleton, Ideal.mem_comap, RingHom.mem_ker, eq_intCast, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hneP : RingHom.ker φ ≠ RingHom.ker φ' := by
    intro h
    have h1 : a - c ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, hφ, map_intCast, sub_self]
    rw [h, RingHom.mem_ker, map_sub, hφ', map_intCast, sub_eq_zero] at h1
    exact hne h1.symm
  have hpp : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  have hmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    hpp.isMaximal (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero)
  have hfin := IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)
  have h2 : 2 ≤ ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard := by
    rw [← Set.ncard_pair hneP]
    refine Set.ncard_le_ncard ?_ hfin
    rintro _ (rfl | rfl)
    · exact ⟨RingHom.ker_isPrime φ, hover φ⟩
    · exact ⟨RingHom.ker_isPrime φ', hover φ'⟩
  have h3 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsGalois.card_aut_eq_finrank, hd] at h3
  exact le_antisymm (Nat.le_of_dvd two_pos ⟨_, h3.symm⟩) h2

/-- The split criterion in the normal closure of a quadratic field. -/
private theorem coH_splits (hd : Module.finrank ℚ K = 2) {a : 𝓞 K} {T N : ℤ}
    (ha : a ^ 2 = T * a + N) (hZ : ∀ n : ℤ, (n : 𝓞 K) ≠ a)
    (hy : ∀ y d : ℤ, y ^ 2 * d = T ^ 2 + 4 * N → d.IsFundamentalDiscr → y = 1 ∨ y = -1)
    (p : ℕ) (hp : p.Prime) (c c' : ℤ) (hc : (c : ZMod p) ^ 2 = T * c + N)
    (hc' : (c' : ZMod p) ^ 2 = T * c' + N) (hne : (c : ZMod p) ≠ c') :
    RationalPrimeSplitsCompletelyInNormalClosure K p := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  refine ⟨hp, inferInstance, ?_⟩
  let f₀ : K →ₐ[ℚ] AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).toRatAlgHom
  let e₀ : K ≃ₐ[ℚ] f₀.fieldRange := AlgEquiv.ofInjectiveField f₀
  have : Normal ℚ f₀.fieldRange := Normal.of_algEquiv e₀
  have hE : IntermediateField.normalClosure ℚ K (AlgebraicClosure K) = f₀.fieldRange := by
    refine le_antisymm (iSup_le fun f ↦ ?_) (AlgHom.fieldRange_le_normalClosure f₀)
    rw [← AlgHom.fieldRange_of_normal (f.comp e₀.symm.toAlgHom)]
    rintro _ ⟨x, rfl⟩
    exact ⟨e₀ x, congrArg f (e₀.symm_apply_apply x)⟩
  intro M
  have hM : Module.finrank ℚ M = 2 := by
    refine (congrArg (fun E : IntermediateField ℚ (AlgebraicClosure K) ↦ Module.finrank ℚ E)
      hE).trans ?_
    rw [← hd]
    exact e₀.toLinearEquiv.finrank_eq.symm
  have : Algebra.IsQuadraticExtension ℚ M := ⟨hM⟩
  let j : K →+* M := (f₀.codRestrict M.toSubalgebra fun x ↦
    AlgHom.fieldRange_le_normalClosure f₀ ⟨x, rfl⟩).toRingHom
  let b : 𝓞 M := RingOfIntegers.mapRingHom j a
  have hb : b ^ 2 = T * b + N := by
    have h := congrArg (RingOfIntegers.mapRingHom j) ha
    rwa [map_pow, map_add, map_mul, map_intCast, map_intCast] at h
  have hbZ (n : ℤ) : (n : 𝓞 M) ≠ b := by
    intro h
    apply hZ n
    apply RingOfIntegers.ext
    apply j.injective
    have h1 := congrArg (fun x : 𝓞 M ↦ (x : M)) h
    have h2 : ((b : 𝓞 M) : M) = j (a : K) := rfl
    rw [h2] at h1
    rw [← h1]
    simp
  rw [hM]
  exact coH_ncard hM hb hbZ hy p hp c c' hc hc' hne

private theorem coH_no_root {T N : ℤ} (m : ℕ) (hm : ∀ x : ZMod m, x ^ 2 ≠ T * x + N) (q : ℚ) :
    q ^ 2 ≠ T * q + N := by
  intro h
  have hq : IsIntegral ℤ q := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.C T * Polynomial.X + Polynomial.C N), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num))
    · rw [← Polynomial.aeval_def, map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.aeval_C, eq_intCast, eq_intCast, h, sub_self]
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  rw [eq_intCast] at h
  have hn : n ^ 2 = T * n + N := by exact_mod_cast h
  exact hm n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod m) hn)

private theorem coH_finrank {L : Type*} [Field L] [CharZero L] {α : L} {T N : ℤ}
    (hα : α ^ 2 = T * α + N) (m : ℕ) (hm : ∀ x : ZMod m, x ^ 2 ≠ T * x + N) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = 2 := by
  let P : Polynomial ℚ :=
    Polynomial.X ^ 2 - (Polynomial.C (T : ℚ) * Polynomial.X + Polynomial.C (N : ℚ))
  have hmon : P.Monic :=
    Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num))
  have hdeg : P.natDegree = 2 := by
    have : (Polynomial.C (T : ℚ) * Polynomial.X + Polynomial.C (N : ℚ)).degree < 2 :=
      lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num)
    exact Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_sub_eq_left_of_degree_lt (by
        rw [Polynomial.degree_X_pow]; exact this)).trans (Polynomial.degree_X_pow 2))
  have hroot : Polynomial.aeval α P = 0 := by
    simp only [P, map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      eq_ratCast, Rat.cast_intCast]
    rw [hα, sub_self]
  have hirr : Irreducible P := by
    rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hmon
      (by rw [hdeg]) (by rw [hdeg]; norm_num)]
    refine Multiset.eq_zero_of_forall_notMem fun q hq ↦ coH_no_root m hm q ?_
    have h := (Polynomial.mem_roots'.mp hq).2
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h
    exact sub_eq_zero.mp h
  have hmin : minpoly ℚ α = P := (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hint : IsIntegral ℚ α := ⟨P, hmon, by rw [← Polynomial.aeval_def, hroot]⟩
  rw [IntermediateField.adjoin.finrank hint, hmin, hdeg]

private theorem coH_isIntegral {α : K} {T N : ℤ} (hα : α ^ 2 = T * α + N) : IsIntegral ℤ α := by
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C T * Polynomial.X + Polynomial.C N), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt Polynomial.degree_linear_le (by norm_num))
  · rw [← Polynomial.aeval_def, map_sub, map_pow, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.aeval_C, eq_intCast, eq_intCast, hα, sub_self]

/-- The arithmetic of a real quadratic field at a split prime with dense units. -/
private theorem coH_package (hd : Module.finrank ℚ K = 2) {a : 𝓞 K} {T N : ℤ}
    (ha : a ^ 2 = T * a + N) (m : ℕ) (hm : ∀ x : ZMod m, x ^ 2 ≠ T * x + N)
    (hy : ∀ y d : ℤ, y ^ 2 * d = T ^ 2 + 4 * N → d.IsFundamentalDiscr → y = 1 ∨ y = -1)
    (hpos : 0 < T ^ 2 + 4 * N) (hlt : T ^ 2 + 4 * N < 16)
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p) (c c' c₂ : ℤ) (hc : (c : ZMod p) ^ 2 = T * c + N)
    (hc' : (c' : ZMod p) ^ 2 = T * c' + N) (hne : (c : ZMod p) ≠ c')
    (hc₂ : (c₂ : ZMod (p ^ 2)) ^ 2 = T * c₂ + N) (hcc : (p : ℤ) ∣ c₂ - c)
    (g : (𝓞 K)ˣ) (x y : ℤ) (hg : (g : 𝓞 K) = x + y * a)
    (hgen : ∀ t : ZMod p, t ≠ 0 → ∃ i < p, t * (x + y * c) ^ i = 1)
    (hw1 : (x + y * c : ZMod p) ^ (p - 1) = 1)
    (hw2 : (x + y * c₂ : ZMod (p ^ 2)) ^ (p - 1) ≠ 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal = Ideal.span {(p : 𝓞 K), a - c} ∧
      v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      (∃ (φ : 𝓞 K →+* ZMod p) (φ₂ : 𝓞 K →+* ZMod (p ^ 2)), φ a = c ∧ φ₂ a = c₂ ∧
        (∀ z, z ∈ v.asIdeal ↔ φ z = 0) ∧ ∀ z ∈ v.asIdeal ^ 2, φ₂ z = 0) ∧
      (p : 𝓞 K) ∈ v.asIdeal ∧ (p : 𝓞 K) ∉ v.asIdeal ^ 2 ∧
      DenseRange (signedUnitToLocalUnits K ∅ v) ∧
      Subsingleton (RayClassGroup (1 : (Ideal (𝓞 K))⁰)
        (∅ : Set {τ : InfinitePlace K // τ.IsReal})) ∧
      NumberField.Units.rank K = 1 ∧ Fintype.card (InfinitePlace K) = 2 ∧
      RationalPrimeSplitsCompletelyInNormalClosure K p := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ (n : ℤ) : (n : 𝓞 K) ≠ a := by
    rintro rfl
    have h : n ^ 2 = T * n + N := by exact_mod_cast ha
    exact hm n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod m) h)
  obtain ⟨hdisc, hs, hi⟩ := coH_basis hd ha hZ hy
  rw [← hdisc] at hpos hlt
  obtain ⟨v, hv, hover, φ, φ₂, hφ, hφ₂, hmem, hsq⟩ := coH_prime ha hs hi p hp c c₂ hc hc₂ hcc
  have hp1 : (p : 𝓞 K) ∈ v.asIdeal := (hmem _).mpr ((map_natCast φ p).trans (ZMod.natCast_self p))
  have hp2 : (p : 𝓞 K) ∉ v.asIdeal ^ 2 := by
    intro h
    have h1 := hsq _ h
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h1
    have h2 := Nat.le_of_dvd hp.pos h1
    nlinarith [hp.two_le]
  have := coH_pid hd hpos hlt
  obtain ⟨hp1', hp2'⟩ := coH_places hd hpos
  refine ⟨v, hv, hover, ⟨φ, φ₂, hφ, hφ₂, hmem, hsq⟩, hp1, hp2, ?_, coH_rayClass,
    coH_rank hd hpos, ?_,
    coH_splits hd ha hZ hy p hp c c' hc hc' hne⟩
  · refine coH_dense v p hp_odd hp1 hp2 (fun d ↦ ⟨(-(φ d)).val, (hmem _).mpr ?_⟩) g
      (fun z hz ↦ ?_) ((hmem _).mpr ?_) fun h ↦ ?_
    · rw [map_add, map_natCast, ZMod.natCast_val, ZMod.cast_id, add_neg_cancel]
    · obtain ⟨i, -, hi⟩ := hgen (φ z) (fun h ↦ hz ((hmem z).mpr h))
      refine ⟨i, (hmem _).mpr ?_⟩
      rw [map_sub, map_mul, map_pow, hg, map_add, map_mul, map_intCast, map_intCast, hφ, hi,
        map_one, sub_self]
    · rw [map_sub, map_pow, hg, map_add, map_mul, map_intCast, map_intCast, hφ, hw1,
        map_one, sub_self]
    · have h1 := hsq _ h
      rw [map_sub, map_pow, hg, map_add, map_mul, map_intCast, map_intCast, hφ₂,
        map_one, sub_eq_zero] at h1
      exact hw2 h1
  · rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hp1', hp2']

end QuadraticFieldHelpers

section QuadraticExampleHelpers

/-- The tower clauses of the examples at a prime satisfying Proposition B.3.3.1. -/
private theorem coH_tower (K : Type u) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (hp_odd : Odd p) (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 K))⁰)
      (∅ : Set {τ : InfinitePlace K // τ.IsReal})))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers K ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits K ∅ v)) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((completedAugmentationIdeal K (AlgebraicClosure K) ∅ v n).Cotangent
      ≃ₗ[v.adicCompletionIntegers K]
      (∀ i : Fin n, v.adicCompletionIntegers K ⧸
        Ideal.span {((p : v.adicCompletionIntegers K) ^ (i.val + 1))})) ∧
    ∀ (q : Ideal (IntegralRayClassAlgebra K (AlgebraicClosure K) 1 ∅)) [q.IsMaximal],
      q.LiesOver v.asIdeal →
        conormalDim K (AlgebraicClosure K) ∅ q (towerModulus v n) = n :=
  ⟨completedConormal_iso_directSum_of_trivial_rayClass K (AlgebraicClosure K) ∅ hcl p hp hp_odd v
      hv hD hdense n hn, fun q _ hq ↦
    conormalDim_eq_of_trivial_rayClass K (AlgebraicClosure K) ∅ hcl p hp hp_odd v hv hD hdense n hn
      q hq⟩

private theorem coH_discr_five (y d : ℤ) (h : y ^ 2 * d = 1 ^ 2 + 4 * 1) :
    y = 1 ∨ y = -1 := by
  have h1 : y ∣ 5 := ⟨y * d, by linarith⟩
  have h2 := Int.le_of_dvd (by norm_num) h1
  have h3 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr h1)
  have h4 : -5 ≤ y := by linarith
  interval_cases y <;> omega

private theorem coH_discr_eight (y d : ℤ) (h : y ^ 2 * d = 0 ^ 2 + 4 * 2)
    (hd : d.IsFundamentalDiscr) : y = 1 ∨ y = -1 := by
  have h1 : y ∣ 8 := ⟨y * d, by linarith⟩
  have h2 := Int.le_of_dvd (by norm_num) h1
  have h3 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr h1)
  have h4 : -8 ≤ y := by linarith
  have h5 := hd.emod_four_eq_zero_or_one
  interval_cases y <;> omega

/-- The chosen root as an integer of the field it generates. -/
private theorem coH_exists_integer {L : Type*} [Field L] [CharZero L] {α : L} {T N : ℤ}
    (hα : α ^ 2 = T * α + N) [NumberField (IntermediateField.adjoin ℚ ({α} : Set L))] :
    ∃ a : 𝓞 (IntermediateField.adjoin ℚ ({α} : Set L)),
      (a : IntermediateField.adjoin ℚ ({α} : Set L)) =
        ⟨α, IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)⟩ ∧ a ^ 2 = T * a + N := by
  let β : IntermediateField.adjoin ℚ ({α} : Set L) :=
    ⟨α, IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)⟩
  have hβ : β ^ 2 = T * β + N := by
    apply Subtype.ext
    push_cast
    exact hα
  let b : 𝓞 (IntermediateField.adjoin ℚ ({α} : Set L)) := ⟨β, coH_isIntegral hβ⟩
  have hb : algebraMap _ (IntermediateField.adjoin ℚ ({α} : Set L)) b = β := rfl
  refine ⟨b, rfl, RingOfIntegers.coe_injective ?_⟩
  rw [map_pow, map_add, map_mul, map_intCast, map_intCast, hb]
  exact hβ

end QuadraticExampleHelpers

/-- Paper: Complete Example B.3.3.2 (`B:eg:seven`), (B.3.3.4), p. 609. For `F = ℚ(√2)`, empty real
modulus `𝔯 = 1`, and `𝔭 = (7, √2 - 3)`: `Cl(F) = 1`, `Â_𝔭 ≃ ℤ_7`, the unit `ε = 1 + √2` satisfies
`v_7(ε^{3 · 7^j} - 1) = j + 1` for all `j ≥ 0`, the units are dense in `ℤ_7ˣ`, and for all `n ≥ 1`
we have `J_n / J_n² ≃ ⨁_{i=1}^n D / 7^i D` and `d_𝔭(𝔭^n) = n` (whereas `F` has `2` infinite
places). -/
theorem example_realQuadraticTwo_seven :
    ∃ (α : AlgebraicClosure ℚ), α ^ 2 = 2 ∧
      let F := IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
      ∃ (_ : NumberField F) (αO : 𝓞 F) (ε : (𝓞 F)ˣ) (v : HeightOneSpectrum (𝓞 F)),
        (αO : F) = ⟨α, IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)⟩ ∧
        (ε : 𝓞 F) = 1 + αO ∧
        v.asIdeal = Ideal.span {(7 : 𝓞 F), αO - 3} ∧
        v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) ∧
        Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) ∅) ∧
        (have : Fact (Nat.Prime 7) := ⟨by decide⟩;
          Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[7])) ∧
        (∀ j : ℕ, v.intValuation (((ε : 𝓞 F) ^ (3 * 7 ^ j)) - 1) =
          WithZero.exp (-((j + 1 : ℕ) : ℤ))) ∧
        DenseRange (signedUnitToLocalUnits F ∅ v) ∧
        Fintype.card (InfinitePlace F) = 2 ∧
        ∀ n : ℕ, 1 ≤ n →
          Nonempty ((completedAugmentationIdeal F (AlgebraicClosure F) ∅ v n).Cotangent
            ≃ₗ[v.adicCompletionIntegers F]
            (∀ i : Fin n,
              v.adicCompletionIntegers F ⧸
                Ideal.span {((7 : v.adicCompletionIntegers F) ^ (i.val + 1))})) ∧
          ∀ (q : Ideal (IntegralRayClassAlgebra F (AlgebraicClosure F) 1 ∅)) [q.IsMaximal],
            q.LiesOver v.asIdeal →
              conormalDim F (AlgebraicClosure F) ∅ q (towerModulus v n) = n := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  refine ⟨α, hα, ?_⟩
  intro F
  have hα' : α ^ 2 = ((0 : ℤ) : AlgebraicClosure ℚ) * α + ((2 : ℤ) : AlgebraicClosure ℚ) := by
    push_cast; linear_combination hα
  have hd : Module.finrank ℚ F = 2 := coH_finrank hα' 3 (by decide)
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hd⟩
  have hF : NumberField F := inferInstance
  obtain ⟨a, haF, ha⟩ := coH_exists_integer hα'
  have ha2 : a ^ 2 = 2 := by push_cast at ha; linear_combination ha
  let ε : (𝓞 F)ˣ := ⟨1 + a, a - 1, by linear_combination ha2, by linear_combination ha2⟩
  have hp : Nat.Prime 7 := by decide
  obtain ⟨v, hv, hover, ⟨φ, φ₂, hφ, hφ₂, hmem, hsq⟩, hp1, hp2, hdense, hcl, -, hcard, hsplit⟩ :=
    coH_package hd ha 3 (by decide) coH_discr_eight (by norm_num)
      (by norm_num) 7 hp (by decide) 3 4 10 (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (-ε) (-1) (-1)
      (by rw [Units.val_neg]; change -(1 + a) = _; push_cast; ring)
      (by decide) (by decide) (by decide)
  have hD := completedLocalRing_iso_padicInt F 7 hp hsplit v hover
  refine ⟨hF, a, ε, v, haF, rfl, ?_, hover, hcl, hD, fun j ↦ ?_, hdense, hcard, fun n hn ↦ ?_⟩
  · rw [hv]; push_cast; rfl
  · have hw : (ε : 𝓞 F) ^ 3 - 1 ∈ v.asIdeal ^ 1 ∧ (ε : 𝓞 F) ^ 3 - 1 ∉ v.asIdeal ^ (1 + 1) := by
      have hε : (ε : 𝓞 F) = 1 + a := rfl
      constructor
      · rw [pow_one, hmem, map_sub, map_pow, hε, map_add, hφ, map_one]
        decide
      · intro h
        have h1 := hsq _ h
        rw [map_sub, map_pow, hε, map_add, hφ₂, map_one] at h1
        exact absurd h1 (by decide)
    have h := coH_pow_primePow_exact v.asIdeal v.ne_bot (p := 7) (by decide) hp1 hp2 le_rfl hw j
    rw [← pow_mul, add_comm 1 j] at h
    exact coH_valuation v h.1 h.2
  · exact coH_tower F 7 hp (by decide) v hover hcl hD hdense n hn

/-- Paper: Complete Example B.3.3.3 (`B:eg:eleven`), p. 609. For `F = ℚ(√5)` with ring of integers
`ℤ[η]` (`η = (1 + √5)/2`, `η² - η - 1 = 0`), empty real modulus `𝔯 = 1`, and `𝔭 = (11, η - 8)`:
`Cl(F) = 1`, `Â_𝔭 ≃ ℤ_11`, `v_11(η^{10} - 1) = 1`, the units are dense in `ℤ_11ˣ`, and for all
`n ≥ 1` we have `J_n / J_n² ≃ ⨁_{i=1}^n D / 11^i D` and `d_𝔭(𝔭^n) = n`. -/
theorem example_realQuadraticFive_eleven :
    ∃ (η : AlgebraicClosure ℚ), η ^ 2 - η - 1 = 0 ∧
      let F := IntermediateField.adjoin ℚ ({η} : Set (AlgebraicClosure ℚ))
      ∃ (_ : NumberField F) (ηO : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)),
        (ηO : F) = ⟨η, IntermediateField.subset_adjoin ℚ {η} (Set.mem_singleton η)⟩ ∧
        v.asIdeal = Ideal.span {(11 : 𝓞 F), ηO - 8} ∧
        v.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) ∧
        Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) ∅) ∧
        (have : Fact (Nat.Prime 11) := ⟨by decide⟩;
          Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[11])) ∧
        v.intValuation ((ηO ^ 10) - 1) = WithZero.exp (-1 : ℤ) ∧
        DenseRange (signedUnitToLocalUnits F ∅ v) ∧
        ∀ n : ℕ, 1 ≤ n →
          Nonempty ((completedAugmentationIdeal F (AlgebraicClosure F) ∅ v n).Cotangent
            ≃ₗ[v.adicCompletionIntegers F]
            (∀ i : Fin n,
              v.adicCompletionIntegers F ⧸
                Ideal.span {((11 : v.adicCompletionIntegers F) ^ (i.val + 1))})) ∧
          ∀ (q : Ideal (IntegralRayClassAlgebra F (AlgebraicClosure F) 1 ∅)) [q.IsMaximal],
            q.LiesOver v.asIdeal →
              conormalDim F (AlgebraicClosure F) ∅ q (towerModulus v n) = n := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : AlgebraicClosure ℚ) two_pos
  have hη : ((1 + s) / 2) ^ 2 - (1 + s) / 2 - 1 = 0 := by linear_combination hs / 4
  refine ⟨(1 + s) / 2, hη, ?_⟩
  generalize (1 + s) / 2 = η at hη
  intro F
  have hη' : η ^ 2 = ((1 : ℤ) : AlgebraicClosure ℚ) * η + ((1 : ℤ) : AlgebraicClosure ℚ) := by
    push_cast; linear_combination hη
  have hd : Module.finrank ℚ F = 2 := coH_finrank hη' 2 (by decide)
  have : Algebra.IsQuadraticExtension ℚ F := ⟨hd⟩
  have hF : NumberField F := inferInstance
  obtain ⟨ηO, hηF, hηO⟩ := coH_exists_integer hη'
  let g : (𝓞 F)ˣ := ⟨ηO, ηO - 1, by push_cast at hηO; linear_combination hηO,
    by push_cast at hηO; linear_combination hηO⟩
  have hp : Nat.Prime 11 := by decide
  obtain ⟨v, hv, hover, ⟨φ, φ₂, hφ, hφ₂, hmem, hsq⟩, hp1, hp2, hdense, hcl, -, -, hsplit⟩ :=
    coH_package hd hηO 2 (by decide) (fun y d h _ ↦ coH_discr_five y d h) (by norm_num)
      (by norm_num) 11 hp (by decide) 8 4 85 (by decide) (by decide) (by decide) (by decide)
      (by norm_num) g 0 1 (by push_cast; ring) (by decide) (by decide) (by decide)
  have hD := completedLocalRing_iso_padicInt F 11 hp hsplit v hover
  refine ⟨hF, ηO, v, hηF, ?_, hover, hcl, hD, ?_, hdense, fun n hn ↦ ?_⟩
  · rw [hv]; push_cast; rfl
  · refine coH_valuation v (n := 1) ?_ fun h ↦ ?_
    · rw [pow_one, hmem, map_sub, map_pow, hφ, map_one]
      decide
    · have h1 := hsq _ h
      rw [map_sub, map_pow, hφ₂, map_one] at h1
      exact absurd h1 (by decide)
  · exact coH_tower F 11 hp (by decide) v hover hcl hD hdense n hn

end ExactCalculation

/-! ### Section B.3.3: Tower transition maps (Remark B.3.3.4) and Corollary B.3.3.5 -/

section TowerTransitionsAndCorollary

variable (F : Type u) [Field F] [NumberField F]

/-- Paper: Complete B.3.3, Remark B.3.3.4, p. 609. Divisibility `𝔭^n ∣ 𝔭^{n+1}` along the
prime-power tower. -/
theorem towerModulus_dvd_succ {F : Type u} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    (towerModulus v n).val ∣ (towerModulus v (n + 1)).val := by
  change v.asIdeal ^ n ∣ v.asIdeal ^ (n + 1)
  exact pow_dvd_pow v.asIdeal (Nat.le_succ n)

/-- Paper: Complete B.3.3, Remark B.3.3.4, (B.3.3.5), p. 609. The transition homomorphism
`B_{n+1} →ₐ[D] B_n` induced by `R(𝔯𝔭^{n+1}) → R(𝔯𝔭^n)`. -/
@[expose] def completedTowerTransition (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    CompletedRayClassAlgebra F Ω S v (n + 1) →ₐ[v.adicCompletionIntegers F]
      CompletedRayClassAlgebra F Ω S v n :=
  baseChangeLocalAlgHom F v (integralRayClassTransition F Ω (towerModulus_dvd_succ v n) S)

/-- Paper: Complete B.3.3, Remark B.3.3.4, (B.3.3.5), p. 609. The right-shift transition
`(a_0, a_1, ..., a_{n+1}) ↦ (a_1, ..., a_{n+1})` on `LocalTupleRing`. -/
@[expose] def localTupleTowerTransition (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ) :
    LocalTupleRing F v p (n + 1) →ₐ[v.adicCompletionIntegers F] LocalTupleRing F v p n where
  toFun a :=
    (⟨fun j ↦ a.val j.succ, fun i ↦ by
      dsimp only
      have hdvd := a.property i.succ
      exact dvd_trans (pow_dvd_pow (p : v.adicCompletionIntegers F) (Nat.le_succ _)) hdvd⟩ :
      LocalTupleSubalgebra F v p n)
  map_one' := Subtype.ext (funext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  map_zero' := Subtype.ext (funext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ rfl)
  commutes' _ := Subtype.ext (funext fun _ ↦ rfl)

section TransitionHelpers

variable (F : Type u) [Field F] [NumberField F]

private theorem coE_idealDiv_succ (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (h : (towerModulus v n).val ∣ (towerModulus v (n + 1)).val) :
    idealDiv (towerModulus v (n + 1)) (towerModulus v n) h = primeIdeal v :=
  ((existsUnique_idealDiv _ _ h).unique (mul_idealDiv _ _ h) (by
    rw [towerModulus, towerModulus, pow_succ]))

private theorem coE_drIndex_mulMap (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (h : (towerModulus v n).val ∣ (towerModulus v (n + 1)).val)
    (s : DeligneRibet (towerModulus v n) S) :
    (drIndex F S v (n + 1) (deligneRibetMulMap F h S s)).val = (drIndex F S v n s).val + 1 := by
  obtain ⟨c, rfl⟩ := DeligneRibet.mk_surjective _ S s
  have h1 := drIndex_mul_prime F S v (n + 1) (DeligneRibet.mk (towerModulus v (n + 1)) S c)
  rw [deligneRibetMulMap_mk, coE_idealDiv_succ, map_mul, h1, drIndex_mk, drIndex_mk]
  omega

private theorem coE_transition_zero (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (h : (towerModulus v n).val ∣ (towerModulus v (n + 1)).val) :
    genericRayClassTransition F Ω h S (indexIdempotent F Ω S v (n + 1) 0) = 0 := by
  refine Subtype.ext (funext fun s ↦ ?_)
  refine ite_eq_right fun h0 ↦ ?_
  have h1 := coE_drIndex_mulMap F S v n h s
  rw [h0] at h1
  simp at h1

private theorem coE_transition_succ (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (h : (towerModulus v n).val ∣ (towerModulus v (n + 1)).val) (i : Fin (n + 1)) :
    genericRayClassTransition F Ω h S (indexIdempotent F Ω S v (n + 1) i.succ) =
      indexIdempotent F Ω S v n i := by
  refine Subtype.ext (funext fun s ↦ ?_)
  have h1 := coE_drIndex_mulMap F S v n h s
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.ext_iff, h1, Fin.val_succ]
  omega

private theorem coE_completedToGeneric_transition (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) (x : CompletedRayClassAlgebra F Ω S v (n + 1)) :
    completedToGeneric F Ω S v n (completedTowerTransition F Ω S v n x) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (v.adicCompletionIntegers F))
        ((genericRayClassTransition F Ω (towerModulus_dvd_succ v n) S).restrictScalars (𝓞 F))
        (completedToGeneric F Ω S v (n + 1) x) := by
  let f : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v (n + 1)) S →+
      v.adicCompletionIntegers F ⊗[𝓞 F] GenericRayClassAlgebra F Ω (towerModulus v n) S :=
    ((completedToGeneric F Ω S v n).comp (completedTowerTransition F Ω S v n)).toRingHom.toAddMonoidHom
  let g : v.adicCompletionIntegers F ⊗[𝓞 F] IntegralRayClassAlgebra F Ω (towerModulus v (n + 1)) S →+
      v.adicCompletionIntegers F ⊗[𝓞 F] GenericRayClassAlgebra F Ω (towerModulus v n) S :=
    (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (v.adicCompletionIntegers F))
      ((genericRayClassTransition F Ω (towerModulus_dvd_succ v n) S).restrictScalars
        (𝓞 F))).toRingHom.toAddMonoidHom.comp
      (completedToGeneric F Ω S v (n + 1)).toRingHom.toAddMonoidHom
  have hfg : f = g := AddMonoidHom.ext fun z ↦ z.inductionOn (fun _ _ ↦ rfl)
    fun a b ha hb ↦ (map_add f a b).trans ((congrArg₂ _ ha hb).trans (map_add g a b).symm)
  exact DFunLike.congr_fun hfg x

end TransitionHelpers

/-- Paper: Complete Remark B.3.3.4 (`B:rem:q6`), (B.3.3.5), p. 609. On elements represented by
index tuples the completed transition acts by dropping the first coordinate. This applies at
every level, since multiplication by `𝔭` increases the index from `i` to `i + 1` on the next
level. -/
theorem completedTowerTransition_tuple (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (a : LocalTupleRing F v p (n + 1)) (x : CompletedRayClassAlgebra F Ω S v (n + 1))
    (hx : completedToGeneric F Ω S v (n + 1) x = indexTupleElem F Ω S v (n + 1) a.val) :
    completedToGeneric F Ω S v n (completedTowerTransition F Ω S v n x) =
      indexTupleElem F Ω S v n (localTupleTowerTransition F v p n a).val := by
  rw [coE_completedToGeneric_transition, hx]
  change Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (v.adicCompletionIntegers F))
      ((genericRayClassTransition F Ω (towerModulus_dvd_succ v n) S).restrictScalars (𝓞 F))
      (∑ i : Fin (n + 1 + 1), a.val i ⊗ₜ[𝓞 F] indexIdempotent F Ω S v (n + 1) i) =
    ∑ i : Fin (n + 1), a.val i.succ ⊗ₜ[𝓞 F] indexIdempotent F Ω S v n i
  rw [map_sum, Fin.sum_univ_succ]
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.restrictScalars_apply,
    coE_transition_zero, coE_transition_succ, TensorProduct.tmul_zero, zero_add]

section TowerSurjectivityHelpers

variable (F : Type u) [Field F] [NumberField F]

/-- Under the tuple descriptions at two consecutive levels, the completed transition is the
shift of tuples. -/
private theorem coG_transition (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (p n : ℕ)
    (e : LocalTupleRing F v p n ≃ₐ[v.adicCompletionIntegers F] CompletedRayClassAlgebra F Ω S v n)
    (e' : LocalTupleRing F v p (n + 1) ≃ₐ[v.adicCompletionIntegers F]
      CompletedRayClassAlgebra F Ω S v (n + 1))
    (he : ∀ a, completedToGeneric F Ω S v n (e a) = indexTupleElem F Ω S v n a.val)
    (he' : ∀ a, completedToGeneric F Ω S v (n + 1) (e' a) = indexTupleElem F Ω S v (n + 1) a.val)
    (a : LocalTupleRing F v p (n + 1)) :
    completedTowerTransition F Ω S v n (e' a) = e (localTupleTowerTransition F v p n a) :=
  completedToGeneric_injective F Ω S v n
    ((completedTowerTransition_tuple F Ω S v p n a (e' a) (he' a)).trans (he _).symm)

private theorem coG_drUnits_subsingleton (S : Set {τ : InfinitePlace F // τ.IsReal})
    (I : (Ideal (𝓞 F))⁰) (h : Subsingleton (RayClassGroup I S)) :
    Subsingleton (DeligneRibet I S)ˣ := by
  obtain ⟨e, -⟩ := exists_rayClassGroupEquivDeligneRibetUnits F I S
  exact e.symm.toEquiv.subsingleton

/-- With trivial unit groups, multiplication by the cofactor `𝔭` embeds level `n` of the
Deligne–Ribet tower in level `n + 1`. -/
private theorem coG_mulMap_injective (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (h : Subsingleton (DeligneRibet (towerModulus v n) S)ˣ) :
    Function.Injective (deligneRibetMulMap F (towerModulus_dvd_succ v n) S) := by
  have hdiv : idealDiv (towerModulus v (n + 1)) (towerModulus v n) (towerModulus_dvd_succ v n) =
      primeIdeal v :=
    (existsUnique_idealDiv (towerModulus v (n + 1)) (towerModulus v n)
      (towerModulus_dvd_succ v n)).unique
      (mul_idealDiv _ _ _) (pow_succ (primeIdeal v) n).symm
  intro x y hxy
  obtain ⟨c, rfl⟩ := DeligneRibet.mk_surjective _ S x
  obtain ⟨d, rfl⟩ := DeligneRibet.mk_surjective _ S y
  rw [deligneRibetMulMap_mk, deligneRibetMulMap_mk, hdiv, map_mul, map_mul] at hxy
  have h1 := congrArg (fun s ↦ (drIndex F S v (n + 1) s).val) hxy
  simp only [drIndex_mul_prime, drIndex_mk] at h1
  have h2 : drIndex F S v n (DeligneRibet.mk (towerModulus v n) S c) =
      drIndex F S v n (DeligneRibet.mk (towerModulus v n) S d) := by
    apply Fin.ext
    rw [drIndex_mk, drIndex_mk]
    omega
  obtain ⟨u, hu⟩ := (drIndex_eq_iff_exists_unit F S v n _ _).mp h2
  obtain ⟨w, hw⟩ := (drIndex_eq_iff_exists_unit F S v n _ _).mp
    (rfl : drIndex F S v n (DeligneRibet.mk (towerModulus v n) S d) = _)
  rw [Subsingleton.elim u w] at hu
  exact hu.trans hw.symm

end TowerSurjectivityHelpers

/-- Paper: Complete Remark B.3.3.4 (`B:rem:q6`), (B.3.3.5), p. 609. The completed transition
`B_2 → B_1` and the integral transition `R(𝔯𝔭²) → R(𝔯𝔭)` fail to be surjective. The image in
`B_1` has `a_2 - a_1 ∈ p² D` and misses `(0, p)`. The generic transition is surjective.
This generalizes the example over `ℚ(√2)` at `𝔭 = (7, √2 - 3)` to the hypotheses of
Proposition B.3.3.1. -/
theorem completedTowerTransition_not_surjective (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S))
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits F S v)) :
    ¬ Function.Surjective (completedTowerTransition F Ω S v 1) ∧
    ¬ Function.Surjective (integralRayClassTransition F Ω (towerModulus_dvd_succ v 1) S) ∧
    Function.Surjective (genericRayClassTransition F Ω (towerModulus_dvd_succ v 1) S) := by
  have h1 : ¬ Function.Surjective (completedTowerTransition F Ω S v 1) := by
    intro hs
    obtain ⟨e, -, he, -⟩ := completedRayClassAlgebra_iso_localTupleRing F Ω S hcl p hp hp_odd v hv
      hD hdense 1 le_rfl
    obtain ⟨e', -, he', -⟩ := completedRayClassAlgebra_iso_localTupleRing F Ω S hcl p hp hp_odd v hv
      hD hdense (1 + 1) (by omega)
    let t : LocalTupleRing F v p 1 :=
      (⟨![0, (p : v.adicCompletionIntegers F)], fun i ↦ by
        fin_cases i
        simp⟩ : LocalTupleSubalgebra F v p 1)
    obtain ⟨x, hx⟩ := hs (e t)
    obtain ⟨a, rfl⟩ := e'.surjective x
    rw [coG_transition F Ω S v p 1 e e' he he'] at hx
    have ha := e.injective hx
    have hd := a.property 1
    have ha0 : a.val 1 = 0 := congrArg (fun z : LocalTupleRing F v p 1 ↦ z.val 0) ha
    have ha1 : a.val 2 = (p : v.adicCompletionIntegers F) :=
      congrArg (fun z : LocalTupleRing F v p 1 ↦ z.val 1) ha
    change (p : v.adicCompletionIntegers F) ^ 2 ∣ a.val 2 - a.val 1 at hd
    rw [ha0, ha1, sub_zero] at hd
    obtain ⟨c, hc⟩ := hd
    have hp0 := coG_natCast_ne_zero F v hp hD
    have hu : (p : v.adicCompletionIntegers F) * c = 1 :=
      mul_left_cancel₀ hp0 (by rw [← mul_assoc, ← pow_two, ← hc, mul_one])
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨E⟩ := hD
    have hE := congrArg E hu
    rw [map_mul, map_natCast, map_one] at hE
    exact (PadicInt.prime_p (p := p)).not_isUnit (IsUnit.of_mul_eq_one _ hE)
  refine ⟨h1, fun hs ↦ h1 ?_, ?_⟩
  · exact LinearMap.lTensor_surjective (v.adicCompletionIntegers F)
      (g := (integralRayClassTransition F Ω (towerModulus_dvd_succ v 1) S).toLinearMap) hs
  · have hsub (j : ℕ) : Subsingleton (DeligneRibet (towerModulus v j) S)ˣ :=
      coG_drUnits_subsingleton F S _ (rayClassGroup_tower_subsingleton_of_dense F S v hcl hdense j)
    have hinj := coG_mulMap_injective F S v 1 (hsub 1)
    have hgal (j : ℕ) (σ : Gal(Ω/F)) (x : DeligneRibet (towerModulus v j) S) :
        (deligneRibetGaloisHom F Ω (towerModulus v j) S σ :
          DeligneRibet (towerModulus v j) S) * x = x := by
      have := hsub j
      rw [Subsingleton.elim (deligneRibetGaloisHom F Ω (towerModulus v j) S σ) 1, Units.val_one,
        one_mul]
    intro g
    classical
    let f (s : DeligneRibet (towerModulus v (1 + 1)) S) : Ω :=
      if h : ∃ x, deligneRibetMulMap F (towerModulus_dvd_succ v 1) S x = s then g.toFun h.choose
      else 0
    have hf (σ : Gal(Ω/F)) (s : DeligneRibet (towerModulus v (1 + 1)) S) : f s = σ (f s) := by
      by_cases h : ∃ x, deligneRibetMulMap F (towerModulus_dvd_succ v 1) S x = s
      · have hfs : f s = g.toFun h.choose := dite_eq_left h
        rw [hfs]
        have := g.property σ h.choose
        rw [hgal] at this
        exact this
      · have hfs : f s = 0 := dite_eq_right h
        rw [hfs, map_zero]
    refine ⟨(⟨f, fun σ s ↦ (congrArg f (hgal _ σ s)).trans (hf σ s)⟩ :
      genericRayClassSubalgebra F Ω (towerModulus v (1 + 1)) S), Subtype.ext (funext fun x ↦ ?_)⟩
    have h : ∃ y, deligneRibetMulMap F (towerModulus_dvd_succ v 1) S y =
        deligneRibetMulMap F (towerModulus_dvd_succ v 1) S x := ⟨x, rfl⟩
    have hfs : f (deligneRibetMulMap F (towerModulus_dvd_succ v 1) S x) = g.toFun h.choose :=
      dite_eq_left h
    exact hfs.trans (congrArg g.toFun (hinj h.choose_spec))

/-- Paper: Complete Remark B.3.3.4 (`B:rem:q6`), p. 609. The compatible-sequences subalgebra
`varprojlim_n B_n` inside `∏_n B_n` along the single prime-power tower `𝔭^n`. -/
@[expose] def completedTowerInverseLimitSubalgebra (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) :
    Subalgebra (v.adicCompletionIntegers F) (∀ n : ℕ, CompletedRayClassAlgebra F Ω S v n) where
  carrier := { x | ∀ n : ℕ, completedTowerTransition F Ω S v n (x (n + 1)) = x n }
  mul_mem' hx hy n := by rw [Pi.mul_apply, map_mul, hx n, hy n]; rfl
  one_mem' n := by rw [Pi.one_apply, map_one]; rfl
  add_mem' hx hy n := by rw [Pi.add_apply, map_add, hx n, hy n]; rfl
  zero_mem' n := by rw [Pi.zero_apply, map_zero]; rfl
  algebraMap_mem' c n := by
    change completedTowerTransition F Ω S v n
      (algebraMap (v.adicCompletionIntegers F) _ c) = algebraMap (v.adicCompletionIntegers F) _ c
    exact (completedTowerTransition F Ω S v n).commutes c

/-- Paper: Complete Remark B.3.3.4 (`B:rem:q6`), p. 609. The inverse limit `varprojlim_n B_n`
along the single prime-power tower `𝔭^n`. -/
@[expose] def CompletedTowerInverseLimit (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (S : Set {τ : InfinitePlace F // τ.IsReal}) (v : HeightOneSpectrum (𝓞 F)) : Type u :=
  completedTowerInverseLimitSubalgebra F Ω S v

instance instCommRingCompletedTowerInverseLimitAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) :
    CommRing (CompletedTowerInverseLimit F Ω S v) :=
  inferInstanceAs (CommRing (completedTowerInverseLimitSubalgebra F Ω S v))

instance instAlgebraCompletedTowerInverseLimitAppendixB (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (v : HeightOneSpectrum (𝓞 F)) :
    Algebra (v.adicCompletionIntegers F) (CompletedTowerInverseLimit F Ω S v) :=
  inferInstanceAs (Algebra (v.adicCompletionIntegers F)
    (completedTowerInverseLimitSubalgebra F Ω S v))

section TowerLimitHelpers

variable (F : Type u) [Field F] [NumberField F]

private theorem coG_eq_zero_of_pow_dvd (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (x : v.adicCompletionIntegers F)
    (hx : ∀ k : ℕ, (p : v.adicCompletionIntegers F) ^ k ∣ x) : x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨E⟩ := hD
  by_contra h0
  have h1 : E x ≠ 0 := (map_ne_zero_iff E E.injective).mpr h0
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p)) h1
  refine hk ?_
  have := map_dvd E (hx (k + 1))
  rwa [map_pow, map_natCast] at this

/-- A compatible family of tuples whose successive differences are divisible by growing powers
of `p` consists of one constant. -/
private theorem coG_constant {D : Type*} [CommRing D] (p : D)
    (h0 : ∀ x : D, (∀ k : ℕ, p ^ k ∣ x) → x = 0) (c : ℕ → ℕ → D)
    (hshift : ∀ n j, c (n + 1) (j + 1) = c n j)
    (hdvd : ∀ n j, j < n + 1 → p ^ (j + 1) ∣ c n (j + 1) - c n j) (n j : ℕ) (hj : j < n + 2) :
    c n j = c 0 0 := by
  have hk (k n j : ℕ) : c (n + k) (j + k) = c n j := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hshift (n + k) (j + k)).trans ih
  have hstep (n j : ℕ) (hj : j < n + 1) : c n (j + 1) = c n j := by
    refine sub_eq_zero.mp (h0 _ fun k ↦ ?_)
    have h := hdvd (n + k) (j + k) (by omega)
    rw [← hk k n (j + 1), ← hk k n j, show j + 1 + k = j + k + 1 by omega]
    exact (pow_dvd_pow p (by omega)).trans h
  have hrow (n j : ℕ) (hj : j < n + 2) : c n j = c n 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep n j (by omega)).trans (ih (by omega))
  have hcol (n : ℕ) : c n 0 = c 0 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hshift n 0, hrow (n + 1) (0 + 1) (by omega)]
  exact (hrow n j hj).trans (hcol n)

end TowerLimitHelpers

/-- Paper: Complete Remark B.3.3.4 (`B:rem:q6`), p. 609. Every compatible sequence in the
single-tower limit `varprojlim_n B_n` has successive differences divisible by arbitrarily
high powers of `p` and hence consists of constant tuples. The resulting equivalence
`varprojlim_n B_n ≃ D` generalizes the calculation over `ℤ_7` in Example B.3.3.2 to the
hypotheses of Proposition B.3.3.1. -/
theorem completedTowerInverseLimit_iso_localRing (Ω : Type u) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (S : Set {τ : InfinitePlace F // τ.IsReal})
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 F))⁰) S))
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers F ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits F S v)) :
    Nonempty (CompletedTowerInverseLimit F Ω S v ≃ₐ[v.adicCompletionIntegers F]
      v.adicCompletionIntegers F) := by
  choose e _ he _ using fun n : ℕ ↦ completedRayClassAlgebra_iso_localTupleRing F Ω S hcl p hp
    hp_odd v hv hD hdense (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hinj : Function.Injective
      (Algebra.ofId (v.adicCompletionIntegers F) (CompletedTowerInverseLimit F Ω S v)) := by
    refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
    have h1 : algebraMap (v.adicCompletionIntegers F) (CompletedRayClassAlgebra F Ω S v (0 + 1)) d =
        0 := congrArg (fun z : CompletedTowerInverseLimit F Ω S v ↦ z.val (0 + 1)) hd
    have h2 : algebraMap (v.adicCompletionIntegers F) (LocalTupleRing F v p (0 + 1)) d = 0 :=
      (e 0).injective (((e 0).commutes d).trans (h1.trans (map_zero (e 0)).symm))
    exact congrArg (fun z : LocalTupleRing F v p (0 + 1) ↦ z.val 0) h2
  have hsurj : Function.Surjective
      (Algebra.ofId (v.adicCompletionIntegers F) (CompletedTowerInverseLimit F Ω S v)) := by
    intro x
    have hcompat (n : ℕ) : completedTowerTransition F Ω S v n (x.val (n + 1)) = x.val n :=
      x.property n
    let a (n : ℕ) : LocalTupleRing F v p (n + 1) := (e n).symm (x.val (n + 1))
    have ha (n : ℕ) : e n (a n) = x.val (n + 1) := (e n).apply_symm_apply _
    have hshift (n : ℕ) : localTupleTowerTransition F v p (n + 1) (a (n + 1)) = a n := by
      apply (e n).injective
      rw [← coG_transition F Ω S v p (n + 1) (e n) (e (n + 1)) (he n) (he (n + 1)), ha, ha, hcompat]
    let c (n j : ℕ) : v.adicCompletionIntegers F :=
      if h : j < n + 2 then (a n).val ⟨j, h⟩ else 0
    have hc (n j : ℕ) (h : j < n + 2) : c n j = (a n).val ⟨j, h⟩ := dite_eq_left h
    have hc0 (n j : ℕ) (h : ¬ j < n + 2) : c n j = 0 := dite_eq_right h
    have hconst (n j : ℕ) (hj : j < n + 2) : c n j = c 0 0 := by
      refine coG_constant (p : v.adicCompletionIntegers F) (coG_eq_zero_of_pow_dvd F v hp hD) c
        (fun n j ↦ ?_) (fun n j hj ↦ ?_) n j hj
      · by_cases h : j < n + 2
        · rw [hc n j h, hc (n + 1) (j + 1) (by omega)]
          exact congrArg (fun z : LocalTupleRing F v p (n + 1) ↦ z.val ⟨j, h⟩) (hshift n)
        · rw [hc0 n j h, hc0 (n + 1) (j + 1) (by omega)]
      · rw [hc n (j + 1) (by omega), hc n j (by omega)]
        exact (a n).property ⟨j, hj⟩
    have hx (n : ℕ) : algebraMap (v.adicCompletionIntegers F)
        (CompletedRayClassAlgebra F Ω S v (n + 1)) (c 0 0) = x.val (n + 1) := by
      rw [← ha, ← (e n).commutes]
      refine congrArg (e n) (Subtype.ext (funext fun j ↦ ?_))
      exact (hconst n j.val j.isLt).symm.trans (hc n j.val j.isLt)
    refine ⟨c 0 0, Subtype.ext (funext fun n ↦ ?_)⟩
    cases n with
    | zero =>
      refine Eq.trans ?_ (hcompat 0)
      rw [← hx 0]
      exact ((completedTowerTransition F Ω S v 0).commutes (c 0 0)).symm
    | succ n => exact hx n
  exact ⟨(AlgEquiv.ofBijective _ ⟨hinj, hsurj⟩).symm⟩

section JointWitnessHelpers

/-- The splitting hypothesis passes to the (trivial) ray class field. -/
private theorem coH_rayField_splits (K : Type u) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {a : 𝓞 K} {T N : ℤ}
    (ha : a ^ 2 = T * a + N) (m : ℕ) (hm : ∀ x : ZMod m, x ^ 2 ≠ T * x + N)
    (hy : ∀ y d : ℤ, y ^ 2 * d = T ^ 2 + 4 * N → d.IsFundamentalDiscr → y = 1 ∨ y = -1)
    (p : ℕ) (hp : p.Prime) (c c' : ℤ) (hc : (c : ZMod p) ^ 2 = T * c + N)
    (hc' : (c' : ZMod p) ^ 2 = T * c' + N) (hne : (c : ZMod p) ≠ c')
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 K))⁰)
      (∅ : Set {τ : InfinitePlace K // τ.IsReal}))) :
    RationalPrimeSplitsCompletelyInNormalClosure
      (rayClassFieldReal K (AlgebraicClosure K) ∅) p := by
  let H := rayClassFieldReal K (AlgebraicClosure K) ∅
  have hfin : FiniteDimensional K H := (rayClassField_spec K (AlgebraicClosure K) 1 ∅).1
  have : NumberField H := NumberField.of_module_finite K _
  have h1 : Module.finrank K H = 1 :=
    (rayClassField_finrank_eq_card K (AlgebraicClosure K) 1 ∅).trans Nat.card_unique
  have hH : Module.finrank ℚ H = 2 := by
    rw [← Module.finrank_mul_finrank ℚ K H, hd, h1]
  let b : 𝓞 H := algebraMap (𝓞 K) (𝓞 H) a
  have hb : b ^ 2 = T * b + N := by
    have h := congrArg (algebraMap (𝓞 K) (𝓞 H)) ha
    rwa [map_pow, map_add, map_mul, map_intCast, map_intCast] at h
  refine coH_splits hH hb (fun n h ↦ ?_) hy p hp c c' hc hc' hne
  rw [← h] at hb
  have h2 : n ^ 2 = T * n + N := by exact_mod_cast hb
  exact hm n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod m) h2)

/-- A maximal ideal of the unit-level ray class algebra above a given prime. -/
private theorem coH_exists_over (K Ω : Type u) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] (S : Set {τ : InfinitePlace K // τ.IsReal}) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ q : Ideal (IntegralRayClassAlgebra K Ω 1 S), q.IsMaximal ∧ q.LiesOver v.asIdeal := by
  obtain ⟨e⟩ := integralRayClassAlgebra_unit_iso K Ω S
  have hfin : FiniteDimensional K (rayClassField K Ω 1 S) := (rayClassField_spec K Ω 1 S).1
  have : NumberField (rayClassField K Ω 1 S) := NumberField.of_module_finite K _
  obtain ⟨w, hw1, hw2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (rayClassField K Ω 1 S)) v.asIdeal
  refine ⟨w.comap e, Ideal.comap_isMaximal_of_surjective e e.surjective, ⟨?_⟩⟩
  refine hw2.over.trans (Ideal.ext fun x ↦ ?_)
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
  exact iff_of_eq (congrArg (· ∈ w) (e.commutes x).symm)

/-- At level one the tuple `(p, 0)` gives a conormal class outside the square of the ideal. -/
private theorem coH_conormal_class (K Ω : Type u) [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (S : Set {τ : InfinitePlace K // τ.IsReal})
    (hcl : Subsingleton (RayClassGroup (1 : (Ideal (𝓞 K))⁰) S))
    (p : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hD : have : Fact p.Prime := ⟨hp⟩; Nonempty (v.adicCompletionIntegers K ≃+* ℤ_[p]))
    (hdense : DenseRange (signedUnitToLocalUnits K S v)) :
    ∃ x ∈ completedAugmentationIdeal K Ω S v 1,
      x ∉ completedAugmentationIdeal K Ω S v 1 ^ 2 ∧
      completedToGeneric K Ω S v 1 x = indexTupleElem K Ω S v 1 ![(p : _), 0] := by
  have : Fact p.Prime := ⟨hp⟩
  let D := v.adicCompletionIntegers K
  obtain ⟨e, e₀, he, he₀⟩ :=
    completedRayClassAlgebra_iso_localTupleRing K Ω S hcl p hp hp_odd v hv hD hdense 1 le_rfl
  have hmemA : (![(p : D), 0] : Fin 2 → D) ∈ LocalTupleSubalgebra K v p 1 := by
    intro i
    fin_cases i
    simp
  let A : LocalTupleRing K v p 1 := ⟨![(p : D), 0], hmemA⟩
  have hJ (b : LocalTupleRing K v p 1) :
      e b ∈ completedAugmentationIdeal K Ω S v 1 ↔ b ∈ localTupleAugmentationIdeal K v p 1 := by
    change completedAugmentation K Ω S v 1 (e b) = 0 ↔ localTupleAugmentation K v p 1 b = 0
    rw [← he₀ b]
    exact (map_eq_zero_iff e₀ e₀.injective).symm
  have hle : (completedAugmentationIdeal K Ω S v 1).map e.symm.toRingEquiv ≤
      localTupleAugmentationIdeal K v p 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    refine (hJ (e.symm y)).mp ?_
    rwa [e.apply_symm_apply]
  refine ⟨e A, (hJ A).mpr rfl, fun h ↦ ?_, he A⟩
  have h1 := Ideal.mem_map_of_mem e.symm.toRingEquiv h
  rw [Ideal.map_pow] at h1
  replace h1 := Ideal.pow_right_mono hle 2 h1
  have h2 : A ∈ localTupleAugmentationIdeal K v p 1 ^ 2 := by
    have h3 : e.symm.toRingEquiv (e A) = A := e.symm_apply_apply A
    rwa [h3] at h1
  have h4 : ((p : D) ^ 2) ∣ (p : D) :=
    ((mem_localTupleAugmentationIdeal_sq_iff K v p 1 A).mp h2).2 0
  obtain ⟨E⟩ := hD
  have h5 : ((p : ℤ_[p]) ^ 2) ∣ (p : ℤ_[p]) := by
    have h6 := map_dvd E h4
    rwa [map_pow, map_natCast] at h6
  have h7 : ((p : ℤ_[p]) ^ 2) ∣ (p : ℤ_[p]) ^ 1 := by rwa [pow_one]
  have h8 := (pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).mp h7
  omega

private theorem coH_idealOrd_self {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : idealOrd v (primeIdeal v) = 1 :=
  Associates.count_self v.associates_irreducible

private theorem coH_idealOrd_one {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : idealOrd v 1 = 0 := by
  change (Associates.mk v.asIdeal).count (Associates.mk (1 : Ideal (𝓞 K))).factors = 0
  rw [Associates.mk_one, Associates.factors_one]
  exact Associates.count_zero v.associates_irreducible

end JointWitnessHelpers

/-- Paper: Complete Example B.3.3.2 and Remark B.3.3.4, p. 609. At `𝔭 = (7, √2 - 3)` in
`ℚ(√2)` with empty real modulus, the rank, splitting, density, and residue-prime hypotheses
hold together. The principal ideal `(2)` is a nonunit coprime cofactor, and the tuple `(7, 0)`
defines a nonzero conormal class at level one. The completed tower has a nontrivial limit and
its transition from level two to level one is not surjective. -/
theorem conormal_joint_seven :
    ∃ α : AlgebraicClosure ℚ, α ^ 2 = 2 ∧
      let K := IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
      ∃ (_ : NumberField K) (αO : 𝓞 K) (v : HeightOneSpectrum (𝓞 K)),
        let L := AlgebraicClosure K
        let D := v.adicCompletionIntegers K
        let I := towerModulus v 1
        letI : Fact (Nat.Prime 7) := ⟨by decide⟩
        (αO : K) = ⟨α, IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)⟩ ∧
        v.asIdeal = Ideal.span {(7 : 𝓞 K), αO - 3} ∧
        0 < NumberField.Units.rank K ∧ Odd 7 ∧
        RationalPrimeSplitsCompletelyInNormalClosure K 7 ∧
        RationalPrimeSplitsCompletelyInNormalClosure (rayClassFieldReal K L ∅) 7 ∧
        v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) ∧
        Nonempty (D ≃+* ℤ_[7]) ∧
        Subsingleton (RayClassGroup (1 : (Ideal (𝓞 K))⁰) ∅) ∧
        DenseRange (signedUnitToLocalUnits K ∅ v) ∧
        (∃ (q : Ideal (IntegralRayClassAlgebra K L 1 ∅)) (_ : q.IsMaximal)
           (hq : q.LiesOver v.asIdeal),
          completedBaseToResidue K L ∅ v q hq 1 ≠ 0 ∧
          conormalDim K L ∅ q I = 1) ∧
        (∃ b : (Ideal (𝓞 K))⁰, b.val = Ideal.span {(2 : 𝓞 K)} ∧
          b ≠ 1 ∧ IsCoprime b.val v.asIdeal) ∧
        (![7, 0] : Fin 2 → 𝓞 K) ∈ IntegralTupleSubalgebra K v 1 ∧
        idealOrd v (primeIdeal v) = 1 ∧
        drIndex K ∅ v 1 (DeligneRibet.mk I ∅ (primeIdeal v)) = 1 ∧
        indexIdempotent K L ∅ v 1 0 ≠ 0 ∧
        (∃ x ∈ completedAugmentationIdeal K L ∅ v 1,
          x ∉ completedAugmentationIdeal K L ∅ v 1 ^ 2 ∧
          completedToGeneric K L ∅ v 1 x = indexTupleElem K L ∅ v 1 ![7, 0]) ∧
        Nontrivial (CompletedTowerInverseLimit K L ∅ v) ∧
        ¬ Function.Surjective (completedTowerTransition K L ∅ v 1) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) two_pos
  refine ⟨α, hα, ?_⟩
  intro K
  have hα' : α ^ 2 = ((0 : ℤ) : AlgebraicClosure ℚ) * α + ((2 : ℤ) : AlgebraicClosure ℚ) := by
    push_cast; linear_combination hα
  have hd : Module.finrank ℚ K = 2 := coH_finrank hα' 3 (by decide)
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hd⟩
  have hF : NumberField K := inferInstance
  obtain ⟨a, haF, ha⟩ := coH_exists_integer hα'
  have ha2 : a ^ 2 = 2 := by push_cast at ha; linear_combination ha
  let ε : (𝓞 K)ˣ := ⟨1 + a, a - 1, by linear_combination ha2, by linear_combination ha2⟩
  have hp : Nat.Prime 7 := by decide
  obtain ⟨v, hv, hover, ⟨φ, φ₂, hφ, hφ₂, hmem, hsq⟩, hp1, hp2, hdense, hcl, hrank, hcard, hsplit⟩ :=
    coH_package hd ha 3 (by decide) coH_discr_eight (by norm_num)
      (by norm_num) 7 hp (by decide) 3 4 10 (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (-ε) (-1) (-1)
      (by rw [Units.val_neg]; change -(1 + a) = _; push_cast; ring)
      (by decide) (by decide) (by decide)
  have hD := completedLocalRing_iso_padicInt K 7 hp hsplit v hover
  refine ⟨hF, a, v, ?_⟩
  intro L D I
  have hodd : Odd 7 := by decide
  have h7 : (7 : 𝓞 K) ∈ v.asIdeal := by exact_mod_cast hp1
  refine ⟨haF, ?_, by rw [hrank]; exact one_pos, hodd, hsplit,
    coH_rayField_splits K hd ha 3 (by decide) coH_discr_eight 7 hp 3 4 (by decide) (by decide)
      (by decide) hcl, hover, hD, hcl, hdense, ?_, ?_, ?_, coH_idealOrd_self v, ?_, ?_, ?_, ?_,
    (completedTowerTransition_not_surjective K L ∅ hcl 7 hp hodd v hover hD hdense).1⟩
  · rw [hv]; push_cast; rfl
  · obtain ⟨q, hq1, hq2⟩ := coH_exists_over K L ∅ v
    refine ⟨q, hq1, hq2, ?_, ?_⟩
    · have : Nontrivial (IntegralRayClassAlgebra K L 1 ∅ ⧸ q) :=
        Ideal.Quotient.nontrivial_iff.mpr hq1.ne_top
      rw [map_one]
      exact one_ne_zero
    · exact conormalDim_eq_of_trivial_rayClass K L ∅ hcl 7 hp hodd v hover hD hdense 1 le_rfl q hq2
  · have h20 : (2 : 𝓞 K) ≠ 0 := two_ne_zero
    refine ⟨⟨Ideal.span {2}, mem_nonZeroDivisors_iff_ne_zero.mpr (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact h20)⟩, rfl, fun h ↦ ?_, ?_⟩
    · have h1 : Ideal.span {(2 : 𝓞 K)} = ⊤ := (congrArg Subtype.val h).trans Ideal.one_eq_top
      have hu : IsUnit (2 : 𝓞 K) := Ideal.span_singleton_eq_top.mp h1
      obtain ⟨-, hs, hi⟩ := coH_basis hd ha (fun n h ↦ by
        rw [← h] at ha
        have h2 : n ^ 2 = 0 * n + 2 := by exact_mod_cast ha
        have h3 : ∀ x : ZMod 3, x ^ 2 ≠ 0 * x + 2 := by decide
        exact h3 n (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) h2)) coH_discr_eight
      obtain ⟨ψ, -⟩ := coH_exists_hom ha hs hi 2 0 (by decide)
      have h4 := hu.map ψ
      rw [map_ofNat] at h4
      exact absurd h4 (by decide)
    · refine Ideal.isCoprime_iff_exists.mpr ⟨(-3) * 2, Ideal.mul_mem_left _ _
        (Ideal.mem_span_singleton_self _), 7, h7, by norm_num⟩
  · intro i
    fin_cases i
    change (0 : 𝓞 K) - 7 ∈ v.asIdeal ^ (0 + 1)
    rw [zero_sub, zero_add, pow_one]
    exact neg_mem h7
  · apply Fin.ext
    rw [drIndex_mk, coH_idealOrd_self]
    rfl
  · intro h
    have h1 : drIndex K ∅ v 1 (DeligneRibet.mk (towerModulus v 1) ∅ 1) = 0 := by
      apply Fin.ext
      rw [drIndex_mk, coH_idealOrd_one]
      rfl
    have h2 : (indexIdempotent K L ∅ v 1 0).toFun (DeligneRibet.mk (towerModulus v 1) ∅ 1) = 1 :=
      ite_eq_left h1
    rw [h] at h2
    exact zero_ne_one h2
  · obtain ⟨x, hx, hx2, hx3⟩ := coH_conormal_class K L ∅ hcl 7 hp hodd v hover hD hdense
    exact ⟨x, hx, hx2, hx3⟩
  · obtain ⟨E⟩ := completedTowerInverseLimit_iso_localRing K L ∅ hcl 7 hp hodd v hover hD hdense
    exact E.toEquiv.nontrivial

/-- Paper: Complete Corollary B.3.3.5 (`B:cor:simultaneous`), pp. 609–610. For every number field
`F` of positive unit rank, every fixed real modulus `𝔯`, and the set of all finite primes,
Questions `(Q2)`, `(Q3)`, and `(Q7)` each fail (and in particular cannot be fulfilled together). -/
theorem simultaneous_realization_fails (Ω : Type u) [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (hrank : 0 < NumberField.Units.rank F)
    (S : Set {τ : InfinitePlace F // τ.IsReal}) :
    ¬ QuestionQ2 F Ω S ∧
    ¬ QuestionQ3 F Ω S ∧
    ∃ (q : Ideal (IntegralRayClassAlgebra F Ω 1 S)) (_ : q.IsMaximal),
      ¬ QuestionQ7 F Ω S q :=
  ⟨questionQ2_false F Ω hrank S, questionQ3_false F Ω hrank S, questionQ7_false F Ω hrank S⟩

end TowerTransitionsAndCorollary

/-! ### Non-vacuity and sanity witness for §§B.3.2–B.3.3 -/

section ConormalObstructionWitness

/-- Paper: Complete B.3.2–B.3.3, pp. 607–609. Zero-sorry sanity and nontriviality witness for
`valuationRecursion`, `localTupleAugmentation`, `localTupleAugmentationIdeal`,
`localTupleTowerTransition`, and the modular arithmetic of Examples B.3.3.2 and B.3.3.3:
1. `valuationRecursion 7 2` evaluates to `1/2, 3/2, 5/2` at `i = 0, 1, 2`.
2. Over `ℚ` at the prime `v` over `7`, `(7, 0)` belongs to `localTupleAugmentationIdeal ℚ v 7 1`
   and does not belong to its square (witnessing nontriviality of the conormal module `J_1 / J_1²`),
   and `localTupleTowerTransition ℚ v 7 1` is not surjective (missing `(0, 7)`).
3. The concrete modular congruences of Examples B.3.3.2 (`ℚ(√2)` at `7`) and B.3.3.3 (`ℚ(√5)` at
   `11`) hold. -/
theorem conormalObstruction_witness :
    valuationRecursion 7 2 0 = 1 / 2 ∧
    valuationRecursion 7 2 1 = 3 / 2 ∧
    valuationRecursion 7 2 2 = 5 / 2 ∧
    (∃ v : HeightOneSpectrum (𝓞 ℚ),
      (∃ a ∈ localTupleAugmentationIdeal ℚ v 7 1,
        a ∉ localTupleAugmentationIdeal ℚ v 7 1 ^ 2) ∧
      ¬ Function.Surjective (localTupleTowerTransition ℚ v 7 1)) ∧
    10 ^ 2 ≡ 2 [MOD 49] ∧
    11 ^ 3 ≡ 1 + 7 [MOD 49] ∧
    85 ^ 2 - 85 - 1 = 59 * 121 ∧
    85 ^ 10 ≡ 1 + 10 * 11 [MOD 121] := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · norm_num [valuationRecursion]
  · norm_num [valuationRecursion]
  · norm_num [valuationRecursion]
  · have hp7 : Nat.Prime 7 := by decide
    have : Fact (Nat.Prime 7) := ⟨hp7⟩
    let p7 : Nat.Primes := ⟨7, hp7⟩
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm p7
    let e : ℤ_[7] ≃+* v.adicCompletionIntegers ℚ :=
      (PadicInt.adicCompletionIntegersEquiv (R := 𝓞 ℚ) p7).toRingEquiv
    have h7_not_unit : ¬ IsUnit (7 : ℤ_[7]) := by
      rw [PadicInt.isUnit_iff]
      change ¬ ‖((7 : ℕ) : ℤ_[7])‖ = 1
      rw [PadicInt.norm_p]
      norm_num
    have h49_not_dvd_7 :
        ¬ ((7 : v.adicCompletionIntegers ℚ) ^ 2 ∣ (7 : v.adicCompletionIntegers ℚ)) := by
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
    refine ⟨v, ?_, ?_⟩
    · have haMem : (![(7 : v.adicCompletionIntegers ℚ), 0] :
          Fin 2 → v.adicCompletionIntegers ℚ) ∈ LocalTupleSubalgebra ℚ v 7 1 := by
        intro i
        fin_cases i
        simp
      let a : LocalTupleRing ℚ v 7 1 := ⟨![(7 : v.adicCompletionIntegers ℚ), 0], haMem⟩
      have haJ : a ∈ localTupleAugmentationIdeal ℚ v 7 1 := rfl
      refine ⟨a, haJ, fun haJ2 ↦ ?_⟩
      have h7_dvd_coord0 : ∀ x ∈ localTupleAugmentationIdeal ℚ v 7 1,
          (7 : v.adicCompletionIntegers ℚ) ∣ x.val 0 := by
        intro x hx
        have h1 : x.val 1 = 0 := hx
        have hd := x.property 0
        change ((7 : v.adicCompletionIntegers ℚ) ^ 1) ∣ (x.val 1 - x.val 0) at hd
        rw [pow_one, h1, zero_sub] at hd
        exact dvd_neg.mp hd
      have h49_dvd_sq : ∀ z ∈ localTupleAugmentationIdeal ℚ v 7 1 ^ 2,
          (7 : v.adicCompletionIntegers ℚ) ^ 2 ∣ z.val 0 := by
        intro z hz
        rw [pow_two] at hz
        refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun u v hu hv ↦ ?_)
        · rcases h7_dvd_coord0 x hx with ⟨cx, hcx⟩
          rcases h7_dvd_coord0 y hy with ⟨cy, hcy⟩
          refine ⟨cx * cy, ?_⟩
          change x.val 0 * y.val 0 = (7 : v.adicCompletionIntegers ℚ) ^ 2 * (cx * cy)
          rw [hcx, hcy]
          ring
        · exact dvd_add hu hv
      exact h49_not_dvd_7 (h49_dvd_sq a haJ2)
    · intro hsurj
      have ht₁Mem : (![0, (7 : v.adicCompletionIntegers ℚ)] :
          Fin 2 → v.adicCompletionIntegers ℚ) ∈ LocalTupleSubalgebra ℚ v 7 1 := by
        intro i
        fin_cases i
        simp
      rcases hsurj ⟨![0, (7 : v.adicCompletionIntegers ℚ)], ht₁Mem⟩ with ⟨b, hb⟩
      have h1 := b.property 1
      change ((7 : v.adicCompletionIntegers ℚ) ^ 2) ∣ (b.val 2 - b.val 1) at h1
      have hb0 : b.val 1 = 0 := congrArg (fun x : LocalTupleRing ℚ v 7 1 ↦ x.val 0) hb
      have hb1 : b.val 2 = (7 : v.adicCompletionIntegers ℚ) :=
        congrArg (fun x : LocalTupleRing ℚ v 7 1 ↦ x.val 1) hb
      rw [hb1, hb0, sub_zero] at h1
      exact h49_not_dvd_7 h1

end ConormalObstructionWitness

end Masullo.AppendixB
