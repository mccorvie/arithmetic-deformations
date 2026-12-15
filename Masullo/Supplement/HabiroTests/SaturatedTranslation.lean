module

public import Masullo.Supplement.HabiroTests.SaturatedAlgebra
import Masullo.Supplement.HabiroTests.SaturatedTranslation_Imports

/-! Supplementary material outside the numbered results of Complete.

ADII v1, §10.6.1, p. 41 (TeX lines 3376–3414). A horizontal element forced by
translation (Proposition 10.6.4) and an extra constant after localization
(Example 10.6.2), for the factorially completed saturation `Ê` of `Sec10l`.

The specialization of `Ê` at `ζ_m` is `Ê/t_m Ê`, an algebra over `S/(t_m) = ℤ[ζ_m]`. Its
horizontal elements are the classes of `x ∈ Ê` with `∂x ∈ t_m Ê`. -/

public section
noncomputable section
namespace Masullo.ADII.ToricPresentation

open CategoryTheory Hab
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Lc" e => Localization (commonDenominators e)

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-- Paper: ADII §10.6.1, p. 41. Polynomials lie in the saturation. -/
theorem polynomial_mem_saturation (U : ToricPresentation e R) (f : P[e]) :
    algebraMap P[e] (Lc e) f ∈ U.saturation :=
  Algebra.mem_inf.mpr ⟨Algebra.subset_adjoin (Or.inl ⟨f, rfl⟩),
    Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin
      (Or.inl ⟨algebraMap P[e] (U.toAmbient.Bf U.J) f, AlgHom.commutes (toCommon U) f⟩)))⟩

/-- Paper: ADII §10.6.1, p. 41. A polynomial as an element of `E`. -/
@[expose] def ofPE (U : ToricPresentation e R) (f : P[e]) : U.saturation :=
  ⟨algebraMap P[e] (Lc e) f, U.polynomial_mem_saturation f⟩

/-! ### The specialization at `ζ_m` and its horizontal elements -/

/-- Paper: ADII Proposition 10.6.4, p. 41. The ideal `t_m Ê` of the factorially completed
saturation. -/
@[expose] def cyclIdeal (U : ToricPresentation e R) (m : ℕ) : Ideal U.GESystem.limit :=
  Ideal.span {U.GESystem.of (algebraMap S U.saturation (cycl m))}

/-- Paper: ADII Proposition 10.6.4, p. 41. The horizontal elements of the specialization
`Ê/t_m Ê` for the derivative `δ`: the classes of `x ∈ Ê` with `δx ∈ t_m Ê`. -/
@[expose] def horizontals (U : ToricPresentation e R) (δ : U.GESystem.limit →ₗ[S] U.GESystem.limit)
    (m : ℕ) : Set (U.GESystem.limit ⧸ U.cyclIdeal m) :=
  {c | ∃ x, Ideal.Quotient.mk _ x = c ∧ δ x ∈ U.cyclIdeal m}

/-- Paper: ADII Proposition 10.6.4, p. 41. The scalars `S/(t_m) = ℤ[ζ_m]` act on `Ê/t_m Ê`. -/
@[expose] def scalarsToSpecialized (U : ToricPresentation e R) (m : ℕ) :
    S ⧸ Ideal.span {cycl m} →+* U.GESystem.limit ⧸ U.cyclIdeal m :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (U.GESystem.of.comp (algebraMap S U.saturation)))
    (fun x hx => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      have h0 : Ideal.Quotient.mk (U.cyclIdeal m)
          (U.GESystem.of (algebraMap S U.saturation (cycl m))) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simp only [RingHom.comp_apply, map_mul]
      rw [h0, mul_zero])

/-- Paper: ADII Proposition 10.6.4, p. 41. The map `O[X] → Ê/t_m Ê`, `X ↦ X`, from the
polynomials in the first variable over `O = S/(t_m) = ℤ[ζ_m]`. -/
@[expose] def specializedPolyMap (U : ToricPresentation e R) (i : Fin e) (m : ℕ) :
    Polynomial (S ⧸ Ideal.span {cycl m}) →+* U.GESystem.limit ⧸ U.cyclIdeal m :=
  Polynomial.eval₂RingHom (U.scalarsToSpecialized m)
    (Ideal.Quotient.mk _ (U.GESystem.of (U.ofPE (MvPolynomial.X i))))

/-- Paper: ADII Proposition 10.6.4, p. 41. The same map after inverting an integer `N`:
`O[1/N][X] → (Ê/t_m Ê)[1/N]`. -/
@[expose] def specializedPolyMapAway (U : ToricPresentation e R) (i : Fin e) (m N : ℕ) :
    Polynomial (Localization.Away (N : S ⧸ Ideal.span {cycl m})) →+*
      Localization.Away (N : U.GESystem.limit ⧸ U.cyclIdeal m) :=
  Polynomial.eval₂RingHom
    (IsLocalization.Away.lift (N : S ⧸ Ideal.span {cycl m})
      (g := (algebraMap (U.GESystem.limit ⧸ U.cyclIdeal m)
        (Localization.Away (N : U.GESystem.limit ⧸ U.cyclIdeal m))).comp
        (U.scalarsToSpecialized m))
      (by rw [RingHom.comp_apply, map_natCast]; exact IsLocalization.Away.algebraMap_isUnit _))
    (algebraMap (U.GESystem.limit ⧸ U.cyclIdeal m)
      (Localization.Away (N : U.GESystem.limit ⧸ U.cyclIdeal m))
      (Ideal.Quotient.mk (U.cyclIdeal m) (U.GESystem.of (U.ofPE (MvPolynomial.X i)))))

/-- Paper: ADII Proposition 10.6.4, p. 41. The horizontal elements of `(Ê/t_m Ê)[1/N]`: the
fractions `y/N^k` with `y` horizontal. -/
@[expose] def horizontalsAway (U : ToricPresentation e R)
    (δ : U.GESystem.limit →ₗ[S] U.GESystem.limit) (m N : ℕ) :
    Set (Localization.Away (N : U.GESystem.limit ⧸ U.cyclIdeal m)) :=
  {c | ∃ y ∈ U.horizontals δ m, ∃ k : ℕ,
    c = IsLocalization.mk' (Localization.Away (N : U.GESystem.limit ⧸ U.cyclIdeal m)) y
      (⟨(N : U.GESystem.limit ⧸ U.cyclIdeal m) ^ k, k, rfl⟩ :
        Submonoid.powers (N : U.GESystem.limit ⧸ U.cyclIdeal m))}

section Sec10mQuotient

/-- The kernels of the rational Taylor expansions decrease. -/
private theorem sec10m_taylor_le (U : ToricPresentation e R) {m n : ℕ} (hmn : m ≤ n)
    (z : Lc e) (hz : U.taylorExpansion n z = 0) : U.taylorExpansion m z = 0 := by
  let f₁ : U.toPresentation.T n →+* U.toPresentation.T m :=
    (rationalMap (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn))).toRingHom
  have key : U.taylorExpansion m = f₁.comp (U.taylorExpansion n) := by
    refine IsLocalization.ringHom_ext (commonDenominators e) (RingHom.ext fun x => ?_)
    have h1 : U.taylorExpansion m (algebraMap P[e] _ x) = U.toPresentation.toT m x :=
      IsLocalization.lift_eq _ x
    have h2 : f₁ (U.taylorExpansion n (algebraMap P[e] _ x)) = U.toPresentation.toT m x :=
      (congrArg f₁ (IsLocalization.lift_eq _ x)).trans (Algebra.TensorProduct.map_tmul _ _ _ _)
    exact h1.trans h2.symm
  rw [key, RingHom.comp_apply, hz, map_zero]

/-- Among `[r+1]_q, …, [r+m]_q` one is divisible by `t_m`. -/
private theorem sec10m_d_mul_dvd {m : ℕ} (hm : 1 < m) (r : ℕ) : d r * cycl m ∣ d (r + m) := by
  rw [d_eq_prod, d_eq_prod, Finset.prod_range_add]
  refine mul_dvd_mul_left _ ?_
  have hmod : r % m < m := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod r m
  have hlt : m - 1 - r % m < m := by omega
  have heq : r + (m - 1 - r % m) + 1 = m * (r / m) + m := by omega
  have hdvd : cycl m ∣ qInt (r + (m - 1 - r % m) + 1) := by
    rw [qInt_eq_prod_cycl (by omega)]
    refine Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩)
    rw [heq]
    exact Dvd.intro (r / m + 1) (by ring)
  exact hdvd.trans
    (Finset.dvd_prod_of_mem (fun x => qInt (r + x + 1)) (Finset.mem_range.mpr hlt))

private theorem sec10m_isUnit_cycl (e : ℕ) {m : ℕ} (hm : 1 < m) :
    IsUnit (algebraMap S (Lc e) (cycl m)) := by
  rw [IsScalarTower.algebraMap_apply S P[e] (Lc e)]
  exact IsLocalization.map_units (Lc e)
    (⟨_, cycl_mem_commonDenominators e hm⟩ : commonDenominators e)

private theorem sec10m_cycl_cancel (U : ToricPresentation e R) {m : ℕ} (hm : 1 < m)
    {x y : U.saturation}
    (h : algebraMap S U.saturation (cycl m) * x = algebraMap S U.saturation (cycl m) * y) :
    x = y := by
  have h' := congrArg U.saturation.val h
  rw [map_mul, map_mul, AlgHom.commutes] at h'
  exact Subtype.ext ((sec10m_isUnit_cycl e hm).mul_left_cancel h')

/-- Paper: ADII Proposition 10.6.4 (proof), p. 41. The estimate `G_{r+m} E ⊂ t_m G_r E`, in the
colon form of Lemma 4.1.1. -/
private theorem sec10m_colonShrinks (U : ToricPresentation e R) {m : ℕ} (hm : 1 < m) :
    U.GESystem.ColonShrinks (algebraMap S U.saturation (cycl m)) := by
  intro r
  refine ⟨r + m, Nat.le_add_right r m, fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := sec10m_d_mul_dvd hm r
  have hx' : algebraMap S U.saturation (cycl m) * x ∈
      Ideal.span {algebraMap S U.saturation (d (r + m))} * U.FE (r + m) := hx
  obtain ⟨y, hy, hxy⟩ := Ideal.mem_span_singleton_mul.mp hx'
  have hxe : x = algebraMap S U.saturation (d r) * (algebraMap S U.saturation q * y) := by
    apply sec10m_cycl_cancel U hm
    rw [← hxy, hq, map_mul, map_mul]
    ring
  have hy' : U.taylorExpansion (r + m) (y : Lc e) = 0 := RingHom.mem_ker.mp hy
  have hyr : y ∈ U.FE r :=
    RingHom.mem_ker.mpr (sec10m_taylor_le U (Nat.le_add_right r m) _ hy')
  have hgoal : x ∈ Ideal.span {algebraMap S U.saturation (d r)} * U.FE r := by
    rw [hxe]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_left _ _ hyr)
  exact hgoal

/-- If `a` satisfies the colon condition and some level lies in `(a)`, then
`A/(a) → Â/(a)` is bijective. -/
private theorem sec10m_quotient_bijective {A : Type} [CommRing A] (F : Masullo.System A) (a : A)
    (hc : F.ColonShrinks a) (N : ℕ) (hN : F.level N ≤ Ideal.span {a})
    (hle : Ideal.span {a} ≤ (Ideal.span {F.of a}).comap F.of) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {F.of a}) F.of hle) := by
  have hΦ : ∀ x : A, F.quotientAddIdealEquiv a hc
      (Ideal.quotientMap (Ideal.span {F.of a}) F.of hle (Ideal.Quotient.mk _ x)) =
        (F.addIdeal (Ideal.span {a})).of x := by
    intro x
    rw [Ideal.quotientMap_mk]
    exact (F.quotientAddIdealEquiv_mk a hc _).trans (F.addIdealMap_of _ x)
  have hof : ∀ (x : A) (n : ℕ), ((F.addIdeal (Ideal.span {a})).of x).val n =
      Ideal.Quotient.mk _ x := fun _ _ => rfl
  have hNle : (F.addIdeal (Ideal.span {a})).level N ≤ Ideal.span {a} := sup_le hN le_rfl
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h0 : (F.addIdeal (Ideal.span {a})).of x = 0 := by rw [← hΦ, hy, map_zero]
    have h1 : Ideal.Quotient.mk ((F.addIdeal (Ideal.span {a})).level N) x = 0 :=
      (hof x N).symm.trans (congrFun (congrArg Subtype.val h0) N)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hNle (Ideal.Quotient.eq_zero_iff_mem.mp h1))
  · intro z
    obtain ⟨ξ, rfl⟩ := (F.quotientAddIdealEquiv a hc).symm.surjective z
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ξ.val N)
    refine ⟨Ideal.Quotient.mk _ x, (F.quotientAddIdealEquiv a hc).injective ?_⟩
    rw [hΦ, RingEquiv.apply_symm_apply]
    apply Subtype.ext
    funext n
    rw [hof]
    rcases le_total n N with hnN | hNn
    · rw [← (F.addIdeal (Ideal.span {a})).compat ξ hnN, ← hx, Ideal.Quotient.factor_mk]
    · obtain ⟨xn, hxn⟩ := Ideal.Quotient.mk_surjective (ξ.val n)
      have hcomp := (F.addIdeal (Ideal.span {a})).compat ξ hNn
      rw [← hxn, ← hx, Ideal.Quotient.factor_mk] at hcomp
      have hmem : xn - x ∈ (F.addIdeal (Ideal.span {a})).level n :=
        (le_sup_right : Ideal.span {a} ≤ F.level n ⊔ Ideal.span {a})
          (hNle (Ideal.Quotient.eq.mp hcomp))
      rw [← hxn]
      exact (Ideal.Quotient.eq.mpr hmem).symm

/-- Paper: ADII Proposition 10.6.4 (proof), p. 41. The estimate `G_m E ⊂ t_m E`. -/
private theorem sec10m_GE_le_span (U : ToricPresentation e R) {m : ℕ} (hm : 1 < m) :
    U.GESystem.level m ≤ Ideal.span {algebraMap S U.saturation (cycl m)} := by
  have hdvd : cycl m ∣ d m := by
    have h := sec10m_d_mul_dvd hm 0
    rwa [d_zero, one_mul, zero_add] at h
  have hG : U.GE m ≤ Ideal.span {algebraMap S U.saturation (cycl m)} := by
    rw [GE]
    exact Ideal.mul_le_left.trans
      (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hdvd))
  exact hG

end Sec10mQuotient

/-- Paper: ADII Proposition 10.6.4 (proof), p. 41. The specialization `C = E/t_m E` is
identified with `Ê/t_m Ê` by the argument of Lemma 10.4.1. -/
theorem saturation_quotient_bijective (U : ToricPresentation e R) {m : ℕ} (hm : 1 < m) :
    Function.Bijective (Ideal.quotientMap (U.cyclIdeal m) U.GESystem.of
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _))) :
        Ideal.span {algebraMap S U.saturation (cycl m)} ≤ (U.cyclIdeal m).comap U.GESystem.of)) :=
  sec10m_quotient_bijective U.GESystem _ (sec10m_colonShrinks U hm) m (sec10m_GE_le_span U hm) _

/-! ### Proposition 10.6.4 -/

/-- Paper: ADII Proposition 10.6.4, p. 41. The presentation `P = S[X, Y]`, `J = (Y − X − 1)`,
with `X = T₀` and `Y = T₁`. -/
@[expose] def IsTranslatedPresentation (U : ToricPresentation 2 R) : Prop :=
  U.J = Ideal.span {MvPolynomial.X 1 - MvPolynomial.X 0 - 1}

section Sec10mTranslated

private theorem sec10m_translated_ker (f : P[2] →ₐ[S] P[1])
    (hf0 : f (MvPolynomial.X 0) = MvPolynomial.X 0)
    (hf1 : f (MvPolynomial.X 1) = MvPolynomial.X 0 + 1) :
    RingHom.ker f.toRingHom = Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 : P[2])} := by
  let ι : P[1] →ₐ[S] P[2] := MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X 0 : P[2]))
  have hι : ι (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ _
  have key : ∀ g : P[2], g - ι (f g) ∈
      Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 : P[2])} := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]
      exact zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p i hp =>
      have hi : (MvPolynomial.X i : P[2]) - ι (f (MvPolynomial.X i)) ∈
          Ideal.span {(MvPolynomial.X 1 - MvPolynomial.X 0 - 1 : P[2])} := by
        fin_cases i
        · change (MvPolynomial.X 0 : P[2]) - ι (f (MvPolynomial.X 0)) ∈ _
          rw [hf0, hι, sub_self]
          exact zero_mem _
        · change (MvPolynomial.X 1 : P[2]) - ι (f (MvPolynomial.X 1)) ∈ _
          rw [hf1, map_add, hι, map_one, ← sub_sub]
          exact Ideal.mem_span_singleton_self _
      have he : p * MvPolynomial.X i - ι (f (p * MvPolynomial.X i)) =
          (p - ι (f p)) * MvPolynomial.X i +
            ι (f p) * (MvPolynomial.X i - ι (f (MvPolynomial.X i))) := by
        rw [map_mul, map_mul]
        ring
      rw [he]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)
  apply le_antisymm
  · intro g hg
    have hg' : f g = 0 := hg
    have hk := key g
    rwa [hg', map_zero, sub_zero] at hk
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine RingHom.mem_ker.mpr ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub, hf1, hf0, map_one]
    ring

private theorem sec10m_translated_onto (f : P[2] →ₐ[S] P[1])
    (hf0 : f (MvPolynomial.X 0) = MvPolynomial.X 0) : Function.Surjective f := by
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add f p' q'⟩
  | mul_X p i hp =>
    obtain ⟨p', rfl⟩ := hp
    exact ⟨p' * MvPolynomial.X 0, by rw [map_mul, hf0, Subsingleton.elim i 0]⟩

end Sec10mTranslated

/-- Paper: ADII Proposition 10.6.4, p. 41. Non-vacuity: the evaluation `S[X, Y] → S[x]`,
`X ↦ x`, `Y ↦ x + 1`, is such a presentation. -/
theorem exists_translatedPresentation :
    ∃ U : ToricPresentation 2 P[1], IsTranslatedPresentation U := by
  have hf0 : MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 + 1] : Fin 2 → P[1])
      (MvPolynomial.X 0 : P[2]) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ _
  have hf1 : MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 + 1] : Fin 2 → P[1])
      (MvPolynomial.X 1 : P[2]) = MvPolynomial.X 0 + 1 := MvPolynomial.aeval_X _ _
  obtain ⟨U, hU⟩ := ToricPresentation.exists_of_eval (e := 2) (R := P[1]) inferInstance
    (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 + 1] : Fin 2 → P[1]))
    (sec10m_translated_onto _ hf0)
  refine ⟨U, ?_⟩
  rw [IsTranslatedPresentation, Presentation.J, hU]
  exact sec10m_translated_ker _ hf0 hf1

/-- Paper: ADII Proposition 10.6.4, p. 41. Differentiation in `Y` over `S[X]` preserves the
saturation and lowers its filtration by at most one (it carries level `n + 1` into level
`n`, as in `IsSaturatedDeriv`; it does not preserve each level, e.g. `Y − X − 1 ∈ G₁` has
derivative `1 ∉ G₁`), so it extends uniquely to `Ê`. -/
theorem exists_saturatedDeriv_translated {U : ToricPresentation 2 R}
    (hU : IsTranslatedPresentation U) : ∃! δ, U.IsSaturatedDeriv 1 δ := by
  sorry

/-- Paper: ADII Proposition 10.6.4, p. 41. A horizontal element forced by translation: for
`P = S[X, Y]`, `J = (Y − X − 1)`, differentiation in `Y`, an odd prime `ℓ` and `m = 2ℓ`,
the map from `O[X]`, `O = ℤ[ζ_m] = S/(t_m)`, to the horizontal elements of the specialized
factorially completed envelope `Ê/t_m Ê` lands in the horizontal elements and is not an
isomorphism onto them. -/
theorem translated_not_iso {U : ToricPresentation 2 R} (hU : IsTranslatedPresentation U)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) {δ : U.GESystem.limit →ₗ[S] U.GESystem.limit}
    (hδ : U.IsSaturatedDeriv 1 δ) :
    Set.range (U.specializedPolyMap 0 (2 * ℓ)) ⊆ U.horizontals δ (2 * ℓ) ∧
    ¬ (Function.Injective (U.specializedPolyMap 0 (2 * ℓ)) ∧
      Set.range (U.specializedPolyMap 0 (2 * ℓ)) = U.horizontals δ (2 * ℓ)) := by
  sorry

/-- Paper: ADII Proposition 10.6.4, p. 41. The same test applies over `ℤ[1/N]` for every fixed
`N ≥ 1` with `ℓ ∤ N`: the map lands in the horizontal elements after inverting `N` and is not
an isomorphism onto them. -/
theorem translated_not_iso_away {U : ToricPresentation 2 R} (hU : IsTranslatedPresentation U)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) {N : ℕ} (hN : 1 ≤ N) (hℓN : ¬ ℓ ∣ N)
    {δ : U.GESystem.limit →ₗ[S] U.GESystem.limit} (hδ : U.IsSaturatedDeriv 1 δ) :
    Set.range (U.specializedPolyMapAway 0 (2 * ℓ) N) ⊆ U.horizontalsAway δ (2 * ℓ) N ∧
    ¬ (Function.Injective (U.specializedPolyMapAway 0 (2 * ℓ) N) ∧
      Set.range (U.specializedPolyMapAway 0 (2 * ℓ) N) = U.horizontalsAway δ (2 * ℓ) N) := by
  sorry

/-- Paper: ADII Proposition 10.6.4, p. 41. Joint non-vacuity for `translated_not_iso` and
`translated_not_iso_away`: on the translated presentation of the line there is an extension
`δ` of `∂_Y` with `δ(Y) = 1` and `δ(X) = 0`, the element `1` is nonzero in `Ê/t₆ Ê`, and the
polynomial maps at `m = 6` (also after inverting `2`) are injective and send `X` to a
horizontal element, and the numerical hypotheses hold for `ℓ = 3`, `N = 2`. -/
theorem translation_sanity :
    ∃ (U : ToricPresentation 2 P[1]) (δ : U.GESystem.limit →ₗ[S] U.GESystem.limit),
      IsTranslatedPresentation U ∧ U.IsSaturatedDeriv 1 δ ∧
      δ (U.GESystem.of (U.ofPE (MvPolynomial.X 1))) = U.GESystem.of (U.ofPE 1) ∧
      δ (U.GESystem.of (U.ofPE (MvPolynomial.X 0))) = U.GESystem.of (U.ofPE 0) ∧
      U.GESystem.of (U.ofPE 1) ∉ U.cyclIdeal 6 ∧
      Function.Injective (U.specializedPolyMap 0 6) ∧
      U.specializedPolyMap 0 6 Polynomial.X ∈ U.horizontals δ 6 ∧
      Function.Injective (U.specializedPolyMapAway 0 6 2) ∧
      U.specializedPolyMapAway 0 6 2 Polynomial.X ∈ U.horizontalsAway δ 6 2 ∧
      Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ 1 ≤ (2 : ℕ) ∧ ¬ (3 : ℕ) ∣ 2 := by
  sorry

/-! ### Example 10.6.2 -/

/-- Paper: ADII Example 10.6.2, p. 41. `s = t₆ = t − 2q` with `t = t₃`. -/
theorem cycl_six_eq_sub : cycl 6 = cycl 3 - 2 * Polynomial.X := by
  rw [cycl, cycl, Polynomial.cyclotomic_six, Polynomial.cyclotomic_three]
  ring

section Sec10mTwo

private theorem sec10m_identity {A : Type*} [CommRing A] {t q u v w T : A}
    (h2 : ∀ x y : A, 2 * x = 2 * y → x = y) (hu : t * u = T ^ 3 - 2)
    (hv : (t - 2 * q) * v = T ^ 6 - 2) (hw : 2 * w = v - t * u ^ 2) :
    (t - 2 * q) * w = 1 + 2 * t * u + q * t * u ^ 2 := by
  apply h2
  linear_combination (t - 2 * q) * hw + hv - (T ^ 3 + t * u + 2) * hu

private theorem sec10m_unit {A : Type*} [CommRing A] {t q u w : A}
    (h : (t - 2 * q) * w = 1 + 2 * t * u + q * t * u ^ 2) :
    t * (w - q * u ^ 2) - 1 = (t * u + q * w) * 2 := by
  linear_combination h

private theorem sec10m_isUnit_two (e : ℕ) : IsUnit (2 : Lc e) := by
  have h : IsUnit (algebraMap P[e] (Lc e) ((2 : ℤ) : P[e])) := IsLocalization.map_units (Lc e)
    (⟨((2 : ℤ) : P[e]), int_mem_commonDenominators e (by norm_num)⟩ : commonDenominators e)
  rwa [Int.cast_ofNat, map_ofNat] at h

private theorem sec10m_two_cancel (U : ToricPresentation e R) (x y : U.saturation)
    (h : 2 * x = 2 * y) : x = y := by
  apply Subtype.ext
  have h' := congrArg U.saturation.val h
  rw [map_mul, map_mul, map_ofNat] at h'
  exact (sec10m_isUnit_two e).mul_left_cancel h'

private theorem sec10m_ofPE_pow_sub_two (U : ToricPresentation e R) (i : Fin e) (m : ℕ) :
    U.ofPE (MvPolynomial.X i ^ m - 2) = U.ofPE (MvPolynomial.X i) ^ m - 2 := by
  apply Subtype.ext
  change algebraMap P[e] (Lc e) _ = U.saturation.val (U.ofPE (MvPolynomial.X i) ^ m - 2)
  rw [map_sub, map_pow, map_ofNat, map_sub, map_pow, map_ofNat]
  rfl

private theorem sec10m_cycl_six (U : ToricPresentation e R) :
    algebraMap S U.saturation (cycl 6) =
      algebraMap S U.saturation (cycl 3) - 2 * algebraMap S U.saturation Polynomial.X := by
  rw [cycl_six_eq_sub, map_sub, map_mul, map_ofNat]

private theorem sec10m_frac_spec {e : ℕ} (x : P[e]) {j : ℕ} (hj : 1 < j) :
    algebraMap S (Lc e) (cycl j) * frac x hj = algebraMap P[e] _ x := by
  rw [IsScalarTower.algebraMap_apply S P[e] (Lc e), frac, Localization.mk_eq_mk'_apply]
  exact IsLocalization.mk'_spec' _ x ⟨_, cycl_mem_commonDenominators e hj⟩

private theorem sec10m_toric_adams_X {e : ℕ} (L : Ambient P[e]) (toric : L.IsToric) (i : Fin e)
    (m : ℕ) (hm : m ≠ 0) : L.lambda.adams m (MvPolynomial.X i) = MvPolynomial.X i ^ m := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => rw [L.lambda.adams_one, AddMonoidHom.id_apply, pow_one]
  | prime p hp => exact toric ⟨p, hp⟩ i
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := fun h0 => hm (by rw [h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    rw [← L.special.adams_adams, hb hb0, ← L.special.coe_adamsRingHom ha0, map_pow,
      L.special.coe_adamsRingHom ha0, ha ha0, ← pow_mul]

private theorem sec10m_qInt_mem (e : ℕ) {j : ℕ} (hj : 1 < j) :
    algebraMap S P[e] (qInt j) ∈ qIntDenoms e :=
  Submonoid.mem_map_of_mem (algebraMap S P[e])
    (Submonoid.subset_closure ⟨j - 1, by simp only; rw [Nat.sub_add_cancel hj.le]⟩)

private theorem sec10m_frac_mem_Wloc {e : ℕ} (x : P[e]) {j : ℕ} (hj : 1 < j) :
    frac x hj ∈ Wloc e := by
  obtain ⟨c, hc⟩ : cycl j ∣ qInt j := by
    rw [qInt_eq_prod_cycl (by omega)]
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self j (by omega)⟩)
  have hQ := sec10m_qInt_mem e hj
  have h1 : algebraMap P[e] (Lc e) (algebraMap S P[e] (cycl j) * algebraMap S P[e] c) *
      IsLocalization.mk' (Lc e) (1 : P[e])
        (⟨algebraMap S P[e] (qInt j), qIntDenoms_le e hQ⟩ : commonDenominators e) = 1 := by
    rw [← map_mul, ← hc]
    exact (IsLocalization.mk'_spec' (Lc e) (1 : P[e]) ⟨_, qIntDenoms_le e hQ⟩).trans (map_one _)
  have he : frac x hj = algebraMap P[e] (Lc e) (x * algebraMap S P[e] c) *
      Localization.mk 1 ⟨algebraMap S P[e] (qInt j), qIntDenoms_le e hQ⟩ := by
    rw [frac, Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply,
      IsLocalization.mk'_eq_iff_eq_mul]
    dsimp only
    rw [map_mul] at h1 ⊢
    linear_combination (-(algebraMap P[e] (Lc e) x)) * h1
  rw [he]
  exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
    (Algebra.subset_adjoin (Or.inr ⟨_, hQ, rfl⟩))

end Sec10mTwo

/-- Paper: ADII Example 10.6.2, p. 41. For `P = S[T]`, `J = (T − 2)`, the saturated envelope
contains `u = (T³ − 2)/t`, `v = (T⁶ − 2)/s` and `w = (v − tu²)/2`. -/
theorem two_saturated_elements {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) :
    ∃ u v w : U.saturation,
      algebraMap S _ (cycl 3) * u = U.ofPE (MvPolynomial.X 0 ^ 3 - 2) ∧
        algebraMap S _ (cycl 6) * v = U.ofPE (MvPolynomial.X 0 ^ 6 - 2) ∧
          2 * w = v - algebraMap S _ (cycl 3) * u ^ 2 := by
  have hU' : U.ε = MvPolynomial.aeval (fun _ : Fin 1 => (2 : S)) := hU
  have hf : (MvPolynomial.X 0 - 2 : P[1]) ∈ U.J := by
    refine (RingHom.mem_ker (f := U.ε.toRingHom)).mpr ?_
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hU', map_sub, MvPolynomial.aeval_X,
      map_ofNat, sub_self]
  have hψ : ∀ m : ℕ, m ≠ 0 → U.toAmbient.lambda.adams m (MvPolynomial.X 0 - 2 : P[1]) =
      MvPolynomial.X 0 ^ m - 2 := by
    intro m hm0
    have hX := sec10m_toric_adams_X U.toAmbient U.toric 0 m hm0
    rw [← U.toAmbient.special.coe_adamsRingHom hm0] at hX ⊢
    rw [map_sub, map_ofNat, hX]
  have h3 : 1 < 3 := by norm_num
  have h6 : 1 < 6 := by norm_num
  have hle : U.enlarged .ad ≤ U.rationalAd := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hu_ad : frac (MvPolynomial.X 0 ^ 3 - 2 : P[1]) h3 ∈ U.enlarged .ad := by
    have h := adams_frac_mem_range U hf Nat.prime_three.isPrimePow
    rw [hψ 3 (by norm_num)] at h
    exact Algebra.subset_adjoin (Or.inl h)
  have hv_ad : frac (MvPolynomial.X 0 ^ 6 - 2 : P[1]) h6 ∈ U.enlarged .ad :=
    Algebra.subset_adjoin (Or.inr ⟨MvPolynomial.X 0 - 2, hf, 6, twoPrimes_six, by
      rw [hψ 6 (by norm_num)]⟩)
  have hu_W := sec10m_frac_mem_Wloc (MvPolynomial.X 0 ^ 3 - 2 : P[1]) h3
  have hv_W := sec10m_frac_mem_Wloc (MvPolynomial.X 0 ^ 6 - 2 : P[1]) h6
  have hu_spec := sec10m_frac_spec (MvPolynomial.X 0 ^ 3 - 2 : P[1]) h3
  have hv_spec := sec10m_frac_spec (MvPolynomial.X 0 ^ 6 - 2 : P[1]) h6
  have hs_spec := sec10m_frac_spec (1 : P[1]) h6
  have hs_W := sec10m_frac_mem_Wloc (1 : P[1]) h6
  generalize frac (MvPolynomial.X 0 ^ 3 - 2 : P[1]) h3 = uL at hu_ad hu_W hu_spec
  generalize frac (MvPolynomial.X 0 ^ 6 - 2 : P[1]) h6 = vL at hv_ad hv_W hv_spec
  generalize frac (1 : P[1]) h6 = sL at hs_W hs_spec
  have h6' : algebraMap S (Lc 1) (cycl 6) =
      algebraMap S (Lc 1) (cycl 3) - 2 * algebraMap S (Lc 1) Polynomial.X := by
    rw [cycl_six_eq_sub, map_sub, map_mul, map_ofNat]
  rw [h6', map_sub, map_pow, map_ofNat] at hv_spec
  rw [h6', map_one] at hs_spec
  rw [map_sub, map_pow, map_ofNat] at hu_spec
  have e2 : algebraMap P[1] (Lc 1) ((2 : ℤ) : P[1]) = 2 := by rw [Int.cast_ofNat, map_ofNat]
  have hhalf_mem : (Localization.mk 1 ⟨((2 : ℤ) : P[1]),
      int_mem_commonDenominators 1 (by norm_num)⟩ : Lc 1) ∈ U.rationalAd :=
    Algebra.subset_adjoin (Or.inr ⟨2, by norm_num, rfl⟩)
  have hhalf : 2 * (Localization.mk 1 ⟨((2 : ℤ) : P[1]),
      int_mem_commonDenominators 1 (by norm_num)⟩ : Lc 1) = 1 := by
    rw [Localization.mk_eq_mk'_apply, ← e2]
    exact (IsLocalization.mk'_spec' (Lc 1) (1 : P[1])
      ⟨_, int_mem_commonDenominators 1 (by norm_num)⟩).trans (map_one _)
  generalize (Localization.mk 1 ⟨((2 : ℤ) : P[1]),
      int_mem_commonDenominators 1 (by norm_num)⟩ : Lc 1) = half at hhalf_mem hhalf
  have hw2 : 2 * ((vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2) * half) =
      vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2 := by
    linear_combination (vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2) * hhalf
  have key := sec10m_identity (fun x y h => (sec10m_isUnit_two 1).mul_left_cancel h)
    hu_spec hv_spec hw2
  have hw_eq : (vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2) * half =
      (1 + algebraMap S (Lc 1) (2 * cycl 3) * uL +
        algebraMap S (Lc 1) (Polynomial.X * cycl 3) * uL ^ 2) * sL := by
    rw [map_mul, map_mul, map_ofNat]
    linear_combination sL * key -
      ((vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2) * half) * hs_spec
  have hw_W : (vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2) * half ∈ Wloc 1 := by
    rw [hw_eq]
    exact mul_mem (add_mem (add_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) hu_W))
      (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem hu_W 2))) hs_W
  have hw_rat : (vL - algebraMap S (Lc 1) (cycl 3) * uL ^ 2) * half ∈ U.rationalAd :=
    mul_mem (sub_mem (hle hv_ad) (mul_mem (Subalgebra.algebraMap_mem _ _)
      (pow_mem (hle hu_ad) 2))) hhalf_mem
  rw [← h6'] at hv_spec
  rw [← map_ofNat (algebraMap P[1] (Lc 1)) 2, ← map_pow, ← map_sub] at hu_spec hv_spec
  exact ⟨⟨uL, Algebra.mem_inf.mpr ⟨hu_W, hle hu_ad⟩⟩, ⟨vL, Algebra.mem_inf.mpr ⟨hv_W, hle hv_ad⟩⟩,
    ⟨_, Algebra.mem_inf.mpr ⟨hw_W, hw_rat⟩⟩, Subtype.ext hu_spec, Subtype.ext hv_spec,
    Subtype.ext hw2⟩

/-- Paper: ADII Example 10.6.2, p. 41. Expanding `T⁶ = (2 + tu)²` gives
`sw = 1 + 2tu + qtu²`. -/
theorem two_saturated_identity {U : ToricPresentation 1 S} (hU : IsTwoPresentation U)
    {u v w : U.saturation} (hu : algebraMap S _ (cycl 3) * u = U.ofPE (MvPolynomial.X 0 ^ 3 - 2))
    (hv : algebraMap S _ (cycl 6) * v = U.ofPE (MvPolynomial.X 0 ^ 6 - 2))
    (hw : 2 * w = v - algebraMap S _ (cycl 3) * u ^ 2) :
    algebraMap S _ (cycl 6) * w =
      1 + 2 * algebraMap S _ (cycl 3) * u + algebraMap S _ (Polynomial.X * cycl 3) * u ^ 2 := by
  have _ := hU
  rw [sec10m_ofPE_pow_sub_two] at hu hv
  rw [sec10m_cycl_six] at hv ⊢
  rw [map_mul]
  exact sec10m_identity (sec10m_two_cancel U) hu hv hw

/-- Paper: ADII Example 10.6.2, p. 41. Thus `t̄(w̄ − qū²) = 1` in `E/2E`. -/
theorem two_saturated_unit {U : ToricPresentation 1 S} (hU : IsTwoPresentation U)
    {u v w : U.saturation} (hu : algebraMap S _ (cycl 3) * u = U.ofPE (MvPolynomial.X 0 ^ 3 - 2))
    (hv : algebraMap S _ (cycl 6) * v = U.ofPE (MvPolynomial.X 0 ^ 6 - 2))
    (hw : 2 * w = v - algebraMap S _ (cycl 3) * u ^ 2) :
    Ideal.Quotient.mk (Ideal.span {(2 : U.saturation)})
      (algebraMap S _ (cycl 3) * (w - algebraMap S _ Polynomial.X * u ^ 2)) = 1 := by
  have h := two_saturated_identity hU hu hv hw
  rw [sec10m_cycl_six, map_mul] at h
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {(2 : U.saturation)})), Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton'.mpr ⟨_, (sec10m_unit h).symm⟩

/-- Paper: ADII Example 10.6.2, p. 41. The Jackson derivative in `T` extends uniquely to `Ê`. -/
theorem exists_saturatedDeriv_two {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) :
    ∃! δ, U.IsSaturatedDeriv 0 δ := by
  sorry

section Sec10mSanity

open scoped TensorProduct

private theorem sec10m_T_one_ne_zero {e : ℕ} (U : ToricPresentation e S) :
    (1 : U.toPresentation.T 1) ≠ 0 := by
  let ev : S →+* ℚ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) 1
  let f := ev.comp U.ε.toRingHom
  have ha : U.toPresentation.a ^ (1 : ℕ) ≤ RingHom.ker f := by
    rw [pow_one, Presentation.a]
    apply sup_le
    · intro b hb
      have hb' : U.ε.toRingHom b = 0 := RingHom.mem_ker.mp hb
      exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, hb', map_zero])
    · apply Ideal.span_le.mpr
      intro b hb
      obtain rfl := Set.mem_singleton_iff.mp hb
      have hv : U.ε.toRingHom (algebraMap S P[e] h) = h := U.ε.commutes h
      apply RingHom.mem_ker.mpr
      rw [RingHom.comp_apply, hv]
      simp only [ev, h, map_sub, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        sub_self]
  let q := Ideal.Quotient.lift (U.toPresentation.a ^ 1) f (fun _ hb => RingHom.mem_ker.mp (ha hb))
  let g : U.toPresentation.T 1 →ₐ[ℚ] ℚ := AlgHom.liftEquiv ℤ ℚ _ ℚ q.toIntAlgHom
  intro h
  exact one_ne_zero ((map_one g).symm.trans ((congrArg g h).trans (map_zero g)))

private theorem sec10m_one_not_mem_GE {e : ℕ} (U : ToricPresentation e S) :
    (1 : U.saturation) ∉ U.GE 1 := by
  intro h
  rw [GE] at h
  have hF : (1 : U.saturation) ∈ U.FE 1 := Ideal.mul_le_right h
  have h1 : U.taylorExpansion 1 ((1 : U.saturation) : Lc e) = 0 := RingHom.mem_ker.mp hF
  rw [OneMemClass.coe_one, map_one] at h1
  exact sec10m_T_one_ne_zero U h1

private theorem sec10m_of_eq {A : Type} [CommRing A] (F : Masullo.System A) {a b : A}
    (h : F.of a = F.of b) (n : ℕ) : a - b ∈ F.level n :=
  Ideal.Quotient.eq.mp (congrArg (fun z : F.limit => z.val n) h)

private theorem sec10m_of_one_ne {e : ℕ} (U : ToricPresentation e S) :
    U.GESystem.of (U.ofPE 1) ≠ U.GESystem.of (U.ofPE 0) := by
  intro h
  have h1 : U.ofPE 1 - U.ofPE 0 = 1 := by
    rw [show U.ofPE 1 = 1 from Subtype.ext (map_one _),
      show U.ofPE 0 = 0 from Subtype.ext (map_zero _), sub_zero]
  have h2 := sec10m_of_eq U.GESystem h 1
  rw [h1] at h2
  exact sec10m_one_not_mem_GE U h2

private theorem sec10m_jackson_X {e : ℕ} (i : Fin e) :
    jacksonPolynomial i (MvPolynomial.X i : P[e]) = 1 := by
  have h := jacksonPolynomial_X_pow i 1
  rwa [pow_one, qInt_one, map_one, one_mul, Nat.sub_self, pow_zero] at h

private theorem sec10m_deriv_X {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    {U : ToricPresentation e R} {i : Fin e} {δ : U.GESystem.limit →ₗ[S] U.GESystem.limit}
    (hδ : U.IsSaturatedDeriv i δ) :
    δ (U.GESystem.of (U.ofPE (MvPolynomial.X i))) = U.GESystem.of (U.ofPE 1) := by
  obtain ⟨y, hy, hδy⟩ := hδ.1 (U.ofPE (MvPolynomial.X i))
  rw [hδy]
  refine congrArg U.GESystem.of (Subtype.ext ?_)
  have hX : ((U.ofPE (MvPolynomial.X i) : U.saturation) : Lc e) =
      Localization.mk (MvPolynomial.X i) 1 := (Localization.mk_one_eq_algebraMap _).symm
  rw [hy, hX, qDerivAt_mk, sec10m_jackson_X, Localization.mk_one_eq_algebraMap]
  rfl

end Sec10mSanity

/-- Paper: ADII Example 10.6.2, p. 41. Joint non-vacuity for `two_extra_horizontal_constant`:
the presentation `T ↦ 2` exists with an extension `δ` of `∂_T` taking the nonzero value
`δ(T) = 1 ≠ 0` on `Ê`. -/
theorem two_sanity :
    ∃ (U : ToricPresentation 1 S) (δ : U.GESystem.limit →ₗ[S] U.GESystem.limit),
      IsTwoPresentation U ∧ U.IsSaturatedDeriv 0 δ ∧
      δ (U.GESystem.of (U.ofPE (MvPolynomial.X 0))) = U.GESystem.of (U.ofPE 1) ∧
      U.GESystem.of (U.ofPE 1) ≠ U.GESystem.of (U.ofPE 0) := by
  obtain ⟨U, hU⟩ := exists_twoPresentation
  obtain ⟨δ, hδ, -⟩ := exists_saturatedDeriv_two hU
  exact ⟨U, δ, hU, hδ, sec10m_deriv_X hδ, sec10m_of_one_ne U⟩

section Sec10mRegular

private theorem sec10m_d_mem (e n : ℕ) : algebraMap S P[e] (d n) ∈ qIntDenoms e := by
  rw [d_eq_prod]
  exact Submonoid.mem_map_of_mem (algebraMap S P[e])
    (Submonoid.prod_mem _ fun i _ => Submonoid.subset_closure ⟨i, rfl⟩)

/-- Paper: ADII Example 10.6.2, p. 41. The quotient `E/G_r` is integer-torsion-free: if
`kx = d_r y` with `y ∈ F^r E`, integer saturation in `L` gives `x/d_r ∈ E`, whose rational
Taylor image of order `r` is zero. -/
private theorem sec10m_GE_saturated (U : ToricPresentation e R) (n : ℕ) {k : ℤ} (hk : k ≠ 0)
    (x : U.saturation) (hx : (k : U.saturation) * x ∈ U.GE n) : x ∈ U.GE n := by
  rw [GE, Ideal.mem_span_singleton_mul] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  have hxy' := congrArg U.saturation.val hxy
  rw [map_mul, map_mul, map_intCast, AlgHom.commutes] at hxy'
  have hD : algebraMap S (Lc e) (d n) * (Localization.mk 1
      ⟨algebraMap S P[e] (d n), qIntDenoms_le e (sec10m_d_mem e n)⟩ : Lc e) = 1 := by
    rw [IsScalarTower.algebraMap_apply S P[e] (Lc e), Localization.mk_eq_mk'_apply]
    exact (IsLocalization.mk'_spec' (Lc e) (1 : P[e])
      ⟨_, qIntDenoms_le e (sec10m_d_mem e n)⟩).trans (map_one _)
  have hD_mem : (Localization.mk 1
      ⟨algebraMap S P[e] (d n), qIntDenoms_le e (sec10m_d_mem e n)⟩ : Lc e) ∈ Wloc e :=
    Algebra.subset_adjoin (Or.inr ⟨_, sec10m_d_mem e n, rfl⟩)
  have hK : (k : Lc e) * (Localization.mk 1
      ⟨(k : P[e]), int_mem_commonDenominators e hk⟩ : Lc e) = 1 := by
    rw [← map_intCast (algebraMap P[e] (Lc e)) k, Localization.mk_eq_mk'_apply]
    exact (IsLocalization.mk'_spec' (Lc e) (1 : P[e])
      ⟨_, int_mem_commonDenominators e hk⟩).trans (map_one _)
  have hK_mem : (Localization.mk 1
      ⟨(k : P[e]), int_mem_commonDenominators e hk⟩ : Lc e) ∈ U.rationalAd :=
    Algebra.subset_adjoin (Or.inr ⟨k, hk, rfl⟩)
  generalize (Localization.mk 1
      ⟨algebraMap S P[e] (d n), qIntDenoms_le e (sec10m_d_mem e n)⟩ : Lc e) = invD
    at hD hD_mem
  generalize (Localization.mk 1
      ⟨(k : P[e]), int_mem_commonDenominators e hk⟩ : Lc e) = invK at hK hK_mem
  have he : U.saturation.val x * invD = U.saturation.val y * invK := by
    linear_combination (-(U.saturation.val x * invD)) * hK + (U.saturation.val y * invK) * hD -
      invD * invK * hxy'
  have hmem : U.saturation.val x * invD ∈ U.saturation := by
    refine Algebra.mem_inf.mpr ⟨mul_mem (Algebra.mem_inf.mp x.property).1 hD_mem, ?_⟩
    rw [he]
    exact mul_mem (Algebra.mem_inf.mp y.property).2 hK_mem
  refine ⟨⟨_, hmem⟩, ?_, Subtype.ext ?_⟩
  · refine RingHom.mem_ker.mpr ?_
    have hy' : U.taylorExpansion n (U.saturation.val y) = 0 := RingHom.mem_ker.mp hy
    change U.taylorExpansion n (U.saturation.val x * invD) = 0
    rw [he, map_mul, hy', zero_mul]
  · change U.saturation.val (algebraMap S U.saturation (d n)) * (U.saturation.val x * invD) =
      U.saturation.val x
    rw [AlgHom.commutes]
    linear_combination U.saturation.val x * hD

/-- Paper: ADII Example 10.6.2, p. 41. The inverse limit of the exact sequences for multiplication
by `2`: if every level is `2`-torsion-free, so is the limit. -/
private theorem sec10m_limit_two_regular {A : Type} [CommRing A] (F : Masullo.System A)
    (hF : ∀ (n : ℕ) (x : A), 2 * x ∈ F.level n → x ∈ F.level n) :
    IsSMulRegular F.limit (2 : F.limit) := by
  intro a b hab
  have hab' : 2 * a = 2 * b := hab
  have h0 : (a - b) + (a - b) = 0 := by rw [← two_mul, mul_sub, hab', sub_self]
  rw [← sub_eq_zero]
  apply Subtype.ext
  funext n
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((a - b).val n)
  have hn := congrArg (fun z : F.limit => z.val n) h0
  simp only [Subring.coe_add, Pi.add_apply] at hn
  rw [← hx, ← map_add, ← two_mul] at hn
  refine hx.symm.trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hF n x (Ideal.Quotient.eq_zero_iff_mem.mp hn))

end Sec10mRegular

/-- Paper: ADII Example 10.6.2, p. 41. `Ê` has no `2`-torsion: `Ê[2] = 0`. -/
theorem two_completed_regular {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) :
    IsSMulRegular U.GESystem.limit (2 : U.GESystem.limit) := by
  have _ := hU
  exact sec10m_limit_two_regular U.GESystem fun n x hx =>
    sec10m_GE_saturated U n two_ne_zero x (by rw [Int.cast_ofNat]; exact hx)

/-- Paper: ADII Example 10.6.2, p. 41. The scalar map `ℋ → Ê` is injective, by evaluation at
`T = 2`, `q = 1 + h` and the injectivity of Habiro's Taylor map [Hab, Theorem 5.4]. -/
theorem two_scalar_injective {U : ToricPresentation 1 S} (hU : IsTwoPresentation U) :
    Function.Injective U.toGELimit := by
  sorry

/-- Paper: ADII Example 10.6.2, p. 41. The identity `t̄(w̄ − qū²) = 1` forces an extra
horizontal constant after factorial completion, even after localization at `W`: there is
`z ∈ Ê` with `∂z = 0` such that no `w₀ z`, `w₀ ∈ W`, lies in the image of `ℋ`. -/
theorem two_extra_horizontal_constant {U : ToricPresentation 1 S} (hU : IsTwoPresentation U)
    {δ : U.GESystem.limit →ₗ[S] U.GESystem.limit} (hδ : U.IsSaturatedDeriv 0 δ) :
    ∃ z : U.GESystem.limit, (∀ n, (δ z).val n = 0) ∧ ∀ w₀ ∈ qIntegers, ∀ c : Habiro,
      algebraMap S U.GESystem.limit w₀ * z ≠ U.toGELimit c := by
  sorry

-- Not formalized: the last paragraph of Example 10.6.2 (p. 41, TeX line 3414), that
-- after the further `h`-adic (Taylor) completion the extra constant `z` becomes the scalar
-- `b(1 + h)/2 ∈ ℤ⟦h⟧`.

end Masullo.ADII.ToricPresentation
