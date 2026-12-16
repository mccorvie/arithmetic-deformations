module

public import Masullo.PartIV.Chapter1.PerfectedDisc
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Masullo.PartIV.Chapter1.NonabelianCoefficientCover_Imports

/-! Complete IV.1.5.2 (2026-12-13), p. 390. A nonabelian coefficient cover.
Artin's example, discussed by Rouse and Thorne [RT, p. 246, before Corollary 1.3]. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory Opposite Polynomial

universe u

section

private theorem finrank_eq_one_of_unramified_over_degree_one
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (hK : Module.finrank ℚ K = 1)
    (hL : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) :
    Module.finrank ℚ L = 1 := by
  by_contra h
  obtain ⟨P, hP, hram⟩ := NumberField.exists_not_isUnramifiedAt_int (K := L) (𝒪 := 𝓞 L) h
  have hz : Algebra.FormallyUnramified ℤ (𝓞 K) :=
    .of_surjective (Algebra.ofId ℤ (𝓞 K))
      (Module.Free.bijective_algebraMap_of_finrank_eq_one ((RingOfIntegers.rank K).trans hK)).2
  have := hL ⟨P, hP.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  exact hram (Algebra.IsUnramifiedAt.comp (P.under (𝓞 K)) P)

end

/-- Paper: Complete Example IV.1.5.2.2 (iv:A5), p. 390. For F = ℚ the coefficient
factor of (IV.1.1.1.4) is trivial, by Minkowski's discriminant bound
[Mil-ANT, Theorem 4.9]. -/
theorem rational_coefficientPi_subsingleton {H : Type} [Field H] [NumberField H]
    (_g : Ground ℚ H) (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω] :
    Subsingleton (Aut (baseFiberFunctor H Ω)) := by
  obtain ⟨e⟩ := fundamentalGroup_ringOfIntegers_iso_galoisMaximalUnramified H Ω
  have hH := finrank_eq_one_of_unramified_over_degree_one (Module.finrank_self ℚ) _g.unramified
  have hmax : maximalUnramifiedExtension H = ⊥ := by
    rw [maximalUnramifiedExtension_def]
    refine le_bot_iff.mp (iSup_le fun L ↦ iSup_le fun hL ↦ ?_)
    obtain ⟨hfin, hunr⟩ := hL
    let : NumberField L := NumberField.of_module_finite H L
    have hdeg := finrank_eq_one_of_unramified_over_degree_one hH hunr
    have hmul := Module.finrank_mul_finrank ℚ H L
    rw [hH, hdeg, one_mul] at hmul
    exact (IntermediateField.finrank_eq_one_iff.mp hmul).le
  have hgal : Subsingleton (Gal((maximalUnramifiedExtension H) / H)) := by
    rw [hmax]
    refine ⟨fun σ τ ↦ AlgEquiv.ext fun x ↦ ?_⟩
    have hdeg : Module.finrank H (⊥ : IntermediateField H (AlgebraicClosure H)) = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr rfl
    obtain ⟨y, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg).2 x
    rw [σ.commutes, τ.commutes]
  exact e.injective.subsingleton

namespace ArtinQuintic

/-- Paper: Complete Example IV.1.5.2.2 (iv:A5), p. 390. The base field F is
generated over ℚ by a square root of 2869. -/
@[expose] def IsDiscriminantField (F : Type u) [Field F] [NumberField F] : Prop :=
  ∃ d : F, d ^ 2 = 2869 ∧ IntermediateField.adjoin ℚ ({d} : Set F) = ⊤

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Artin's integral polynomial. -/
@[expose] def quintic : ℤ[X] := X ^ 5 - X - 1

/-- The polynomial is nonconstant, independently of its discriminant calculation. -/
theorem quintic_natDegree : quintic.natDegree = 5 := by
  rw [quintic, ← C_1, natDegree_sub_C, natDegree_X_pow_sub_X (by decide)]

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Its polynomial discriminant. -/
theorem quintic_discr : quintic.discr = 2869 := by
  have h : quintic = X ^ 5 + C (-1) * X + C (-1) := by
    rw [quintic, map_neg, C_1, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  rw [h, TauCeti.discr_X_pow_five_add_C_mul_X_add_C]
  norm_num

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The two prime factors. -/
theorem discr_factorization : (2869 : ℤ) = 19 * 151 ∧ Nat.Prime 19 ∧ Nat.Prime 151 := by
  decide

/-- Paper: Complete Example IV.1.5.2.2, p. 390. On roots in characteristic
five, Frobenius is translation by one. -/
theorem frobenius_five {K : Type*} [Field K] [CharP K 5] (x : K)
    (hx : x ∈ quintic.rootSet K) : x ^ 5 = x + 1 := by
  have he := aeval_eq_zero_of_mem_rootSet hx
  simp only [quintic, map_sub, map_pow, aeval_X, map_one] at he
  rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at he
  exact he

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Reduction modulo two
factors into the displayed quadratic and cubic. -/
theorem factorization_two :
    quintic.map (algebraMap ℤ (ZMod 2)) = (X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1) := by
  simp only [quintic, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X])
      (show (2 : ZMod 2) = 0 by decide)
  linear_combination -(X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * h2

section

private theorem quintic_monic : quintic.Monic := by
  rw [quintic, sub_sub]
  exact monic_X_pow_sub (lt_of_le_of_lt (degree_add_le _ _) (by norm_num [degree_X, degree_one]))

private theorem quintic_multiple_root_of_char {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hdisc : p ∣ 2869) (h4 : ¬ p ∣ 4) (h5 : ¬ p ∣ 5) (h20 : ¬ p ∣ 20) (x : K) :
    let f := quintic.map (algebraMap ℤ K)
    (2 ≤ f.rootMultiplicity x ↔ x = -5 / 4) ∧ f.rootMultiplicity (-5 / 4) = 2 := by
  let f := quintic.map (algebraMap ℤ K)
  have hf : f = X ^ 5 - X - 1 := by
    simp only [f, quintic, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  have hd : f.derivative = C 5 * X ^ 4 - 1 := by
    rw [hf, derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_one,
      sub_zero]
    rfl
  have hdd : f.derivative.derivative = C 20 * X ^ 3 := by
    rw [hd, derivative_sub, derivative_one, sub_zero, derivative_C_mul, derivative_X_pow,
      ← mul_assoc, ← C_mul]
    norm_num
  have h2869 : (2869 : K) = 0 := (CharP.cast_eq_zero_iff K p 2869).mpr hdisc
  have h4K : (4 : K) ≠ 0 := (CharP.cast_eq_zero_iff K p 4).not.mpr h4
  have h5K : (5 : K) ≠ 0 := (CharP.cast_eq_zero_iff K p 5).not.mpr h5
  have h20K : (20 : K) ≠ 0 := (CharP.cast_eq_zero_iff K p 20).not.mpr h20
  have hf0 : f ≠ 0 := (quintic_monic.map _).ne_zero
  have hroot (y : K) : 2 ≤ f.rootMultiplicity y ↔ y = -5 / 4 := by
    rw [show 2 ≤ f.rootMultiplicity y ↔ 1 < f.rootMultiplicity y from Iff.rfl,
      one_lt_rootMultiplicity_iff_isRoot hf0]
    simp only [IsRoot]
    rw [hd, hf]
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, eval_C]
    constructor
    · rintro ⟨hy, hy'⟩
      apply (eq_div_iff h4K).mpr
      linear_combination y * hy' - 5 * hy
    · rintro rfl
      constructor
      · field_simp [h4K]
        linear_combination -h2869
      · field_simp [h4K]
        linear_combination h2869
  refine ⟨hroot x, le_antisymm ?_ ((hroot _).mpr rfl)⟩
  by_contra! h
  have hzero := isRoot_iterate_derivative_of_lt_rootMultiplicity h
  rw [Function.iterate_succ_apply', Function.iterate_one, IsRoot, hdd,
    eval_mul, eval_C, eval_pow, eval_X] at hzero
  exact (mul_ne_zero h20K (pow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr h5K) h4K))) hzero

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. At each discriminant prime
the unique multiple root is −5/4 and it is double. The characteristic
condition makes the denominator a unit. -/
theorem multiple_root {K : Type*} [Field K] (hK : CharP K 19 ∨ CharP K 151) (x : K) :
    let f := quintic.map (algebraMap ℤ K)
    (2 ≤ f.rootMultiplicity x ↔ x = -5 / 4) ∧ f.rootMultiplicity (-5 / 4) = 2 := by
  rcases hK with h | h
  · exact quintic_multiple_root_of_char (p := 19) (by decide) (by decide) (by decide) (by decide) x
  · exact quintic_multiple_root_of_char (p := 151) (by decide) (by decide) (by decide) (by decide) x

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Adjoin the roots to F in
the fixed algebraic closure of H. For the discriminant field this is already
the splitting field M over ℚ, as asserted in `splittingField`. -/
@[expose] def rootField : IntermediateField F (AlgebraicClosure H) :=
  IntermediateField.adjoin F (quintic.rootSet (AlgebraicClosure H))

section

private theorem quintic_rat_separable : (quintic.map (algebraMap ℤ ℚ)).Separable :=
  (quintic_monic.discr_ne_zero_iff_separable_map ℚ).mp (by rw [quintic_discr]; decide)

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Since F is the discriminant
field, adjoining F does not enlarge the rational splitting field. -/
theorem splittingField (hF : IsDiscriminantField F) :
    Polynomial.IsSplittingField ℚ (rootField F H) (quintic.map (algebraMap ℤ ℚ)) := by
  classical
  let K := AlgebraicClosure H
  let f := quintic.map (algebraMap ℤ ℚ)
  let L := IntermediateField.adjoin ℚ (f.rootSet K)
  have hs : (f.map (algebraMap ℚ K)).Splits := IsAlgClosed.splits _
  have hroots : f.rootSet K = quintic.rootSet K := rootSet_map (R := K) (T := ℚ) quintic
  let e : Fin f.natDegree ≃ f.rootSet K := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, card_rootSet_eq_natDegree quintic_rat_separable hs])
  let δ := TauCeti.discrSqrt e
  have hδmem : δ ∈ L := by
    dsimp only [δ]
    rw [TauCeti.discrSqrt_def]
    exact prod_mem fun i _ ↦ prod_mem fun j _ ↦
      sub_mem (IntermediateField.subset_adjoin ℚ _ (e i).property)
        (IntermediateField.subset_adjoin ℚ _ (e j).property)
  have hδ : δ ^ 2 = (2869 : K) := by
    rw [(quintic_monic.map _).discrSqrt_sq e, quintic_monic.discr_map, quintic_discr,
      ← IsScalarTower.algebraMap_apply, map_ofNat]
  obtain ⟨d, hd, hgen⟩ := hF
  have hdL : algebraMap F K d ∈ L := by
    have heq : (algebraMap F K d) ^ 2 = δ ^ 2 := by rw [← map_pow, hd, map_ofNat, hδ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · exact h ▸ hδmem
    · exact h ▸ neg_mem hδmem
  let i := IsScalarTower.toAlgHom ℚ F K
  have hbase : i.fieldRange ≤ L := by
    rw [AlgHom.fieldRange_eq_map, ← hgen, IntermediateField.adjoin_map,
      Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
    exact hdL
  have hfield : (rootField F H).restrictScalars ℚ = L := by
    let j : F ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjective i i.injective
    have hj : (algebraMap F K : F → K) = (algebraMap i.fieldRange K : i.fieldRange → K) ∘ j :=
      rfl
    have he := IntermediateField.restrictScalars_adjoin_of_algEquiv j hj (f.rootSet K)
    rw [rootField, ← hroots, he, IntermediateField.restrictScalars_adjoin_eq_sup]
    exact sup_eq_right.mpr hbase
  change f.IsSplittingField ℚ ((rootField F H).restrictScalars ℚ)
  rw [hfield]
  exact IntermediateField.adjoin_rootSet_isSplittingField hs

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The Galois group over ℚ
is the full symmetric group on five letters. -/
theorem gal_over_rat (hF : IsDiscriminantField F) :
    Nonempty (Gal((rootField F H) / ℚ) ≃* Equiv.Perm (Fin 5)) := by
  classical
  let f := quintic.map (algebraMap ℤ ℚ)
  let : f.IsSplittingField ℚ (rootField F H) := splittingField F H hF
  let : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have hsurj : Function.Surjective (Gal.galActionHom f ℂ) :=
    TauCeti.surjective_galActionHom_X_pow_five_sub_X_sub_one
  have hdeg : f.natDegree = 5 :=
    (quintic_monic.natDegree_map (algebraMap ℤ ℚ)).trans quintic_natDegree
  let e : f.rootSet ℂ ≃ Fin 5 :=
    Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree quintic_rat_separable
      (IsAlgClosed.splits _)).trans hdeg)
  let ef := AlgEquiv.autCongr (IsSplittingField.algEquiv (rootField F H) f)
  let er := MulEquiv.ofBijective (Gal.galActionHom f ℂ)
    ⟨Gal.galActionHom_injective f ℂ, hsurj⟩
  exact ⟨ef.trans (er.trans e.permCongrHom)⟩

section

private theorem discriminantField_finrank_le (hF : IsDiscriminantField F) :
    Module.finrank ℚ F ≤ 2 := by
  obtain ⟨d, hd, hgen⟩ := hF
  have hm := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) d)
  rw [hgen, IntermediateField.finrank_top'] at hm
  have hdiv : minpoly ℚ d ∣ X ^ 2 - C 2869 := minpoly.dvd ℚ d (by
    simp only [map_sub, map_pow, aeval_X, map_ofNat, hd, sub_self])
  have hdeg : (X ^ 2 - C 2869 : ℚ[X]).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_X_pow]
  rw [hm, ← hdeg]
  exact natDegree_le_of_dvd hdiv (by intro h; rw [h, natDegree_zero] at hdeg; contradiction)

private theorem splittingAction_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) [f.IsSplittingField K L] [Fact ((f.map (algebraMap K L)).Splits)] :
    Function.Injective ((Gal.galActionHom f L).comp (Gal.restrict f L)) := by
  intro σ τ h
  apply AlgEquiv.coe_toAlgHom_injective
  refine AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L f) fun x hx ↦ ?_
  exact (Gal.galActionHom_restrict f L σ ⟨x, hx⟩).symm.trans
    ((congrArg (fun p : Equiv.Perm (f.rootSet L) ↦ (p ⟨x, hx⟩ : L)) h).trans
      (Gal.galActionHom_restrict f L τ ⟨x, hx⟩))

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Over the quadratic
discriminant field the group is A₅. -/
theorem gal_over_discriminantField (hF : IsDiscriminantField F) :
    Nonempty (Gal((rootField F H) / F) ≃* alternatingGroup (Fin 5)) := by
  classical
  let M := rootField F H
  let : DecidableEq M := Classical.decEq M
  let f := quintic.map (algebraMap ℤ F)
  let fQ := quintic.map (algebraMap ℤ ℚ)
  let : fQ.IsSplittingField ℚ M := splittingField F H hF
  have hf : fQ.map (algebraMap ℚ F) = f := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let : f.IsSplittingField F M := hf ▸ IsSplittingField.map (K := F) (L := M) fQ
  let : Fact ((f.map (algebraMap F M)).Splits) := ⟨IsSplittingField.splits M f⟩
  have : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M fQ
  have : FiniteDimensional F M := IsSplittingField.finiteDimensional M f
  have hsep : f.Separable := hf ▸ quintic_rat_separable.map
  have : IsGalois F M := IsGalois.of_separable_splitting_field hsep
  have hdisc : IsSquare f.discr := by
    obtain ⟨d, hd, _⟩ := hF
    rw [quintic_monic.discr_map, quintic_discr, map_ofNat]
    exact ⟨d, (pow_two d ▸ hd).symm⟩
  have heven := (hsep.isSquare_discr_iff_range_le_alternatingGroup (E := M)
    (by rw [ringChar.eq_zero]; decide)).mp hdisc
  let a := ((Gal.galActionHom f M).comp (Gal.restrict f M)).codRestrict
    (alternatingGroup (f.rootSet M)) (fun σ ↦ heven ⟨Gal.restrict f M σ, rfl⟩)
  let e : f.rootSet M ≃ Fin 5 := Fintype.equivFinOfCardEq
    ((card_rootSet_eq_natDegree hsep Fact.out).trans
      ((quintic_monic.natDegree_map (algebraMap ℤ F)).trans quintic_natDegree))
  let a' := e.altCongrHom.toMonoidHom.comp a
  have ha : Function.Injective a' := e.altCongrHom.injective.comp
    (fun _ _ h ↦ splittingAction_injective f (congrArg Subtype.val h))
  have h60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  obtain ⟨eQ⟩ := gal_over_rat F H hF
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field quintic_rat_separable
  have h120 : Module.finrank ℚ M = 120 := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eQ.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  have hupper := Nat.card_le_card_of_injective _ ha
  have hlower := Nat.mul_le_mul_right (Module.finrank F M) (discriminantField_finrank_le F hF)
  rw [Module.finrank_mul_finrank ℚ F M, h120, two_mul, ← IsGalois.card_aut_eq_finrank] at hlower
  refine ⟨MulEquiv.ofBijective a' ((Nat.bijective_iff_injective_and_card a').mpr ⟨ha, ?_⟩)⟩
  omega

/-- The root field is a finite extension of F. This justifies using the
height-one spectrum of its ring of integers independently of the group calculation. -/
theorem rootField_numberField : NumberField (rootField F H) := by
  let : Finite (quintic.rootSet (AlgebraicClosure H)) := (quintic.rootSet_finite _).to_subtype
  have : FiniteDimensional F (rootField F H) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  exact NumberField.of_module_finite F _

section

private theorem quintic_residue_fibres {M : Type*} [Field M] [NumberField M]
    (P : Ideal (𝓞 M)) [P.IsMaximal] [DecidableEq (𝓞 M ⧸ P)]
    [hs : Fact (((quintic.map (algebraMap ℤ ℚ)).map (algebraMap ℚ M)).Splits)] :
    let f := quintic.map (algebraMap ℤ ℚ)
    ∃ r : f.rootSet M → 𝓞 M ⧸ P,
      (∀ σ ∈ P.inertia (Gal(M/ℚ)), ∀ x,
        r (Gal.galActionHom f M (Gal.restrict f M σ) x) = r x) ∧
      ∀ z, Nat.card {x // r x = z} =
        (quintic.map (algebraMap ℤ (𝓞 M ⧸ P))).rootMultiplicity z := by
  let f := quintic.map (algebraMap ℤ ℚ)
  obtain ⟨_, r, hr, hc⟩ := TauCeti.NumberField.splits_and_exists_card_fiber_eq_rootMultiplicity
    quintic_monic quintic_rat_separable hs.out (Ideal.Quotient.mk P)
  refine ⟨r, ?_, fun z ↦ (Nat.card_eq_fintype_card (α := {x // r x = z})).trans (hc z)⟩
  intro σ hσ x
  have hx : x.val ∈ quintic.rootSet M := (rootSet_map (R := M) (T := ℚ) quintic) ▸ x.property
  have hxi : IsIntegral ℤ x.val :=
    ⟨quintic, quintic_monic, aeval_eq_zero_of_mem_rootSet hx⟩
  let y := IsIntegralClosure.mk' (𝓞 M) x.val hxi
  have hy : algebraMap (𝓞 M) M y = x := IsIntegralClosure.algebraMap_mk' (𝓞 M) x.val hxi
  have hy' : algebraMap (𝓞 M) M (σ • y) =
      (Gal.galActionHom f M (Gal.restrict f M σ) x : M) := by
    rw [Gal.galActionHom_restrict, NumberField.algebraMap_smul_eq_apply, hy]
  rw [hr _ _ hy', hr _ _ hy]
  exact Ideal.Quotient.eq.mpr ((Ideal.mem_inertia.mp hσ) y)

private theorem perm_eq_one_or_swap_of_fibres {A B : Type*} [Finite A] [DecidableEq A]
    (r : A → B) (b : B) (hd : Nat.card {x // r x = b} = 2)
    (hs : ∀ z ≠ b, Nat.card {x // r x = z} ≤ 1) :
    ∃ x y : A, x ≠ y ∧ ∀ σ : Equiv.Perm A, (∀ z, r (σ z) = r z) →
      σ = 1 ∨ σ = Equiv.swap x y := by
  obtain ⟨x, y, hxy, hpair⟩ := Nat.card_eq_two_iff.mp hd
  have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  have hmem (z : A) (hz : r z = b) : z = x.val ∨ z = y.val := by
    have h : (⟨z, hz⟩ : {x // r x = b}) ∈ ({x, y} : Set {x // r x = b}) := by
      rw [hpair]
      exact Set.mem_univ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)
  refine ⟨x, y, hne, fun σ hσ ↦ ?_⟩
  have hfix (z : A) (hz : r z ≠ b) : σ z = z :=
    congrArg Subtype.val ((Finite.card_le_one_iff_subsingleton.mp (hs _ hz)).elim
      (⟨σ z, hσ z⟩ : {v // r v = r z}) ⟨z, rfl⟩)
  rcases hmem (σ x) ((hσ x).trans x.property) with hx | hx <;>
    rcases hmem (σ y) ((hσ y).trans y.property) with hy | hy
  · exact (hne (σ.injective (hx.trans hy.symm))).elim
  · left
    ext z
    by_cases hz : r z = b
    · rcases hmem z hz with rfl | rfl
      · exact hx
      · exact hy
    · exact hfix z hz
  · right
    ext z
    by_cases hz : r z = b
    · rcases hmem z hz with rfl | rfl
      · rw [Equiv.swap_apply_left]; exact hx
      · rw [Equiv.swap_apply_right]; exact hy
    · have hzx : z ≠ x.val := fun h ↦ hz ((congrArg r h).trans x.property)
      have hzy : z ≠ y.val := fun h ↦ hz ((congrArg r h).trans y.property)
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact hfix z hz
  · exact (hne (σ.injective (hx.trans hy.symm))).elim

private theorem two_le_ramificationIdx_of_discr_sqrt {M : Type*} [Field M] [NumberField M]
    (P : HeightOneSpectrum (𝓞 M)) (p q : ℕ) (hp : p.Prime) (hpq : p * q = 2869)
    (hc : IsCoprime (p : ℤ) (q : ℤ)) (hpP : (p : 𝓞 M) ∈ P.asIdeal)
    (d : 𝓞 M) (hd : d ^ 2 = 2869) : 2 ≤ P.asIdeal.ramificationIdx ℤ := by
  let I := P.asIdeal
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hJ : J.map (algebraMap ℤ (𝓞 M)) = Ideal.span {(p : 𝓞 M)} := by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hJ0 : J.map (algebraMap ℤ (𝓞 M)) ≠ ⊥ :=
    hJ ▸ (fun h ↦ hp.ne_zero (by exact_mod_cast Ideal.span_singleton_eq_bot.mp h))
  have hpqM : (p : 𝓞 M) * (q : 𝓞 M) = 2869 := by exact_mod_cast hpq
  have hdI : d ∈ I := P.isPrime.mem_of_pow_mem 2 (by rw [hd, ← hpqM]; exact I.mul_mem_right _ hpP)
  have hpqI : (p : 𝓞 M) * (q : 𝓞 M) ∈ I ^ 2 := hpqM.trans hd.symm ▸ Ideal.pow_mem_pow hdI 2
  obtain ⟨a, b, hab⟩ := hc.map (algebraMap ℤ (𝓞 M))
  have hp2 : (p : 𝓞 M) ∈ I ^ 2 := by
    have he : a * (p : 𝓞 M) ^ 2 + b * ((p : 𝓞 M) * (q : 𝓞 M)) = p := by
      simp only [map_natCast] at hab
      linear_combination (p : 𝓞 M) * hab
    exact he ▸ add_mem ((I ^ 2).mul_mem_left a (Ideal.pow_mem_pow hpP 2))
      ((I ^ 2).mul_mem_left b hpqI)
  have : I.LiesOver J :=
    (Ideal.liesOver_span_iff P.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa only [map_natCast] using hpP)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity J I hJ0]
  exact (FiniteMultiplicity.of_prime_left P.prime hJ0).pow_dvd_iff_le_multiplicity.mp
    (Ideal.dvd_iff_le.mpr (hJ ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp2)))

private theorem exists_integral_discr_sqrt {K : Type*} [Field K] [NumberField K]
    {d : K} (hd : d ^ 2 = 2869) : ∃ a : 𝓞 K, a ^ 2 = 2869 := by
  have hi : IsIntegral ℤ d := ⟨X ^ 2 - C 2869, monic_X_pow_sub_C _ (by decide), by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, hd, sub_self]⟩
  let a : 𝓞 K := ⟨d, hi⟩
  refine ⟨a, FaithfulSMul.algebraMap_injective (𝓞 K) K ?_⟩
  rw [map_pow, map_ofNat]
  exact hd

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. At a prime over 19 or 151
the inertia group consists of the identity and one transposition of the roots. -/
theorem inertia_transposition (hF : IsDiscriminantField F) :
    letI := rootField_numberField F H
    let M := rootField F H
    ∀ w : HeightOneSpectrum (𝓞 M), (19 : 𝓞 M) ∈ w.asIdeal ∨ (151 : 𝓞 M) ∈ w.asIdeal →
      ∃ (τ : Gal(M/ℚ)) (x y : M), x ∈ quintic.rootSet M ∧ y ∈ quintic.rootSet M ∧
        x ≠ y ∧ τ x = y ∧ τ y = x ∧ (∀ z ∈ quintic.rootSet M, z ≠ x → z ≠ y → τ z = z) ∧
        ∀ σ : Gal(M/ℚ), σ ∈ w.asIdeal.inertia (Gal(M/ℚ)) ↔ σ = 1 ∨ σ = τ := by
  classical
  dsimp only
  let : NumberField (rootField F H) := rootField_numberField F H
  let M := rootField F H
  let f := quintic.map (algebraMap ℤ ℚ)
  let : f.IsSplittingField ℚ M := splittingField F H hF
  let : Fact ((f.map (algebraMap ℚ M)).Splits) := ⟨IsSplittingField.splits M f⟩
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field quintic_rat_separable
  obtain ⟨d, hd, _⟩ := hF
  let a : M := algebraMap F M d
  have ha : a ^ 2 = 2869 := by rw [← map_pow, hd, map_ofNat]
  obtain ⟨aO, haO⟩ := exists_integral_discr_sqrt ha
  intro w hw
  let P := w.asIdeal
  let k := 𝓞 M ⧸ P
  have : P.IsPrime := w.isPrime
  have : P.IsMaximal := w.isPrime.isMaximal w.ne_bot
  let : Field k := Ideal.Quotient.field P
  have hchar : CharP k 19 ∨ CharP k 151 := by
    rcases hw with h | h
    · exact Or.inl ((CharP.charP_iff_prime_eq_zero discr_factorization.2.1).mpr
        (by rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact h))
    · exact Or.inr ((CharP.charP_iff_prime_eq_zero discr_factorization.2.2).mpr
        (by rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact h))
  have he : 2 ≤ P.ramificationIdx ℤ := by
    rcases hw with h | h
    · exact two_le_ramificationIdx_of_discr_sqrt w 19 151 discr_factorization.2.1
        (by decide) ⟨8, -1, by decide⟩ h aO haO
    · exact two_le_ramificationIdx_of_discr_sqrt w 151 19 discr_factorization.2.2
        (by decide) ⟨-1, 8, by decide⟩ h aO haO
  obtain ⟨r, hr, hc⟩ := quintic_residue_fibres P
  obtain ⟨x, y, hxy, hperm⟩ := perm_eq_one_or_swap_of_fibres r (-5 / 4)
    ((hc _).trans (multiple_root hchar (0 : k)).2) fun z hz ↦ by
      rw [hc]
      exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun hm ↦ hz ((multiple_root hchar z).1.mp hm)))
  let π := (Gal.galActionHom f M).comp (Gal.restrict f M)
  have hπ := splittingAction_injective (L := M) f
  let I := P.inertia (Gal(M/ℚ))
  have hI : I ≠ ⊥ := by
    intro h
    have hcard := Ideal.card_inertia_eq_ramificationIdx ℤ (Gal(M/ℚ)) P
    change Nat.card I = _ at hcard
    rw [h, Subgroup.card_bot] at hcard
    omega
  obtain ⟨τ, hτ, hτ1⟩ := not_forall₂.mp (mt (Subgroup.eq_bot_iff_forall (H := I)).mpr hI)
  have hswap : π τ = Equiv.swap x y := (hperm (π τ) (hr τ hτ)).resolve_left
    (fun h ↦ hτ1 (hπ (h.trans (map_one π).symm)))
  have happly (z : f.rootSet M) : (Equiv.swap x y z : M) = τ z :=
    (congrArg (fun π : Equiv.Perm (f.rootSet M) ↦ (π z : M)) hswap).symm.trans
      (Gal.galActionHom_restrict f M τ z)
  have hroot : f.rootSet M = quintic.rootSet M := rootSet_map (R := M) (T := ℚ) quintic
  refine ⟨τ, x, y, hroot ▸ x.property, hroot ▸ y.property,
    fun h ↦ hxy (Subtype.ext h), ?_, ?_, ?_, ?_⟩
  · rw [← happly x, Equiv.swap_apply_left]
  · rw [← happly y, Equiv.swap_apply_right]
  · intro z hz hzx hzy
    let z' : f.rootSet M := ⟨z, hroot ▸ hz⟩
    exact (happly z').symm.trans (congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ hzx (congrArg Subtype.val h)) (fun h ↦ hzy (congrArg Subtype.val h))))
  · intro σ
    constructor
    · intro hσ
      exact (hperm (π σ) (hr σ hσ)).imp (fun h ↦ hπ (h.trans (map_one π).symm))
        (fun h ↦ hπ (h.trans hswap.symm))
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem I
      · exact hτ

section

private theorem inertia_eq_bot_away_from_discr {M : Type*} [Field M] [NumberField M]
    [(quintic.map (algebraMap ℤ ℚ)).IsSplittingField ℚ M]
    (P : Ideal (𝓞 M)) [P.IsMaximal] (h19 : (19 : 𝓞 M) ∉ P) (h151 : (151 : 𝓞 M) ∉ P) :
    P.inertia (Gal(M/ℚ)) = ⊥ := by
  classical
  let f := quintic.map (algebraMap ℤ ℚ)
  let : Fact ((f.map (algebraMap ℚ M)).Splits) := ⟨IsSplittingField.splits M f⟩
  let k := 𝓞 M ⧸ P
  let : Field k := Ideal.Quotient.field P
  have h19' : (19 : k) ≠ 0 := by
    rwa [← map_ofNat (Ideal.Quotient.mk P), ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have h151' : (151 : k) ≠ 0 := by
    rwa [← map_ofNat (Ideal.Quotient.mk P), ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have hsep : (quintic.map (algebraMap ℤ k)).Separable := by
    apply (quintic.separable_map_iff_map_discr_ne_zero _ (by
      rw [quintic_monic.leadingCoeff, map_one]; exact one_ne_zero)).mpr
    rw [quintic_discr, discr_factorization.1, map_mul, map_ofNat, map_ofNat]
    exact mul_ne_zero h19' h151'
  obtain ⟨r, hr, hc⟩ := quintic_residue_fibres P
  refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ ↦ splittingAction_injective f ?_
  rw [map_one]
  apply Equiv.ext
  intro x
  have hs := Finite.card_le_one_iff_subsingleton.mp
    ((hc (r x)).trans_le (rootMultiplicity_le_one_of_separable hsep _))
  exact congrArg Subtype.val (hs.elim
    (⟨_, hr σ hσ x⟩ : {y // r y = r x}) ⟨x, rfl⟩)

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. M/F is unramified at
every finite place, including the places over 19 and 151. -/
theorem unramified (hF : IsDiscriminantField F) :
    letI := rootField_numberField F H
    ∀ w : HeightOneSpectrum (𝓞 (rootField F H)), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
  classical
  let M := rootField F H
  let : NumberField M := rootField_numberField F H
  let : (quintic.map (algebraMap ℤ ℚ)).IsSplittingField ℚ M := splittingField F H hF
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field quintic_rat_separable
  intro w
  let P := w.asIdeal
  let Q := P.under (𝓞 F)
  have : P.IsPrime := w.isPrime
  have : P.IsMaximal := w.isPrime.isMaximal w.ne_bot
  have : Q.IsPrime := inferInstance
  let v : HeightOneSpectrum (𝓞 F) := ⟨Q, inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩
  have htower := Ideal.ramificationIdx_tower (R := ℤ) Q P
  have hcard := Ideal.card_inertia_eq_ramificationIdx ℤ (Gal(M/ℚ)) P
  have hpos : 0 < P.ramificationIdx ℤ := hcard ▸ Nat.card_pos
  apply Ideal.ramificationIdx_eq_one_iff.mp
  by_cases hw : (19 : 𝓞 M) ∈ P ∨ (151 : 𝓞 M) ∈ P
  · obtain ⟨τ, x, y, _, _, hxy, hτx, _, _, hI⟩ := inertia_transposition F H hF w hw
    have hτ : τ ≠ 1 := by
      rintro rfl
      exact hxy hτx
    have htwo : Nat.card (P.inertia (Gal(M/ℚ))) = 2 := by
      let t : P.inertia (Gal(M/ℚ)) := ⟨τ, (hI τ).mpr (Or.inr rfl)⟩
      refine Nat.card_eq_two_iff.mpr ⟨1, t, fun h ↦ hτ (congrArg Subtype.val h.symm), ?_⟩
      apply Set.eq_univ_of_forall
      intro σ
      rcases (hI σ).mp σ.property with hh | hh
      · exact Set.mem_insert _ _
          |> (fun h ↦ (Subtype.ext hh : σ = 1) ▸ h)
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext hh))
    obtain ⟨d, hd, _⟩ := hF
    obtain ⟨a, ha⟩ := exists_integral_discr_sqrt hd
    have hQ : 2 ≤ Q.ramificationIdx ℤ := by
      rcases hw with hh | hh
      · exact two_le_ramificationIdx_of_discr_sqrt v 19 151 discr_factorization.2.1
          (by decide) ⟨8, -1, by decide⟩
          (by
            change algebraMap (𝓞 F) (𝓞 M) (19 : 𝓞 F) ∈ P
            rwa [map_ofNat]) a ha
      · exact two_le_ramificationIdx_of_discr_sqrt v 151 19 discr_factorization.2.2
          (by decide) ⟨-1, 8, by decide⟩
          (by
            change algebraMap (𝓞 F) (𝓞 M) (151 : 𝓞 F) ∈ P
            rwa [map_ofNat]) a ha
    rw [← hcard, htwo] at htower
    nlinarith
  · push Not at hw
    rw [inertia_eq_bot_away_from_discr P hw.1 hw.2, Subgroup.card_bot] at hcard
    rw [← hcard, mul_comm] at htower
    exact Nat.eq_one_of_dvd_one ⟨_, htower⟩

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The group A₅ is simple. -/
theorem alternating_simple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp only [Nat.card_fin, le_refl])

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The group A₅ is nonabelian. -/
theorem alternating_nonabelian : ¬ IsMulCommutative (alternatingGroup (Fin 5)) := by
  rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_fin]
  decide

/-- Paper: Complete Example IV.1.5.2.2, p. 390. A₅ has no nontrivial
abelian quotient. -/
theorem alternating_no_abelian_quotient {A : Type*} [CommGroup A]
    (f : alternatingGroup (Fin 5) →* A) (hf : Function.Surjective f) : Subsingleton A := by
  let := alternating_simple
  rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with hk | hk
  · have hi := (MonoidHom.ker_eq_bot_iff f).mp hk
    exact (alternating_nonabelian ⟨⟨fun a b ↦ hi (by rw [map_mul, map_mul, mul_comm])⟩⟩).elim
  · have he (a : A) : a = 1 := by
      obtain ⟨x, rfl⟩ := hf a
      exact (f.mem_ker).mp (hk.symm ▸ Subgroup.mem_top x)
    exact ⟨fun a b ↦ (he a).trans (he b).symm⟩

section

private theorem rootField_isGalois (hF : IsDiscriminantField F) : IsGalois F (rootField F H) := by
  let := splittingField F H hF
  have : IsGalois ℚ (rootField F H) := IsGalois.of_separable_splitting_field quintic_rat_separable
  exact IsGalois.tower_top_of_isGalois ℚ F (rootField F H)

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. Inside H̄, M intersects
the image of the ordinary Hilbert class field H in F. -/
theorem intersection (hF : IsDiscriminantField F) (_g : Ground F H) :
    rootField F H ⊓ (IsScalarTower.toAlgHom F H (AlgebraicClosure H)).fieldRange = ⊥ := by
  let M := rootField F H
  let i := IsScalarTower.toAlgHom F H (AlgebraicClosure H)
  let J : IntermediateField F (AlgebraicClosure H) := M ⊓ i.fieldRange
  let jM : J →ₐ[F] M := IntermediateField.inclusion inf_le_left
  let jH : J →ₐ[F] H := (AlgEquiv.ofInjective i i.injective).symm.toAlgHom.comp
    (IntermediateField.inclusion inf_le_right)
  let : Algebra J M := jM.toRingHom.toAlgebra
  have : IsScalarTower F J M := IsScalarTower.of_algebraMap_eq' jM.comp_algebraMap.symm
  have : IsAbelianGalois F H := _g.abelian
  have : IsAbelianGalois F J := IsAbelianGalois.of_algHom jH
  have : IsGalois F M := rootField_isGalois F H hF
  let : NumberField M := rootField_numberField F H
  have : FiniteDimensional F M := Module.Finite.right ℚ F M
  have : FiniteDimensional F J := Module.Finite.of_injective jM.toLinearMap jM.injective
  obtain ⟨e⟩ := gal_over_discriminantField F H hF
  let r : Gal(M/F) →* Gal(J/F) := AlgEquiv.restrictNormalHom J
  let f := r.comp e.symm.toMonoidHom
  have hsub : Subsingleton (Gal(J/F)) := by
    let : CommGroup (Gal(J/F)) :=
      { (inferInstance : Group (Gal(J/F))) with
        mul_comm := (inferInstance : IsMulCommutative (Gal(J/F))).is_comm.comm }
    exact alternating_no_abelian_quotient f
      ((AlgEquiv.restrictNormalHom_surjective M).comp e.symm.surjective)
  change J = ⊥
  rw [← IntermediateField.finrank_eq_one_iff, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_unique

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The compositum MH inside
H̄, viewed as an extension of H. -/
@[expose] def compositum : IntermediateField H (AlgebraicClosure H) :=
  IntermediateField.adjoin H (rootField F H : Set (AlgebraicClosure H))

section

private theorem compositum_isSplittingField :
    (quintic.map (algebraMap ℤ H)).IsSplittingField H (compositum F H) := by
  let K := AlgebraicClosure H
  let f := quintic.map (algebraMap ℤ H)
  have hroots : f.rootSet K = quintic.rootSet K := rootSet_map (R := K) (T := H) quintic
  have hM : rootField F H ≤ (IntermediateField.adjoin H (f.rootSet K)).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr fun x hx ↦
      IntermediateField.subset_adjoin H (f.rootSet K) (hroots ▸ hx)
  have hN : compositum F H = IntermediateField.adjoin H (f.rootSet K) :=
    le_antisymm (IntermediateField.adjoin_le_iff.mpr hM)
      (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ IntermediateField.subset_adjoin H _
        (IntermediateField.subset_adjoin F (quintic.rootSet K) (hroots ▸ hx)))
  rw [hN]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. MH/H is Galois. -/
theorem compositum_galois (hF : IsDiscriminantField F) (_g : Ground F H) :
    IsGalois H (compositum F H) := by
  let := compositum_isSplittingField F H
  have hsep := quintic_rat_separable.map (f := algebraMap ℚ H)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hsep
  exact IsGalois.of_separable_splitting_field hsep

section

private def rootField_inclusion : rootField F H →ₐ[F] compositum F H :=
  IntermediateField.inclusion
    (show rootField F H ≤ (compositum F H).restrictScalars F from
      fun _ hx ↦ IntermediateField.subset_adjoin H _ hx)

private def compositum_restrict (hF : IsDiscriminantField F) :
    Gal((compositum F H) / H) →* Gal((rootField F H) / F) := by
  let j := rootField_inclusion F H
  letI : Algebra (rootField F H) (compositum F H) := j.toRingHom.toAlgebra
  have : IsScalarTower F (rootField F H) (compositum F H) :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsGalois F (rootField F H) := rootField_isGalois F H hF
  exact (AlgEquiv.restrictNormalHom (rootField F H)).comp (AlgEquiv.restrictScalarsHom F)

private theorem compositum_restrict_apply (hF : IsDiscriminantField F)
    (σ : Gal((compositum F H) / H)) (x : rootField F H) :
    rootField_inclusion F H (compositum_restrict F H hF σ x) = σ (rootField_inclusion F H x) := by
  let j := rootField_inclusion F H
  let : Algebra (rootField F H) (compositum F H) := j.toRingHom.toAlgebra
  have : IsScalarTower F (rootField F H) (compositum F H) :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsGalois F (rootField F H) := rootField_isGalois F H hF
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) _ x

private theorem compositum_restrict_injective (hF : IsDiscriminantField F) :
    Function.Injective (compositum_restrict F H hF) := by
  let N := compositum F H
  let f := quintic.map (algebraMap ℤ H)
  let : f.IsSplittingField H N := compositum_isSplittingField F H
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ AlgEquiv.coe_toAlgHom_injective ?_
  refine AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet N f) fun x hx ↦ ?_
  have hx' := rootSet_mapsTo N.val hx
  rw [rootSet_map (R := AlgebraicClosure H) (T := H) quintic] at hx'
  let y : rootField F H := ⟨x.val, IntermediateField.subset_adjoin F _ hx'⟩
  have h := compositum_restrict_apply F H hF σ y
  rw [hσ] at h
  exact h.symm

private theorem compositum_finrank (hF : IsDiscriminantField F) (g : Ground F H) :
    Module.finrank H (compositum F H) = Module.finrank F (rootField F H) := by
  let M := rootField F H
  let i := IsScalarTower.toAlgHom F H (AlgebraicClosure H)
  let B := i.fieldRange
  let e := AlgEquiv.ofInjective i i.injective
  let : NumberField M := rootField_numberField F H
  have : FiniteDimensional F M := Module.Finite.right ℚ F M
  have : FiniteDimensional F H := Module.Finite.right ℚ F H
  have : FiniteDimensional F B := Module.Finite.of_surjective e.toLinearEquiv.toLinearMap
    e.surjective
  have : IsGalois F M := rootField_isGalois F H hF
  have hd : M.LinearDisjoint B := IntermediateField.LinearDisjoint.of_inf_eq_bot
    (intersection F H hF g)
  have hd' : M.LinearDisjoint H := (IntermediateField.linearDisjoint_iff M H).mpr
    ((IntermediateField.linearDisjoint_iff' (A := M) (B := B)).mp hd)
  exact congrArg Cardinal.toNat (hd'.adjoin_rank_eq_rank_left_of_isAlgebraic_left)

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The group over H is A₅. -/
theorem gal_over_classField (hF : IsDiscriminantField F) (_g : Ground F H) :
    Nonempty (Gal((compositum F H) / H) ≃* alternatingGroup (Fin 5)) := by
  let M := rootField F H
  let N := compositum F H
  let := compositum_isSplittingField F H
  let : NumberField M := rootField_numberField F H
  have : FiniteDimensional F M := Module.Finite.right ℚ F M
  have : FiniteDimensional H N := IsSplittingField.finiteDimensional N
    (quintic.map (algebraMap ℤ H))
  have : IsGalois F M := rootField_isGalois F H hF
  have : IsGalois H N := compositum_galois F H hF _g
  obtain ⟨e⟩ := gal_over_discriminantField F H hF
  let r := compositum_restrict F H hF
  have hr : Function.Bijective r := (Nat.bijective_iff_injective_and_card r).mpr
    ⟨compositum_restrict_injective F H hF, by
      rw [IsGalois.card_aut_eq_finrank H N, IsGalois.card_aut_eq_finrank F M]
      exact compositum_finrank F H hF _g⟩
  exact ⟨(MulEquiv.ofBijective r hr).trans e⟩

section

private theorem compositum_finite : FiniteDimensional H (compositum F H) := by
  let := compositum_isSplittingField F H
  exact IsSplittingField.finiteDimensional _ (quintic.map (algebraMap ℤ H))

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. MH is a finite subextension
of H̄ unramified at all finite places of H. -/
theorem compositum_unramified (hF : IsDiscriminantField F) (_g : Ground F H) :
    IsFiniteUnramifiedSubextension H (compositum F H) := by
  let M := rootField F H
  let N := compositum F H
  let hfin := compositum_finite F H
  refine ⟨hfin, ?_⟩
  let : NumberField N := NumberField.of_module_finite H N
  let : NumberField M := rootField_numberField F H
  let j := rootField_inclusion F H
  let : Algebra M N := j.toRingHom.toAlgebra
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsGalois H N := compositum_galois F H hF _g
  have : IsGalois F M := rootField_isGalois F H hF
  intro w
  let P := w.asIdeal
  let Q := P.under (𝓞 M)
  have : P.IsPrime := w.isPrime
  have : Q.IsPrime := inferInstance
  have hQ : Algebra.IsUnramifiedAt (𝓞 F) Q :=
    unramified F H hF ⟨Q, inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩
  have hQbot : Q.inertia (Gal(M/F)) = ⊥ := by
    apply Subgroup.eq_bot_of_card_eq
    rw [Ideal.card_inertia_eq_ramificationIdx (𝓞 F) (Gal(M/F)) Q]
    exact Ideal.ramificationIdx_eq_one Q (𝓞 F)
  have hPbot : P.inertia (Gal(N/H)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ ↦
      compositum_restrict_injective F H hF ?_
    rw [map_one]
    let τ := compositum_restrict F H hF σ
    have hτ : τ ∈ Q.inertia (Gal(M/F)) := by
      refine Ideal.mem_inertia.mpr fun y ↦ ?_
      have hsmul : algebraMap (𝓞 M) (𝓞 N) (τ • y) = σ • algebraMap (𝓞 M) (𝓞 N) y := by
        apply FaithfulSMul.algebraMap_injective (𝓞 N) N
        rw [NumberField.algebraMap_smul_eq_apply]
        simp only [← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 N) N,
          IsScalarTower.algebraMap_apply (𝓞 M) M N, NumberField.algebraMap_smul_eq_apply]
        exact compositum_restrict_apply F H hF σ (algebraMap (𝓞 M) M y)
      change algebraMap (𝓞 M) (𝓞 N) (τ • y - y) ∈ P
      rw [map_sub, hsmul]
      exact Ideal.mem_inertia.mp hσ _
    rwa [hQbot, Subgroup.mem_bot] at hτ
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.card_inertia_eq_ramificationIdx (𝓞 H) (Gal(N/H)) P, hPbot, Subgroup.card_bot]

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The integral closure
𝓞_MH is a finite étale B-algebra. -/
theorem compositum_finiteEtale (hF : IsDiscriminantField F) (g : Ground F H) :
    Module.Finite (𝓞 H) (𝓞 (compositum F H)) ∧
      Algebra.Etale (𝓞 H) (𝓞 (compositum F H)) := by
  obtain ⟨hfin, hunr⟩ := compositum_unramified F H hF g
  let N := compositum F H
  let : NumberField N := NumberField.of_module_finite H N
  have hfu : Algebra.FormallyUnramified (𝓞 H) (𝓞 N) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.isPrime⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hunr ⟨q.asIdeal, q.isPrime, hq⟩
  have : Algebra.FinitePresentation (𝓞 H) (𝓞 N) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, Algebra.Etale.of_formallyUnramified_of_flat⟩

variable {F H}

/-- Paper: Complete Example IV.1.5.2.2 (iv:A5), p. 390. The actual coefficient
scheme Spec 𝓞_MH over Spec B, represented by its finite étale algebra. -/
@[expose] def coefficientCover (hF : IsDiscriminantField F) (g : Ground F H) :
    (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ :=
  haveI := (compositum_finiteEtale F H hF g).1
  haveI := (compositum_finiteEtale F H hF g).2
  op (CommAlgCat.FiniteEtale.of (𝓞 H) (𝓞 (compositum F H)))

/-- The coordinate algebra is the ring of integers of the specified compositum. -/
theorem coefficientCover_obj (hF : IsDiscriminantField F) (g : Ground F H) :
    (coefficientCover hF g).unop.obj = 𝓞 (compositum F H) := by rfl

/-- Paper: Complete Example IV.1.5.2.2, p. 390. A connected Galois A₅-cover,
expressed by the deck group acting simply transitively on a nonempty geometric
fibre. This criterion works in both cover categories without choosing a
Galois category instance. -/
structure IsA5Cover {C : Type*} [Category* C] (ω : C ⥤ FintypeCat.{u}) (P : C) : Prop where
  connected : PreGaloisCategory.IsConnected P
  fibre_nonempty : Nonempty (ω.obj P)
  group : Nonempty (Aut P ≃* alternatingGroup (Fin 5))
  regular : ∀ x : ω.obj P, Function.Bijective (fun σ : Aut P ↦ ω.map σ.asIso.hom x)

section

open scoped TensorProduct
open CategoryTheory.Limits

private theorem finiteEtale_epi_surjective {R : Type u} [CommRing R]
    {B A : CommAlgCat.FiniteEtale.{u} R} (f : B ⟶ A) [Epi f] :
    Function.Surjective f.hom.hom := by
  let : Algebra B.obj A.obj := f.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R B.obj A.obj :=
    IsScalarTower.of_algebraMap_eq' f.hom.hom.comp_algebraMap.symm
  have : Module.Finite B.obj A.obj := Module.Finite.of_restrictScalars_finite R _ _
  have : Algebra.Etale B.obj A.obj := Algebra.Etale.of_restrictScalars R _ _
  let T := A.obj ⊗[B.obj] A.obj
  have : Module.Finite R T := Module.Finite.trans B.obj T
  have : Algebra.Etale B.obj T := Algebra.Etale.comp _ A.obj _
  have : Algebra.Etale R T := Algebra.Etale.comp _ B.obj _
  let C := CommAlgCat.FiniteEtale.of R T
  let l : A ⟶ C := ObjectProperty.homMk (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeLeft : A.obj →ₐ[B.obj] T).restrictScalars R))
  let r : A ⟶ C := ObjectProperty.homMk (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight : A.obj →ₐ[B.obj] T).restrictScalars R))
  have h : l = r := (cancel_epi f).mp (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
    (AlgHom.ext fun b ↦
      ((Algebra.TensorProduct.includeLeft : A.obj →ₐ[B.obj] T).commutes b).trans
        ((Algebra.TensorProduct.includeRight : A.obj →ₐ[B.obj] T).commutes b).symm)))
  exact (Algebra.isEpi_iff_surjective_algebraMap_of_finite (R := B.obj) (A := A.obj)).mp
    ((Algebra.isEpi_iff_forall_one_tmul_eq B.obj A.obj).mpr fun a ↦
      (congrArg (fun m : A ⟶ C ↦ m.hom.hom a) h).symm)

private theorem finiteEtale_domain_connected {R : Type u} [CommRing R] [IsDomain R]
    (B : CommAlgCat.FiniteEtale.{u} R) [IsDomain B.obj] :
    PreGaloisCategory.IsConnected (op B) := by
  constructor
  · intro hi
    let Z := Localization.Away (0 : R)
    have : Subsingleton Z := IsLocalization.subsingleton (M := Submonoid.powers (0 : R))
      ⟨1, pow_one _⟩
    have : Algebra.Etale R Z := Algebra.Etale.of_isLocalizationAway (0 : R)
    have : Module.Finite R Z := inferInstance
    let z := CommAlgCat.FiniteEtale.of R Z
    let f := (hi.to (op z)).unop.hom.hom
    exact zero_ne_one (f.map_zero.symm.trans
      ((congrArg f (Subsingleton.elim 0 1)).trans f.map_one))
  · intro Y i _ hY
    let A := Y.unop
    have hA : Nontrivial A.obj := by
      refine not_subsingleton_iff_nontrivial.mp fun hs ↦ hY ?_
      exact (IsTerminal.ofUniqueHom
        (fun X ↦ ObjectProperty.homMk (CommAlgCat.ofHom (default : X.obj →ₐ[R] A.obj)))
        (fun _ f ↦ ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (Subsingleton.elim _ _)))).op
    let f : B.obj →ₐ[R] A.obj := i.unop.hom.hom
    have hinj : Function.Injective f := by
      apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
      apply Ideal.eq_bot_of_under_eq_bot (R := R)
      have hcomp : f.toRingHom.comp (algebraMap R B.obj) = algebraMap R A.obj := f.comp_algebraMap
      rw [Ideal.under, RingHom.comap_ker, hcomp]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R A.obj)
    let e := CommAlgCat.FiniteEtale.isoMk
      (AlgEquiv.ofBijective f ⟨hinj, finiteEtale_epi_surjective i.unop⟩)
    exact (isIso_unop_iff i).mp (show IsIso e.hom from inferInstance)

private theorem integer_embedding_injective {K L Ω : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Field Ω] [Algebra K Ω]
    [Algebra (𝓞 K) Ω] [IsScalarTower (𝓞 K) K Ω] (φ : 𝓞 L →ₐ[𝓞 K] Ω) :
    Function.Injective φ := by
  apply (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := 𝓞 K)
  have hcomp : φ.toRingHom.comp (algebraMap (𝓞 K) (𝓞 L)) = algebraMap (𝓞 K) Ω :=
    φ.comp_algebraMap
  rw [Ideal.under, RingHom.comap_ker, hcomp, IsScalarTower.algebraMap_eq (𝓞 K) K Ω]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    ((algebraMap K Ω).injective.comp RingOfIntegers.coe_injective)

private def restrict_embedding {K L Ω : Type*} [Field K] [Field L] [Algebra K L]
    [Field Ω] [Algebra K Ω] [Algebra (𝓞 K) Ω] [IsScalarTower (𝓞 K) K Ω]
    (φ : L →ₐ[K] Ω) : 𝓞 L →ₐ[𝓞 K] Ω :=
  (φ.restrictScalars (𝓞 K)).comp (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L)

private theorem restrict_embedding_bijective {K L Ω : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Field Ω] [Algebra K Ω]
    [Algebra (𝓞 K) Ω] [IsScalarTower (𝓞 K) K Ω] :
    Function.Bijective (restrict_embedding (K := K) (L := L) (Ω := Ω)) := by
  constructor
  · intro f g h
    apply AlgHom.toRingHom_injective
    exact IsFractionRing.ringHom_ext (A := 𝓞 L) fun a ↦ AlgHom.congr_fun h a
  · intro x
    have hx := integer_embedding_injective x
    let y : L →ₐ[𝓞 K] Ω := IsFractionRing.liftAlgHom hx
    have hy (a : 𝓞 L) : y.toRingHom (algebraMap (𝓞 L) L a) = x a :=
      IsFractionRing.lift_algebraMap hx a
    have hK : y.toRingHom.comp (algebraMap K L) = algebraMap K Ω := by
      refine IsFractionRing.ringHom_ext (A := 𝓞 K) fun a ↦ ?_
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, hy, x.commutes,
        ← IsScalarTower.algebraMap_apply (𝓞 K) K Ω]
    exact ⟨{ y.toRingHom with commutes' := RingHom.congr_fun hK }, AlgHom.ext hy⟩

private def integer_deck_hom {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite (𝓞 K) (𝓞 L)] [Algebra.Etale (𝓞 K) (𝓞 L)] :
    Gal(L/K) →* Aut (op (CommAlgCat.FiniteEtale.of (𝓞 K) (𝓞 L))) where
  toFun σ := Aut.of ((CommAlgCat.FiniteEtale.isoMk (RingOfIntegers.mapAlgEquiv σ.symm)).op)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    rfl
  map_mul' σ τ := by
    apply Aut.ext
    apply Iso.ext
    rfl

end

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField H) Ω]

/-- Paper: Complete Example IV.1.5.2.2 (iv:A5), p. 390. MH/H gives a
connected Galois A₅-cover of Spec B. -/
theorem coefficientCover_isA5 (hF : IsDiscriminantField F) (g : Ground F H) :
    IsA5Cover (baseFiberFunctor H Ω) (coefficientCover hF g) := by
  classical
  let N := compositum F H
  let P := coefficientCover hF g
  have := compositum_finite F H
  let : NumberField N := NumberField.of_module_finite H N
  have : IsGalois H N := compositum_galois F H hF g
  let : Algebra H Ω := ((algebraMap (HorizontalField H) Ω).comp
    (algebraMap H (HorizontalField H))).toAlgebra
  let : Algebra (𝓞 H) Ω := ((algebraMap (HorizontalField H) Ω).comp
    ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  have : IsScalarTower (𝓞 H) H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hconn : PreGaloisCategory.IsConnected P := by
    let : IsDomain P.unop.obj := inferInstanceAs (IsDomain (𝓞 N))
    exact finiteEtale_domain_connected P.unop
  have hne : Nonempty ((baseFiberFunctor H Ω).obj P) := ⟨
    restrict_embedding (IsSepClosed.lift : N →ₐ[H] Ω)⟩
  have := (compositum_finiteEtale F H hF g).1
  have := (compositum_finiteEtale F H hF g).2
  let d : Gal(N/H) →* Aut P := integer_deck_hom
  have heval (x : (baseFiberFunctor H Ω).obj P) :
      Function.Injective (fun σ : Aut P ↦ (baseFiberFunctor H Ω).map σ.asIso.hom x) := by
    intro σ τ h
    apply Aut.ext
    apply Iso.ext
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun a ↦ integer_embedding_injective x
      (AlgHom.congr_fun h a)
  have hact (x : (baseFiberFunctor H Ω).obj P) :
      Function.Bijective (fun σ ↦ (baseFiberFunctor H Ω).map (d σ).asIso.hom x) := by
    obtain ⟨y, rfl⟩ := restrict_embedding_bijective.surjective
      (show 𝓞 N →ₐ[𝓞 H] Ω from x)
    let : Algebra N Ω := y.toRingHom.toAlgebra
    have : IsScalarTower H N Ω := IsScalarTower.of_algebraMap_eq' y.comp_algebraMap.symm
    let e := Normal.algHomEquivAut H Ω N
    exact (restrict_embedding_bijective (K := H) (L := N) (Ω := Ω)).comp
      (e.symm.bijective.comp inv_involutive.bijective)
  obtain ⟨x⟩ := hne
  have hd : Function.Bijective d := ⟨fun _ _ h ↦ (hact x).injective
    (congrArg (fun σ : Aut P ↦ (baseFiberFunctor H Ω).map σ.asIso.hom x) h),
    fun σ ↦ by
      obtain ⟨τ, hτ⟩ := (hact x).surjective ((baseFiberFunctor H Ω).map σ.asIso.hom x)
      exact ⟨τ, heval x hτ⟩⟩
  obtain ⟨e⟩ := gal_over_classField F H hF g
  exact ⟨hconn, ⟨x⟩, ⟨(MulEquiv.ofBijective d hd).symm.trans e⟩,
    fun y ↦ ⟨heval y, (hact y).surjective.of_comp⟩⟩

section

open CategoryTheory.Limits

private def trivialActionFunctor (C : Type*) [Category* C] (G : Type*) [Monoid G] :
    C ⥤ Action C G where
  obj := Action.trivial G
  map f := ⟨f, fun _ ↦ by
    change 𝟙 _ ≫ f = f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]⟩

private def trivialActionFullyFaithful (C : Type*) [Category* C] (G : Type*) [Monoid G] :
    (trivialActionFunctor C G).FullyFaithful where
  preimage f := f.hom
  map_preimage _ := Action.Hom.ext rfl
  preimage_map _ := rfl

private theorem trivialAction_connected {C : Type*} [Category* C] {G : Type*} [CommMonoid G]
    {P : C} (hP : PreGaloisCategory.IsConnected P) :
    PreGaloisCategory.IsConnected (Action.trivial G P) := by
  let T := trivialActionFunctor C G
  let hT := trivialActionFullyFaithful C G
  let : T.Full := hT.full
  let : T.Faithful := hT.faithful
  constructor
  · exact fun h ↦ hP.notInitial (h.isInitialOfObj T P)
  · intro Y i _ hY
    have hρ (a : G) : (Y.ρ a).asHom = 𝟙 Y.V := by
      let t : Y ⟶ Y := ⟨(Y.ρ a).asHom, fun b ↦ by
        have h := congrArg End.asHom ((map_mul Y.ρ a b).symm.trans
          ((congrArg Y.ρ (mul_comm a b)).trans (map_mul Y.ρ b a)))
        exact h⟩
      have ht : t ≫ i = 𝟙 Y ≫ i := by
        apply Action.Hom.ext
        have ha := i.comm a
        change (Y.ρ a).asHom ≫ i.hom = i.hom ≫ 𝟙 P at ha
        simpa only [t, Action.comp_hom, Action.id_hom, Category.id_comp] using
          ha.trans (Category.comp_id i.hom)
      exact congrArg Action.Hom.hom ((cancel_mono i).mp ht)
    have hiMono : Mono i.hom := ⟨fun g₁ g₂ h ↦ by
      let f₁ : Action.trivial G _ ⟶ Y := ⟨g₁, fun a ↦ by
        change 𝟙 _ ≫ g₁ = g₁ ≫ (Y.ρ a).asHom
        rw [hρ, Category.id_comp, Category.comp_id]⟩
      let f₂ : Action.trivial G _ ⟶ Y := ⟨g₂, fun a ↦ by
        change 𝟙 _ ≫ g₂ = g₂ ≫ (Y.ρ a).asHom
        rw [hρ, Category.id_comp, Category.comp_id]⟩
      exact congrArg Action.Hom.hom ((cancel_mono i).mp
        (show f₁ ≫ i = f₂ ≫ i from Action.Hom.ext h))⟩
    have : IsIso i.hom := @hP.noTrivialComponent Y.V i.hom hiMono fun h ↦
      hY (IsInitial.ofUniqueHom
        (fun A ↦ ⟨h.to A.V, fun _ ↦ h.hom_ext _ _⟩)
        (fun _ f ↦ Action.Hom.ext (h.hom_ext _ _)))
    infer_instance

end

/-- Paper: Complete Example IV.1.5.2.2 (iv:A5), p. 390. The same cover
with trivial scalar action pulls back along the integral quotient functor of
IV.1.5.1 to a connected Galois A₅-cover of 𝒳. -/
theorem quotientCover_isA5 (hF : IsDiscriminantField F) {g : Ground F H}
    {c : CoherentGenerators g} (M : IntegralModel c) :
    IsA5Cover (horizontalFiberFunctor M Ω)
      ((pullbackToQuotient M).obj (Action.trivial Fˣ (coefficientCover hF g))) := by
  let P := coefficientCover hF g
  let T := trivialActionFunctor (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ
  let L := pullbackToQuotient M
  let U := baseFiberFunctor H Ω
  let V := horizontalFiberFunctor M Ω
  let Y := L.obj (T.obj P)
  have : L.IsEquivalence := gluing_integralQuotient_pullback_isEquivalence M
  let hT := trivialActionFullyFaithful (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ
  let hL := Functor.FullyFaithful.ofFullyFaithful L
  let e : Aut P ≃* Aut Y := (hT.comp hL).autMulEquivOfFullyFaithful P
  obtain ⟨α, _⟩ := gluing_fibre_comparison M Ω
  let eP : V.obj Y ≃ U.obj P := FintypeCat.equivEquivIso.symm (α.app (T.obj P))
  have hP := coefficientCover_isA5 Ω hF g
  have hconn : PreGaloisCategory.IsConnected Y := (L.isConnected_obj_iff _).mpr
    (trivialAction_connected hP.connected)
  obtain ⟨r⟩ := hP.group
  refine ⟨hconn, hP.fibre_nonempty.map eP.symm, ⟨e.symm.trans r⟩, fun x ↦ ?_⟩
  have heq : (fun τ : Aut Y ↦ V.map τ.asIso.hom x) =
      eP.symm ∘ (fun σ : Aut P ↦ U.map σ.asIso.hom (eP x)) ∘ e.symm := by
    funext τ
    obtain ⟨σ, rfl⟩ := e.surjective τ
    apply eP.injective
    rw [Function.comp_apply, Function.comp_apply, eP.apply_symm_apply, e.symm_apply_apply]
    exact ConcreteCategory.congr_hom (α.hom.naturality (T.map σ.asIso.hom)) x
  change Function.Bijective (fun τ : Aut Y ↦ V.map τ.asIso.hom x)
  rw [heq]
  exact eP.symm.bijective.comp ((hP.regular _).comp e.symm.bijective)

section

open scoped PreGaloisCategory

private theorem quotient_of_regular_fibre {C : Type*} [Category* C]
    (U : C ⥤ FintypeCat.{u}) (P : C) (x : U.obj P) (hP : IsA5Cover U P)
    (htrans : ∀ y : U.obj P, ∃ γ : Aut U, γ.asIso.hom.app P x = y) :
    letI : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
    ∃ q : Aut U →* alternatingGroup (Fin 5), Continuous q ∧ Function.Surjective q ∧
      ∀ γ, q γ = 1 ↔ γ.asIso.hom.app P = 𝟙 _ := by
  classical
  let : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
  obtain ⟨r⟩ := hP.group
  let b := Equiv.ofBijective _ (hP.regular x)
  let m (γ : Aut U) := b.symm (γ.asIso.hom.app P x)
  have hm (γ : Aut U) : U.map (m γ).asIso.hom x = γ.asIso.hom.app P x :=
    b.apply_symm_apply _
  have hcomm (γ : Aut U) (σ : Aut P) (y : U.obj P) :
      γ.asIso.hom.app P (U.map σ.asIso.hom y) = U.map σ.asIso.hom (γ.asIso.hom.app P y) :=
    ConcreteCategory.congr_hom (γ.asIso.hom.naturality σ.asIso.hom) y
  have hmul (γ δ : Aut U) : m (γ * δ) = m δ * m γ := by
    apply b.injective
    change U.map (m (γ * δ)).asIso.hom x = U.map (m δ * m γ).asIso.hom x
    rw [hm]
    change γ.asIso.hom.app P (δ.asIso.hom.app P x) = U.map (m δ * m γ).asIso.hom x
    rw [← hm δ, hcomm, ← hm γ, Aut.mul_asIso, Iso.trans_hom, Functor.map_comp]
    rfl
  let q : Aut U →* alternatingGroup (Fin 5) :=
    MonoidHom.mk' (fun γ ↦ r ((m γ)⁻¹)) fun γ δ ↦ by rw [hmul, mul_inv_rev, map_mul]
  have hsurj : Function.Surjective m := fun σ ↦ by
    obtain ⟨γ, hγ⟩ := htrans (b σ)
    exact ⟨γ, b.injective ((hm γ).trans hγ)⟩
  have hcont : Continuous (fun γ : Aut U ↦ PreGaloisCategory.autEmbedding U γ P) :=
    (continuous_apply P).comp (continuous_induced_dom :
      Continuous (PreGaloisCategory.autEmbedding U))
  refine ⟨q, (continuous_of_discreteTopology (f :=
    fun ζ : Aut (U.obj P) ↦ r ((b.symm (ζ.asIso.hom x))⁻¹))).comp hcont,
    r.surjective.comp (inv_involutive.surjective.comp hsurj), fun γ ↦ ?_⟩
  have hk : q γ = 1 ↔ m γ = 1 := by
    change r ((m γ)⁻¹) = 1 ↔ m γ = 1
    rw [← map_one r, r.injective.eq_iff, inv_eq_one]
  rw [hk]
  constructor
  · intro h
    refine FintypeCat.hom_ext _ _ fun y ↦ ?_
    obtain ⟨σ, rfl⟩ := b.surjective y
    have hx : (U.map (𝟙 P)) x = γ.asIso.hom.app P x := by
      simpa only [h, Aut.one_asIso, Iso.refl_hom] using hm γ
    have hx' : x = γ.asIso.hom.app P x :=
      (ConcreteCategory.congr_hom (U.map_id P) x).symm.trans hx
    change γ.asIso.hom.app P (U.map σ.asIso.hom x) = U.map σ.asIso.hom x
    rw [hcomm, ← hx']
  · intro h
    apply b.injective
    change U.map (m γ).asIso.hom x = U.map (1 : Aut P).asIso.hom x
    rw [hm, h, Aut.one_asIso, Iso.refl_hom]
    exact (ConcreteCategory.congr_hom (U.map_id P) x).symm

private theorem lift_closure_embedding_bijective {K Ω : Type u} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [Algebra (𝓞 K) Ω] [IsScalarTower (𝓞 K) K Ω]
    (ι : AlgebraicClosure K →ₐ[K] Ω) (A : CommAlgCat.FiniteEtale.{u} (𝓞 K)) :
    Function.Bijective (fun ψ : A.obj →ₐ[𝓞 K] AlgebraicClosure K ↦
      (ι.restrictScalars (𝓞 K)).comp ψ) := by
  constructor
  · intro ψ χ h
    exact AlgHom.ext fun a ↦ ι.injective (AlgHom.congr_fun h a)
  · intro φ
    have hmem (a : A.obj) : φ a ∈ (ι.restrictScalars (𝓞 K)).range := by
      have hi : IsIntegral K (φ a) :=
        ((Algebra.IsIntegral.isIntegral (R := 𝓞 K) a).map φ).tower_top
      have he := Polynomial.Splits.image_rootSet
        (IsAlgClosed.splits ((minpoly K (φ a)).map (algebraMap K (AlgebraicClosure K)))) ι
      have hr : φ a ∈ (minpoly K (φ a)).rootSet Ω :=
        (mem_rootSet_of_ne (minpoly.ne_zero hi)).mpr (minpoly.aeval _ _)
      rw [← he] at hr
      obtain ⟨y, _, hy⟩ := hr
      exact ⟨y, hy⟩
    let e := AlgEquiv.ofInjective (ι.restrictScalars (𝓞 K)) ι.injective
    exact ⟨e.symm.toAlgHom.comp (φ.codRestrict _ hmem), AlgHom.ext fun a ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨φ a, hmem a⟩)⟩

private def closure_fibre_iso {K Ω : Type u} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [Algebra (𝓞 K) Ω] [IsScalarTower (𝓞 K) K Ω]
    (ι : AlgebraicClosure K →ₐ[K] Ω) :
    CommAlgCat.FiniteEtale.fiber.{u} (𝓞 K) (AlgebraicClosure K) ≅
      CommAlgCat.FiniteEtale.fiber.{u} (𝓞 K) Ω :=
  NatIso.ofComponents (fun A ↦ FintypeCat.equivEquivIso
    (Equiv.ofBijective _ (lift_closure_embedding_bijective ι A.unop)))
    (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl)

private def closure_embedding_aut {K A : Type u} [Field K] [NumberField K]
    [CommRing A] [Algebra (𝓞 K) A] (σ : Gal(AlgebraicClosure K/K)) :
    (A →ₐ[𝓞 K] AlgebraicClosure K) ≃ (A →ₐ[𝓞 K] AlgebraicClosure K) where
  toFun φ := (σ.toAlgHom.restrictScalars (𝓞 K)).comp φ
  invFun φ := (σ.symm.toAlgHom.restrictScalars (𝓞 K)).comp φ
  left_inv φ := AlgHom.ext fun a ↦ σ.symm_apply_apply (φ a)
  right_inv φ := AlgHom.ext fun a ↦ σ.apply_symm_apply (φ a)

private def closure_fibre_aut {K : Type u} [Field K] [NumberField K]
    (σ : Gal(AlgebraicClosure K/K)) :
    Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 K) (AlgebraicClosure K)) :=
  Aut.of (NatIso.ofComponents
    (fun A ↦ FintypeCat.equivEquivIso (closure_embedding_aut (A := A.unop.obj) σ))
    (fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl))

private theorem closure_fibre_conjugate_apply {K Ω : Type u} [Field K] [NumberField K]
    [Field Ω] [Algebra (𝓞 K) Ω]
    (E : CommAlgCat.FiniteEtale.fiber.{u} (𝓞 K) (AlgebraicClosure K) ≅
      CommAlgCat.FiniteEtale.fiber.{u} (𝓞 K) Ω)
    (σ : Gal(AlgebraicClosure K/K)) (P : (CommAlgCat.FiniteEtale.{u} (𝓞 K))ᵒᵖ)
    (ψ : P.unop.obj →ₐ[𝓞 K] AlgebraicClosure K) :
    (Aut.of (E.symm ≪≫ (closure_fibre_aut σ).asIso ≪≫ E)).asIso.hom.app P (E.hom.app P ψ) =
      E.hom.app P ((σ.toAlgHom.restrictScalars (𝓞 K)).comp ψ) := by
  have hx : E.inv.app P (E.hom.app P ψ) = ψ := ConcreteCategory.congr_hom
    (NatTrans.congr_app E.hom_inv_id P) ψ
  change E.hom.app P ((closure_fibre_aut σ).asIso.hom.app P (E.inv.app P (E.hom.app P ψ))) = _
  rw [hx]
  rfl

end

/-- Paper: Complete Example IV.1.5.2.2, p. 390. The nonabelian simple
quotient of the coefficient factor is detected on the sheets of this cover. -/
theorem coefficientPi_quotient (hF : IsDiscriminantField F) (g : Ground F H) :
    letI : TopologicalSpace (alternatingGroup (Fin 5)) := ⊥
    ∃ q : Aut (baseFiberFunctor H Ω) →* alternatingGroup (Fin 5),
      Continuous q ∧ Function.Surjective q ∧
        ∀ γ, q γ = 1 ↔ γ.asIso.hom.app (coefficientCover hF g) = 𝟙 _ := by
  let N := compositum F H
  let P := coefficientCover hF g
  have := compositum_finite F H
  let : NumberField N := NumberField.of_module_finite H N
  have : IsGalois H N := compositum_galois F H hF g
  let : Algebra H Ω := ((algebraMap (HorizontalField H) Ω).comp
    (algebraMap H (HorizontalField H))).toAlgebra
  let : Algebra (𝓞 H) Ω := ((algebraMap (HorizontalField H) Ω).comp
    ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  have : IsScalarTower (𝓞 H) H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ι : AlgebraicClosure H →ₐ[H] Ω := IsSepClosed.lift
  let E := closure_fibre_iso ι
  let ψ : 𝓞 N →ₐ[𝓞 H] AlgebraicClosure H := restrict_embedding N.val
  let x : (baseFiberFunctor H Ω).obj P := E.hom.app P ψ
  refine quotient_of_regular_fibre _ P x (coefficientCover_isA5 Ω hF g) fun y ↦ ?_
  let φ : 𝓞 N →ₐ[𝓞 H] AlgebraicClosure H := E.inv.app P y
  obtain ⟨j, hj⟩ := restrict_embedding_bijective.surjective φ
  let e := Normal.algHomEquivAut H (AlgebraicClosure H) N
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure H) (e j)
  have hψ : (σ.toAlgHom.restrictScalars (𝓞 H)).comp ψ = φ := by
    have hcomp : N.val.comp (e j).toAlgHom = j := e.symm_apply_apply j
    refine AlgHom.ext fun a ↦ ?_
    change σ (algebraMap N (AlgebraicClosure H) (algebraMap (𝓞 N) N a)) = φ a
    rw [← AlgEquiv.restrictNormal_commutes σ N]
    exact (congrArg (fun τ : Gal(N/H) ↦ N.val (τ (algebraMap (𝓞 N) N a))) hσ).trans
      ((AlgHom.congr_fun hcomp _).trans (AlgHom.congr_fun hj a))
  exact ⟨Aut.of (E.symm ≪≫ (closure_fibre_aut σ).asIso ≪≫ E),
    (closure_fibre_conjugate_apply E σ P ψ).trans
      ((congrArg (E.hom.app P) hψ).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app E.inv_hom_id P) y))⟩

/-- Adjoining a root in the algebraic closure of ℚ realizes the field condition. -/
theorem discriminantField_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsDiscriminantField K := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (2869 : AlgebraicClosure ℚ) zero_lt_two
  have hi : IsIntegral ℚ d := Algebra.IsIntegral.isIntegral d
  let K := IntermediateField.adjoin ℚ ({d} : Set (AlgebraicClosure ℚ))
  let b : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hi
  let : NumberField K := { to_finiteDimensional := b.finite }
  refine ⟨K, inferInstance, inferInstance, b.gen, ?_,
    IntermediateField.adjoin_eq_top_of_algebra ℚ _ b.adjoin_gen_eq_top⟩
  apply Subtype.ext
  change d ^ 2 = _
  exact hd

section

private theorem card_A5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

private theorem fibre_card_of_isA5Cover {C : Type*} [Category* C]
    {ω : C ⥤ FintypeCat.{u}} {P : C} (hP : IsA5Cover ω P) : Nat.card (ω.obj P) = 60 := by
  obtain ⟨x⟩ := hP.fibre_nonempty
  obtain ⟨e⟩ := hP.group
  exact (Nat.card_congr (Equiv.ofBijective _ (hP.regular x)).symm).trans
    ((Nat.card_congr e.toEquiv).trans card_A5)

end

/-- Joint witness for Artin's example, including the ordinary class field,
coherent generators and integral formal module. Both fibres have sixty sheets.
The witness uses the same extension and geometric point for the two covers. -/
theorem coefficientCovers_nonvacuous :
    ∃ (F H : Type) (_ : Field F) (_ : NumberField F) (_ : Field H) (_ : NumberField H)
      (_ : Algebra F H) (hF : IsDiscriminantField F) (g : Ground F H)
      (c : CoherentGenerators g) (M : IntegralModel c),
      let Ω := AlgebraicClosure (HorizontalField H)
      let P := coefficientCover hF g
      let Y := (pullbackToQuotient M).obj (Action.trivial Fˣ P)
      Module.finrank ℚ F = 2 ∧ Module.finrank ℚ (rootField F H) = 120 ∧
      Module.finrank H (compositum F H) = 60 ∧
      IsA5Cover (baseFiberFunctor H Ω) P ∧ IsA5Cover (horizontalFiberFunctor M Ω) Y ∧
      Nat.card ((baseFiberFunctor H Ω).obj P) = 60 ∧
      Nat.card ((horizontalFiberFunctor M Ω).obj Y) = 60 := by
  obtain ⟨F, _, _, hF⟩ := discriminantField_nonvacuous
  obtain ⟨H, _, _, _, g, ⟨c⟩⟩ := exists_ground_coherent F
  obtain ⟨M⟩ := globalRelativeFormalModule c
  let Ω := AlgebraicClosure (HorizontalField H)
  let L := rootField F H
  let N := compositum F H
  let := splittingField F H hF
  let : NumberField L := rootField_numberField F H
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field quintic_rat_separable
  have : IsGalois H N := compositum_galois F H hF g
  have := compositum_finite F H
  obtain ⟨e⟩ := gal_over_rat F H hF
  obtain ⟨e'⟩ := gal_over_classField F H hF g
  have hL : Module.finrank ℚ L = 120 := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  have hN : Module.finrank H N = 60 :=
    (IsGalois.card_aut_eq_finrank H N).symm.trans ((Nat.card_congr e'.toEquiv).trans card_A5)
  have hLF : Module.finrank F L = 60 := (compositum_finrank F H hF g).symm.trans hN
  have hF' : Module.finrank ℚ F = 2 := by
    have h := Module.finrank_mul_finrank ℚ F L
    rw [hL, hLF] at h
    omega
  have hP := coefficientCover_isA5 Ω hF g
  have hY := quotientCover_isA5 Ω hF M
  exact ⟨F, H, _, _, _, _, _, hF, g, c, M, hF', hL, hN, hP, hY,
    fibre_card_of_isA5Cover hP, fibre_card_of_isA5Cover hY⟩

/-- Rational comparison with the same ordinary class-field and formal-module
hypotheses, at an explicit geometric point over ℚ((h)). -/
theorem rational_coefficient_nonvacuous :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (_ : IntegralModel c),
      Subsingleton (Aut (baseFiberFunctor ℚ (AlgebraicClosure (HorizontalField ℚ)))) := by
  obtain ⟨g, c, M, _⟩ := rational_perfectedDisc_nonvacuous
  exact ⟨g, c, M, rational_coefficientPi_subsingleton g _⟩

end ArtinQuintic

end Masullo.PartIV.Chapter1
