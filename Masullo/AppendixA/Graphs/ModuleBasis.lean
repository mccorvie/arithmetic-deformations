module

public import Masullo.AppendixA.CorrectedPowers.RecursiveLaws
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Masullo.AppendixA.Graphs.ModuleBasis_Imports

/-! Complete, Appendix A.

ADI v1, §3.1. In the polynomial ring on the concatenated tuple, the first
block has length d and the second length e. -/

public section
noncomputable section
namespace Masullo.ADI.Graph

open Masullo.ADII (h qInt)
open scoped Classical TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable {d e : ℕ}
local notation "B" => P[d]
local notation "C" => P[e]
local notation "A" => P[d + e]
local notation "L" => Localization (scalarDenoms A)
local notation "ι" => algebraMap A L
variable (a : Fin e → MvPolynomial (Fin d) (Polynomial ℤ))

/-- Paper: Complete Definition A.3.1.1, p. 466. Inclusion of the X polynomial factor. -/
@[expose] def left (d e : ℕ) : P[d] →ₐ[S] P[d + e] := MvPolynomial.rename (Fin.castAdd e)

/-- Paper: Complete Definition A.3.1.1, p. 466. Inclusion of the Y polynomial factor. -/
@[expose] def right (d e : ℕ) : P[e] →ₐ[S] P[d + e] := MvPolynomial.rename (Fin.natAdd d)

/-- Paper: Complete Definition A.3.1.1, p. 466. Substitution of the tuple a for the variables Y. -/
@[expose] def substitution : C →ₐ[S] B := MvPolynomial.aeval a

/-- Paper: Complete Definition A.3.1.1, p. 466. Restriction of polynomial functions to the graph. -/
@[expose] def augment : A →ₐ[S] B := MvPolynomial.aeval (Fin.addCases MvPolynomial.X a)

/-- Paper: Complete Definition A.3.1.1, p. 466. The ith equation in the displayed order. -/
@[expose] def equation (i : Fin e) : A := MvPolynomial.X (Fin.natAdd d i) - left d e (a i)

/-- Paper: Complete Definition A.3.1.1, p. 466. The restrictions of the augmentation to its two factors. -/
theorem augment_factors :
    (augment a).comp (left d e) = AlgHom.id S B ∧
    (augment a).comp (right d e) = substitution a := by
  constructor
  · ext i
    simp only [AlgHom.comp_apply, left, MvPolynomial.rename_X, augment,
      MvPolynomial.aeval_X, Fin.addCases_left, AlgHom.id_apply]
  · ext i
    simp only [AlgHom.comp_apply, right, MvPolynomial.rename_X, augment, substitution,
      MvPolynomial.aeval_X, Fin.addCases_right]

section

private theorem augment_equation (i : Fin e) : augment a (equation a i) = 0 := by
  have hleft := DFunLike.congr_fun (augment_factors a).1 (a i)
  rw [AlgHom.comp_apply, AlgHom.id_apply] at hleft
  rw [equation, map_sub, hleft]
  simp only [augment, MvPolynomial.aeval_X, Fin.addCases_right,
    sub_self]

end

/-- Paper: Complete Lemma A.3.1.2, p. 466. The displayed differences generate the graph ideal. -/
theorem ker_augment : RingHom.ker (augment a).toRingHom = Ideal.span (Set.range (equation a)) :=
  by
    let I := Ideal.span (Set.range (equation a))
    have hle : I ≤ RingHom.ker (augment a).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (augment_equation a i))
    let m := Ideal.Quotient.mkₐ S I
    have hm : m.comp ((left d e).comp (augment a)) = m := by
      ext i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [AlgHom.comp_apply, augment, MvPolynomial.aeval_X, Fin.addCases_left,
          left, MvPolynomial.rename_X]
      · simp only [AlgHom.comp_apply, augment, MvPolynomial.aeval_X, Fin.addCases_right]
        exact (sub_eq_zero.mp (by
          rw [← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩) :
            m (MvPolynomial.X (Fin.natAdd d j)) - m (left d e (a j)) = 0)).symm
    refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) hle
    have he := DFunLike.congr_fun hm x
    have hx' : augment a x = 0 := RingHom.mem_ker.mp hx
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hx', map_zero, map_zero] at he
    exact he.symm

section

open MvPolynomial

private def shiftY : A →ₐ[S] A :=
  aeval (Fin.addCases (fun j ↦ X (Fin.castAdd e j))
    (fun i ↦ X (Fin.natAdd d i) + left d e (a i)))

private theorem shiftY_left : (shiftY a).comp (left d e) = left d e := by
  ext j
  simp only [shiftY, AlgHom.comp_apply, left, rename_X, aeval_X, Fin.addCases_left]

private theorem shiftY_inverse :
    (shiftY a).comp (shiftY (fun i ↦ -a i)) = AlgHom.id S A := by
  ext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp only [shiftY, AlgHom.comp_apply, aeval_X, Fin.addCases_left, AlgHom.id_apply]
  · have hl := AlgHom.congr_fun (shiftY_left a) (a i)
    simp only [AlgHom.comp_apply] at hl
    simp only [AlgHom.comp_apply, show shiftY (fun i ↦ -a i) (X (Fin.natAdd d i)) =
      X (Fin.natAdd d i) + left d e (-a i) by simp only [shiftY, aeval_X, Fin.addCases_right],
      map_add, map_neg, hl, AlgHom.id_apply]
    rw [show shiftY a (X (Fin.natAdd d i)) = X (Fin.natAdd d i) + left d e (a i) by
      simp only [shiftY, aeval_X, Fin.addCases_right], add_neg_cancel_right]

private def shiftEquiv : A ≃ₐ[S] A :=
  AlgEquiv.ofAlgHom (shiftY a) (shiftY (fun i ↦ -a i)) (shiftY_inverse a)
    (by simpa only [neg_neg] using shiftY_inverse (fun i ↦ -a i))

private theorem shiftEquiv_equation (i : Fin e) :
    (shiftEquiv a).symm (X (Fin.natAdd d i)) = equation a i := by
  simp only [shiftEquiv, AlgEquiv.ofAlgHom_symm_apply, shiftY, aeval_X, Fin.addCases_right,
    map_neg, equation, sub_eq_add_neg]

/-- A preceding set of coordinate variables cuts out a polynomial quotient that is a domain. -/
private theorem variables_weaklyRegular {R : Type*} [CommRing R] [IsDomain R]
    {σ : Type*} {n : ℕ} (f : Fin n → σ) (hf : Function.Injective f) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ R) (List.ofFn (X (R := R) ∘ f)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro j hj
  have hj' : j < n := by simpa only [List.length_ofFn] using hj
  let t := f '' {i : Fin n | i.val < j}
  have he : Ideal.ofList ((List.ofFn (X (R := R) ∘ f)).take j) = Ideal.span (X '' t) := by
    rw [← Fin.ofFn_take_eq_take_ofFn hj'.le]
    apply congrArg Ideal.span
    ext x
    change x ∈ List.ofFn (Fin.take j hj'.le (X (R := R) ∘ f)) ↔ x ∈ X (R := R) '' t
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨f (Fin.castLE hj'.le i), ⟨Fin.castLE hj'.le i, i.isLt, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact List.mem_ofFn.mpr ⟨⟨i.val, hi⟩, rfl⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top, he, List.getElem_ofFn]
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  intro b hb
  apply ((span_X_image_isPrime (R := R) t).mem_or_mem hb).resolve_left
  intro hm
  have hs : Finsupp.single (f ⟨j, hj'⟩) 1 ∈ (X (R := R) (f ⟨j, hj'⟩)).support := by
    rw [support_X]
    exact Finset.mem_singleton_self _
  obtain ⟨_, ⟨i, hi, rfl⟩, hpow⟩ := mem_ideal_span_X_image.mp hm _ hs
  exact hpow (Finsupp.single_eq_of_ne (fun h ↦ (Nat.ne_of_lt hi) (congrArg Fin.val (hf h))))

end

/-- Paper: Complete Lemma A.3.1.2, p. 466. Successive graph equations form a regular sequence. -/
theorem regular_equations : RingTheory.Sequence.IsRegular A (List.ofFn (equation a)) := by
  refine ⟨?_, ?_⟩
  · have hc : List.Forall₂
        (fun r s : A ↦ ∀ x : A, (shiftEquiv a).symm (r • x) = s • (shiftEquiv a).symm x)
        (List.ofFn (MvPolynomial.X ∘ Fin.natAdd d)) (List.ofFn (equation a)) := by
      apply List.forall₂_of_length_eq_of_get (by simp only [List.length_ofFn])
      intro i hi hj x
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [smul_eq_mul, smul_eq_mul, map_mul, Function.comp_apply, shiftEquiv_equation]
    exact ((shiftEquiv a).symm.toAddEquiv.isWeaklyRegular_congr hc).mp
      (variables_weaklyRegular (Fin.natAdd d) (Fin.natAdd_injective e d))
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, show Ideal.ofList (List.ofFn (equation a)) =
        Ideal.span (Set.range (equation a)) by simp only [Ideal.ofList, List.mem_ofFn, Set.range],
      ← ker_augment]
    exact (RingHom.ker_ne_top (augment a).toRingHom).symm

/-- Paper: Complete Definition A.3.1.3, p. 466. The substitution is a polynomial change of coordinates
when the blocks have the same length and substitution is invertible over S. -/
@[expose] def IsChange : Prop := d = e ∧ Function.Bijective (substitution a)

/-- Paper: Complete Definition A.3.1.3, p. 466. Substituting the inverse polynomials in either order
recovers the named variables. -/
theorem isChange_iff : IsChange a ↔ d = e ∧ ∃ b : Fin d → C,
    (∀ j, substitution a (b j) = MvPolynomial.X j) ∧
    (∀ i, substitution b (a i) = MvPolynomial.X i) := by
  constructor
  · rintro ⟨hde, hab⟩
    let f := AlgEquiv.ofBijective (substitution a) hab
    refine ⟨hde, fun j ↦ f.symm (MvPolynomial.X j), fun j ↦ f.apply_symm_apply (MvPolynomial.X j), ?_⟩
    have hsub : substitution (fun j ↦ f.symm (MvPolynomial.X j)) = f.symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [substitution, MvPolynomial.aeval_X, AlgEquiv.coe_toAlgHom]
    intro i
    rw [hsub, AlgEquiv.coe_toAlgHom]
    exact (congrArg f.symm (MvPolynomial.aeval_X a i).symm).trans (f.symm_apply_apply _)
  · rintro ⟨hde, b, hba, hab⟩
    have h₁ : (substitution a).comp (substitution b) = AlgHom.id S B := by
      apply MvPolynomial.algHom_ext
      intro j
      simpa only [AlgHom.comp_apply, substitution, MvPolynomial.aeval_X, AlgHom.id_apply]
        using hba j
    have h₂ : (substitution b).comp (substitution a) = AlgHom.id S C := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, substitution, MvPolynomial.aeval_X, AlgHom.id_apply]
        using hab i
    exact ⟨hde, (AlgEquiv.ofAlgHom _ _ h₂ h₁).symm.bijective⟩

/-- Paper: Complete Definition A.3.1.5, p. 466. The graph has a §2 presentation with its
ordinary augmentation, ordered equations and the toric operations on the ambient ring. -/
theorem exists_presentation : ∃ U : Presentation A B, U.ε = augment a ∧
    List.ofFn U.equation = List.ofFn (equation a) ∧ ∀ j : Fin (d+e), U.lambda.IsLine (MvPolynomial.X j) :=
  by
    obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin (d + e))
    let U : Presentation A B :=
      { lambda := Λ
        special := hs
        adams_q := fun _ hn ↦ hq.adams_eq_pow hn
        flat := inferInstance
        finiteType := inferInstance
        smooth := ⟨inferInstance, inferInstance⟩
        ε := augment a
        onto := fun x ↦ ⟨left d e x, AlgHom.congr_fun (augment_factors a).1 x⟩
        arity := e
        equation := equation a
        generates := (ker_augment a).symm }
    exact ⟨U, rfl, rfl, hline⟩

/-- Paper: Complete Definition A.3.1.5, p. 466. Toric presentation used to take corrected powers. -/
def presentation : Presentation A B := (exists_presentation a).choose

/-- Paper: Complete Definition A.3.1.5, p. 466. The selected operations, list and augmentation. -/
theorem presentation_spec : (presentation a).ε = augment a ∧
    List.ofFn (presentation a).equation = List.ofFn (equation a) ∧
    ∀ j : Fin (d+e), (presentation a).lambda.IsLine (MvPolynomial.X j) := by
  exact (exists_presentation a).choose_spec

/-- Paper: Complete Definition A.3.1.5, p. 466. The nth corrected power of the ith graph equation. -/
@[expose] def symbol (i : Fin e) (n : ℕ) : L := (presentation a).power n (ι (equation a i))

/-- Paper: Complete Definition A.3.1.5, p. 466. One symbol for each of the independent Y directions. -/
@[expose] def mixed (ν : Fin e → ℕ) : L := ∏ i, symbol a i (ν i)

/-- Paper: Complete Definition A.3.1.5, p. 466. A finite expansion with coefficients in the X factor. -/
@[expose] def expansion (c : (Fin e → ℕ) →₀ B) : L := c.sum fun ν b ↦ ι (left d e b) * mixed a ν

section

open MvPolynomial

local notation "hA" => algebraMap S A h
local notation "hB" => (MvPolynomial.C h : B)
local notation "A₀" => A ⧸ hIdeal A
local notation "F" => A₀ ⊗[ℤ] ℚ
local notation "J" => Ideal.span {ι hA}
local notation "BQ" => MvPolynomial (Fin d) ℚ
local notation "G" => MvPolynomial (Fin e) BQ

private def expansionAdd : ((Fin e → ℕ) →₀ B) →+ L :=
  Finsupp.liftAddHom fun ν ↦ (AddMonoidHom.mulRight (mixed a ν)).comp
    ((RingHom.comp ι (left d e).toRingHom).toAddMonoidHom)

private theorem expansionAdd_apply (c : (Fin e → ℕ) →₀ B) : expansionAdd a c = expansion a c := rfl

private theorem expansion_smul (b : B) (c : (Fin e → ℕ) →₀ B) :
    expansion a (b • c) = ι (left d e b) * expansion a c := by
  rw [expansion, Finsupp.sum_smul_index (fun _ ↦ by rw [map_zero, map_zero, zero_mul]),
    expansion, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by rw [map_mul, map_mul, mul_assoc])

include a in
private theorem h_localization_regular : IsLeftRegular (ι hA) := by
  intro x y hxy
  let L' := Localization (powerDenoms A)
  let v : powerDenoms A := ⟨hA, h_mem_powerDenoms A⟩
  have hv := IsLocalization.map_units L' v
  apply (presentation a).localization_injective
  apply hv.mul_left_cancel
  simpa only [map_mul, toPowerLocalization_numerator] using congrArg (toPowerLocalization A) hxy

variable (d e) in
private def graphSpecialize : L →+* F :=
  (exists_fibreEquiv A).choose.toRingHom.comp (Ideal.Quotient.mk J)

private theorem graphSpecialize_numerator (x : A) :
    graphSpecialize d e (ι x) = Ideal.Quotient.mk (hIdeal A) x ⊗ₜ[ℤ] (1 : ℚ) :=
  (exists_fibreEquiv A).choose_spec x

private theorem graphSpecialize_eq_specialize (z : L) :
    graphSpecialize d e z = specialize A (algebraMap L _ z) := by
  have he := DFunLike.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk (I := J)) z
  simp only [graphSpecialize, specialize, RingHom.comp_apply] at he ⊢
  rw [he]

private theorem graphSpecialize_symbol (i : Fin e) (n : ℕ) :
    graphSpecialize d e (symbol a i n) =
      rationalGamma n (Ideal.Quotient.mk (hIdeal A) (equation a i) ⊗ₜ[ℤ] (1 : ℚ)) := by
  rw [graphSpecialize_eq_specialize, symbol]
  apply (presentation a).specialize_power
  rw [(presentation_spec a).1]
  exact RingHom.mem_ker.mpr (augment_equation a i)

private def reducedScalar : S →+* ℚ :=
  (Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1)

private theorem reducedScalar_h : reducedScalar h = 0 := by
  simp only [reducedScalar, RingHom.comp_apply, Polynomial.coe_evalRingHom, h,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]

variable (d) in
private def reducedBase : B →+* BQ := MvPolynomial.map reducedScalar

private theorem reducedBase_zero_dvd (b : B) (hb : reducedBase d b = 0) : hB ∣ b := by
  have hc (m : Fin d →₀ ℕ) : h ∣ b.coeff m := by
    have hm := congrArg (fun z : BQ ↦ z.coeff m) hb
    simp only [reducedBase, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, reducedScalar, RingHom.comp_apply] at hm
    have he : b.coeff m ∈ RingHom.ker (Polynomial.evalRingHom (1 : ℤ)) :=
      RingHom.mem_ker.mpr (Int.cast_eq_zero.mp hm)
    simpa only [Polynomial.ker_evalRingHom, map_one, h, Ideal.mem_span_singleton] using he
  rw [b.as_sum]
  apply Finset.dvd_sum
  intro m _
  obtain ⟨r, hr⟩ := hc m
  exact ⟨monomial m r, by rw [hr, C_mul_monomial]⟩

private def reducedGraph : A →+* G :=
  eval₂Hom (RingHom.comp MvPolynomial.C (RingHom.comp MvPolynomial.C reducedScalar))
    (Fin.addCases (fun j ↦ MvPolynomial.C (X j)) (fun i ↦ X i + MvPolynomial.C (reducedBase d (a i))))

private theorem reducedGraph_left (b : B) : reducedGraph a (left d e b) = MvPolynomial.C (reducedBase d b) := by
  have he : (reducedGraph a).comp (left d e).toRingHom = RingHom.comp MvPolynomial.C (reducedBase d) := by
    apply ringHom_ext
    · intro r
      change reducedGraph a (left d e (MvPolynomial.C r)) = MvPolynomial.C (reducedBase d (MvPolynomial.C r))
      simp only [left, rename_C, reducedGraph, eval₂Hom_C, RingHom.comp_apply, reducedBase, map_C]
    · intro j
      change reducedGraph a (left d e (X j)) = MvPolynomial.C (reducedBase d (X j))
      simp only [left, rename_X, reducedGraph, eval₂Hom_X', Fin.addCases_left, reducedBase, map_X]
  exact DFunLike.congr_fun he b

private theorem reducedGraph_equation (i : Fin e) : reducedGraph a (equation a i) = X i := by
  rw [equation, map_sub, reducedGraph_left]
  simp only [reducedGraph, eval₂Hom_X', Fin.addCases_right, add_sub_cancel_right]

private def quotientGraph : A₀ →+* G :=
  Ideal.Quotient.lift _ (reducedGraph a) (by
    intro x hx
    rw [hIdeal, Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, show reducedGraph a hA = 0 by
      simp only [reducedGraph, MvPolynomial.algebraMap_eq, eval₂Hom_C, RingHom.comp_apply,
        reducedScalar_h, map_zero], zero_mul])

private def fibreGraph : F →+* G :=
  (Algebra.TensorProduct.lift (quotientGraph a).toIntAlgHom (algebraMap ℚ G).toIntAlgHom
    (fun _ _ ↦ Commute.all _ _)).toRingHom

private theorem fibreGraph_tmul (x : A) (r : ℚ) :
    fibreGraph a (Ideal.Quotient.mk (hIdeal A) x ⊗ₜ[ℤ] r) =
      reducedGraph a x * MvPolynomial.C (MvPolynomial.C r) := by
  rfl

private theorem fibreGraph_symbol (i : Fin e) (n : ℕ) :
    fibreGraph a (graphSpecialize d e (symbol a i n)) =
      X i ^ n * MvPolynomial.C (MvPolynomial.C ((n.factorial : ℚ)⁻¹)) := by
  rw [graphSpecialize_symbol, rationalGamma, map_mul, map_pow, fibreGraph_tmul, reducedGraph_equation,
    ← map_one (Ideal.Quotient.mk (hIdeal A)), fibreGraph_tmul]
  simp only [map_one, mul_one, one_mul]

private theorem reduced_expansion (c : (Fin e → ℕ) →₀ B) :
    fibreGraph a (graphSpecialize d e (expansion a c)) = ∑ ν ∈ c.support,
      MvPolynomial.C (reducedBase d (c ν) * ∏ i, MvPolynomial.C (((ν i).factorial : ℚ)⁻¹)) * ∏ i, (X i : G) ^ ν i := by
  simp only [expansion, Finsupp.sum, map_sum, map_mul, graphSpecialize_numerator,
    fibreGraph_tmul, reducedGraph_left, map_one, mul_one, mixed]
  refine Finset.sum_congr rfl (fun ν _ ↦ ?_)
  rw [map_prod, map_prod]
  simp only [fibreGraph_symbol, Finset.prod_mul_distrib]
  rw [← map_prod]
  ac_rfl

/-- The divided monomials reduce to distinct monomials with invertible rational factors. -/
private theorem reduced_coefficients (c : (Fin e → ℕ) →₀ B)
    (hc : graphSpecialize d e (expansion a c) = 0) (ν : Fin e → ℕ) :
    reducedBase d (c ν) = 0 := by
  by_cases hν : ν ∈ c.support
  · have he := congrArg (fun z ↦ (fibreGraph a z).coeff
      (Finsupp.indicator Finset.univ (fun i _ ↦ ν i))) hc
    simp only [reduced_expansion, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_sum, coeff_C_mul, coeff_prod_X_pow,
      mul_ite, mul_one, mul_zero] at he
    rw [Finset.sum_eq_single_of_mem ν hν] at he
    · simp only [ite_true] at he
      exact (mul_eq_zero.mp he).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun i _ hz ↦
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((ν i).factorial : ℚ) ≠ 0))
            (MvPolynomial.C_injective (Fin d) ℚ (hz.trans (map_zero MvPolynomial.C).symm)))
    · intro μ _ hμ
      rw [ite_eq_right]
      intro hh
      apply hμ
      funext i
      have hi := DFunLike.congr_fun hh i
      simpa only [Finsupp.indicator_apply, Finset.mem_univ, dite_true] using hi.symm
  · rw [Finsupp.notMem_support_iff.mp hν, map_zero]

private theorem expansion_div_h (c : (Fin e → ℕ) →₀ B)
    (hc : graphSpecialize d e (expansion a c) = 0) :
    ∃ c' : (Fin e → ℕ) →₀ B, c = hB • c' := by
  choose g hg using fun ν ↦ reducedBase_zero_dvd (c ν) (reduced_coefficients a c hc ν)
  let b : (Fin e → ℕ) → B := fun ν ↦ if ν ∈ c.support then g ν else 0
  have hb : (Function.support b).Finite := c.support.finite_toSet.subset fun ν hν ↦ by
    by_contra hh
    exact hν (ite_eq_right hh)
  refine ⟨Finsupp.ofSupportFinite b hb, Finsupp.ext fun ν ↦ ?_⟩
  rw [Finsupp.smul_apply, congrFun Finsupp.ofSupportFinite_coe ν, smul_eq_mul]
  by_cases hν : ν ∈ c.support
  · rw [show b ν = g ν from ite_eq_left hν, ← hg]
  · rw [show b ν = 0 from ite_eq_right hν, mul_zero, Finsupp.notMem_support_iff.mp hν]

private theorem reducedBase_h : reducedBase d hB = 0 := by
  simp only [reducedBase, map_C, reducedScalar_h, map_zero]

/-- Cancel the parameter after each division, then use separation in the coefficient ring. -/
private theorem expansion_zero (c : (Fin e → ℕ) →₀ B) (hc : expansion a c = 0) : c = 0 := by
  have hp (n : ℕ) : ∃ b : (Fin e → ℕ) →₀ B, c = hB ^ n • b ∧ expansion a b = 0 := by
    induction n with
    | zero => exact ⟨c, by rw [pow_zero, one_smul], hc⟩
    | succ n ih =>
      obtain ⟨b, hcb, hb⟩ := ih
      obtain ⟨b', hb'⟩ := expansion_div_h a b (by rw [hb, map_zero])
      have hz := hb
      rw [hb', expansion_smul] at hz
      have hh : left d e hB = hA := rename_C _ _
      rw [hh, ← mul_zero (ι hA)] at hz
      exact ⟨b', by rw [hcb, hb', smul_smul, pow_succ], h_localization_regular a hz⟩
  have hne : (Ideal.span {hB} : Ideal B) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (RingHom.ker_ne_top (reducedBase d)) (Ideal.span_le.mpr ?_)
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr reducedBase_h)
  apply Finsupp.ext
  intro ν
  have hm : c ν ∈ ⨅ n : ℕ, (Ideal.span {hB} : Ideal B) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    obtain ⟨b, hcb, _⟩ := hp n
    rw [hcb, Finsupp.smul_apply, smul_eq_mul, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hne] at hm
  exact (show c ν = 0 from hm).trans Finsupp.zero_apply.symm

end

/-- Paper: Complete Lemma A.3.1.6, p. 467. Finite B-linear expansions are unique. -/
theorem expansion_injective : Function.Injective (expansion a) := by
  intro c b hcb
  apply sub_eq_zero.mp
  apply expansion_zero a
  rw [← expansionAdd_apply, map_sub, expansionAdd_apply, expansionAdd_apply, hcb, sub_self]

section

open TauCeti PreLambdaStructure

private theorem lambda_line_mul {T : Type*} [CommRing T] [IsAddTorsionFree T]
    (Λ : PreLambdaStructure T) (hΛ : Λ.IsSpecial) {q : T} (hq : Λ.IsLine q)
    (z : T) (n : ℕ) : Λ.lambda n (q * z) = q ^ n * Λ.lambda n z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp only [hn, Λ.lambda_zero, pow_zero, one_mul]
    have had (k : ℕ) (hk : k ≠ 0) : Λ.adams k (q * z) = q ^ k * Λ.adams k z := by
      rw [hΛ.adams_mul, hq.adams_eq_pow hk]
    have hs :
        (∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i (q * z) * Λ.adams (n - i) (q * z)) =
        q ^ n * ∑ i ∈ Finset.Ico 1 n, (-1) ^ (i + 1) * Λ.lambda i z * Λ.adams (n - i) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hil := (Finset.mem_Ico.mp hi).2
      rw [ih i hil, had _ (by omega),
        show q ^ n = q ^ i * q ^ (n - i) by rw [← pow_add, Nat.add_sub_of_le hil.le]]
      ac_rfl
    have he := congrArg (q ^ n * ·) (Λ.adams_eq_sum n z)
    rw [← had n hn, mul_add, ← hs, Λ.adams_eq_sum n (q * z)] at he
    have hc := add_left_cancel he
    apply eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
    have hs' : IsUnit ((-1 : T) ^ (n + 1)) := (isUnit_one.neg).pow _
    apply hs'.mul_left_cancel
    convert hc using 1 <;> simp only [nsmul_eq_mul] <;> ac_rfl

private theorem lambda_line_add {T : Type*} [CommRing T] (Λ : PreLambdaStructure T)
    {y : T} (hy : Λ.IsLine y) (z : T) (n : ℕ) :
    Λ.lambda (n + 1) (y + z) = Λ.lambda (n + 1) z + y * Λ.lambda n z := by
  have he := congrArg (PowerSeries.coeff (n + 1)) (Λ.totalSeries_add y z)
  simpa only [hy.totalSeries_eq, add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, Λ.coeff_totalSeries] using he

private theorem lambda_add_Icc {T : Type*} [CommRing T] (Λ : PreLambdaStructure T)
    (x z : T) (n : ℕ) :
    Λ.lambda n (x + z) =
      Λ.lambda n z + ∑ r ∈ Finset.Icc 1 n, Λ.lambda r x * Λ.lambda (n - r) z := by
  have hi : insert 0 (Finset.Icc 1 n) = Finset.range (n + 1) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  have h0 : 0 ∉ Finset.Icc 1 n := fun hr ↦ Nat.not_succ_le_zero _ (Finset.mem_Icc.mp hr).1
  rw [Λ.lambda_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← hi, Finset.sum_insert h0]
  simp only [Λ.lambda_zero, Nat.sub_zero, one_mul]

/-- Compare the exterior coefficients of the two expressions for the translated argument. -/
private theorem corrected_mul_line {T : Type*} [CommRing T] [IsAddTorsionFree T]
    (Λ : PreLambdaStructure T) (hΛ : Λ.IsSpecial) {q x y z t v : T}
    (hq : Λ.IsLine q) (hy : Λ.IsLine y) (hxy : x + q * z = y + z) (n : ℕ)
    (hv : q ^ (n + 1) - 1 = v * t) :
    y * (t ^ n * Λ.lambda n z) =
      v * (t ^ (n + 1) * Λ.lambda (n + 1) z) +
      ∑ r ∈ Finset.Icc 1 (n + 1),
        (t ^ (r - 1) * q ^ (n + 1 - r) * Λ.lambda r x) *
          (t ^ (n + 1 - r) * Λ.lambda (n + 1 - r) z) := by
  have he := congrArg (Λ.lambda (n + 1)) hxy
  simp only [lambda_line_add Λ hy, lambda_add_Icc Λ x, lambda_line_mul Λ hΛ hq] at he
  have hrec : y * Λ.lambda n z = (q ^ (n + 1) - 1) * Λ.lambda (n + 1) z +
      ∑ r ∈ Finset.Icc 1 (n + 1), Λ.lambda r x * (q ^ (n + 1 - r) * Λ.lambda (n + 1 - r) z) := by
    linear_combination -he
  rw [mul_left_comm, hrec, hv, mul_add, Finset.mul_sum]
  congr 1
  · rw [pow_succ]; ac_rfl
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
    rw [show t ^ n = t ^ (r - 1) * t ^ (n + 1 - r) by rw [← pow_add]; congr 1; omega]
    ac_rfl

private theorem scalar_qInt_parameter (n : ℕ) : qInt n * h = Polynomial.X ^ n - 1 := by
  rw [h, Masullo.ADII.qInt_eq_sum, ← QCrys.qInteger_eq_sum, QCrys.qInteger_mul_sub_one]

end

/-- Paper: Complete Lemma A.3.1.6, p. 467. Multiplication by Y on a single corrected power, (A.3.1.3). -/
theorem mul_symbol (i : Fin e) (n : ℕ) :
    ι (MvPolynomial.X (Fin.natAdd d i)) * symbol a i n =
      ι (MvPolynomial.C (qInt (n+1))) * symbol a i (n+1) +
      ∑ r ∈ Finset.Icc 1 (n+1),
        ι (MvPolynomial.C (h ^ (r-1) * Polynomial.X ^ (n+1-r)) *
          (presentation a).lambda.lambda r (left d e (a i))) * symbol a i (n+1-r) := by
  let U := presentation a
  let L' := Localization (powerDenoms A)
  let j := algebraMap A L'
  let f := j.comp (algebraMap S A)
  let t := f h
  let v := IsLocalization.mk' L' 1 ⟨algebraMap S A h, h_mem_powerDenoms A⟩
  let z := j (equation a i) * v
  let Λ := U.powerLambda
  have ht : t * v = 1 := by
    rw [show t = j (algebraMap S A h) from rfl]
    simpa only [map_one] using
      IsLocalization.mk'_spec' L' (1 : A) ⟨algebraMap S A h, h_mem_powerDenoms A⟩
  have hz : t * z = j (MvPolynomial.X (Fin.natAdd d i)) - j (left d e (a i)) := by
    rw [show z = j (equation a i) * v from rfl, mul_left_comm, ht, mul_one, equation, map_sub]
  have hq : f Polynomial.X - 1 = t := by rw [show t = f h from rfl, h, map_sub, map_one]
  have hxy : j (left d e (a i)) + f Polynomial.X * z = j (MvPolynomial.X (Fin.natAdd d i)) + z := by
    linear_combination hz + z * hq
  have hline {x : A} (hx : U.lambda.IsLine x) : Λ.IsLine (j x) :=
    (TauCeti.PreLambdaStructure.isLine_iff Λ).mpr fun k hk ↦
      (U.powerLambda_spec.2 k x).trans (by rw [hx.lambda_eq_zero hk, map_zero])
  have hqInt : f Polynomial.X ^ (n + 1) - 1 = f (qInt (n + 1)) * t := by
    simpa only [map_pow, map_sub, map_one, map_mul] using
      congrArg f (scalar_qInt_parameter (n + 1)).symm
  let : Module.Flat S L' := Module.Flat.trans S A L'
  let : IsAddTorsionFree L' := ⟨fun {k} hk {x y} _ hxy ↦
    Module.Flat.isSMulRegular_of_isRegular (M := L')
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hk) : IsRegular (k : S))
      (by simpa only [Nat.cast_smul_eq_nsmul] using hxy)⟩
  have he := corrected_mul_line Λ U.powerLambda_spec.1 (hline U.isLine_q)
    (hline ((presentation_spec a).2.2 _)) hxy n hqInt
  apply U.localization_injective
  simp only [symbol, map_add, map_mul, map_sum, Presentation.power_spec, Presentation.powerInL',
    toPowerLocalization_numerator, ← MvPolynomial.algebraMap_eq, map_pow]
  have hlam (r : ℕ) : Λ.lambda r (j (left d e (a i))) =
      j (U.lambda.lambda r (left d e (a i))) := U.powerLambda_spec.2 r _
  simp only [hlam, t, f, RingHom.comp_apply] at he
  exact he

/-- Paper: Complete Proposition A.3.1.7, p. 467. The graph span as a submodule of the scalar localization. -/
@[expose] def span : Submodule A L := Submodule.span A (Set.range (mixed a))

section

open TauCeti

private theorem lambda_left_mem (b : B) (n : ℕ) :
    (presentation a).lambda.lambda n (left d e b) ∈ (left d e).toRingHom.range := by
  let V := (left d e).toRingHom.range
  have hadd {x y : A} (hx : ∀ n, (presentation a).lambda.lambda n x ∈ V) (hy : ∀ n, (presentation a).lambda.lambda n y ∈ V)
      (n : ℕ) : (presentation a).lambda.lambda n (x + y) ∈ V := by
    rw [(presentation a).lambda.lambda_add]
    exact V.sum_mem (fun p _ ↦ V.mul_mem (hx p.1) (hy p.2))
  have hmul {x y : A} (hx : ∀ n, (presentation a).lambda.lambda n x ∈ V) (hy : y ∈ V)
      (hline : (presentation a).lambda.IsLine y) (n : ℕ) : (presentation a).lambda.lambda n (x * y) ∈ V := by
    rw [mul_comm, lambda_line_mul (presentation a).lambda (presentation a).special hline]
    exact V.mul_mem (V.pow_mem hy _) (hx n)
  suffices hb : ∀ n, (presentation a).lambda.lambda n (left d e b) ∈ V from hb n
  induction b using MvPolynomial.induction_on with
  | «C» r =>
    have hC (r : S) : left d e (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.rename_C _ _
    simp only [hC]
    induction r using Polynomial.induction_on with
    | «C» z =>
      intro k
      rw [← Polynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℤ S A, eq_intCast,
        PreLambdaStructure.lambda_intCast_of_isLine_one (presentation a).special.isLine_one]
      exact intCast_mem V _
    | add p q hp hq =>
      simp only [map_add]
      exact hadd hp hq
    | monomial m z ih =>
      intro k
      rw [pow_succ, ← mul_assoc, map_mul]
      exact hmul ih ⟨MvPolynomial.C Polynomial.X, hC _⟩ (presentation a).isLine_q k
  | add x y hx hy =>
    simp only [map_add]
    exact hadd hx hy
  | mul_X x i hx =>
    simp only [map_mul, left, MvPolynomial.rename_X] at hx ⊢
    intro k
    exact hmul hx ⟨MvPolynomial.X i, MvPolynomial.rename_X _ _⟩
      ((presentation_spec a).2.2 _) k

private def expansionRange : AddSubgroup L := (expansionAdd a).range

private theorem mem_expansionRange (z : L) :
    z ∈ expansionRange a ↔ ∃ c, expansion a c = z := Iff.rfl

private theorem expansion_single (ν : Fin e → ℕ) (b : B) :
    expansion a (Finsupp.single ν b) = ι (left d e b) * mixed a ν := by
  rw [expansion, Finsupp.sum_single_index (by rw [map_zero, map_zero, zero_mul])]

private theorem single_mul_mixed_mem (b : B) (ν : Fin e → ℕ) :
    ι (left d e b) * mixed a ν ∈ expansionRange a :=
  (mem_expansionRange a _).mpr ⟨Finsupp.single ν b, expansion_single a ν b⟩

private theorem expansionRange_left (b : B) {z : L} (hz : z ∈ expansionRange a) :
    ι (left d e b) * z ∈ expansionRange a := by
  obtain ⟨c, rfl⟩ := (mem_expansionRange a _).mp hz
  exact (mem_expansionRange a _).mpr ⟨b • c, expansion_smul a b c⟩

private theorem right_mul_mixed_mem (i : Fin e) (ν : Fin e → ℕ) :
    ι (MvPolynomial.X (Fin.natAdd d i)) * mixed a ν ∈ expansionRange a := by
  let p := ∏ j ∈ Finset.univ.erase i, symbol a j (ν j)
  have hν : mixed a ν = symbol a i (ν i) * p :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hp (k : ℕ) : symbol a i k * p = mixed a (Function.update ν i k) := by
    rw [mixed, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hν, ← mul_assoc, mul_symbol, add_mul, Finset.sum_mul, mul_assoc, hp]
  refine (expansionRange a).add_mem ?_ ((expansionRange a).sum_mem fun r _ ↦ ?_)
  · simpa only [left, MvPolynomial.rename_C] using
      single_mul_mixed_mem a (MvPolynomial.C (qInt (ν i + 1))) (Function.update ν i (ν i + 1))
  · obtain ⟨b, hb⟩ := (RingHom.mem_range).mp (lambda_left_mem a (a i) r)
    have hb' : left d e b = (presentation a).lambda.lambda r (left d e (a i)) := hb
    rw [mul_assoc, hp, ← hb']
    have hc : left d e (MvPolynomial.C (h ^ (r - 1) * Polynomial.X ^ (ν i + 1 - r))) =
        MvPolynomial.C _ := MvPolynomial.rename_C _ _
    rw [← hc, ← map_mul (left d e)]
    exact single_mul_mixed_mem a _ _

private theorem expansionRange_right (i : Fin e) {z : L} (hz : z ∈ expansionRange a) :
    ι (MvPolynomial.X (Fin.natAdd d i)) * z ∈ expansionRange a := by
  obtain ⟨c, rfl⟩ := (mem_expansionRange a _).mp hz
  rw [expansion, Finsupp.sum, Finset.mul_sum]
  refine (expansionRange a).sum_mem (fun ν _ ↦ ?_)
  rw [mul_left_comm]
  exact expansionRange_left a _ (right_mul_mixed_mem a i ν)

private theorem expansionRange_ambient (p : A) {z : L} (hz : z ∈ expansionRange a) :
    ι p * z ∈ expansionRange a := by
  induction p using MvPolynomial.induction_on generalizing z with
  | «C» r =>
    rw [← MvPolynomial.rename_C (Fin.castAdd e)]
    exact expansionRange_left a _ hz
  | add p q hp hq =>
    rw [map_add, add_mul]
    exact (expansionRange a).add_mem (hp hz) (hq hz)
  | mul_X p i hp =>
    rw [map_mul, mul_assoc]
    apply hp
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [← MvPolynomial.rename_X (Fin.castAdd e)]
      exact expansionRange_left a _ hz
    · exact expansionRange_right a j hz

private def expansionSubmodule : Submodule A L where
  carrier := expansionRange a
  zero_mem' := (expansionRange a).zero_mem
  add_mem' := (expansionRange a).add_mem
  smul_mem' := fun p z hz ↦ by
    rw [Algebra.smul_def]
    exact expansionRange_ambient a p hz

private theorem expansionSubmodule_eq : expansionSubmodule a = span a := by
  apply le_antisymm
  · intro z hz
    obtain ⟨c, rfl⟩ := (mem_expansionRange a z).mp hz
    rw [expansion, Finsupp.sum]
    refine (span a).sum_mem fun ν _ ↦ ?_
    rw [← Algebra.smul_def]
    exact (span a).smul_mem (left d e (c ν)) (Submodule.subset_span ⟨ν, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨ν, rfl⟩
    show mixed a ν ∈ expansionRange a
    simpa only [map_one, one_mul] using single_mul_mixed_mem a 1 ν

end

/-- Paper: Complete Proposition A.3.1.7, p. 467. This A-module consists exactly of the finite B-expansions. -/
theorem mem_span_iff (z : L) : z ∈ span a ↔ ∃ c, expansion a c = z := by
  rw [← expansionSubmodule_eq]
  exact mem_expansionRange a z

/-- Paper: Complete Proposition A.3.1.7, p. 467. Every ambient polynomial belongs to the graph module. -/
theorem polynomial_mem (p : A) : ι p ∈ span a := by
  have hzero : mixed a (fun _ ↦ 0) = 1 := by
    simp only [mixed, symbol, Presentation.power_zero, Finset.prod_const_one]
  have hmem : (1 : L) ∈ span a := hzero ▸ Submodule.subset_span ⟨fun _ ↦ 0, rfl⟩
  simpa only [Algebra.smul_def, mul_one] using (span a).smul_mem p hmem

/-- Paper: Complete Proposition A.3.1.7, p. 467. The element of the coefficient module attached to a polynomial. -/
@[expose] def polynomial (p : A) : span a := ⟨ι p, polynomial_mem a p⟩

/-- Paper: Complete Proposition A.3.1.7, p. 467. The basis vector as an element of the coefficient module. -/
@[expose] def basisVector (ν : Fin e → ℕ) : span a :=
  ⟨mixed a ν, Submodule.subset_span ⟨ν, rfl⟩⟩

section

private theorem mem_principal_precision {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (t : R) (n : ℕ) (x : M) :
    x ∈ (Ideal.span {t} : Ideal R) ^ n • (⊤ : Submodule R M) ↔ ∃ y : M, x = t ^ n • y := by
  open scoped Pointwise in
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, eq_comm]

local notation "hA" => algebraMap S A h
local notation "J" => Ideal.span {ι hA}
local notation "I" => hIdeal A

private theorem graphSpecialize_eq_zero (z : L) :
    graphSpecialize d e z = 0 ↔ z ∈ (J : Ideal L) := by
  simp only [graphSpecialize, RingHom.comp_apply]
  exact (map_eq_zero_iff _ (exists_fibreEquiv A).choose.injective).trans
    Ideal.Quotient.eq_zero_iff_mem

private theorem graph_saturation_one (x : span a) (hx : graphSpecialize d e x.val = 0) :
    ∃ y : span a, x = hA • y := by
  obtain ⟨c, hc⟩ := (mem_span_iff a x.val).mp x.property
  obtain ⟨b, hb⟩ := expansion_div_h a c (hc ▸ hx)
  let y : span a := ⟨expansion a b, (mem_span_iff a _).mpr ⟨b, rfl⟩⟩
  refine ⟨y, Subtype.ext ?_⟩
  have hleft : left d e (MvPolynomial.C h : B) = hA := MvPolynomial.rename_C _ _
  rw [← hc, hb, expansion_smul, hleft]
  exact (Algebra.smul_def hA (expansion a b)).symm

/-- Saturation at every precision follows by cancellation in the ambient localization. -/
private theorem graph_saturation (n : ℕ) (x : span a) (z : L) (hx : x.val = hA ^ n • z) :
    ∃ y : span a, x = hA ^ n • y := by
  induction n generalizing x with
  | zero => exact ⟨x, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    have hx' : x.val = hA • (hA ^ n • z) := by rw [hx, pow_succ', mul_smul]
    have hx0 : graphSpecialize d e x.val = 0 := by
      apply (graphSpecialize_eq_zero x.val).mpr
      rw [hx', Algebra.smul_def, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    obtain ⟨y, hy⟩ := graph_saturation_one a x hx0
    have he : ι hA * y.val = ι hA * (hA ^ n • z) := by
      rw [← Algebra.smul_def, ← Algebra.smul_def, ← hx']
      exact (congrArg Subtype.val hy).symm
    obtain ⟨w, hw⟩ := ih y (h_localization_regular a he)
    exact ⟨w, by rw [hy, hw, pow_succ', mul_smul]⟩

private theorem graph_precision_injective (n : ℕ) :
    Function.Injective ((span a).subtype.reduceModIdeal (I ^ n)) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [LinearMap.reduceModIdeal_apply, LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq] at hxy
  rw [Submodule.Quotient.eq, hIdeal, mem_principal_precision]
  rw [hIdeal, mem_principal_precision] at hxy
  obtain ⟨z, hz⟩ := hxy
  exact graph_saturation a n (x - y) z hz

end

section

/-- The adic neighborhoods of a completed element are determined by its finite evaluations. -/
private theorem completion_mem_closure {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (hI : I.FG) (N : Submodule R M) (x : AdicCompletion I M) :
    x ∈ @closure _ (I.adicModuleTopology (AdicCompletion I M)) (AdicCompletion.of I M '' (N : Set M)) ↔
      ∀ n, ∃ z : N, AdicCompletion.eval I M n (AdicCompletion.of I M z.val) =
        AdicCompletion.eval I M n x := by
  let H := AdicCompletion I M
  let : TopologicalSpace R := I.adicTopology
  let b := (I.ringFilterBasis.moduleFilterBasis (I.adic_module_basis H)).toAddGroupFilterBasis
  let : TopologicalSpace H := b.topology
  change x ∈ @closure H b.topology _ ↔ _
  rw [mem_closure_iff_nhds_basis (b.nhds_hasBasis x)]
  constructor
  · intro hx n
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, he⟩ := hx _ ⟨n, rfl⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    have hw' : w ∈ I ^ n • (⊤ : Submodule R H) := hw
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI] at hw'
    rw [← he, map_add, LinearMap.mem_ker.mp hw', add_zero]
  · rintro hx _ ⟨n, rfl⟩
    obtain ⟨z, hz⟩ := hx n
    let w := AdicCompletion.of I M z.val
    refine ⟨w, ⟨z.val, z.property, rfl⟩, w - x, ?_, by dsimp only; rw [add_comm, sub_add_cancel]⟩
    change w - x ∈ I ^ n • (⊤ : Submodule R H)
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, hz, sub_self]

private theorem completion_subtype_closure {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (hI : I.FG) (N : Submodule R M)
    (hinj : ∀ n, Function.Injective (N.subtype.reduceModIdeal (I ^ n))) :
    Function.Injective (AdicCompletion.map I N.subtype) ∧
      Set.range (AdicCompletion.map I N.subtype) =
        @closure _ (I.adicModuleTopology (AdicCompletion I M)) (AdicCompletion.of I M '' (N : Set M)) := by
  constructor
  · intro x y hxy
    apply AdicCompletion.ext
    intro n
    apply hinj n
    simpa only [AdicCompletion.map_val_apply] using
      congrArg (fun z : AdicCompletion I M ↦ z.val n) hxy
  · ext x
    rw [completion_mem_closure I hI]
    constructor
    · rintro ⟨y, rfl⟩ n
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
      refine ⟨z, ?_⟩
      rw [AdicCompletion.eval_of, AdicCompletion.eval_apply, AdicCompletion.map_val_apply, ← hz,
        LinearMap.reduceModIdeal_apply]
      rfl
    · intro hx
      have he (n : ℕ) : ∃ w, N.subtype.reduceModIdeal (I ^ n) w = x.val n := by
        obtain ⟨z, hz⟩ := hx n
        refine ⟨Submodule.Quotient.mk z, ?_⟩
        rw [LinearMap.reduceModIdeal_apply]
        rw [AdicCompletion.eval_of, AdicCompletion.eval_apply] at hz
        exact hz
      choose w hw using he
      let y : AdicCompletion I N := ⟨w, by
        intro m n hmn
        apply hinj m
        have ht := LinearMap.congr_fun
          (AdicCompletion.transitionMap_comp_reduceModIdeal I N.subtype hmn) (w n)
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hw,
          AdicCompletion.transitionMap_comp_eval_apply] at ht
        exact ht.symm.trans (hw m).symm⟩
      exact ⟨y, AdicCompletion.ext fun n ↦ (AdicCompletion.map_val_apply _ _ _).trans (hw n)⟩

end

/-- Paper: Complete Proposition A.3.1.7, p. 467. Completion embeds the graph module as the closure of
its image in the completed localization, for the topology defined by h. -/
theorem completion_closure :
    let H := AdicCompletion (hIdeal A) L
    let f := AdicCompletion.map (hIdeal A) (span a).subtype
    let τ := (hIdeal A).adicModuleTopology H
    Function.Injective f ∧ Set.range f =
      @closure H τ (AdicCompletion.of (hIdeal A) L '' (span a : Set L)) := by
  apply completion_subtype_closure
  · rw [hIdeal]
    exact Submodule.fg_span_singleton _
  · exact graph_precision_injective a

section

local notation "I" => hIdeal A
local notation "hA" => algebraMap S A h
local notation "A₀" => A ⧸ I
local notation "F" => A₀ ⊗[ℤ] ℚ
local notation "H" => AdicCompletion I (span a)
local notation "P₁" => I ^ 1 • (⊤ : Submodule A (span a))

private theorem graphSpecialize_smul (b : A) (z : L) :
    graphSpecialize d e (b • z) = Ideal.Quotient.mk I b • graphSpecialize d e z := by
  rw [Algebra.smul_def, map_mul, graphSpecialize_numerator, Algebra.smul_def,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]

private def fibreOnSpan : span a →ₗ[A] F where
  toFun x := graphSpecialize d e x.val
  map_add' x y := map_add _ x.val y.val
  map_smul' b x := by
    rw [RingHom.id_apply, Submodule.coe_smul, graphSpecialize_smul, ← Ideal.Quotient.algebraMap_eq,
      IsScalarTower.algebraMap_smul]

private theorem fibreOnSpan_ker : (fibreOnSpan a).ker = P₁ := by
  ext x
  change graphSpecialize d e x.val = 0 ↔
    x ∈ (Ideal.span {hA} : Ideal A) ^ 1 • (⊤ : Submodule A (span a))
  rw [mem_principal_precision, pow_one]
  constructor
  · exact graph_saturation_one a x
  · rintro ⟨y, rfl⟩
    apply (graphSpecialize_eq_zero _).mpr
    rw [Submodule.coe_smul, Algebra.smul_def, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _

private def fibreAtOne : H →ₗ[A] F :=
  ((P₁ : Submodule A (span a)).liftQ (fibreOnSpan a) (fibreOnSpan_ker a).ge).comp
    (AdicCompletion.eval I (span a) 1)

private theorem fibreAtOne_of (z : span a) :
    fibreAtOne a (AdicCompletion.of I (span a) z) = graphSpecialize d e z.val := by
  rw [fibreAtOne, LinearMap.comp_apply, AdicCompletion.eval_of]
  exact Submodule.liftQ_apply P₁ (fibreOnSpan a) z

private theorem fibreAtOne_ker (x : H) :
    fibreAtOne a x = 0 ↔ ∃ y, x = hA • y := by
  let ev := AdicCompletion.eval I (span a) 1
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (ev x)
  have he : fibreAtOne a x = 0 ↔ ev x = 0 := by
    rw [fibreAtOne, LinearMap.comp_apply]
    rw [show AdicCompletion.eval I (span a) 1 x = Submodule.Quotient.mk z from hz.symm,
      Submodule.liftQ_apply, ← LinearMap.mem_ker, fibreOnSpan_ker, Submodule.Quotient.mk_eq_zero]
  have hI : (hIdeal A).FG := Submodule.fg_span_singleton _
  rw [he, ← LinearMap.mem_ker]
  change x ∈ (AdicCompletion.eval I (span a) 1).ker ↔ _
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hI]
  change x ∈ (Ideal.span {hA} : Ideal A) ^ 1 • (⊤ : Submodule A H) ↔ _
  rw [mem_principal_precision, pow_one]

private def dividedMixed (ν : Fin e → ℕ) : F :=
  ∏ i, rationalGamma (ν i) (Ideal.Quotient.mk I (equation a i) ⊗ₜ[ℤ] (1 : ℚ))

private theorem graphSpecialize_mixed (ν : Fin e → ℕ) :
    graphSpecialize d e (mixed a ν) = dividedMixed a ν := by
  simp only [mixed, map_prod, graphSpecialize_symbol, dividedMixed]

private theorem fibreAtOne_basis (ν : Fin e → ℕ) :
    fibreAtOne a (AdicCompletion.of I (span a) (basisVector a ν)) = dividedMixed a ν :=
  (fibreAtOne_of a (basisVector a ν)).trans (graphSpecialize_mixed a ν)

private def fibreRange : Submodule A₀ F where
  carrier := Set.range (fibreAtOne a)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  smul_mem' := by
    rintro b _ ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨r • x, by rw [map_smul, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]⟩

private theorem graphSpecialize_mem_dividedSpan (z : L) (hz : z ∈ span a) :
    graphSpecialize d e z ∈ Submodule.span A₀ (Set.range (dividedMixed a)) := by
  refine Submodule.span_induction (p := fun x _ ↦
    graphSpecialize d e x ∈ Submodule.span A₀ (Set.range (dividedMixed a))) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨ν, rfl⟩
    rw [graphSpecialize_mixed]
    exact Submodule.subset_span ⟨ν, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [graphSpecialize_smul]
    exact Submodule.smul_mem _ _ hx

private theorem fibreRange_eq : fibreRange a = Submodule.span A₀ (Set.range (dividedMixed a)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I (span a) 1 x)
    have he : fibreAtOne a x = graphSpecialize d e y.val := by
      rw [fibreAtOne, LinearMap.comp_apply, ← hy]
      exact Submodule.liftQ_apply P₁ (fibreOnSpan a) y
    rw [he]
    exact graphSpecialize_mem_dividedSpan a y.val y.property
  · rintro _ ⟨ν, rfl⟩
    exact ⟨_, fibreAtOne_basis a ν⟩

end

/-- Paper: Complete Proposition A.3.1.7, p. 467. Specialization of the completed graph module maps
onto the integral span of divided monomials in the rational fibre, with kernel exactly hM.
On basis vectors it sends each factor to the corresponding ordinary divided power. -/
theorem special_fibre :
    let H := AdicCompletion (hIdeal A) (span a)
    let A₀ := A ⧸ hIdeal A
    let γ := fun (ν : Fin e → ℕ) ↦ ∏ i, rationalGamma (ν i)
      ((Ideal.Quotient.mk (hIdeal A) (equation a i)) ⊗ₜ[ℤ] (1 : ℚ))
    ∃ ρ : H →+ (A₀ ⊗[ℤ] ℚ),
      (∀ b : A, ∀ x, ρ (b • x) = Ideal.Quotient.mk (hIdeal A) b • ρ x) ∧
      (∀ x, ρ x = 0 ↔ ∃ y, x = algebraMap S A h • y) ∧
      Set.range ρ = (Submodule.span A₀ (Set.range γ) : Set _) ∧
      ∀ ν, ρ (AdicCompletion.of (hIdeal A) _ (basisVector a ν)) = γ ν := by
  refine ⟨(fibreAtOne a).toAddMonoidHom, ?_, fibreAtOne_ker a, ?_, fibreAtOne_basis a⟩
  · intro b x
    change fibreAtOne a (b • x) = _
    rw [map_smul, ← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul]
    rfl
  · exact congrArg SetLike.coe (fibreRange_eq a)

/-- Paper: Complete Example A.3.1.4, p. 466. Translation gives inverse polynomials, a regular nonzero
equation, and nonconstant, nonzero elements in both the graph module and its special fibre. -/
theorem translation_witness :
    let a : Fin 1 → P[1] := fun _ ↦ MvPolynomial.X 0 + 1
    let p := MvPolynomial.X (0 : Fin 1)
    let z := basisVector a (fun _ ↦ 1)
    let c := AdicCompletion.of (hIdeal P[1+1]) _ z
    IsChange a ∧ substitution a (p - 1) = p ∧
      equation a 0 = right 1 1 p - left 1 1 (p+1) ∧
      (presentation a).RegularEquations ∧ augment a (equation a 0) = 0 ∧
      expansion a (Finsupp.single (fun _ ↦ 1) 1) = z.val ∧
      z.val = symbol a 0 1 ∧ polynomial a (equation a 0) = z ∧
      mixed a (fun _ ↦ 0) ≠ z.val ∧ c ≠ 0 ∧
      ¬ ∃ y, c = (algebraMap S P[1+1] h) • y := by
  intro a p z c
  have hp : substitution a p = p + 1 := MvPolynomial.aeval_X a 0
  have hs : substitution a (p - 1) = p := by
    rw [map_sub, map_one, hp, add_sub_cancel_right]
  have hchange : IsChange a := by
    refine (isChange_iff a).mpr ⟨rfl, fun _ ↦ p - 1, ?_, ?_⟩
    · intro j
      rw [Fin.eq_zero j]
      exact hs
    · intro i
      rw [Fin.eq_zero i, show a 0 = p + 1 from rfl, map_add, map_one]
      have he : substitution (fun _ : Fin 1 ↦ p - 1) p = p - 1 :=
        MvPolynomial.aeval_X _ 0
      rw [he, sub_add_cancel]
  have hreg : (presentation a).RegularEquations := by
    rw [Presentation.RegularEquations, (presentation_spec a).2.1]
    exact regular_equations a
  have heq : equation a 0 = right 1 1 p - left 1 1 (p + 1) := by
    simp only [equation, right, p, MvPolynomial.rename_X]
    rfl
  have hz : z.val = symbol a 0 1 := by
    simp only [z, basisVector, mixed, Fin.prod_univ_one]
  have hpol : polynomial a (equation a 0) = z := by
    apply Subtype.ext
    rw [hz, symbol, Presentation.power_one]
    rfl
  have hsingle (ν : Fin 1 → ℕ) : expansion a (Finsupp.single ν 1) = mixed a ν := by
    rw [expansion_single, map_one, map_one, one_mul]
  have hdiff : mixed a (fun _ ↦ 0) ≠ z.val := by
    intro he
    have he' := expansion_injective a ((hsingle _).trans (he.trans (hsingle _).symm))
    exact Nat.zero_ne_one (congrFun ((Finsupp.single_left_inj one_ne_zero).mp he') 0)
  have hρ : fibreAtOne a c ≠ 0 := by
    intro he
    have he' := congrArg (fibreGraph a) he
    have hc : fibreAtOne a c = graphSpecialize 1 1 z.val := fibreAtOne_of a z
    rw [hc, hz, fibreGraph_symbol, pow_one, Nat.factorial_one, Nat.cast_one, inv_one,
      map_one, map_one, mul_one, map_zero] at he'
    exact MvPolynomial.X_ne_zero 0 he'
  exact ⟨hchange, hs, heq, hreg, augment_equation a 0, hsingle _, hz, hpol, hdiff,
    fun hc ↦ hρ (hc ▸ map_zero _), fun hc ↦ hρ ((fibreAtOne_ker a c).mpr hc)⟩

end Masullo.ADI.Graph
