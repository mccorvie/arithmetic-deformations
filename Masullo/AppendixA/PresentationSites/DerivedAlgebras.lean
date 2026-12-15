module

public import Masullo.AppendixA.AffineDiagram.IntegralRecovery
public import Masullo.AppendixA.Derived.CompletionModel
import Masullo.AppendixA.PresentationSites.DerivedAlgebras_Imports

/-! Complete, Appendix A.

ADI v1, §5.1, pp. 55–57 (TeX lines 3681–3895): the enhancement of affine functoriality.

Definition 5.1.1 (`def:i46-derived-categories`), Example 5.1.2 (two choices of equations of the
same graph), Definition 5.1.2 (`def:i46-derived-input`), Proposition 5.1.3
(`prop:enhanced-derived-input`), and the subsubsection on descent on two affine opens. Definition
5.2.1 (presentations with chosen equations and their structure modules) begins `Sec5b`.

Example 5.1.1 (three successive restrictions) is the motivation for the coherent unit; it is
recorded by `Masullo.ADI.AffineDiagram.Coherent` (`Sec4m2`), whose docstring cites it.

Deviation (whole file): Mathlib has quasi-categories (`AlgebraicTopology.Quasicategory`) but no
localization of a nerve at the quasi-isomorphisms, no Eilenberg–Mac Lane spectra and no
`∞`-category `CAlg_{HS}` of commutative algebra spectra. The derived `∞`-category `D_∞(A)` is
recorded through its strict model `Ch(A)` and the localization `Ch(A)[qis⁻¹]`, whose homotopy
category is `D(A)`. Proposition 5.1.3 itself is therefore not stated: we record its ordinary
(homotopy-category) analogue `ordinaryFullyFaithfulExtension`, which is *not* the spectral theorem,
and the simplicial indexing step `simplicialWeights` (weighted colimits over `𝒞 × Δ` for every
simplicial weight), which keeps all simplices of the mapping spaces. -/

public section
noncomputable section
namespace Masullo.ADI.Globalization

open CategoryTheory Limits
open Masullo.ADII (h qInt d)
open Masullo.ADI.AffineDiagram
open scoped TensorProduct Pointwise
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### Definition 5.1.1: the derived category and its homotopy category -/

section Sec5aDerivedHelpers

private theorem sec5a_isLocalization (A : Type) [CommRing A] :
    (DerivedCategory.Q : CochainComplex (ModuleCat.{0} A) ℤ ⥤ _).IsLocalization (qis A) :=
  inferInstanceAs ((DerivedCategory.Q : CochainComplex (ModuleCat.{0} A) ℤ ⥤ _).IsLocalization
    (HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ)))

private theorem sec5a_isZero_of_equivalence {C D : Type*} [Category* C] [Category* D] (e : C ≌ D)
    {Z : C} (hz : IsZero Z) : IsZero (e.functor.obj Z) where
  unique_to Y :=
    haveI : Unique (Z ⟶ e.inverse.obj Y) := (hz.unique_to _).some
    ⟨(e.toAdjunction.homEquiv Z Y).unique⟩
  unique_from Y :=
    haveI : Unique (e.symm.functor.obj Y ⟶ Z) := (hz.unique_from _).some
    ⟨(e.symm.toAdjunction.homEquiv Y Z).symm.unique⟩

private theorem sec5a_nontrivial_Sh : Nontrivial Sh :=
  haveI : Nontrivial (Sm 1) := Sm_witness.1
  (shToSm 1).domain_nontrivial

private theorem sec5a_not_isZero_Q_single :
    ¬ IsZero ((DerivedCategory.Q : CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ _).obj
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of Sh Sh))) := by
  intro hz
  have h1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).obj
      ((DerivedCategory.Q : CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ _).obj
        ((HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of Sh Sh)))) :=
    (DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).map_isZero hz
  have h2 : IsZero (ModuleCat.of Sh Sh) :=
    h1.of_iso (((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _) ≪≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of Sh Sh))).symm
  have := sec5a_nontrivial_Sh
  exact not_subsingleton Sh (ModuleCat.subsingleton_of_isZero h2)

end Sec5aDerivedHelpers

section DerivedCategories

/-- Paper: Complete Definition A.5.1.1, p. 528, `eq:i46-derived-categories`. The strict model of the derived
`∞`-category: the category of `ℤ`-indexed cochain complexes of `A`-modules localized at the
quasi-isomorphisms, `Ch(A)[qis⁻¹]`.

Deviation: the printed `D_∞(A) = N Ch(A)[qis⁻¹]` is an `∞`-categorical localization of the nerve;
we record its homotopy category, the ordinary localization. -/
def DInftyHo (A : Type) [CommRing A] : Type 1 := (qis A).Localization

/-- Paper: Complete Definition A.5.1.1, p. 528. The category structure on `Ch(A)[qis⁻¹]`. -/
instance instCategoryDInftyHoSec5a (A : Type) [CommRing A] : Category (DInftyHo A) :=
  inferInstanceAs (Category (qis A).Localization)

/-- Paper: Complete Definition A.5.1.1, p. 528. The localization functor `Ch(A) → Ch(A)[qis⁻¹]`. -/
def toDInftyHo (A : Type) [CommRing A] :
    CochainComplex (ModuleCat.{0} A) ℤ ⥤ DInftyHo A :=
  (qis A).Q

/-- Paper: Complete Definition A.5.1.1, p. 528, `eq:i46-derived-categories`: `D(A) = h D_∞(A)`. The derived category
`D(A)` used throughout §§3–4 (for `A = Ŝ` the derived category of §4.2) is the localization of
`Ch(A)` at the quasi-isomorphisms: the functor `Q : Ch(A) → D(A)` is a localization functor for
`qis`, and hence `D(A)` is equivalent to `Ch(A)[qis⁻¹]` compatibly with the two localization
functors. -/
theorem derivedCategories (A : Type) [CommRing A] :
    (DerivedCategory.Q : CochainComplex (ModuleCat.{0} A) ℤ ⥤ _).IsLocalization (qis A) ∧
      ∃ e : DInftyHo A ≌ DerivedCategory (ModuleCat.{0} A),
        Nonempty (toDInftyHo A ⋙ e.functor ≅ DerivedCategory.Q) := by
  have := sec5a_isLocalization A
  have : (toDInftyHo A).IsLocalization (qis A) :=
    inferInstanceAs ((qis A).Q.IsLocalization (qis A))
  exact ⟨inferInstance, Localization.uniq (toDInftyHo A) DerivedCategory.Q (qis A),
    ⟨Localization.compUniqFunctor (toDInftyHo A) DerivedCategory.Q (qis A)⟩⟩

/-- Paper: Complete Definition A.5.1.1, p. 528. Non-vacuity: for `A = Ŝ` the localization `D(Ŝ)` has a
nonzero object (the image of `Ŝ` in degree zero). -/
theorem derivedCategories_witness :
    ∃ X : CochainComplex (ModuleCat.{0} Sh) ℤ, ¬ IsZero ((toDInftyHo Sh).obj X) := by
  obtain ⟨_, e, ⟨φ⟩⟩ := derivedCategories Sh
  exact ⟨(HomologicalComplex.single (ModuleCat.{0} Sh) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of Sh Sh), fun hz ↦ sec5a_not_isZero_Q_single
      ((sec5a_isZero_of_equivalence e hz).of_iso (φ.app _).symm)⟩

end DerivedCategories

/-! ### Example 5.1.2: two choices of equations of the same graph -/

section TwoChoices

/-- Paper: Complete Example A.5.1.3, p. 528, `eq:enhanced-two-markings`. The hypotheses of the example: a toric
presentation of `S` by `P = S[X,Y]` (here `P[2]`, with `X = X₀`, `Y = X₁`) augmented by
`X, Y ↦ 2`, whose ordered list of equations is the given list `l`. -/
@[expose] def IsTwoPointPresentation (U : Presentation P[2] S) (l : List P[2]) : Prop :=
  (∀ j, U.lambda.IsLine (MvPolynomial.X j)) ∧
    U.ε = MvPolynomial.aeval (fun _ ↦ (2 : S)) ∧
    U.RegularEquations ∧ List.ofFn U.equation = l

/-- Paper: Complete Example A.5.1.3, p. 528, `eq:enhanced-two-markings`–`eq:enhanced-obstruction`. For the two regular lists
`a = (X − 2, Y − 2)` and `b = (X − 2, Y − X)` generating the kernel of `S[X,Y] → S`,
`X, Y ↦ 2`, the identity of `P` induces no semilinear (that is, `P`-linear) map from the completed
coefficient module for `a` to that for `b` extending the identity on polynomial coefficients
(sending the class of `1` to the class of `1`). The printed proof composes with the substitution
`X, Y ↦ T` and extracts the coefficient of `s₀` modulo `h³`, reaching `(2 + h) p₀(z) = h²`. -/
theorem twoChoices (Ua Ub : Presentation P[2] S)
    (ha : IsTwoPointPresentation Ua
      [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.C 2])
    (hb : IsTwoPointPresentation Ub
      [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.X 0]) :
    ¬ ∃ φ : Ua.completedModule →ₗ[P[2]] Ub.completedModule,
      φ (Ua.toCompleted (Ua.generator fun _ ↦ 0)) = Ub.toCompleted (Ub.generator fun _ ↦ 0) := by
  sorry

section Sec5aTwoChoicesHelpers

/-- For a presentation of `S` itself, evaluation at `q = 1` separates the unit symbol from the
first two-precision neighbourhood (the argument of `Sec3d`, Example 3.3.1). -/
private theorem sec5a_tc_unit_not_mem_level {A : Type*} [CommRing A] [Algebra S A]
    (U : Presentation A S) : U.generator (fun _ ↦ 0) ∉ U.level 1 1 := by
  let ev0 : A →+* ℤ := (Polynomial.evalRingHom (1 : ℤ)).comp U.ε.toRingHom
  have hev_h : ev0 (algebraMap S A h) = 0 := by
    change (Polynomial.evalRingHom (1 : ℤ)) (U.ε (algebraMap S A h)) = 0
    rw [AlgHom.commutes]
    change h.eval 1 = 0
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  have hev_eq (i : Fin U.arity) : ev0 (U.equation i) = 0 := by
    have hf : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    exact (congrArg (Polynomial.evalRingHom (1 : ℤ)) (RingHom.mem_ker.mp hf)).trans (map_zero _)
  let ev := (Int.castRingHom ℚ).comp ev0
  have hker : hIdeal A ≤ RingHom.ker ev := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [ev, RingHom.comp_apply, hev_h, map_zero]
  let hg : ∀ b ∈ hIdeal A, ev b = 0 := fun b hb ↦ RingHom.mem_ker.mp (hker hb)
  let g := Ideal.Quotient.lift (hIdeal A) ev hg
  have hg_mk (b : A) : g (Ideal.Quotient.mk (hIdeal A) b) = (ev0 b : ℚ) :=
    Ideal.Quotient.lift_mk (hIdeal A) ev hg
  let e := Algebra.TensorProduct.lift g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _)
  have heval (a : A ⧸ hIdeal A) (b : ℚ) : e (a ⊗ₜ[ℤ] b) = g a * b :=
    Algebra.TensorProduct.lift_tmul g.toIntAlgHom (AlgHom.id ℤ ℚ) (fun _ _ ↦ mul_comm _ _) a b
  let ρ : Localization (scalarDenoms A) →+* ℚ :=
    e.toRingHom.comp ((specialize A).comp (algebraMap _ _))
  have hρ (b : A) : ρ (algebraMap A _ b) = (ev0 b : ℚ) := by
    change e (specialize A (algebraMap _ _ (algebraMap A _ b))) = _
    rw [specialize_numerator, heval, hg_mk, mul_one]
  have hgen (ν : Fin U.arity → ℕ) (hν : ν ≠ fun _ ↦ 0) : ρ (U.mixed ν) = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra! hz
      exact hν (funext hz)
    rw [Presentation.mixed, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hf : U.equation i ∈ RingHom.ker U.ε.toRingHom :=
      U.generates ▸ Ideal.subset_span (Set.mem_range_self i)
    change e (specialize A (algebraMap _ _ (U.power (ν i) (algebraMap A _ (U.equation i))))) = 0
    rw [U.specialize_power _ hf, rationalGamma, map_mul, map_pow, heval, hg_mk, hev_eq,
      Int.cast_zero, mul_one, zero_pow hi, zero_mul]
  have hρmul (c : A) (x : Localization (scalarDenoms A)) : ρ (c • x) = (ev0 c : ℚ) * ρ x := by
    rw [Algebra.smul_def, map_mul, hρ]
  have htail : ∀ t ∈ U.tail 1, ρ t.val = 0 := by
    intro t ht
    rw [Presentation.tail] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨ν, hν, rfl⟩ := ht
      refine hgen ν ?_
      rintro rfl
      exact Nat.not_succ_le_zero 0
        (by simpa only [Set.mem_ofPred_eq, Finset.sum_const_zero] using hν)
    | zero => exact map_zero ρ
    | add x y _ _ hx hy => rw [Submodule.coe_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Submodule.coe_smul, hρmul, hx, mul_zero]
  intro hmem
  rw [Presentation.level] at hmem
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  obtain ⟨t, ht, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  have h1 := congrArg (fun z : U.mixedSpan ↦ ρ z.val) hxy
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, hρmul, htail t ht, pow_one, hev_h,
    Int.cast_zero, zero_mul, mul_zero, add_zero] at h1
  have h2 : ρ (U.generator (fun _ ↦ 0)).val = 1 := by
    change ρ (U.mixed (fun _ ↦ 0)) = 1
    rw [U.mixed_zero, map_one]
  rw [h2] at h1
  exact zero_ne_one h1

private theorem sec5a_tc_toCompleted_ne_zero {A : Type*} [CommRing A] [Algebra S A]
    (U : Presentation A S) : U.toCompleted (U.generator fun _ ↦ 0) ≠ 0 := by
  intro hre
  have hh := congrArg (fun x : U.completedModule ↦ x.val 0) hre
  exact sec5a_tc_unit_not_mem_level U ((Submodule.Quotient.mk_eq_zero _).mp hh)

open MvPolynomial

private theorem sec5a_tc_sub_mem (p : P[2]) :
    p - C (aeval (fun _ : Fin 2 ↦ (2 : S)) p) ∈
      Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - C 2]) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    rw [map_add, map_add]
    convert this using 1
    ring
  | mul_X p i hp =>
    have hi : (X i - C 2 : P[2]) ∈
        Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - C 2]) := by
      apply Ideal.subset_span
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have := Ideal.add_mem _ (Ideal.mul_mem_right (X i) _ hp)
      (Ideal.mul_mem_left _ (C (aeval (fun _ : Fin 2 ↦ (2 : S)) p)) hi)
    rw [map_mul, aeval_X, C_mul]
    convert this using 1
    ring

private theorem sec5a_tc_ker_a :
    Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - C 2]) =
      RingHom.ker (aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S).toRingHom := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have h2 : (aeval (fun _ : Fin 2 ↦ (2 : S))) (C 2 : P[2]) = 2 := by
      rw [aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    fin_cases i
    · change (aeval (fun _ : Fin 2 ↦ (2 : S))) (X 0 - C 2 : P[2]) = 0
      rw [map_sub, aeval_X, h2, sub_self]
    · change (aeval (fun _ : Fin 2 ↦ (2 : S))) (X 1 - C 2 : P[2]) = 0
      rw [map_sub, aeval_X, h2, sub_self]
  · intro p hp
    have hp' : aeval (fun _ : Fin 2 ↦ (2 : S)) p = 0 := hp
    have := sec5a_tc_sub_mem p
    rwa [hp', map_zero, sub_zero] at this

private theorem sec5a_tc_span_b :
    Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - X 0]) =
      Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - C 2]) := by
  have ha0 : (X 0 - C 2 : P[2]) ∈ Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - C 2]) :=
    Ideal.subset_span ⟨0, rfl⟩
  have ha1 : (X 1 - C 2 : P[2]) ∈ Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - C 2]) :=
    Ideal.subset_span ⟨1, rfl⟩
  have hb0 : (X 0 - C 2 : P[2]) ∈ Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - X 0]) :=
    Ideal.subset_span ⟨0, rfl⟩
  have hb1 : (X 1 - X 0 : P[2]) ∈ Ideal.span (Set.range ![(X 0 - C 2 : P[2]), X 1 - X 0]) :=
    Ideal.subset_span ⟨1, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha0
    · change (X 1 - X 0 : P[2]) ∈ _
      rw [show (X 1 - X 0 : P[2]) = (X 1 - C 2) - (X 0 - C 2) by ring]
      exact Ideal.sub_mem _ ha1 ha0
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hb0
    · change (X 1 - C 2 : P[2]) ∈ _
      rw [show (X 1 - C 2 : P[2]) = (X 1 - X 0) + (X 0 - C 2) by ring]
      exact Ideal.add_mem _ hb1 hb0

private theorem sec5a_tc_ofList (a b : P[2]) :
    Ideal.ofList [a, b] = Ideal.span (Set.range ![a, b]) := by
  rw [Ideal.ofList]
  congr 1
  ext x
  simp [eq_comm]
  exact or_comm

private theorem sec5a_tc_regular_a :
    RingTheory.Sequence.IsRegular P[2] [(X 0 - C 2 : P[2]), X 1 - C 2] := by
  have h := Graph.regular_equations (d := 0) (e := 2) (fun _ ↦ (C 2 : P[0]))
  have e0 : List.ofFn (Graph.equation (d := 0) fun _ : Fin 2 ↦ (C 2 : P[0])) =
      [(X 0 - C 2 : P[0 + 2]), X 1 - C 2] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Graph.equation, Graph.left, rename_C]
    rfl
  rw [e0] at h
  exact h

private def sec5a_tc_shift : P[2] ≃ₐ[S] P[2] :=
  AlgEquiv.ofAlgHom (aeval ![X 0, X 1 - X 0 + C 2]) (aeval ![X 0, X 1 + X 0 - C 2])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp
      · simp [MvPolynomial.algebraMap_eq]
        ring)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp
      · simp [MvPolynomial.algebraMap_eq]
        ring)

private theorem sec5a_tc_shift_C (s : S) : sec5a_tc_shift (C s : P[2]) = C s := by
  simp [sec5a_tc_shift, MvPolynomial.algebraMap_eq]

private theorem sec5a_tc_shift_X0 : sec5a_tc_shift (X 0 : P[2]) = X 0 := by
  simp [sec5a_tc_shift]

private theorem sec5a_tc_shift_X1 : sec5a_tc_shift (X 1 : P[2]) = X 1 - X 0 + C 2 := by
  simp [sec5a_tc_shift]

private theorem sec5a_tc_regular_b :
    RingTheory.Sequence.IsRegular P[2] [(X 0 - C 2 : P[2]), X 1 - X 0] := by
  refine ⟨?_, ?_⟩
  · have hc : List.Forall₂
        (fun r s : P[2] ↦ ∀ x : P[2], sec5a_tc_shift (r • x) = s • sec5a_tc_shift x)
        [(X 0 - C 2 : P[2]), X 1 - C 2] [(X 0 - C 2 : P[2]), X 1 - X 0] := by
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · intro x
        rw [smul_eq_mul, smul_eq_mul, map_mul, map_sub, sec5a_tc_shift_X0, sec5a_tc_shift_C]
      · intro x
        rw [smul_eq_mul, smul_eq_mul, map_mul, map_sub, sec5a_tc_shift_X1, sec5a_tc_shift_C,
          add_sub_cancel_right]
    exact (sec5a_tc_shift.toAddEquiv.isWeaklyRegular_congr hc).mp
      sec5a_tc_regular_a.toIsWeaklyRegular
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, sec5a_tc_ofList, sec5a_tc_span_b, sec5a_tc_ker_a]
    exact (RingHom.ker_ne_top _).symm

private theorem sec5a_tc_exists (b : P[2]) (hb : b = X 1 - C 2 ∨ b = X 1 - X 0) :
    ∃ U : Presentation P[2] S, IsTwoPointPresentation U [X 0 - C 2, b] := by
  obtain ⟨Λ, hs, hq, hline⟩ := toric_polynomial (Fin 2)
  have hreg : RingTheory.Sequence.IsRegular P[2] [(X 0 - C 2 : P[2]), b] := by
    rcases hb with rfl | rfl
    · exact sec5a_tc_regular_a
    · exact sec5a_tc_regular_b
  have hgen : Ideal.span (Set.range ![(X 0 - C 2 : P[2]), b]) =
      RingHom.ker (aeval (fun _ : Fin 2 ↦ (2 : S)) : P[2] →ₐ[S] S).toRingHom := by
    rcases hb with rfl | rfl
    · exact sec5a_tc_ker_a
    · rw [sec5a_tc_span_b, sec5a_tc_ker_a]
  let U : Presentation P[2] S :=
    { lambda := Λ
      special := hs
      adams_q := fun n hn ↦ hq.adams_eq_pow hn
      flat := by infer_instance
      finiteType := by infer_instance
      smooth := by infer_instance
      ε := aeval (fun _ : Fin 2 ↦ (2 : S))
      onto := fun s ↦ ⟨C s, by rw [aeval_C, Algebra.algebraMap_self, RingHom.id_apply]⟩
      arity := 2
      equation := ![X 0 - C 2, b]
      generates := hgen }
  exact ⟨U, hline, rfl, hreg, rfl⟩

end Sec5aTwoChoicesHelpers

/-- Paper: Complete Example A.5.1.3, p. 528. Joint non-vacuity: both presentations of the example exist,
their completed coefficient modules are nonzero, and for the list `b` itself the identity is a
`P`-linear map fixing the class of `1` (so the obstruction is specific to changing the list). -/
theorem twoChoices_witness :
    ∃ (Ua Ub : Presentation P[2] S),
      IsTwoPointPresentation Ua
        [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.C 2] ∧
      IsTwoPointPresentation Ub
        [MvPolynomial.X 0 - MvPolynomial.C 2, MvPolynomial.X 1 - MvPolynomial.X 0] ∧
      Ua.toCompleted (Ua.generator fun _ ↦ 0) ≠ 0 ∧
      Ub.toCompleted (Ub.generator fun _ ↦ 0) ≠ 0 ∧
      ∃ φ : Ub.completedModule →ₗ[P[2]] Ub.completedModule,
        φ (Ub.toCompleted (Ub.generator fun _ ↦ 0)) = Ub.toCompleted (Ub.generator fun _ ↦ 0) := by
  obtain ⟨Ua, ha⟩ := sec5a_tc_exists (MvPolynomial.X 1 - MvPolynomial.C 2) (Or.inl rfl)
  obtain ⟨Ub, hb⟩ := sec5a_tc_exists (MvPolynomial.X 1 - MvPolynomial.X 0) (Or.inr rfl)
  exact ⟨Ua, Ub, ha, hb, sec5a_tc_toCompleted_ne_zero Ua, sec5a_tc_toCompleted_ne_zero Ub,
    LinearMap.id, rfl⟩

end TwoChoices

section Sec5aKan

open Masullo.ADII.Higher.IAlgebra (diagramEquivalences derivedConst)

/-- Evaluation at a terminal object is left adjoint to the constant-diagram functor. -/
private def sec5a_kan_evAdj {C : Type*} [Category* C] {J : Type*} [Category* J] {t : J}
    (ht : IsTerminal t) : (evaluation J C).obj t ⊣ Functor.const J :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦
            { app := fun j ↦ X.map (ht.from j)
              naturality := fun i j f ↦ by
                dsimp
                rw [Category.comp_id, ← X.map_comp]
                exact congrArg X.map (ht.hom_ext _ _) }
          naturality := fun X Y f ↦ by
            ext j
            exact (f.naturality (ht.from j)).symm }
      counit := { app := fun Y ↦ 𝟙 Y }
      left_triangle := by
        ext X
        dsimp
        rw [ht.hom_ext (ht.from t) (𝟙 t)]
        simp
      right_triangle := by
        ext Y j
        simp }

private theorem sec5a_kan_evAdj_unit_app {C : Type*} [Category* C] {J : Type*} [Category* J]
    {t : J} (ht : IsTerminal t) (X : J ⥤ C) (j : J) :
    ((sec5a_kan_evAdj (C := C) ht).unit.app X).app j = X.map (ht.from j) := rfl

/-- A strict cocone to a constant diagram which is a weak equivalence at a terminal index
represents coherent cocones in the localized diagram category. -/
private theorem sec5a_kan_terminal {C : Type*} [Category* C] (W : MorphismProperty C)
    {J : Type*} [Category* J] {t : J} (ht : IsTerminal t) {X : J ⥤ C} {Y : C}
    (c : X ⟶ (Functor.const J).obj Y) (hc : W (c.app t))
    (F' : W.Localization ⥤ (diagramEquivalences W J).Localization)
    (fac : W.Q ⋙ F' = Functor.const J ⋙ (diagramEquivalences W J).Q) (T : C) :
    Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦
      (diagramEquivalences W J).Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f) := by
  let G : (J ⥤ C) ⥤ C := (evaluation J C).obj t
  have hG : (diagramEquivalences W J).IsInvertedBy (G ⋙ W.Q) :=
    fun A B f hf ↦ W.Q_inverts _ (hf t)
  let G' := Localization.Construction.lift (G ⋙ W.Q) hG
  let sqG : CatCommSq G (diagramEquivalences W J).Q W.Q G' :=
    ⟨eqToIso (Localization.Construction.fac _ hG).symm⟩
  let sqF : CatCommSq (Functor.const J) W.Q (diagramEquivalences W J).Q F' := ⟨eqToIso fac.symm⟩
  let adj' := (sec5a_kan_evAdj (C := C) ht).localization (diagramEquivalences W J).Q
    (diagramEquivalences W J) W.Q W G' F'
  have hq : IsIso (W.Q.map (c.app t)) := W.Q_inverts _ hc
  let u : G'.obj ((diagramEquivalences W J).Q.obj X) ⟶ W.Q.obj Y :=
    sqG.iso.inv.app X ≫ W.Q.map (c.app t)
  have hu : IsIso u := IsIso.comp_isIso
  have hcu : (sec5a_kan_evAdj (C := C) ht).unit.app X ≫ (Functor.const J).map (c.app t) = c := by
    ext j
    rw [NatTrans.comp_app, sec5a_kan_evAdj_unit_app, Functor.const_map_app]
    exact (c.naturality (ht.from j)).trans (Category.comp_id _)
  have key : ∀ f : W.Q.obj Y ⟶ W.Q.obj T,
      (diagramEquivalences W J).Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f =
        adj'.homEquiv ((diagramEquivalences W J).Q.obj X) (W.Q.obj T) (u ≫ f) := by
    intro f
    have h1 : sqF.iso.hom.app Y = eqToHom (Functor.congr_obj fac Y).symm :=
      eqToHom_app fac.symm Y
    have h2 := sqF.iso.hom.naturality (c.app t)
    have h3 : sqG.iso.hom.app X ≫ u = W.Q.map (c.app t) := Iso.hom_inv_id_app_assoc _ _ _
    have h4 : adj'.unit.app ((diagramEquivalences W J).Q.obj X) =
        (diagramEquivalences W J).Q.map ((sec5a_kan_evAdj (C := C) ht).unit.app X) ≫
          sqF.iso.hom.app (G.obj X) ≫ F'.map (sqG.iso.hom.app X) :=
      Adjunction.localization_unit_app _ _ _ _ _ _ _ _
    rw [Adjunction.homEquiv_unit, h4, ← h1, ← hcu]
    simp only [Category.assoc, CategoryTheory.Functor.map_comp]
    congr 1
    rw [← CategoryTheory.Functor.map_comp_assoc, h3]
    exact (reassoc_of% h2) _
  have hpre : Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦ u ≫ f) :=
    ⟨fun a b hab ↦ (cancel_epi u).1 hab, fun g ↦ ⟨inv u ≫ g, IsIso.hom_inv_id_assoc u g⟩⟩
  have hfun : (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦
      (diagramEquivalences W J).Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ F'.map f) =
      (adj'.homEquiv ((diagramEquivalences W J).Q.obj X) (W.Q.obj T)) ∘ fun f ↦ u ≫ f :=
    funext key
  rw [hfun]
  exact (adj'.homEquiv _ _).bijective.comp hpre

end Sec5aKan

/-! ### Definition 5.1.2 and Proposition 5.1.3: extension to derived input algebras -/

section DerivedInput

/-- Paper: Complete Proposition A.5.1.5, p. 529. Restriction of scalars along `S → Ŝ` on `ℤ`-indexed
complexes. -/
@[expose] def restrictSh :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  (ModuleCat.restrictScalars (algebraMap S Sh)).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Proposition A.5.1.5, p. 529, `eq:enhanced-derived-extension`. A complex of `Ŝ`-modules is derived
`h`-complete: the natural map to `R lim_m (M ⊗^L S/hᵐ)` is an isomorphism in `D(S)`
(Definition 2.4.1, `Masullo.ADI.Derived.Complete`). -/
@[expose] def IsHComplete (X : CochainComplex (ModuleCat.{0} Sh) ℤ) : Prop :=
  Derived.Complete (restrictSh.obj X)

open Masullo.ADII.Higher.IAlgebra (diagramEquivalences derivedConst) in
/-- Paper: Complete Proposition A.5.1.5, p. 529, `eq:enhanced-derived-extension` ("the first line computes the colimit in
that subcategory"). A strict cocone `c : X → const Y` realizes the homotopy colimit of `X` in
the derived `h`-complete `Ŝ`-modules: for every derived `h`-complete test complex `T`, composing
with `c` is a bijection `Hom_{D(Ŝ)}(Y, T) → Hom_{Ho(Fun(J, Ch(Ŝ)))}(X, const T)`. This is
`realizesColimit` (`Sec4m2`) with test objects restricted to the complete subcategory. -/
@[expose] def realizesCompleteColimit {J : Type*} [Category* J]
    {X : J ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ} {Y : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (c : X ⟶ (Functor.const J).obj Y) : Prop :=
  let W := qis Sh
  let D := diagramEquivalences W J
  let fac : W.Q ⋙ derivedConst W J = Functor.const J ⋙ D.Q := Localization.Construction.fac _ _
  ∀ T : CochainComplex (ModuleCat.{0} Sh) ℤ, IsHComplete T →
    Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj T ↦
      D.Q.map c ≫ eqToHom (Functor.congr_obj fac Y).symm ≫ (derivedConst W J).map f)

variable {Ch : Choices} (K : KanModel Ch)

/-- Paper: Complete Proposition A.5.1.5, p. 529 (ordinary analogue only; **not** the printed spectral
statement). The transported affine diagram, with strict representative `completedCh K`
(Proposition 4.2.21, `transport`), admits a pointwise left Kan extension `K̃` along an ordinary
fully faithful functor `j : 𝒞 → E` of locally small categories, with values in derived
`h`-complete `Ŝ`-modules: at every `B` the cocone over `j/B` formed from the unit `η` and the
structure maps of `K̃` realizes the homotopy colimit in the derived `h`-complete modules, and the
unit `η : K → K̃ ∘ j` is an objectwise quasi-isomorphism.

Deviation: the printed `CAlg_{HS}` has mapping spaces; triangles over a spectral `B` commute only up
to a specified homotopy (proof of Proposition 5.1.3, around `eq:enhanced-derived-extension`). The
comma category `CostructuredArrow j B` of an ordinary category keeps only the components of these
mapping spaces, so this statement does not imply Proposition 5.1.3 (already over
`B = HS ⊕ ΣHS` the point `t = 0` of `Map(H(S[t]), B)` has loops coming from derivations). The
simplicial indexing step is `simplicialWeights`.
-- TODO(later): needs a spectral model of `CAlg_{HS}` with functorial mapping weights
-- `W_B(R, [n]) = Map(HR, B)_n`, their invariance under equivalences, and the comparison with
-- `eq:enhanced-derived-extension`; only then can Proposition 5.1.3 be specialized from
-- `simplicialWeights`. -/
theorem ordinaryFullyFaithfulExtension (H : Coherent K) {E : Type*} [Category.{0} E]
    (j : AffObj ⥤ E) (hj : j.FullyFaithful) :
    ∃ (Kt : E ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (η : completedCh K ⟶ j ⋙ Kt),
      (∀ B, IsHComplete (Kt.obj B)) ∧ (∀ R, QuasiIso (η.app R)) ∧
      ∀ B : E, ∃ c : CostructuredArrow.proj j B ⋙ completedCh K ⟶ (Functor.const _).obj (Kt.obj B),
        (∀ i, c.app i = η.app i.left ≫ Kt.map i.hom) ∧ realizesCompleteColimit c := by
  sorry

/-- Paper: Complete Proposition A.5.1.5, p. 529 (non-vacuity of the ordinary analogue). For some choices with a
coherent strict model, along the identity of `𝒞` (fully faithful) the Kan extension exists and some
value is nonzero in `D(Ŝ)`; moreover the strict representative `completedCh K` itself consists of
derived `h`-complete complexes (Lemma 3.4.2, `lem:framevertex`, used in the printed proof). -/
theorem ordinaryFullyFaithfulExtension_witness :
    ∃ (Ch : Choices) (K : KanModel Ch) (_ : Coherent K),
      (∀ R, IsHComplete ((completedCh K).obj R)) ∧
      ∃ (Kt : AffObj ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ) (η : completedCh K ⟶ 𝟭 AffObj ⋙ Kt),
        (∀ R, QuasiIso (η.app R)) ∧
        (∀ B : AffObj, ∃ c : CostructuredArrow.proj (𝟭 AffObj) B ⋙ completedCh K ⟶
            (Functor.const _).obj (Kt.obj B),
          (∀ i, c.app i = η.app i.left ≫ Kt.map i.hom) ∧ realizesCompleteColimit c) ∧
        ∃ R, ¬ IsZero (DerivedCategory.Q.obj (Kt.obj R)) := by
  obtain ⟨Ch⟩ := choices_nonempty
  obtain ⟨K, ⟨H⟩⟩ := kan Ch
  refine ⟨Ch, K, H, fun R ↦ completedDiagram_complete K R, completedCh K,
    (Functor.leftUnitor _).inv, fun R ↦ ?_, fun B ↦ ?_, ?_⟩
  · rw [Functor.leftUnitor_inv_app]
    infer_instance
  · refine ⟨{ app := fun i ↦ (completedCh K).map i.hom, naturality := fun i j f ↦ ?_ },
      fun i ↦ ?_, fun T _ ↦ ?_⟩
    · dsimp only [Functor.comp_obj, Functor.comp_map, CostructuredArrow.proj_obj,
        CostructuredArrow.proj_map, Functor.const_obj_obj, Functor.const_obj_map]
      rw [Category.comp_id, ← CategoryTheory.Functor.map_comp]
      exact congrArg (completedCh K).map (CostructuredArrow.w f)
    · rw [Functor.leftUnitor_inv_app]
      exact (Category.id_comp _).symm
    · refine sec5a_kan_terminal (qis Sh) (t := CostructuredArrow.mk (𝟙 B))
        CostructuredArrow.mkIdTerminal _ ?_
        (Masullo.ADII.Higher.IAlgebra.derivedConst (qis Sh) _)
        (Localization.Construction.fac _ _) T
      change QuasiIso ((completedCh K).map (𝟙 B))
      rw [CategoryTheory.Functor.map_id]
      infer_instance
  · obtain ⟨R, hR, _⟩ := completedDiagram_witness K
    exact ⟨R, hR⟩

/-- Paper: Complete Definition A.5.1.4 and Proposition A.5.1.5, p. 529, ADI TeX lines 3819–3874 (simplicial indexing
step of the proof). Index the affine diagram by `𝒟 = 𝒞 × Δ`, so that a simplicial weight
`W : 𝒟ᵒᵖ → Set` can record every simplex of a mapping space: for a spectral `B` the intended weight is
`W_B(R, [n]) = Map_{CAlg_{HS}}(HR, B)_n`, and for `B = HR₀` it is represented by `(R₀, [0])`. The
statement: there are a functor `L` from simplicial weights to `Ŝ`-complexes and a strict diagram
`Z` on `𝒟` related by objectwise quasi-isomorphisms `l : Z → K ∘ pr₁` and `r : Z → L ∘ y` (`y` the
Yoneda embedding of `𝒟`), such that every value `L(W)` is derived `h`-complete and the cocone over
the category of elements of `W` formed from `r` and `L` realizes the homotopy colimit in the derived
`h`-complete modules (the `h`-completed weighted colimit `LΛ_h colim_{(R,[n],u) ∈ ∫W} K(R)`).

Deviation: this is the intermediate statement of the review of task 367; the specialization to the
spectral weights `W_B` (and hence Proposition 5.1.3) remains pending, see
`ordinaryFullyFaithfulExtension`. -/
theorem simplicialWeights (H : Coherent K) :
    let D := AffObj × SimplexCategory
    let y : D ⥤ (Dᵒᵖ ⥤ Type) := yoneda
    ∃ (L : (Dᵒᵖ ⥤ Type) ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (Z : D ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (l : Z ⟶ CategoryTheory.Prod.fst AffObj SimplexCategory ⋙ completedCh K)
      (r : Z ⟶ y ⋙ L),
      (∀ d, QuasiIso (l.app d) ∧ QuasiIso (r.app d)) ∧
      ∀ W, IsHComplete (L.obj W) ∧
        ∃ c : CostructuredArrow.proj y W ⋙ Z ⟶ (Functor.const _).obj (L.obj W),
          (∀ i, c.app i = r.app i.left ≫ L.map i.hom) ∧ realizesCompleteColimit c := by
  sorry

end DerivedInput

/-! ### Descent on two affine opens -/

section Sec5aTwoHelpers

/-- In the `I`-adic completion, `1 - a` is invertible for `a ∈ I` (geometric series). -/
private theorem sec5a_two_unit {R : Type*} [CommRing R] (I : Ideal R) (a : R) (ha : a ∈ I) :
    ∃ z : AdicCompletion I R, algebraMap R (AdicCompletion I R) (1 - a) * z = 1 := by
  let s : ℕ → R := fun n ↦ ∑ j ∈ Finset.range n, a ^ j
  have hs (n : ℕ) : s n ≡ s (n + 1) [SMOD (I ^ n • (⊤ : Submodule R R))] := by
    apply SModEq.symm
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    rw [Submodule.restrictScalars_mem]
    simpa only [s, Finset.sum_range_succ, add_sub_cancel_left] using Ideal.pow_mem_pow ha n
  refine ⟨AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _ s hs), ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_mul, map_one, AdicCompletion.evalₐ_mk]
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalₐ_of]
  have key : Ideal.Quotient.mk (I ^ n) (1 - a) *
      Ideal.Quotient.mk (I ^ n) (∑ j ∈ Finset.range n, a ^ j) = 1 := by
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)
    rw [← map_mul, mul_neg_geom_sum, map_sub, map_one, hz, sub_zero]
  exact key

/-- The image of the base parameter `q = 1 + h` in an `S[x]`-algebra. -/
private theorem sec5a_two_q {R : Type*} [CommRing R] [Algebra (Polynomial ℤ) R]
    [Algebra (Polynomial (Polynomial ℤ)) R]
    [IsScalarTower (Polynomial ℤ) (Polynomial (Polynomial ℤ)) R] :
    algebraMap (Polynomial (Polynomial ℤ)) R (Polynomial.C (Polynomial.X : Polynomial ℤ)) =
      1 + algebraMap (Polynomial ℤ) R h := by
  have hC : (Polynomial.C (Polynomial.X : Polynomial ℤ) : Polynomial (Polynomial ℤ)) =
      1 + Polynomial.C h := by
    rw [Masullo.ADII.h, Polynomial.C_sub, Polynomial.C_1, add_sub_cancel]
  rw [hC, map_add, map_one, IsScalarTower.algebraMap_apply (Polynomial ℤ)
    (Polynomial (Polynomial ℤ)) R h, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]

/-- The ring identities behind the Jackson derivative of `x⁻¹`. -/
private theorem sec5a_two_dilation_aux {H : Type*} [CommRing H] (Q X qi xi hh : H)
    (hQ : Q * qi = 1) (hX : X * xi = 1) (hhh : hh = Q - 1) :
    Q * X * (qi * xi) = 1 ∧ qi * xi - xi = hh * X * (-(qi * xi ^ 2)) := by
  subst hhh
  constructor
  · linear_combination X * xi * hQ + hX
  · linear_combination xi * hQ + ((Q - 1) * qi * xi) * hX

/-- The ring identity behind the geometric series inverting `1 − qx`. -/
private theorem sec5a_two_series_aux {R : Type*} [CommRing R] (Q X u hh : R) (n : ℕ)
    (hQ : Q = 1 + hh) (hu : (1 - X) * u = 1) :
    (1 - Q * X) * (u * ∑ a ∈ Finset.range n, (hh * X * u) ^ a) - 1 = -(hh * X * u) ^ n := by
  have hg := mul_neg_geom_sum (hh * X * u) n
  subst hQ
  linear_combination hg + (∑ a ∈ Finset.range n, (hh * X * u) ^ a) * hu

end Sec5aTwoHelpers

section TwoOpens

local notation "x" => (Polynomial.X : Polynomial S)
local notation "q" => (Polynomial.C (Polynomial.X : S) : Polynomial S)

/-- Paper: Complete §A.5.1, "Descent on two affine opens". On the principal open `D(x)` of the affine
line the dilation `x ↦ qx` exists after `h`-adic completion (where `q = 1 + h` and `qx` are
units), and the Jackson derivative of `x⁻¹` is `∂_{q,x}(x⁻¹) = −q⁻¹x⁻²`, i.e.
`(qx)⁻¹ − x⁻¹ = h x · (−q⁻¹ x⁻²)`. -/
theorem twoOpens_dilation :
    let R₁ := Localization.Away x
    let H := AdicCompletion (hIdeal R₁) R₁
    let ι := algebraMap R₁ H
    let xi : R₁ := IsLocalization.Away.invSelf x
    ∃ y qi : H, ι (algebraMap _ R₁ q * algebraMap _ R₁ x) * y = 1 ∧ ι (algebraMap _ R₁ q) * qi = 1 ∧
      y - ι xi = ι (algebraMap S R₁ h * algebraMap _ R₁ x) * (-(qi * ι xi ^ 2)) := by
  dsimp only
  have hq : algebraMap (Polynomial S) (Localization.Away x) q =
      1 - (-(algebraMap S (Localization.Away x) h)) := by
    rw [sub_neg_eq_add]
    exact sec5a_two_q
  have hmem : -(algebraMap S (Localization.Away x) h) ∈ hIdeal (Localization.Away x) :=
    (hIdeal (Localization.Away x)).neg_mem (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨qi, hqi⟩ := sec5a_two_unit (hIdeal (Localization.Away x)) _ hmem
  rw [← hq] at hqi
  have hx : algebraMap (Polynomial S) (Localization.Away x) x *
      IsLocalization.Away.invSelf x = 1 := IsLocalization.Away.mul_invSelf x
  have hx' := congrArg (algebraMap (Localization.Away x)
    (AdicCompletion (hIdeal (Localization.Away x)) (Localization.Away x))) hx
  rw [map_mul, map_one] at hx'
  have hh : algebraMap (Localization.Away x)
      (AdicCompletion (hIdeal (Localization.Away x)) (Localization.Away x))
        (algebraMap S (Localization.Away x) h) =
      algebraMap (Localization.Away x)
        (AdicCompletion (hIdeal (Localization.Away x)) (Localization.Away x))
        (algebraMap (Polynomial S) (Localization.Away x) q) - 1 := by
    rw [hq, sub_neg_eq_add, map_add, map_one, add_sub_cancel_left]
  obtain ⟨h1, h2⟩ := sec5a_two_dilation_aux _ _ qi _ _ hqi hx' hh
  refine ⟨qi * algebraMap _ _ (IsLocalization.Away.invSelf x : Localization.Away x), qi, ?_, hqi, ?_⟩
  · rw [map_mul]
    exact h1
  · rw [map_mul]
    exact h2

/-- Paper: Complete §A.5.1, "Descent on two affine opens". On the principal open `D(1 − x)` the
substitution requires the inverse of `1 − qx`, given in the Taylor (`h`-adic) completion by the
convergent series `(1 − qx)⁻¹ = (1 − x)⁻¹ Σ_{a ≥ 0} (hx/(1 − x))ᵃ`: the partial sums invert `1 − qx`
modulo `hⁿ`. -/
theorem twoOpens_series (n : ℕ) :
    let R₂ := Localization.Away (1 - x)
    let u : R₂ := IsLocalization.Away.invSelf (1 - x)
    (1 - algebraMap _ R₂ q * algebraMap _ R₂ x) *
        (u * ∑ a ∈ Finset.range n, (algebraMap S R₂ h * algebraMap _ R₂ x * u) ^ a) - 1 ∈
      hIdeal R₂ ^ n := by
  dsimp only
  have hu : (1 - algebraMap (Polynomial S) (Localization.Away (1 - x)) x) *
      IsLocalization.Away.invSelf (1 - x) = 1 := by
    have h0 : algebraMap (Polynomial S) (Localization.Away (1 - x)) (1 - x) *
        IsLocalization.Away.invSelf (1 - x) = 1 := IsLocalization.Away.mul_invSelf (1 - x)
    rwa [map_sub, map_one] at h0
  have hmem : algebraMap S (Localization.Away (1 - x)) h *
      algebraMap (Polynomial S) (Localization.Away (1 - x)) x *
        IsLocalization.Away.invSelf (1 - x) ∈ hIdeal (Localization.Away (1 - x)) := by
    rw [mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  rw [sec5a_two_series_aux _ _ _ _ n sec5a_two_q hu]
  exact (hIdeal (Localization.Away (1 - x)) ^ n).neg_mem (Ideal.pow_mem_pow hmem n)

end TwoOpens

section TwoOpenFibre

open CochainComplex

variable {Ch : Choices} (K : KanModel Ch)

/-- Paper: Complete §A.5.1, "Descent on two affine opens", ADI TeX lines 3876–3895. Let `X` be the affine
line, with coordinate `x` (an `S`-algebra isomorphism `S[x] ≅ X`), `U = D(x)`, `V = D(1 − x)` and
`W = U ∩ V = D(x(1 − x))` with the restriction arrows of `𝒞`. The completed complex `K(X)` is the
homotopy fibre of the difference of restrictions `K(U) ⊕ K(V) → K(W)`, `(a, b) ↦ a|_W − b|_W`:
there is a quasi-isomorphism `K(X) → cone(δ)[−1]` (the mapping cocone of `δ`) whose first component
is the pair of restrictions `(·|_U, ·|_V)` in every degree. On the intersection the difference kills
the pair `(x, x)`. The sheaf-level counterpart for the framed situation is `EtaleSite.open_descent`
(`Sec3y`). -/
theorem twoOpenFibre (_H : Coherent K)
    (X U V W : AffObj) (x : X.ring) (_hX : ∃ e : P[1] ≃ₐ[S] X.ring, e (MvPolynomial.X 0) = x)
    (a : X ⟶ U) (b : X ⟶ V) (i : U ⟶ W) (j : V ⟶ W)
    (_ha : @IsLocalization.Away _ _ x U.ring _ (toAlg a).toRingHom.toAlgebra)
    (_hb : @IsLocalization.Away _ _ (1 - x) V.ring _ (toAlg b).toRingHom.toAlgebra)
    (_hw : @IsLocalization.Away _ _ (x * (1 - x)) W.ring _ (toAlg (a ≫ i)).toRingHom.toAlgebra)
    (_he : a ≫ i = b ≫ j) :
    let F := completedCh K
    let δ := biprod.desc (F.map i) (-F.map j)
    ∃ t : F.obj X ⟶ mappingCocone δ, QuasiIso t ∧
      t ≫ mappingCocone.fst δ = biprod.lift (F.map a) (F.map b) := by
  sorry

end TwoOpenFibre


end Masullo.ADI.Globalization
