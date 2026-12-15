module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Homology.Double
import Masullo.PartI.Chapter3.HodgeTate.TorusSixthRoot_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, §10.2, pp. 33–34 (TeX lines 2530–2612). The torus at a primitive
sixth root of unity: the cyclotomic specialization of the factorial completion
loses the class of `dx/x` (Theorem 10.2.1). -/

public section
noncomputable section
namespace Masullo.ADII.Hab

open CategoryTheory Limits _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor Pretriangulated
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### The cyclotomic points -/

/-- Paper: ADII §10.2, p. 33. `ℚ(ζ_m)` is a cyclotomic extension of `ℚ`. -/
theorem cyclotomicField_isCyclotomicExtension (m : ℕ) [NeZero m] :
    IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
  haveI : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  CyclotomicField.isCyclotomicExtension m ℚ

/-- Paper: ADII §10.2, p. 33. The chosen primitive `m`-th root of unity `ζ_m ∈ ℚ(ζ_m)`. -/
@[expose] def zeta (m : ℕ) [NeZero m] : CyclotomicField m ℚ :=
  haveI := cyclotomicField_isCyclotomicExtension m
  IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)

/-- Paper: ADII §10.2, p. 33. `ζ_m` is a primitive `m`-th root of unity. -/
theorem zeta_isPrimitiveRoot (m : ℕ) [NeZero m] : IsPrimitiveRoot (zeta m) m :=
  haveI := cyclotomicField_isCyclotomicExtension m
  IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)

/-- Paper: ADII §10.2, p. 33 and Proposition 10.3.1, p. 34. The specialization
`S → k_m = ℚ(ζ_m)`, `q ↦ ζ_m`. -/
@[expose] def evalZeta (m : ℕ) [NeZero m] : S →+* CyclotomicField m ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom _) (zeta m)

/-- Paper: ADII §10.2, p. 33. The scalar `a_m` vanishes at `ζ_m`, since it has the
factor `1 − q^m`. -/
theorem evalZeta_a (m : ℕ) [NeZero m] : evalZeta m (a m) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [a_succ, map_mul, map_sub, map_one, map_pow, evalZeta, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, (zeta_isPrimitiveRoot (n + 1)).pow_eq_one, sub_self, mul_zero]

/-- Paper: ADII §10.2, p. 33. The point `q ↦ ζ_m` of Habiro's ring, through `ℋ → S/(a_m)`. -/
@[expose] def zetaHom (m : ℕ) [NeZero m] : Habiro →+* CyclotomicField m ℚ :=
  (Ideal.Quotient.lift (habiroSystem.level m) (evalZeta m) (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, evalZeta_a, mul_zero])).comp (proj m)

/-- Paper: ADII §10.2, p. 33. The field `k = ℚ(ζ₆)` as an `ℋ`-module through `q ↦ ζ₆`. -/
@[expose] def zetaSixModule : ModuleCat.{0} Habiro :=
  (ModuleCat.restrictScalars (zetaHom 6)).obj (ModuleCat.of (CyclotomicField 6 ℚ) (CyclotomicField 6 ℚ))

/-! ### The residue on the torus -/

section TorusDeRham

open LaurentPolynomial

variable {K : Type*} [Field K]

/-- The Euler operator `x d/dx` on Laurent polynomials, `x^n ↦ n x^n`. -/
private def eulerLinear (K : Type*) [Field K] : K[T;T⁻¹] →ₗ[K] K[T;T⁻¹] :=
  (AddMonoidAlgebra.basis ℤ K).constr K fun n => (n : K) • (T n : K[T;T⁻¹])

private theorem eulerLinear_T (n : ℤ) :
    eulerLinear K (T n) = (n : K) • (T n : K[T;T⁻¹]) := by
  have h := (AddMonoidAlgebra.basis ℤ K).constr_basis K
    (fun n => (n : K) • (T n : K[T;T⁻¹])) n
  rwa [AddMonoidAlgebra.basis_apply] at h

private theorem eulerLinear_C_mul_T (n : ℤ) (a : K) :
    eulerLinear K (C a * T n) = (a * n) • (T n : K[T;T⁻¹]) := by
  rw [← smul_eq_C_mul, map_smul, eulerLinear_T, smul_smul]

private theorem eulerLinear_leibniz (f g : K[T;T⁻¹]) :
    eulerLinear K (f * g) = f • eulerLinear K g + g • eulerLinear K f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      rw [add_mul, map_add, hp, hq, map_add, add_smul, smul_add]
      abel
  | C_mul_T m a =>
      induction g using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
          rw [mul_add, map_add, hp, hq, map_add, add_smul, smul_add]
          abel
      | C_mul_T n b =>
          have h1 : C a * T m * (C b * T n) = C (a * b) * (T (m + n) : K[T;T⁻¹]) := by
            rw [T_add, map_mul]; ring
          rw [h1, eulerLinear_C_mul_T, eulerLinear_C_mul_T, eulerLinear_C_mul_T, smul_eq_mul,
            smul_eq_mul, ← smul_eq_C_mul, ← smul_eq_C_mul, T_add, Int.cast_add]
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (T n) (T m)]
          rw [← add_smul]
          congr 1
          ring

/-- The Euler derivation `x d/dx` of `K[x, x⁻¹]`. -/
private def eulerDerivation (K : Type*) [Field K] : Derivation K K[T;T⁻¹] K[T;T⁻¹] :=
  Derivation.mk' (eulerLinear K) eulerLinear_leibniz

/-- The residue functional `Ω → K`: `f dx/x ↦` constant coefficient of `f`. -/
private def residue (K : Type*) [Field K] : Ω[K[T;T⁻¹]⁄K] →ₗ[K] K :=
  ((AddMonoidAlgebra.basis ℤ K).coord 0).comp
    ((eulerDerivation K).liftKaehlerDifferential.restrictScalars K)

private theorem coord_zero_T (n : ℤ) :
    (AddMonoidAlgebra.basis ℤ K).coord 0 (T n : K[T;T⁻¹]) = if n = 0 then 1 else 0 := by
  have hT : (T n : K[T;T⁻¹]) = AddMonoidAlgebra.basis ℤ K n := rfl
  rw [hT, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem residue_D (f : K[T;T⁻¹]) :
    residue K (KaehlerDifferential.D K K[T;T⁻¹] f) = 0 := by
  have h : residue K (KaehlerDifferential.D K K[T;T⁻¹] f) =
      (AddMonoidAlgebra.basis ℤ K).coord 0 (eulerLinear K f) := by
    rw [residue, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [h]
  clear h
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | C_mul_T n a =>
      rw [eulerLinear_C_mul_T, map_smul, coord_zero_T]
      split_ifs with hn
      · rw [hn, Int.cast_zero, mul_zero, zero_smul]
      · rw [smul_zero]

private theorem residue_dlog :
    residue K ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1)) = 1 := by
  rw [residue, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
    Derivation.liftKaehlerDifferential_comp_D]
  have h : eulerDerivation K (T 1) = eulerLinear K (T 1) := rfl
  rw [h, eulerLinear_T, Int.cast_one, one_smul, smul_eq_mul, ← T_add, coord_zero_T]
  rfl

private theorem D_T (n : ℤ) :
    KaehlerDifferential.D K K[T;T⁻¹] (T n) = (n : K) • (T n : K[T;T⁻¹]) •
      ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1)) := by
  let dlog : ℤ →+ Ω[K[T;T⁻¹]⁄K] := AddMonoidHom.mk'
    (fun n => (T (-n) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T n)) (fun m n => by
      have h1 : (T (-(m + n)) * T m : K[T;T⁻¹]) = T (-n) := by
        rw [← T_add]; congr 1; ring
      have h2 : (T (-(m + n)) * T n : K[T;T⁻¹]) = T (-m) := by
        rw [← T_add]; congr 1; ring
      change (T (-(m + n)) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T (m + n)) = _
      rw [T_add, Derivation.leibniz, smul_add, smul_smul, smul_smul, h1, h2, add_comm])
  have hn : dlog n = (n : K) • dlog 1 := by
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  have hdn : dlog n = (T (-n) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T n) := rfl
  have hd1 : dlog 1 = (T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1) := rfl
  rw [← hd1, smul_comm, ← hn, hdn, smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]

/-- Every Kähler differential of `K[x, x⁻¹]` is a multiple of `dx/x`. -/
private theorem exists_eq_smul_dlog (ω : Ω[K[T;T⁻¹]⁄K]) :
    ∃ g : K[T;T⁻¹], ω = g • ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1)) := by
  have hω : ω ∈ Submodule.span K[T;T⁻¹] (Set.range (KaehlerDifferential.D K K[T;T⁻¹])) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
          obtain ⟨g₁, h₁⟩ := hp
          obtain ⟨g₂, h₂⟩ := hq
          exact ⟨g₁ + g₂, by rw [map_add, h₁, h₂, add_smul]⟩
      | C_mul_T n a =>
          refine ⟨(a * n) • T n, ?_⟩
          rw [← smul_eq_C_mul, Derivation.map_smul, D_T, smul_smul, smul_assoc]
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y _ _ hx hy =>
      obtain ⟨g₁, h₁⟩ := hx
      obtain ⟨g₂, h₂⟩ := hy
      exact ⟨g₁ + g₂, by rw [h₁, h₂, add_smul]⟩
  | smul a x _ hx =>
      obtain ⟨g, hg⟩ := hx
      exact ⟨a * g, by rw [hg, smul_smul]⟩

/-- Modulo exact forms, `g dx/x` is the constant coefficient of `g` times `dx/x`. -/
private theorem smul_dlog_sub_mem_range [CharZero K] (g : K[T;T⁻¹]) :
    ∃ c : K, g • ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1)) -
      c • ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1)) ∈
        LinearMap.range (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨c₁, h₁⟩ := hp
      obtain ⟨c₂, h₂⟩ := hq
      refine ⟨c₁ + c₂, ?_⟩
      have := Submodule.add_mem _ h₁ h₂
      rwa [add_smul, add_smul, add_sub_add_comm]
  | C_mul_T n a =>
      by_cases hn : n = 0
      · refine ⟨a, ?_⟩
        rw [hn, T_zero, mul_one, C_eq_algebraMap, algebraMap_smul, sub_self]
        exact Submodule.zero_mem _
      · refine ⟨0, ?_⟩
        rw [zero_smul, sub_zero]
        refine ⟨(a / n) • T n, ?_⟩
        have hn' : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
        change KaehlerDifferential.D K K[T;T⁻¹] ((a / (n : K)) • T n) = _
        rw [Derivation.map_smul, D_T, smul_smul, div_mul_cancel₀ a hn', ← smul_eq_C_mul,
          smul_assoc]

/-- The cokernel of `d` on `K[x, x⁻¹]` is one-dimensional, spanned by `dx/x`. -/
private theorem deRham_H1_aux (K : Type*) [Field K] [CharZero K] :
    ∃ φ : (Ω[K[T;T⁻¹]⁄K] ⧸ LinearMap.range (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap)
        ≃ₗ[K] K,
      φ (Submodule.Quotient.mk ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹]
        (T 1 : K[T;T⁻¹]))) = 1 := by
  have hle : LinearMap.range (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap ≤
      LinearMap.ker (residue K) := by
    rintro _ ⟨f, rfl⟩
    exact residue_D f
  have hker : LinearMap.ker (residue K) ≤
      LinearMap.range (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap := by
    intro ω hω
    obtain ⟨g, rfl⟩ := exists_eq_smul_dlog ω
    obtain ⟨c, hc⟩ := smul_dlog_sub_mem_range g
    have hc0 : c = 0 := by
      have h := hle hc
      rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.mp hω, map_smul, residue_dlog,
        smul_eq_mul, mul_one, zero_sub, neg_eq_zero] at h
      exact h
    rwa [hc0, zero_smul, sub_zero] at hc
  have hinj : Function.Injective ((LinearMap.range
      (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap).liftQ (residue K) hle) :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ hle hker)
  have hsurj : Function.Surjective ((LinearMap.range
      (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap).liftQ (residue K) hle) := fun c =>
    ⟨Submodule.Quotient.mk (c • ((T (-1) : K[T;T⁻¹]) • KaehlerDifferential.D K K[T;T⁻¹] (T 1))),
      by rw [Submodule.liftQ_apply, map_smul, residue_dlog, smul_eq_mul, mul_one]⟩
  have hbij : Function.Bijective ((LinearMap.range
      (KaehlerDifferential.D K K[T;T⁻¹]).toLinearMap).liftQ (residue K) hle) := ⟨hinj, hsurj⟩
  refine ⟨LinearEquiv.ofBijective _ hbij, ?_⟩
  rw [LinearEquiv.ofBijective_apply, Submodule.liftQ_apply, residue_dlog]

end TorusDeRham

/-! ### The two sides of (10.2.1) on the torus -/

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. The Laurent polynomial ring `ℤ[x, x⁻¹]` is smooth
over `ℤ`. -/
theorem laurentPolynomial_smooth : Algebra.Smooth ℤ (LaurentPolynomial ℤ) := by
  have : Algebra.Smooth (Polynomial ℤ) (LaurentPolynomial ℤ) :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℤ)
  have : Algebra.Smooth ℤ (Polynomial ℤ) := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp ℤ (Polynomial ℤ) (LaurentPolynomial ℤ)

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. The one-dimensional torus `A = ℤ[x, x⁻¹]`. -/
@[expose] def torus : SmoothZ := ⟨CommRingCat.of (LaurentPolynomial ℤ), laurentPolynomial_smooth⟩

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: ADII Equation (10.2.1), p. 33. The left side `C ⊗ᴸ_ℋ k` for `k = ℚ(ζ₆)`, as a
complex of `ℋ`-modules. -/
@[expose] def zetaSixFibre (C : DerivedCategory (ModuleCat.{0} Habiro)) :
    DerivedCategory (ModuleCat.{0} Habiro) :=
  ((canonicalDerivedTensorProductFunctor Habiro).obj C).obj
    ((DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj zetaSixModule)

local notation "k" => CyclotomicField 6 ℚ
local notation "L" => LaurentPolynomial (CyclotomicField 6 ℚ)

/-- Paper: ADII Equation (10.2.1), p. 33. The algebraic de Rham complex
`k[x, x⁻¹] → Ω¹` of `Spec(A ⊗_ℤ k)/k` for the torus, regarded as a complex of
`ℋ`-modules through `q ↦ ζ₆`. Since the torus is a smooth affine curve, this
two-term complex computes `RΓ_dR(Spec(A ⊗_ℤ k)/k)`. -/
@[expose] def torusDeRham : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  HomologicalComplex.double
    ((ModuleCat.restrictScalars (zetaHom 6)).map
      (ModuleCat.ofHom (KaehlerDifferential.D k L).toLinearMap :
        ModuleCat.of k L ⟶ ModuleCat.of k (Ω[L⁄k])))
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl)

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. On the torus, for every derived cyclotomic
completion `C = C_ℋ(A)` of the nerve, the left side `C ⊗ᴸ_ℋ k` of (10.2.1) is `k[0]`.
Deviation: the isomorphism is stated in `D(ℋ)`, for the underlying `ℋ`-complex of
the `k`-complex `C ⊗ᴸ_ℋ k`. -/
theorem torus_fibre {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    Nonempty (zetaSixFibre C ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      zetaSixModule) := by
  sorry

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. The right side has `H¹ = k dx/x`: the cokernel of
`d : k[x, x⁻¹] → Ω¹` is one-dimensional, spanned by the class of `x⁻¹ dx`. -/
theorem torus_deRham_H1 :
    ∃ φ : (Ω[L⁄k] ⧸ LinearMap.range (KaehlerDifferential.D k L).toLinearMap) ≃ₗ[k] k,
      φ (Submodule.Quotient.mk ((LaurentPolynomial.T (-1) : L) • KaehlerDifferential.D k L
        (LaurentPolynomial.T 1 : L))) = 1 :=
  deRham_H1_aux (CyclotomicField 6 ℚ)

section ComparisonFails

/-- If a two-term complex `X₀ ⟶ X₁` placed in degrees `0, 1` is exact in degree `1`, then
its differential is an epimorphism. -/
private theorem epi_of_double_exactAt {A : Type*} [Category A] [Abelian A] {X₀ X₁ : A}
    (f : X₀ ⟶ X₁) (hrel : (ComplexShape.up ℕ).Rel 0 1)
    (hex : (HomologicalComplex.double f hrel).ExactAt 1) : Epi f := by
  have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 ((ComplexShape.up ℕ).prev_eq' hrel)
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))] at hex
  have hg : ((HomologicalComplex.double f hrel).sc' 0 1 2).g = 0 :=
    HomologicalComplex.double_d_eq_zero₁ f hrel 1 2 (by norm_num)
  rw [ShortComplex.exact_iff_epi _ hg] at hex
  have hf : ((HomologicalComplex.double f hrel).sc' 0 1 2).f =
      (HomologicalComplex.doubleXIso₀ f hrel).hom ≫ f ≫
        (HomologicalComplex.doubleXIso₁ f hrel h01).inv :=
    HomologicalComplex.double_d f hrel h01
  rw [hf] at hex
  have h1 : Epi (f ≫ (HomologicalComplex.doubleXIso₁ f hrel h01).inv) :=
    epi_of_epi (HomologicalComplex.doubleXIso₀ f hrel).hom _
  have h2 := epi_comp (f ≫ (HomologicalComplex.doubleXIso₁ f hrel h01).inv)
    (HomologicalComplex.doubleXIso₁ f hrel h01).hom
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h2

/-- A complex of `ℋ`-modules which is isomorphic in `D(ℋ)` to a module placed in degree `0`
has no cohomology in degree `1`. -/
private theorem isZero_homology_one_of_single_iso (M : ModuleCat.{0} Habiro)
    (K : CochainComplex (ModuleCat.{0} Habiro) ℤ)
    (e : (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj M ≅
      DerivedCategory.Q.obj K) : IsZero (K.homology 1) := by
  have h1 : IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} Habiro) 0).obj M).homology 1) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M 1 (by norm_num)
  have e1 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Habiro) 1).app
    ((CochainComplex.singleFunctor (ModuleCat.{0} Habiro) 0).obj M)
  have e2 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Habiro) 1).app K
  have e3 := (DerivedCategory.homologyFunctor (ModuleCat.{0} Habiro) 1).mapIso
    (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Habiro) 0).app M).symm ≪≫ e)
  exact h1.of_iso (e2.symm ≪≫ e3.symm ≪≫ e1)

end ComparisonFails

/-- Paper: Complete Remark I.3.1.3.3 (related calculation). Earlier formulation in ADII Theorem 10.2.1, p. 33. The comparison (10.2.1) fails on the torus: for no
derived cyclotomic completion `C = C_ℋ(A)` is `C ⊗ᴸ_ℋ k` isomorphic to the de Rham
complex of `Spec(A ⊗_ℤ k)/k`, even as complexes of `ℋ`-modules. -/
theorem torus_comparison_fails {C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData torus) C) :
    IsEmpty (zetaSixFibre C ≅
      DerivedCategory.Q.obj (torusDeRham.extend ComplexShape.embeddingUpNat)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e₀⟩ := torus_fibre hC
  have hX : IsZero ((torusDeRham.extend ComplexShape.embeddingUpNat).homology 1) :=
    isZero_homology_one_of_single_iso _ _ (e₀.symm ≪≫ e)
  have hex : torusDeRham.ExactAt 1 :=
    (HomologicalComplex.extend_exactAt_iff torusDeRham ComplexShape.embeddingUpNat
      (j := 1) (j' := 1) rfl).mp ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hX)
  have hepi := epi_of_double_exactAt _ _ hex
  have hsurj : Function.Surjective (KaehlerDifferential.D k L) :=
    (ModuleCat.epi_iff_surjective _).mp hepi
  obtain ⟨φ, hφ⟩ := torus_deRham_H1
  obtain ⟨f, hf⟩ := hsurj ((LaurentPolynomial.T (-1) : L) • KaehlerDifferential.D k L
    (LaurentPolynomial.T 1 : L))
  have hzero : (Submodule.Quotient.mk ((LaurentPolynomial.T (-1) : L) • KaehlerDifferential.D k L
      (LaurentPolynomial.T 1 : L)) :
      Ω[L⁄k] ⧸ LinearMap.range (KaehlerDifferential.D k L).toLinearMap) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨f, hf⟩
  rw [hzero, map_zero] at hφ
  exact zero_ne_one hφ

/-! ### Steps of the proof of Theorem 10.2.1 -/

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33. The scalar `t = Φ₆(q)` is regular on the
actual fractional algebra `B` of a finite toric presentation. -/
theorem fractional_cyclotomic_six_regular {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    IsSMulRegular (U.toAmbient.Bf U.J) (algebraMap S P[e] (Polynomial.cyclotomic 6 ℤ)) := by
  sorry

/-- Paper: ADII Theorem 10.2.1 (proof), p. 33, also used in Proposition 10.3.1, p. 34.
At a root of unity `ζ_m` whose order `m > 1` is not a prime power, every prime-power
cyclotomic denominator is a unit, and `B ⊗_S k_m = P ⊗_S k_m`: the natural map is
bijective. The paper states the case `m = 6` in the proof of Theorem 10.2.1. -/
theorem fractional_baseChange_bijective {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (m : ℕ) [NeZero m] (hm : 1 < m) (hnp : ¬ IsPrimePow m) :
    letI := (evalZeta m).toAlgebra
    letI : Algebra S (U.toAmbient.Bf U.J) :=
      ((algebraMap P[e] (U.toAmbient.Bf U.J)).comp (algebraMap S P[e])).toAlgebra
    let f : P[e] →ₐ[S] U.toAmbient.Bf U.J :=
      { algebraMap P[e] (U.toAmbient.Bf U.J) with commutes' := fun _ => rfl }
    Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id (CyclotomicField m ℚ) (CyclotomicField m ℚ)) f) := by
  sorry

/-! ### The remark after Theorem 10.2.1 -/

/-- Paper: ADII §10.2, p. 34. The identity `Φ₆ = 1 + qh`. -/
theorem cyclotomic_six_eq : Polynomial.cyclotomic 6 ℤ = 1 + Polynomial.X * h := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := 6) (by norm_num) ℤ
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, Polynomial.cyclotomic_one,
    Polynomial.cyclotomic_two, Polynomial.cyclotomic_three] at hprod
  have hne : ((Polynomial.X - 1) * ((Polynomial.X + 1) *
      (Polynomial.X ^ 2 + Polynomial.X + 1)) : Polynomial ℤ) ≠ 0 := by
    rw [← Polynomial.cyclotomic_one ℤ, ← Polynomial.cyclotomic_two ℤ,
      ← Polynomial.cyclotomic_three ℤ]
    exact mul_ne_zero (Polynomial.cyclotomic_ne_zero 1 ℤ)
      (mul_ne_zero (Polynomial.cyclotomic_ne_zero 2 ℤ) (Polynomial.cyclotomic_ne_zero 3 ℤ))
  refine mul_left_cancel₀ hne ?_
  rw [h]
  linear_combination hprod

/-- Paper: ADII §10.2, p. 34. The rational orders decrease. -/
theorem OrderRing.F_antitone' {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R]
    [Algebra S R] {U : Presentation P R} {A : CommAlgCat.{0} P} (X : OrderRing U A) :
    Antitone X.F := by
  intro i j hij
  cases X with
  | onD V =>
      rw [rationalOrder, rationalOrder]
      exact Ideal.comap_mono (Ideal.pow_le_pow_right hij)
  | onB V =>
      have hF : ∀ n, (OrderRing.onB V).F n =
          ((OrderRing.onD V).F n).comap (toCompletion V.B).toRingHom := fun n => by
        cases n with
        | zero => exact Ideal.comap_top.symm
        | succ n => rfl
      rw [hF, hF, rationalOrder, rationalOrder]
      exact Ideal.comap_mono (Ideal.comap_mono (Ideal.pow_le_pow_right hij))
  | localD V poly =>
      rw [local_rationalOrder, local_rationalOrder]
      exact Ideal.comap_mono (Ideal.pow_le_pow_right hij)
  | localB V poly =>
      have hF : ∀ n, (OrderRing.localB U poly).F n = ((OrderRing.localD U poly).F n).comap
          (toCompletion (U.toAmbient.Bf U.J)).toRingHom := fun n => by
        cases n with
        | zero => exact Ideal.comap_top.symm
        | succ n => rfl
      rw [hF, hF, local_rationalOrder, local_rationalOrder]
      exact Ideal.comap_mono (Ideal.comap_mono (Ideal.pow_le_pow_right hij))

/-- Paper: ADII §10.2, p. 34. The system of rational-order ideals `F^n B`. -/
@[expose] def FSystem {P : Type} [CommRing P] [Algebra S P] {R : Type} [CommRing R]
    [Algebra S R] {U : Presentation P R} {A : CommAlgCat.{0} P} (X : OrderRing U A) :
    Masullo.System A :=
  ⟨X.F, OrderRing.F_antitone' X⟩

section GeometricSeries

/-- Geometric series in a tower limit: if `u ^ n` lies in the `n`-th ideal for every `n`,
then `1 - u` is invertible in the limit, with inverse the compatible residues of the
partial sums `∑_{j<n} u^j`. -/
private theorem isUnit_of_one_sub_of_pow_mem {R : Type*} [CommRing R] (F : Masullo.System R)
    (u : R) (hu : ∀ n, u ^ n ∈ F.level n) : IsUnit (F.of (1 - u)) := by
  let y : F.limit := ⟨fun n => Ideal.Quotient.mk _ (∑ j ∈ Finset.range n, u ^ j), by
    unfold Masullo.System.limit
    rw [TauCeti.mem_ringTowerLimit]
    intro n
    rw [Masullo.System.step, Ideal.Quotient.factor_mk, Finset.sum_range_succ, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hu n), add_zero]⟩
  refine IsUnit.of_mul_eq_one y (Subtype.ext (funext fun n => ?_))
  change Ideal.Quotient.mk _ (1 - u) * Ideal.Quotient.mk _ (∑ j ∈ Finset.range n, u ^ j) = 1
  rw [← map_mul, mul_neg_geom_sum, map_sub, map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr (hu n), sub_zero]

end GeometricSeries

/-- Paper: ADII §10.2, p. 34. Even dropping the factor `d_n`: since `h^n ∈ F^n B` and
`Φ₆ = 1 + qh`, the scalar `Φ₆` is invertible in `lim_n B/F^n B`. -/
theorem cyclotomic_six_isUnit_FLimit {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    IsUnit ((FSystem U.fractional).of
      (algebraMap P[e] _ (algebraMap S P[e] (Polynomial.cyclotomic 6 ℤ)))) := by
  have hΦ : algebraMap P[e] (U.toAmbient.Bf U.J)
      (algebraMap S P[e] (Polynomial.cyclotomic 6 ℤ)) =
      1 - (-algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] Polynomial.X)) *
        algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] h) := by
    rw [cyclotomic_six_eq, map_add, map_add, map_one, map_one, map_mul, map_mul]
    ring
  rw [hΦ]
  refine isUnit_of_one_sub_of_pow_mem (FSystem U.fractional) _ fun n => ?_
  rw [mul_pow]
  exact Ideal.mul_mem_left _ _ (h_pow_mem_F U.fractional n)

end Masullo.ADII.Hab
