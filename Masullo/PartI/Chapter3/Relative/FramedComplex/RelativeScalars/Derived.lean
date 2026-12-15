module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.DiagonalFibre.Principal
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1 and (9.3.1), pp. 26–27. Complete, Theorem
I.3.5.5.1 and (I.3.5.5.2), pp. 107–108. Regularity of h on the expanded
coefficients descends to the actual normalized terms. This computes the
canonical derived extension comparison at the augmentation and after
rationalization at every precision. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal

open CategoryTheory Hab RelativeNerve
open scoped TensorProduct Simplicial

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "hA" => algebraMap S (A) h
local notation "hQ" => algebraMap S (RQ) h
local notation "emb" => ComplexShape.embeddingUpNat

section

variable (R) in
private def polynomialEquiv : (RQ) ≃+* Polynomial R :=
  ((Algebra.TensorProduct.comm ℤ S R).trans (polyEquivTensor ℤ R).symm).toRingEquiv

private theorem polynomialEquiv_tmul (s : S) (x : R) :
    polynomialEquiv R (s ⊗ₜ[ℤ] x) = x • s.map (algebraMap ℤ R) := rfl

variable (R) in
private theorem polynomialEquiv_h :
    polynomialEquiv R hQ = Polynomial.X - Polynomial.C (1 : R) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    polynomialEquiv_tmul, one_smul, h, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, Polynomial.C_1]

variable (R) in
/-- Multiplication by the parameter is injective even for an arbitrary
constant ring. The polynomial is monic before completion. -/
theorem parameter_regular : IsRegular hA := by
  rw [IsScalarTower.algebraMap_apply S (RQ) (A)]
  apply IsRegular.adicCompletion
  apply (Commute.isRegular_iff (fun _ => Commute.all _ _)).mpr
  intro x y hxy
  apply (polynomialEquiv R).injective
  apply (Polynomial.monic_X_sub_C (1 : R)).isRegular.left
  rw [← polynomialEquiv_h]
  exact (map_mul (polynomialEquiv R) _ x).symm.trans
    ((congrArg (polynomialEquiv R) hxy).trans (map_mul _ _ y))

/-- On constant coefficients the augmentation is the identity. -/
theorem constAug_constIncl (r : R) : constAug R (constIncl R r) = r := by
  change (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ => Commute.all _ _)) ((1 : S) ⊗ₜ[ℤ] r) = r
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.id_apply]

private theorem constAug_eval (x : A) (y : RQ)
    (hy : Ideal.Quotient.mk (Ideal.span {hQ}) y = AdicCompletion.evalOneₐ _ x) :
    constAug R x = (polynomialEquiv R y).eval 1 := by
  dsimp only [constAug, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← hy]
  change (Algebra.TensorProduct.lift (Polynomial.aeval (1 : R)) (AlgHom.id ℤ R)
    (fun _ _ => Commute.all _ _)) y = _
  clear hy
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, Polynomial.eval_add, hx, hy]
  | tmul s r =>
    rw [polynomialEquiv_tmul, Polynomial.eval_smul, Polynomial.eval_map, smul_eq_mul, mul_comm]
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, Polynomial.aeval_def]

variable (R) in
/-- In the completed tensor-product model of R⟦h⟧, evaluation at q = 1
has kernel exactly (h). -/
theorem ker_constAug :
    RingHom.ker (constAug R) = Ideal.span {hA} := by
  have hker : RingHom.ker (AdicCompletion.evalOneₐ (Ideal.span {hQ})).toRingHom =
      Ideal.span {hA} := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
      Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply S (RQ) (A)]
  ext x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ (Ideal.span {hQ}) x)
  rw [← hker, RingHom.mem_ker, RingHom.mem_ker, constAug_eval x y hy,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← hy, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, ← map_dvd_iff (polynomialEquiv R), polynomialEquiv_h,
    Polynomial.dvd_iff_isRoot]
  rfl

end

/-- The special parameter acts on the relative nerve through the original
Habiro parameter, including in degree zero. -/
theorem relativeNerve_h_smul (E : Sm) (a : SimplexCategory)
    (x : ((relativeNerve F).obj E).obj a) :
    hA • x = H • (show ((expandedNerve F).obj E).obj a from x) := by
  have he : ground R H = hA := by
    rw [ground_of, ← IsScalarTower.algebraMap_apply]
  rw [Algebra.smul_def, relativeNerve_algebraMap, ← he, scalars_ground]
  exact (Algebra.smul_def H (show ((expandedNerve F).obj E).obj a from x)).symm

/-- Regularity on the relative coefficients follows from the filtered
nerve and its actual completion map. -/
theorem relativeNerve_regular (E : Sm) (a : SimplexCategory) :
    IsSMulRegular (((relativeNerve F).obj E).obj a) hA := by
  intro x y he
  exact (expand_reduction _ (nerve_regular F E a)).right
    ((relativeNerve_h_smul F E a x).symm.trans (he.trans (relativeNerve_h_smul F E a y)))

/-- The joint kernels inherit regularity in every degree. -/
theorem relativeComplex_regular (E : Sm) (n : ℕ) :
    IsSMulRegular (((relativeComplex F).obj E).X n) hA := by
  let e := HomologicalComplex.Hom.isoApp ((relativeNormalizationIso F).app E) n
  apply (e.toLinearEquiv.isSMulRegular_congr hA).mp
  intro x y he
  exact Subtype.ext (relativeNerve_regular F E ⦋n⦌ (congrArg Subtype.val he))

/-- The extension by zero used for localization is termwise h-regular. -/
theorem relativeComplex_extend_regular (E : Sm) (j : ℤ) :
    IsSMulRegular ((((relativeComplex F).obj E).extend (emb)).X j) hA := by
  let K := (relativeComplex F).obj E
  by_cases hj : ∃ i, (emb).f i = j
  · obtain ⟨i, hi⟩ := hj
    exact ((K.extendXIso (emb) hi).toLinearEquiv.isSMulRegular_congr hA).mpr
      (relativeComplex_regular F E i)
  · have : Subsingleton ((K.extend (emb)).X j) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X (emb) j (fun i hi => hj ⟨i, hi⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. The fourth conjunct of
`IsRelativeComplexModel` for the strict affine representative. -/
theorem relativeComplex_constAug_comparison (E : Sm) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (constAug R)).comparison.app
      (((relativeComplex F).obj E).extend (emb))) := by
  let e := RingHom.quotientKerEquivOfSurjective
    (show Function.Surjective (constAug R) from fun r => ⟨constIncl R r, constAug_constIncl r⟩)
  exact isIso_baseChange_comparison_comp_flat (Ideal.Quotient.mk (RingHom.ker (constAug R)))
    e.toRingHom (.of_bijective e.bijective) _
    (Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ (ker_constAug R)
      (parameter_regular R) _ (relativeComplex_extend_regular F E))

/-- The same comparison is invertible at all integral precisions,
including the zero quotient at m = 0. -/
theorem relativeComplex_precision_comparison (m : ℕ) (E : Sm) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0}
      (Ideal.Quotient.mk (Ideal.span {hA} ^ m))).comparison.app
        (((relativeComplex F).obj E).extend (emb))) :=
  Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _
    (Ideal.span_singleton_pow _ _) ((parameter_regular R).pow m) _
    (fun j => (relativeComplex_extend_regular F E j).pow m)

/-- Paper: Complete (I.3.5.5.2), p. 108. The derived-to-ordinary comparison
required in `RationalDiagrams` for every rational precision. -/
theorem relativeComplex_ratPrecMap_comparison (m : ℕ) (E : Sm) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} (ratPrecMap R m)).comparison.app
      (((relativeComplex F).obj E).extend (emb))) := by
  let B := (A) ⧸ (Ideal.span {hA} ^ m)
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hg : (algebraMap B (B ⊗[ℤ] ℚ)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  exact isIso_baseChange_comparison_comp_flat (Ideal.Quotient.mk _) _ hg _
    (relativeComplex_precision_comparison F m E)

end Masullo.ADII.Scholze.RelativeTotal
