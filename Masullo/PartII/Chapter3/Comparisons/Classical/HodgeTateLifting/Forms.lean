module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateSpanning
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The comparison in degrees zero and one, and regularity on all source
modules, by finite projectivity before completion. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HomologicalComplex HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Scalars

variable {S X : Type u} [CommRing S] [CommRing X] [Algebra S X] (p : ℕ)
local notation:max "I" T:arg => Ideal.span {(p : T)}
local notation "T" => AdicCompletion (I X) X

private theorem completion_bijective (f : AdicCompletion (I S) X →ₗ[S] T)
    (hf : ∀ x, f (AdicCompletion.of (I S) X x) = algebraMap X T x) :
    Function.Bijective f := by
  have : IsAdicComplete (I S) (AdicCompletion (I S) X) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have : IsAdicComplete (I S) T := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := T), Ideal.map_span,
      Set.image_singleton, map_natCast]
    exact HodgeTateZero.complete_hat _ _
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply (IsHausdorff.eq_iff_smodEq («I» := I S)).mpr
    intro n
    obtain ⟨y,z,hz⟩ := approximate (p : S) x n
    have hy : y ∈ (I X) ^ n := by
      apply (AdicCompletion.algebraMap_mem_map_pow_iff n).mp
      rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
        Ideal.mem_span_singleton, ← hf, show AdicCompletion.of (I S) X y = x - (p : S)^n • z
          by rw [← hz, sub_sub_cancel], map_sub, hx, zero_sub, map_smul, Algebra.smul_def,
        map_pow, map_natCast]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
    obtain ⟨w,rfl⟩ := hy
    rw [show (p : X)^n * w = (p : S)^n • w by rw [Algebra.smul_def,map_pow,map_natCast],
      map_smul] at hz
    rw [SModEq.zero, sub_eq_iff_eq_add.mp hz, ← smul_add]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial
  apply surjective_of_mkQ_comp_surjective («I» := I S)
  intro z
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x,hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    («I» := I X) (Submodule.fg_span_singleton _) 1 y
  rw [pow_one,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.mem_span_singleton] at hx
  obtain ⟨w,hw⟩ := hx
  refine ⟨AdicCompletion.of (I S) _ x, Eq.symm ?_⟩
  rw [LinearMap.comp_apply, hf, ← sub_eq_zero, ← map_sub, hw,
    show (p : T) * w = (p : S) • w by rw [Algebra.smul_def,map_natCast]]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)

end Scalars

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "j" => RingHom.comp π (algebraMap A B)
local notation "Y" => adamsPullback G R p
local notation "r" => pullbackCoordinate G R p
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation "m" n:arg => Marking.mark (MarkedDiagram.point D ⦋n⦌)
local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => KaehlerDifferential A₀ R
local notation "F" n:arg => C ⊗[A₀] (⋀[R]^n Ω)
local notation "W" n:arg => AdicCompletion P (F n)

/-- The normalized power of the dual line and the identification of
derived and quotient cohomology both preserve bijectivity. -/
theorem comparison_bijective_iff_continuous (hD : D.IsAdamsDiagonal) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD n) ↔ Function.Bijective (continuous D hD n) := by
  let := (completedResidue G p).toAlgebra
  let e := (diagonalFibreHomologyIso D n).toLinearEquiv
  have he : e ∘ comparison D hD n = continuous D hD n ∘ untwist R N p n :=
    funext (comparison_untwist D hD n)
  exact (e.bijective.of_comp_iff' (comparison D hD n)).symm.trans
    ((iff_of_eq (congrArg Function.Bijective he)).trans
      (Function.Bijective.of_comp_iff _ (untwist R N p n).bijective))

section LowDegrees

private theorem continuous_empty (hD : D.IsAdamsDiagonal) (t : R) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    continuous D hD 0 (AdicCompletion.of P _ (1 ⊗ₜ[A₀]
      ((exteriorPower.zeroEquiv R Ω).symm t))) = structureMap D (r t) := by
  let := (completedResidue G p).toAlgebra
  let v : Fin 0 → R := Fin.elim0
  have he : (exteriorPower.zeroEquiv R Ω).symm t =
      t • exteriorPower.ιMulti R 0 (fun i => KaehlerDifferential.D A₀ R (v i)) := by
    apply (exteriorPower.zeroEquiv R Ω).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, mul_one]
  rw [he, continuous_apply, symbol_apply, products_zero, ← structure_cup]
  exact cup_unit D 0 _

private theorem continuous_zero_bijective (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (continuous D hD 0) := by
  let := (completedResidue G p).toAlgebra
  let X := C ⊗[A₀] R
  let α := algebraMap X (AdicCompletion (Ideal.span {(p.val : X)}) X)
  let e := ((exteriorPower.zeroEquiv R Ω).symm.restrictScalars A₀).baseChange A₀ C _ _
  let b := (AdicCompletion.congr P e).restrictScalars C
  let g := LinearEquiv.ofBijective (structureMap D) (structureMap_bijective D hD)
  let f := g.symm.toLinearMap.comp ((continuous D hD 0).comp b.toLinearMap)
  suffices Function.Bijective f from
    (Function.Bijective.of_comp_iff _ b.bijective).mp (g.symm.bijective.of_comp_iff' _ |>.mp this)
  apply completion_bijective p.val
  intro x
  change f (AdicCompletion.of P _ x) = α x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add]
    rfl
  | tmul c t =>
    have hv : f (AdicCompletion.of P _ (1 ⊗ₜ[A₀] t)) = r t := by
      apply g.injective
      change g (g.symm (continuous D hD 0 (AdicCompletion.of P _
        (1 ⊗ₜ[A₀] ((exteriorPower.zeroEquiv R Ω).symm t))))) = _
      rw [LinearEquiv.apply_symm_apply]
      exact continuous_empty D hD t
    have ha : algebraMap C Y c = α (algebraMap C X c) :=
      IsScalarTower.algebraMap_apply C X (AdicCompletion (Ideal.span {(p.val : X)}) X) c
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, hv,
      Algebra.smul_def, ha, Algebra.smul_def, map_mul]
    rfl

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Bijectivity of the actual cup
comparison on the empty wedge, using the marked structure map. -/
theorem comparison_zero_bijective (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD 0) := by
  let := (completedResidue G p).toAlgebra
  exact (comparison_bijective_iff_continuous D hD 0).mpr (continuous_zero_bijective D hD)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The degree-one case is precisely
the twisted comparison proved by integration on the closed fibre. -/
theorem comparison_one_bijective (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD 1) := by
  let := (completedResidue G p).toAlgebra
  rw [comparison_one]
  exact HodgeTateForms.comparison_bijective D hD

end LowDegrees

section Regular

private theorem completion_projective_regular {k R S M : Type u}
    [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Module.Finite R M] [Module.Projective R M] (s a : S)
    (hr : IsSMulRegular (AdicCompletion (Ideal.span {s}) (S ⊗[k] R)) a) :
    IsSMulRegular (AdicCompletion (Ideal.span {s}) (S ⊗[k] M)) a := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := Pi.basisFun R (Fin n)
  let l (i : Fin n) := (e.coord i).comp g
  let b (i : Fin n) := f (e i)
  have hs (v : M) : ∑ i, l i v • b i = v := by
    have h := congrArg f (e.sum_repr (g v))
    rw [map_sum, ← LinearMap.comp_apply, hfg, LinearMap.id_apply] at h
    simp only [map_smul] at h
    exact h
  let I := Ideal.span {s}
  let c (i : Fin n) := (AdicCompletion.map I
    (((l i).restrictScalars k).baseChange S)).restrictScalars S
  let d (i : Fin n) := (AdicCompletion.map I
    (((LinearMap.toSpanSingleton R M (b i)).restrictScalars k).baseChange S)).restrictScalars S
  have : IsAdicComplete I (AdicCompletion I (S ⊗[k] M)) :=
    AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have eq : ∑ i, (d i).comp (c i) = LinearMap.id := by
    apply completedTensor_ext s
    intro x
    rw [LinearMap.sum_apply,LinearMap.id_apply]
    change ∑ i, AdicCompletion.of I _ ((1 : S) ⊗ₜ[k] (l i x • b i)) = _
    rw [← map_sum, ← TensorProduct.tmul_sum, hs]
  intro x y h
  have hc (i : Fin n) : c i x = c i y := by
    apply hr
    change a • c i x = a • c i y
    rw [← map_smul, ← map_smul]
    exact congrArg (c i) h
  rw [← LinearMap.id_apply (R := S) x, ← LinearMap.id_apply (R := S) y, ← eq]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,hc]

/-- On every completed exterior power the image of a regular generator
of the original ideal is regular. The mark embeds functions in degree
zero, and projectivity gives a finite family of tests by functions. -/
theorem forms_regular (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    IsSMulRegular (W n) (j h) := by
  let := (completedResidue G p).toAlgebra
  have : Algebra.Smooth A₀ R := V.smooth
  have : Module.Projective R Ω := Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective R (⋀[R]^n Ω) := exteriorPower.instProjective n
  apply completion_projective_regular (R := R)
  let t := ((exteriorPower.zeroEquiv R Ω).symm.restrictScalars A₀).baseChange A₀ C _ _
  let e := (AdicCompletion.congr P t).restrictScalars C ≪≫ₗ completedZeroFormsEquiv G R p
  have hr : IsSMulRegular (Q 0) (j h) := (isSMulRegular_algebraMap_iff (Q 0)).mp
    (HodgeTateZero.diagonal_quotient_parameter D hD ⦋0⦌ h hh hI)
  have hm (x : Y) : (m 0) (j h • x) = j h • (m 0) x := by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    exact congrArg (· * (m 0) x) ((D.point ⦋0⦌).over _)
  intro x y he
  apply e.injective
  apply adams_mark_injective D hD
  apply hr
  change j h • (m 0) (e x) = j h • (m 0) (e y)
  rw [← hm, ← hm, ← map_smul, ← map_smul]
  exact congrArg (fun z => (m 0) (e z)) he

end Regular

end Masullo.ADIV.PrimeComparison.HodgeTateCup
