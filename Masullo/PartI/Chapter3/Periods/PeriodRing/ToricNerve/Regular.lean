module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Joint
import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import Mathlib.RingTheory.Regular.Flat

/-! Complete I.3.5.3.1, p. 102. The pair (p,ξ) on the uncompleted
tensor and on the p-adic period envelopes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open CategoryTheory ModuleCat PrimeAction TauCeti RingTheory.Sequence
open PeriodEnvelope hiding complete
open scoped TensorProduct Pointwise Simplicial

section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (t a : A)

private theorem regular_algebra
    (ht : Function.Injective (algebraMap A B t * ·))
    (hc : ∀ x y : B, algebraMap A B a * x = algebraMap A B t * y → algebraMap A B t ∣ x) :
    PairRegular t a (ModuleCat.of A B) := by
  constructor
  · intro x y hxy
    change t • (x : B) = t • (y : B) at hxy
    rw [Algebra.smul_def, Algebra.smul_def] at hxy
    exact ht hxy
  · intro x y he
    change a • (x : B) = t • (y : B) at he
    rw [Algebra.smul_def, Algebra.smul_def] at he
    obtain ⟨z, hz⟩ := hc x y he
    exact ⟨z, hz.trans (Algebra.smul_def _ _).symm⟩

private theorem regular_both {b : B} (h : IsWeaklyRegular B [algebraMap A B t, b])
    (ha : algebraMap A B a ∣ b) :
    PairRegular t a (ModuleCat.of A B) ∧
      PairRegular t a ((complete (Ideal.span {t,a})).obj (ModuleCat.of A B)) := by
  let i := algebraMap A B
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at h
  have hr : IsSMulRegular (QuotSMulTop (i t) B) (i a) := by
    obtain ⟨y, hy⟩ := ha
    intro z w he
    apply h.2
    dsimp only at he ⊢
    rw [hy, mul_comm, mul_smul, mul_smul, he]
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, ← Submodule.ideal_span_singleton_smul,
    Ideal.smul_eq_mul, Ideal.mul_top] at hr
  have hc (x y : B) (he : i a * x = i t * y) : i t ∣ x :=
    Ideal.mem_span_singleton.mp (hr x (Ideal.mem_span_singleton.mpr ⟨y, he⟩))
  let J := Ideal.span {i a, i t}
  have he : (Ideal.span {t,a}).map i = J := by rw [Ideal.map_span, Set.image_pair, Ideal.span_pair_comm]
  refine ⟨regular_algebra t a h.1 hc, regular_iso t a (extended _ B J he).toModuleIso ?_⟩
  have ht := completed_regular (i a) (i t) h.1 hc J rfl
  apply regular_algebra
  · rw [IsScalarTower.algebraMap_apply A B (AdicCompletion J B)]
    exact ht.1
  · rw [IsScalarTower.algebraMap_apply A B (AdicCompletion J B),
      IsScalarTower.algebraMap_apply A B (AdicCompletion J B) t]
    exact ht.2

end

local notation "S" => Polynomial ℤ
local notation "P[" D "]" => MvPolynomial (Fin (Chart.vars D)) S
variable (p : Nat.Primes)
local instance factRegular : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "Env(" D ")" => CommAlgCat.of P[D] (Setup.E (Chart.setup D) p)
local notation "F(" D ")" => primeCompletion p Env(D)
local notation "j(" D ")" => factorBase p (Chart.setup D)
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "uε" => WittVector.teichmuller p.val ε
local notation "μ" => mu p.val C ε
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "I(" e ")" => Ideal.span {(p.val : Ainf), ξ(e)}
local notation "G(" e ")" => extendScalars (β(e))
local notation "M(" e "," D ")" => Functor.obj (prime p ⋙ modules Dp ⋙ G(e)) D

/-- Flat extension carries (p,h) to (p,μ) on the ordinary tensor,
so the divisor ξ of μ is regular modulo p. This is also true after
completion, with no p-inversion. -/
theorem term_regular (hε : IsRootSystem p.val C ε) (D : Chart) :
    PairRegular (p.val : Ainf) ξ(hε) M(hε,D) ∧
    PairRegular (p.val : Ainf) ξ(hε) ((complete I(hε)).obj M(hε,D)) := by
  let := (β(hε)).toAlgebra
  let := (j(D)).toAlgebra
  let i := algebraMap Ainf (Ainf ⊗[Dp] F(D))
  let k := (Algebra.TensorProduct.includeRight (R := Dp) (A := Ainf) (B := F(D))).toRingHom
  have : Module.Flat Dp Ainf := padicBase_flat p C ε hε
  have hk : k.Flat := by
    have h₁ : (algebraMap F(D) (F(D) ⊗[Dp] Ainf)).Flat :=
      RingHom.flat_algebraMap_iff.mpr inferInstance
    have he : k = (Algebra.TensorProduct.comm Dp F(D) Ainf).toRingHom.comp
        (algebraMap F(D) (F(D) ⊗[Dp] Ainf)) := RingHom.ext fun _ => rfl
    rw [he]
    exact h₁.comp (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm Dp F(D) Ainf).bijective)
  have hr : IsWeaklyRegular (Ainf ⊗[Dp] F(D)) [k (p.val : F(D)), k (j(D) PowerSeries.X)] := by
    let := k.toAlgebra
    have : Module.Flat F(D) (Ainf ⊗[Dp] F(D)) := hk
    exact (factor_pair p D.setup).of_flat («S» := Ainf ⊗[Dp] F(D))
  have he : i (β(hε) PowerSeries.X) = k (j(D) PowerSeries.X) :=
    RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := Dp) (A := Ainf) (B := F(D))) PowerSeries.X
  rw [map_natCast, ← he, periodPadicBase_X, ← map_natCast i] at hr
  exact regular_both (p.val : Ainf) ξ(hε) hr (map_dvd i ⟨_, (xi_spec p.val C ε hε).symm⟩)

end Masullo.ADII.Scholze.ToricNerve
