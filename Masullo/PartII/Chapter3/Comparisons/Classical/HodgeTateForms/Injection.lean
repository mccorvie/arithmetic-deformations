module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateForms.Projective
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Principal

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32. The Bockstein map is injective
after completion, and the quotient by its image is separated. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateForms

open CategoryTheory HomologicalComplex
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Lifting

variable {S U Q : Type u} [CommRing S] [AddCommGroup U] [Module S U]
    [AddCommGroup Q] [Module S Q] (a : S) (f : U →ₗ[S] Q)

private theorem reflect_powers (hr : IsSMulRegular Q a)
    (hf : ∀ x, (∃ v, f x = a • v) → ∃ y, x = a • y) (n : ℕ) :
    ∀ x, (∃ v, f x = a ^ n • v) → ∃ y, x = a ^ n • y := by
  induction n with
  | zero => exact fun x _ => ⟨x, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    rintro x ⟨v,hv⟩
    rw [pow_succ', mul_smul] at hv
    obtain ⟨y,rfl⟩ := hf x ⟨_,hv⟩
    rw [map_smul] at hv
    obtain ⟨w,rfl⟩ := ih y ⟨v,hr hv⟩
    exact ⟨w, by rw [pow_succ', mul_smul]⟩

private theorem injective_complete [IsHausdorff (Ideal.span {a}) U]
    (hr : IsSMulRegular Q a)
    (hf : ∀ x, (∃ v, f x = a • v) → ∃ y, x = a • y) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {a})).mpr
  intro n
  obtain ⟨w,rfl⟩ := reflect_powers a f hr hf n x ⟨0, by rw [hx, smul_zero]⟩
  rw [SModEq.zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial

private theorem quotient_regular (hr : IsSMulRegular Q a)
    (hf : ∀ x, (∃ v, f x = a • v) → ∃ y, x = a • y) :
    IsSMulRegular (Q ⧸ LinearMap.range f) a := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  obtain ⟨v,rfl⟩ := (LinearMap.range f).mkQ_surjective z
  rw [← map_smul] at hz
  obtain ⟨x,hx⟩ := (LinearMap.exact_map_mkQ_range f _).mp hz
  obtain ⟨w,rfl⟩ := hf x ⟨v,hx⟩
  rw [map_smul] at hx
  exact (LinearMap.exact_map_mkQ_range f _).mpr ⟨w,hr hx⟩

end Lifting

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes}
    (D : MarkedDiagram N V p)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "C" => B ⧸ J
local notation "K" => Functor.obj (affineCochains C) (D.algebras ⋙ cartierFibre J)
local notation "j" => RingHom.comp (Ideal.Quotient.mk J) (algebraMap A B)
local notation "M" => ModuleCat.carrier (opcycles (K) 1)
local notation "i₁" => ModuleCat.Hom.hom (homologyι (K) 1)
local notation "I" => Ideal.span {(p.val : C)}
local notation "Ω" => ⋀[R]^1 (KaehlerDifferential A₀ R)
local notation "W" => AdicCompletion I (C ⊗[A₀] Ω)

include N in
/-- The two adic topologies on modules agree over the Cartier base. -/
theorem parameter_complete (h : A) (hI : G.I = Ideal.span {h}) (Z : Type u)
    [AddCommGroup Z] [Module C Z] [IsAdicComplete I Z] :
    IsAdicComplete (Ideal.span {j h}) Z := by
  obtain ⟨hp,hh⟩ := parameter_dvd (N := N) (p := p) h hI
  apply IsAdicComplete.of_pow_le_of_pow_le («I» := I) (k := p.val) (l := 1)
  · rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  · rwa [pow_one, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The oriented comparison detects
divisibility by every power of a regular parameter. -/
theorem oriented_reflects_powers (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    ∀ x : W, (∃ v, i₁ (oriented D x) = j h ^ n • v) → ∃ y, x = j h ^ n • y := by
  let := (completedResidue G p).toAlgebra
  exact reflect_powers (j h) ((i₁).comp (oriented D)) (opcycles_regular D hD h hI hh)
    (oriented_reflects_parameter D hD h hI) n

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. Injectivity on completed
one-forms, including the case of zero prism ideal. -/
theorem oriented_injective (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Injective (oriented D) := by
  let := (completedResidue G p).toAlgebra
  rcases N.principal with hI | ⟨h,hh,hI⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨v,hv⟩ := oriented_reflects_parameter D hD 0
      (hI.trans Ideal.span_singleton_zero.symm) x ⟨0, by rw [hx, map_zero, smul_zero]⟩
    rwa [map_zero, zero_smul] at hv
  have : IsAdicComplete I W := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have := parameter_complete (N := N) (p := p) h hI W
  exact Function.Injective.of_comp (f := (i₁)) (injective_complete (j h)
    ((i₁).comp (oriented D)) (opcycles_regular D hD h hI hh)
    (oriented_reflects_parameter D hD h hI))

/-- The obstruction to expressing a cochain by a sum of boundaries
and Bockstein symbols has no parameter torsion. -/
theorem obstruction_regular (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    IsSMulRegular (M ⧸ LinearMap.range ((i₁).comp (oriented D))) (j h) := by
  let := (completedResidue G p).toAlgebra
  exact quotient_regular (j h) ((i₁).comp (oriented D)) (opcycles_regular D hD h hI hh)
    (oriented_reflects_parameter D hD h hI)

/-- The quotient of one-cochains by boundaries and completed symbols
is p-adically complete, including separatedness. -/
theorem obstruction_complete (hD : D.IsAdamsDiagonal) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    IsAdicComplete I (M ⧸ LinearMap.range ((i₁).comp (oriented D))) := by
  let := (completedResidue G p).toAlgebra
  rcases N.principal with hI | ⟨h,hh,hI⟩
  · have hp := (parameter_dvd (p := p) (N := N) 0 (hI.trans Ideal.span_singleton_zero.symm)).1
    rw [map_zero] at hp
    exact IsAdicComplete.span_singleton_of_dvd hp
  have : IsAdicComplete I W := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have := opcycles_complete D hD
  have := parameter_complete (N := N) (p := p) h hI W
  have := parameter_complete (N := N) (p := p) h hI M
  let f := (i₁).comp (oriented D)
  have : IsAdicComplete (Ideal.span {j h}) (M ⧸ LinearMap.range f) :=
    { toIsHausdorff := separated_cokernel (j h) f _ (LinearMap.exact_map_mkQ_range f)
        (Submodule.mkQ_surjective _) (obstruction_regular D hD h hI hh)
      toIsPrecomplete := IsPrecomplete.of_surjective _ _ (Submodule.mkQ_surjective _) }
  exact IsAdicComplete.span_singleton_of_dvd (parameter_dvd (p := p) (N := N) h hI).1

end Masullo.ADIV.PrimeComparison.HodgeTateForms
