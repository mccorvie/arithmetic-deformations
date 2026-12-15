module

public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.PD
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Criterion
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.Forms
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateLifting.One
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Lift
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
Exact reduction of bijectivity for the marked Adams diagonal to the PD
calculation in degrees at least two. The normalization parameter h in A
is distinct from the Cartier equation. Its image in C divides p. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory HodgeTateForms
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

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
local notation "E" => D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains C) E
local notation "U" n:arg => D.algebras.obj ⦋n⦌
local notation "Q" n:arg => (U n) ⧸ Ideal.map (algebraMap B (U n)) J
local notation "P" => Ideal.span {(p.val : C)}
local notation "Ω" => KaehlerDifferential A₀ R
local notation "F" n:arg => C ⊗[A₀] (⋀[R]^n Ω)
local notation "W" n:arg => AdicCompletion P (F n)

section Parameters

include N in
private theorem generator_cases (h : A) (hI : G.I = Ideal.span {h}) :
    h = 0 ∨ IsLeftRegular h := by
  rcases N.principal with h0 | ⟨t,ht,he⟩
  · left
    have hm : h ∈ G.I := hI.symm ▸ Ideal.mem_span_singleton_self h
    rw [h0] at hm
    exact hm
  have hm : t ∈ G.I := he.symm ▸ Ideal.mem_span_singleton_self t
  rw [hI,Ideal.mem_span_singleton] at hm
  obtain ⟨v,rfl⟩ := hm
  right
  intro x y heq
  apply ht
  change h * v * x = h * v * y
  rw [mul_comm h, mul_assoc, mul_assoc, show h*x = h*y from heq]

private theorem terms_regular (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h}) (hh : IsLeftRegular h) (n : ℕ) :
    IsSMulRegular ((K).X n) (j h) := by
  change IsSMulRegular (Q n) (j h)
  exact (isSMulRegular_algebraMap_iff (Q n)).mp
    (HodgeTateZero.diagonal_quotient_parameter D hD ⦋n⦌ h hh hI)

private theorem terms_complete (h : A) (hI : G.I = Ideal.span {h}) (n : ℕ) :
    IsAdicComplete (Ideal.span {j h}) ((K).X n) := by
  change IsAdicComplete (Ideal.span {j h}) (Q n)
  have : IsAdicComplete P (Q n) := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := Q n), Ideal.map_span,
      Set.image_singleton, map_natCast]
    exact HodgeTateZero.diagonal_quotient_complete D ⦋n⦌
  exact parameter_complete (N := N) (p := p) h hI _

end Parameters

variable (Z : CrystallineFibre G R p)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. In degree n+2 it suffices to check
spanning and independence in that degree and spanning alone in degree
n+1. For n = 0 the latter is automatic. The PD predicates are indexed
by the degree of the incoming boundary. -/
theorem comparison_bijective_of_adjacent (hD : D.IsAdamsDiagonal)
    (h : A) (hI : G.I = Ideal.span {h}) (n : ℕ)
    (hp : n ≠ 0 → PDSpans V Z n)
    (hs : PDSpans V Z (n+1)) (hi : PDIndependent V Z h (n+1)) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD (n+2)) := by
  let := (completedResidue G p).toAlgebra
  have hprev : PDSpans V Z n := by
    by_cases hz : n = 0
    · subst n
      exact pdSpans_one V Z
    exact hp hz
  have := terms_complete D h hI (n+1)
  have := terms_complete D h hI (n+2)
  have : IsAdicComplete P (W (n+2)) := AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
  have := parameter_complete (N := N) (p := p) h hI (W (n+2))
  obtain ⟨hs',hi'⟩ := closed_iff_pd D Z hD h hI (n+1)
  apply (comparison_bijective_iff_continuous D hD (n+2)).mpr
  refine bijective_of_closed (K) (j h) (n+1) (continuous D hD (n+1)) _ ?_
    ((closed_iff_pd D Z hD h hI n).1.mpr hprev) (hs'.mpr hs) (hi'.mpr hi)
  rcases generator_cases (N := N) h hI with rfl | hh
  · exact Or.inl (map_zero _)
  exact Or.inr ⟨terms_regular D hD h hI hh _, terms_regular D hD h hI hh _⟩

private theorem independent_of_comparison (hD : D.IsAdamsDiagonal)
    (h : A) (hI : G.I = Ideal.span {h}) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD (n+1)) → PDIndependent V Z h n := by
  let := (completedResidue G p).toAlgebra
  intro hf
  refine (closed_iff_pd D Z hD h hI n).2.mp
    (independentClosed_of_bijective (K) (j h) (n+1) _ ?_
      ((comparison_bijective_iff_continuous D hD _).mp hf))
  rcases generator_cases (N := N) h hI with rfl | hh
  · exact Or.inl (map_zero _)
  exact Or.inr (terms_regular D hD h hI hh _)

/-- The one-form computation supplies the independence test in degree one.
Together with `pdSpans_one` this settles both tests in that degree. -/
theorem pdIndependent_one (hD : D.IsAdamsDiagonal)
    (h : A) (hI : G.I = Ideal.span {h}) : PDIndependent V Z h 0 :=
  independent_of_comparison D Z hD h hI 0 (comparison_one_bijective D hD)

/-- Paper: Complete §II.3.8.3 (related results). Earlier formulation in ADIV Theorem 5.4.1, pp. 31–32. The converse closed-fibre tests
use the comparison only in the tested degree and the next degree. -/
theorem pd_of_comparison_bijective (hD : D.IsAdamsDiagonal)
    (h : A) (hI : G.I = Ideal.span {h}) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD (n+1)) →
    Function.Bijective (comparison D hD (n+2)) →
    PDSpans V Z n ∧ PDIndependent V Z h n := by
  let := (completedResidue G p).toAlgebra
  intro hf hg
  have hf' := (comparison_bijective_iff_continuous D hD _).mp hf
  have hg' := (comparison_bijective_iff_continuous D hD _).mp hg
  refine ⟨(closed_iff_pd D Z hD h hI n).1.mp
    (spansClosed_of_bijective (K) (j h) (n+1) _ _ ?_ hf'.2 hg'),
    independent_of_comparison D Z hD h hI n hf⟩
  rcases generator_cases (N := N) h hI with rfl | hh
  · exact Or.inl (map_zero _)
  exact Or.inr ⟨terms_regular D hD h hI hh _,forms_regular D hD h hI hh _⟩

/-- Paper: ADIV Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
On the actual marked Adams diagonal, bijectivity in every degree is
equivalent to the ordinary PD computations modulo p in degrees n+2.
Neither side assumes completeness of cohomology. -/
theorem comparison_bijective_iff_pd (hD : D.IsAdamsDiagonal)
    (h : A) (hI : G.I = Ideal.span {h}) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    (∀ n, Function.Bijective (comparison D hD n)) ↔
      ∀ n, PDSpans V Z (n+1) ∧ PDIndependent V Z h (n+1) := by
  let := (completedResidue G p).toAlgebra
  constructor
  · intro hb n
    exact pd_of_comparison_bijective D Z hD h hI (n+1) (hb _) (hb _)
  intro hp n
  match n with
  | 0 => exact comparison_zero_bijective D hD
  | 1 => exact comparison_one_bijective D hD
  | n+2 =>
    apply comparison_bijective_of_adjacent D Z hD h hI n _ (hp n).1 (hp n).2
    intro hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (hp i).1

/-- Application without any auxiliary choices. It suffices to prove the
PD statement for the chart and its prime. -/
theorem comparison_bijective_of_pd (hD : D.IsAdamsDiagonal)
    (hp : ∀ (Z : CrystallineFibre G R p) (h : A), G.I = Ideal.span {h} →
      ∀ n, PDSpans V Z (n+1) ∧ PDIndependent V Z h (n+1)) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    Function.Bijective (comparison D hD n) := by
  let := (completedResidue G p).toAlgebra
  obtain ⟨Z⟩ := crystallineFibre_exists (R := R) N p
  obtain ⟨h,hI⟩ : ∃ h : A, G.I = Ideal.span {h} := by
    rcases N.principal with e | ⟨h,_,e⟩
    · exact ⟨0,e.trans Ideal.span_singleton_zero.symm⟩
    exact ⟨h,e⟩
  exact (comparison_bijective_iff_pd D Z hD h hI).mpr (hp Z h hI) n

/-- Paper: ADIV Theorem 5.4.1, pp. 31–32, and Complete II.3.8.3.1, p. 209.
The affine equivalence for any one choice of fibre and generator satisfying
the two PD tests in degrees at least two. The underlying linear map is the
cup comparison. -/
theorem affine_hodgeTate_of_pd (hD : D.IsAdamsDiagonal) (h : A)
    (hI : G.I = Ideal.span {h})
    (hp : ∀ n, PDSpans V Z (n+1) ∧ PDIndependent V Z h (n+1)) (n : ℕ) :
    letI : Algebra A₀ C := (completedResidue G p).toAlgebra
    let L := linePower (ModuleCat.of C (Ideal.Cotangent J)) (-(n : ℤ))
    Nonempty ((W n ⊗[C] L) ≃ₗ[C]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} C) (n : ℤ)).obj
        ((scalarExtension π).obj (affineComplex D.algebras)) : ModuleCat.{u} C)) := by
  let := (completedResidue G p).toAlgebra
  exact ⟨LinearEquiv.ofBijective (comparison D hD n)
    ((comparison_bijective_iff_pd D Z hD h hI).mpr hp n)⟩

end Masullo.ADIV.PrimeComparison.HodgeTateCup
