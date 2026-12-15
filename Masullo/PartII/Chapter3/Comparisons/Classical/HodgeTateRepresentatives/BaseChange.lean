module

public import Masullo.PartII.Chapter3.PrimewiseComparison.Lift
public import StacksFrontier.RingTheory.DeRham.Complex
import StacksFrontier.RingTheory.DeRham.PolynomialHomotopy

/-! Reduction of the ordinary de Rham complex, including the differential
and the individual Cartier wedges, by base change along S → S/p. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateCup

open CategoryTheory KaehlerDifferential exteriorPower
open scoped Pointwise TensorProduct

universe u

variable (S L : Type u) [CommRing S] [CommRing L] [Algebra S L] (p : ℕ)
local notation "k" => S ⧸ Ideal.span {(p : S)}
local notation "Y" => Functor.obj (Functor.mapHomologicalComplex
  (scalarReduction (p : S)) (ComplexShape.up ℕ)) (deRhamComplex S L)
local notation:max "π" n:arg => Submodule.mkQ ((p : S) • (⊤ : Submodule S (⋀[L]^n Ω[L⁄S])))

variable (T : Type u) [CommRing T] [Algebra S T] [Algebra (S ⧸ Ideal.span {(p : S)}) T] [Algebra L T]
    [IsScalarTower S (S ⧸ Ideal.span {(p : S)}) T] [IsScalarTower S L T]
    [Algebra.IsPushout S (S ⧸ Ideal.span {(p : S)}) L T]
local notation:max "Ω₀" n:arg => (⋀[T]^n Ω[T⁄k])
local notation "r" => algebraMap L T
local notation "δ" => deRhamDifferential (A := k) (B := T)
local notation:max "ψ" n:arg => mapTower (S := T) n (KaehlerDifferential.map S k L T)

private theorem change_spec :
    (∀ n, IsBaseChange k ((ψ n).restrictScalars S)) ∧
    ∀ (n : ℕ) (ω : ⋀[L]^n Ω[L⁄S]), ψ (n+1) (deRhamDifferential n ω) = δ n (ψ n ω) :=
  isBaseChange_exteriorPower_and_deRhamDifferential_comm
    (A := S) (A' := k) (B := L) (B' := T) (fun n => ψ n) (fun n => mapTower_ιMulti n _)

/-- Base change of ordinary forms along S → S/p, with the graded
piece on the source taken in the scalar reduction functor. -/
def cartierFormsEquiv (n : ℕ) : (Y).X n ≃+ Ω₀ n :=
  ((QuotSMulTop.equivQuotTensor (p : S) (⋀[L]^n Ω[L⁄S])).trans
    (((change_spec S L p T).1 n).equiv.restrictScalars S)).toAddEquiv

local notation:max "e" n:arg => cartierFormsEquiv S L p T n

private theorem forms_mk (n : ℕ) (ω : ⋀[L]^n Ω[L⁄S]) :
    e n (π n ω) = ψ n ω := by
  change ((change_spec S L p T).1 n).equiv (1 ⊗ₜ[S] ω) = _
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

/-- The comparison with the characteristic-p fibre commutes with d. -/
theorem cartierFormsEquiv_d (n : ℕ) (ω : (Y).X n) :
    e (n+1) ((Y).d n (n+1) ω) = δ n (e n ω) := by
  obtain ⟨w,rfl⟩ := (Submodule.mkQ_surjective ((p : S) • (⊤ : Submodule S (⋀[L]^n Ω[L⁄S])))) ω
  change e (n+1) (π (n+1) ((deRhamComplex S L).d n (n+1) w)) = δ n (e n (π n w))
  rw [deRhamComplex_d, forms_mk]
  exact (forms_mk S L p T (n+1) (deRhamDifferential n w)).trans ((change_spec S L p T).2 n w)

/-- The comparison evaluates the Cartier wedge factor by factor. -/
theorem cartierFormsEquiv_wedge (n : ℕ) (a : L) (v : Fin n → L) :
    e n (π n (a • ιMulti L n (fun i => v i ^ (p-1) • D S L (v i)))) =
      r a • ιMulti T n (fun i => r (v i) ^ (p-1) • D k T (r (v i))) := by
  rw [forms_mk, map_smul, mapTower_ιMulti, ← algebraMap_smul T]
  refine congrArg (r a • ·) (congrArg (ιMulti T n) (funext fun i => ?_))
  rw [map_smul, map_D, ← algebraMap_smul T (v i ^ (p-1)), map_pow]

end Masullo.ADIV.PrimeComparison.HodgeTateCup
