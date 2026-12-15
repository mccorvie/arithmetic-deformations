module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.Submodule.Quotient

/-! Base change of the graded pieces of de Rham forms modulo a prime.
We keep the original base ring as the ring of scalars. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open KaehlerDifferential exteriorPower
open scoped TensorProduct Pointwise
universe u

variable (S L : Type u) [CommRing S] [CommRing L] [Algebra S L] (p : ℕ)
local notation "P" => Ideal.span {(p : L)}
local notation "B" => L ⧸ P
local notation "π" => Ideal.Quotient.mk P

private theorem change_one :
    Function.Bijective (mapBaseChange S L B) := by
  have hs : Function.Surjective (algebraMap L B) := Ideal.Quotient.mk_surjective
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, mapBaseChange_surjective _ _ _ hs⟩
  intro x hx
  obtain ⟨a,rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange S L B hs x).mp hx
  obtain ⟨a,rfl⟩ := Ideal.toCotangent_surjective _ a
  rw [kerCotangentToTensor_toCotangent]
  have ha : a.val ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp a.property)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp ha
  have hz : (p : B) = 0 := (map_natCast (π) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  rw [hy, ← nsmul_eq_mul, map_nsmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', nsmul_eq_mul, hz,
    zero_mul, TensorProduct.zero_tmul]

private def wedgeEquiv {R M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (a : M ≃ₗ[R] N) (q : ℕ) : (⋀[R]^q M) ≃ₗ[R] (⋀[R]^q N) :=
  { exteriorPower.map q a.toLinearMap with
    invFun := exteriorPower.map q a.symm.toLinearMap
    left_inv := fun x => by
      change exteriorPower.map q _ (exteriorPower.map q a.toLinearMap x) = _
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
        exteriorPower.map_id, LinearMap.id_apply]
    right_inv := fun x => by
      change exteriorPower.map q a.toLinearMap (exteriorPower.map q a.symm.toLinearMap x) = _
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.comp_symm,
        exteriorPower.map_id, LinearMap.id_apply] }

private theorem change_tensor (M : Type u) [AddCommGroup M] [Module S M] [Module L M]
    [IsScalarTower S L M] :
    ∃ e : QuotSMulTop (p : S) M ≃ₗ[S] B ⊗[L] M,
      ∀ x, e (Submodule.Quotient.mk x) = 1 ⊗ₜ[L] x := by
  have h : (p : S) • (⊤ : Submodule S M) = ((p : L) • (⊤ : Submodule L M)).restrictScalars S := by
    ext x
    simp only [Submodule.restrictScalars_mem, Submodule.mem_smul_pointwise_iff_exists,
      Nat.cast_smul_eq_nsmul]
    simp
  refine ⟨(Submodule.quotEquivOfEqRestrictScalars _ _ h).trans
    ((QuotSMulTop.equivQuotTensor (p : L) M).restrictScalars S), fun x => ?_⟩
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEqRestrictScalars_mk]
  rfl

/-- Reduction of an exterior power of the differentials agrees with
the corresponding power for the quotient over the same base. -/
public theorem forms_mod (q : ℕ) :
    ∃ e : QuotSMulTop (p : S) (⋀[L]^q Ω[L⁄S]) ≃ₗ[S] (⋀[B]^q Ω[B⁄S]),
      ∀ (x : L) (v : Fin q → L), e (Submodule.Quotient.mk (x • ιMulti L q (D S L ∘ v))) =
        π x • ιMulti B q (D S B ∘ (π) ∘ v) := by
  obtain ⟨e,he⟩ := change_tensor S L p (⋀[L]^q Ω[L⁄S])
  let a := LinearEquiv.ofBijective _ (change_one S L p)
  let t := (baseChangeEquiv L Ω[L⁄S] B q).trans (wedgeEquiv a q)
  refine ⟨e.trans (t.restrictScalars S), fun x v => ?_⟩
  rw [LinearEquiv.trans_apply, he, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    Algebra.smul_def, mul_one]
  change exteriorPower.map q a.toLinearMap (baseChangeEquiv L Ω[L⁄S] B q
    (π x ⊗ₜ[L] ιMulti L q _)) = _
  rw [baseChangeEquiv_tmul_ιMulti, map_smul, map_apply_ιMulti]
  congr 2
  funext i
  change mapBaseChange S L B (1 ⊗ₜ[L] D S L (v i)) = _
  rw [mapBaseChange_tmul, one_smul, map_D]
  rfl

end Masullo.ADIV.PrimeComparison.Poincare
