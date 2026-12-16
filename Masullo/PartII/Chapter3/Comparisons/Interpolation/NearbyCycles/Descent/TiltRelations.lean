module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltLifted
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Complete II.3.8.4.1. Expressing the tensor obstruction by
a finite set of relations in a free presentation of the quotient. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u


open scoped TensorProduct
open LinearMap TensorProduct
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private theorem expand {Q : Type u} [AddCommGroup Q] [Module R Q]
    (G : (S →₀ R) →ₗ[R] Q) (h : Function.Surjective G) (v : S →₀ R)
    (hv : G v ⊗ₜ[R] (1 : S) = 0) :
    ∃ (J : Type u) (s : Finset J) (m : J → S →₀ R) (w : J → S),
      (∀ j ∈ s, G (m j) = 0) ∧ ∀ i, algebraMap R S (v i) =
        ∑ j ∈ s, algebraMap R S (m j i) * w j := by
  let e := v ⊗ₜ[R] (1 : S)
  have he : e ∈ ker (rTensor S G) := by
    rw [mem_ker, rTensor_tmul]
    exact hv
  have ht := rTensor_exact S G.exact_subtype_ker_map h
  rw [ht.linearMap_ker_eq] at he
  obtain ⟨a, ha⟩ := he
  obtain ⟨s, rfl : a = ∑ j ∈ s, j.1 ⊗ₜ[R] j.2⟩ := TensorProduct.exists_finset a
  refine ⟨_, s, fun j ↦ j.1.val, Prod.snd, fun j _ ↦ mem_ker.mp j.1.property, ?_⟩
  intro i
  classical
  have hw := congrArg (fun y ↦ finsuppScalarLeft R S S y i) ha.symm
  simpa only [e, map_sum, Finsupp.finsetSum_apply, rTensor_tmul, Submodule.coe_subtype,
    finsuppScalarLeft_apply_tmul_apply, Algebra.smul_def, mul_one] using hw

/-- A zero tensor with one yields finitely many column relations and
an exact expression for the coordinate vector of z in their span
after changing scalars to S. -/
public theorem relations {d : R} {z : S}
    (hz : (lifted d S).mkQ z ⊗ₜ[R] (1 : S) = 0) :
    ∃ (J : Type u) (s : Finset J) (m : J → S →₀ R) (w : J → S),
      (∀ j ∈ s, Finsupp.linearCombination R id (m j) ∈ lifted d S) ∧
      ∀ i, algebraMap R S (Finsupp.single z 1 i) =
        ∑ j ∈ s, algebraMap R S (m j i) * w j := by
  let G := (lifted d S).mkQ.comp (Finsupp.linearCombination R (id : S → S))
  have hs (x : S) : G (Finsupp.single x 1) = (lifted d S).mkQ x := by
    simp only [G, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, id_eq]
  have hg : Function.Surjective G := by
    intro y
    obtain ⟨x, rfl⟩ := (lifted d S).mkQ_surjective y
    exact ⟨_, hs x⟩
  obtain ⟨J, s, m, w, hm, hw⟩ := expand G hg (Finsupp.single z 1) (by rw [hs]; exact hz)
  refine ⟨J, s, m, w, ?_, hw⟩
  intro j hj
  rw [← (lifted d S).ker_mkQ, LinearMap.mem_ker]
  exact hm j hj

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
