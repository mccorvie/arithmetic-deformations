module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltPresent

/-! Complete II.3.8.4.1. The algebraic approximation from
vanishing of the obstruction after tensoring with the cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

attribute [local instance] Stage.baseRing Stage.coverRing Stage.termRing Stage.action

open scoped TensorProduct
variable {p : ℕ} {X : Stage.{u} p}

/-- The class modulo boundaries and d³ vanishes on tensoring with S. -/
@[expose] public def Vanishes (X : Stage.{u} p) (z : X.A) : Prop :=
  letI := X.f.toAlgebra
  (residual X.d X.U 3).mkQ z ⊗ₜ[X.R] (1 : X.S) = 0

private theorem eval_sum (X : Stage.{u} p) (t : Finset X.A) (v : X.A →₀ X.R)
    (hv : v.support ⊆ t) :
    Finsupp.linearCombination X.R id v =
      ∑ i : t, algebraMap X.R X.A (v i.val) * i.val := by
  have he := Finsupp.linearCombination_apply_of_mem_supported X.R
    (v := (id : X.A → X.A)) (l := v) (s := t) hv
  rw [he, Finset.univ_eq_attach,
    Finset.sum_attach t (fun a ↦ algebraMap X.R X.A (v a) * a)]
  simp only [Algebra.smul_def, id_eq]

/-- On a family satisfying binary detection, the vanishing of the
tensor obstruction supplies approximations with arbitrarily small loss
in the exponent. In particular the covering ring may differ from the
cochain ring and the submodule may be the image of a differential. -/
public theorem Vanishes.approx [Fact p.Prime] {P : Stage.{u} p → Prop}
    {z : X.A} (hz : Vanishes X z) (hP : Detects P) (hX : P X) : Approx p X.d X.U z := by
  classical
  let := X.f.toAlgebra
  obtain ⟨J, s, m, w, hm, hw⟩ := relations
    (show (residual X.d X.U 3).mkQ z ⊗ₜ[X.R] (1 : X.S) = 0 from hz)
  let b : X.A →₀ X.R := Finsupp.single z 1
  let t := b.support ∪ s.biUnion (fun j ↦ (m j).support)
  have hb : b.support ⊆ t := Finset.subset_union_left
  have hc (j) (hj : j ∈ s) : (m j).support ⊆ t :=
    (Finset.subset_biUnion_of_mem (fun j ↦ (m j).support) hj).trans Finset.subset_union_right
  have H : Relations X z s (fun (i : t) j ↦ m j i.val)
      (fun i ↦ b i.val) (fun i ↦ i.val) w := by
    constructor
    · rw [← eval_sum X t b hb]
      simp only [b, Finsupp.linearCombination_single, one_smul, id_eq]
    · exact fun i ↦ hw i.val
    · intro j hj
      have hu := hm j hj
      rw [eval_sum X t (m j) (hc j hj)] at hu
      exact hu
  exact H.approx hP hX

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
