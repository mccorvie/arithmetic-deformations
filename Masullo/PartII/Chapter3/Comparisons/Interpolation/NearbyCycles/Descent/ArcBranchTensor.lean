module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcBranchMatrix
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRelations

/-! Complete II.3.8.4.1. From the tensor equation to a chart with a lift in
arbitrary characteristic. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
universe u


attribute [local instance] Problem.base Problem.target
open TiltSpread

open scoped TensorProduct
variable {R S : Type u} [CommRing R] [CommRing S] {d : R} {z : S}

private theorem eval_sum [Algebra R S] (t : Finset S) (v : S →₀ R)
    (hv : v.support ⊆ t) :
    Finsupp.linearCombination R id v =
      ∑ i : t, algebraMap R S (v i.val) * i.val := by
  have he := Finsupp.linearCombination_apply_of_mem_supported R
    (v := (id : S → S)) (l := v) (s := t) hv
  rw [he, Finset.univ_eq_attach, Finset.sum_attach t (fun a ↦ algebraMap R S (v a) * a)]
  simp only [Algebra.smul_def, id_eq]

/-- Whenever the clopen problem persists through binary choices,
the original numerator can be approximated on a descendant in the
same class. The tensor congruence needs only the third power. -/
public theorem Refines.tensor {P : Problem.{u} → Prop} (h : Refines P)
    (X : Problem.{u}) (hX : P X)
    (hδ : letI := X.f.toAlgebra
          algebraMap X.R (X.S ⊗[X.R] X.S) X.d ^ 3 ∣
            X.z ⊗ₜ[X.R] (1 : X.S) - (1 : X.S) ⊗ₜ[X.R] X.z) :
    ∃ Y, P Y ∧ Close Y Y.z := by
  let := X.f.toAlgebra
  have hz := vanish hδ
  classical
  obtain ⟨J, s, m, w, hm, hw⟩ := relations hz
  let b : X.S →₀ X.R := Finsupp.single X.z 1
  let t := b.support ∪ s.biUnion (fun j ↦ (m j).support)
  have hb : b.support ⊆ t := Finset.subset_union_left
  have hc (j) (hj : j ∈ s) : (m j).support ⊆ t :=
    (Finset.subset_biUnion_of_mem (fun j ↦ (m j).support) hj).trans Finset.subset_union_right
  have H : TiltSpread.System X.d (algebraMap X.R X.S) X.z s (fun (i : t) j ↦ m j i.val)
      (fun i ↦ b i.val) (fun i ↦ i.val) w := by
    constructor
    · rw [← eval_sum t b hb]
      simp only [b, Finsupp.linearCombination_single, one_smul, id_eq]
    · exact fun i ↦ hw i.val
    · intro j hj
      have hu := hm j hj
      rw [eval_sum t (m j) (hc j hj)] at hu
      exact mem_lifted.mp hu
  obtain ⟨Y, e, hy, he⟩ := h.solve hX H
  rw [e.value] at he
  exact ⟨Y, hy, he⟩


end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcBranch
