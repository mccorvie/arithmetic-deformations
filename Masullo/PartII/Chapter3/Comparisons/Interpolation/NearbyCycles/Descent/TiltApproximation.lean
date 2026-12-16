module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltRelations

/-! Complete II.3.8.4.1. Restricting the free presentation
to finitely many rows and applying elimination to the tensor equation. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
universe u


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

private theorem solve_tensor (p : ℕ) [Fact p.Prime] [Algebra R S] (hr : (p : R) = 0)
    (hf : ArcUntilt.Covers d (algebraMap R S))
    (hz : (lifted d S).mkQ z ⊗ₜ[R] (1 : S) = 0) :
    Good p d (algebraMap R S) z := by
  classical
  obtain ⟨J, s, m, w, hm, hw⟩ := relations hz
  let b : S →₀ R := Finsupp.single z 1
  let t := b.support ∪ s.biUnion (fun j ↦ (m j).support)
  have hb : b.support ⊆ t := Finset.subset_union_left
  have hc (j) (hj : j ∈ s) : (m j).support ⊆ t :=
    (Finset.subset_biUnion_of_mem (fun j ↦ (m j).support) hj).trans Finset.subset_union_right
  have H : System d (algebraMap R S) z s (fun (i : t) j ↦ m j i.val)
      (fun i ↦ b i.val) (fun i ↦ i.val) w := by
    constructor
    · rw [← eval_sum t b hb]
      simp only [b, Finsupp.linearCombination_single, one_smul, id_eq]
    · exact fun i ↦ hw i.val
    · intro j hj
      have hu := hm j hj
      rw [eval_sum t (m j) (hc j hj)] at hu
      exact mem_lifted.mp hu
  exact H.good hr hf

/-- A single tensor congruence at order three suffices for the scaled
approximation on a punctured cover of characteristic-p rings. -/
public theorem approximate (p : ℕ) [Fact p.Prime] {f : R →+* S} (hr : (p : R) = 0)
    (hf : ArcUntilt.Covers d f)
    (h : letI := f.toAlgebra
         algebraMap R (S ⊗[R] S) d ^ 3 ∣ z ⊗ₜ[R] (1 : S) - (1 : S) ⊗ₜ[R] z) :
    Good p d f z := by
  let := f.toAlgebra
  exact solve_tensor p hr hf (vanish h)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltSpread
