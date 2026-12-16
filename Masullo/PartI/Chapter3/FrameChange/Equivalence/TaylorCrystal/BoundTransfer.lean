module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Division
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Presentation
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Iterate
import Mathlib.RingTheory.Polynomial.Quotient

/-! Complete I.3.5.7, p. 112. A bound for division by the prism
generator persists when adjoining a new toric point. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.Relative
open MvPolynomial TauCeti
variable {B ι : Type} [CommRing B] (I : Ideal B) (L : Ideal (MvPolynomial ι B))
local notation "P" => MvPolynomial ι B
local notation "j(" K ")" => Ideal.map (C (R := B) (σ := ι)) K

theorem divisionBound_quotient (u : P →ₗ[B] P)
    (hs : ∀ x, u x - x ∈ L) (hc : ∀ x ∈ L, u x ∈ j(I) * L)
    (b : B) (h : DivisionBound I b) :
    DivisionBound (Ideal.map (Ideal.Quotient.mk L) (j(I))) (Ideal.Quotient.mk L (C b)) := by
  have hem (n : ℕ) (z : P) :
      Ideal.Quotient.mk L z ∈ (Ideal.map (Ideal.Quotient.mk L) (j(I))) ^ n ↔
      z ∈ j(I ^ n) ⊔ L := by
    rw [← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    exact iff_of_eq (congrArg (fun K => z ∈ j(I ^ n) ⊔ K) (Ideal.mk_ker (I := L)))
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun n x hx => ?_⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, hem] at hx
  rw [hem]
  have hu := iterate_reduce I L u hc (n+k) _ hx
  rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, Algebra.smul_def,
    MvPolynomial.algebraMap_eq] at hu
  have hv : (u ^ (n+k)) x ∈ j(I ^ n) := by
    apply mem_map_C_iff.mpr
    intro i
    apply hk
    rw [← coeff_C_mul]
    exact mem_map_C_iff.mp hu _
  have ht := Ideal.sub_mem (j(I ^ n) ⊔ L) (Ideal.mem_sup_left hv)
    (Ideal.mem_sup_right (iterate_sub L u hs (n+k) x))
  simpa only [sub_sub_cancel] using ht

variable {p d : ℕ} [Fact p.Prime] (T : PDTest p) (c : Fin d → T.B)

theorem divisionBound_base (b : T.B)
    (h : DivisionBound (Ideal.span {(p : T.B), T.q - 1}) b) :
    DivisionBound (Ideal.span {↑p, base T c T.q - 1}) (base T c b) := by
  rw [← map_joint]
  obtain ⟨u,hs,hc⟩ := contract T.preg T.q T.toric c
  exact divisionBound_completion _ _ (joint_fg T c) (divisionBound_quotient _ _ u hs hc b h)

theorem divisionBound_qInteger
    (h : DivisionBound (Ideal.span {(p : T.B), T.q - 1}) (QCrys.qInteger T.q p)) :
    DivisionBound (Ideal.span {↑p, base T c T.q - 1}) (QCrys.qInteger (base T c T.q) p) := by
  rw [← QCrys.map_qInteger]
  exact divisionBound_base T c _ h

end Masullo.ADII.Scholze.TaylorCrystal.Relative
