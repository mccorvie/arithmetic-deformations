module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Correction
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.NilpotentChange

/-! Complete I.3.5.7. Lift a change of lattice on the open factor while
preserving its reductions in the completed factors. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct

section
variable {R B M V : Type} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module.Projective R M]
  [AddCommGroup V] [Module R V]

/-- Lifting from precision m+1 to precision m+2. The integrality condition
at the lower level is tested in the enlarged localization, so the set of
primes may grow. The output is normalized modulo h. -/
theorem lift_change {I : Type} {C L : I → Type} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    {k : ∀ i, B ⊗[R] M →ₗ[R] C i} {j : ∀ i, L i →ₗ[R] C i}
    (g : ∀ i, B ⊗[R] M →ₗ[R] C i) (h : R) (m : ℕ) (nil : IsNilpotent (algebraMap R B h))
    (approx : Approximation k j)
    (top : ∀ i x, h ^ (m+1) • g i x = h ^ (m+1) • k i x)
    (r : B ⊗[R] M →ₗ[R] V) (surj : Function.Surjective r)
    (trunc : ∀ v : V, h ^ (m+1) • v = 0)
    (t : M →ₗ[R] V)
    (lower : ∀ (v : M) x, r x = r ((1 : B) ⊗ₜ[R] v) + h • t v →
      ∀ i, ∃ y : L i, ∃ z : C i, g i x - j i y = h ^ (m+1) • z) :
    ∃ b : M →ₗ[R] B ⊗[R] M, ∀ v : M,
      r (change h b nil (1 ⊗ₜ[R] v)) = r ((1 : B) ⊗ₜ[R] v) + h • t v ∧
      ∀ i, g i (change h b nil (1 ⊗ₜ[R] v)) ∈ LinearMap.range (j i) := by
  obtain ⟨d,hd⟩ := Module.projective_lifting_property r t surj
  let a := TensorProduct.mk R B M (1 : B) + h • d
  have ha (v : M) : r (a v) = r ((1 : B) ⊗ₜ[R] v) + h • t v := by
    change r ((1 : B) ⊗ₜ[R] v + h • d v) = _
    rw [map_add,map_smul,show r (d v) = t v from DFunLike.congr_fun hd v]
  obtain ⟨x,hx⟩ := correct_map g h (m+1) approx top a (fun v => lower v _ (ha v))
  refine ⟨d - h ^ m • x,fun v => ?_⟩
  have he : change h (d - h ^ m • x) nil (1 ⊗ₜ[R] v) = a v - h ^ (m+1) • x v := by
    rw [change_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_sub,← mul_smul,
      ← pow_succ',← add_sub_assoc]
    rfl
  rw [he]
  exact ⟨by rw [map_sub,map_smul,trunc,sub_zero,ha],hx v⟩

end
end Masullo.ADII.Scholze.Patching
