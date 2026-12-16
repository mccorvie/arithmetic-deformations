module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Compatible
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Changes
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Successive

/-! Complete I.3.5.7. Retain the congruence to the identity at every
stage of the construction of the compatible changes. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching.OpenTower
open scoped TensorProduct
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (T : OpenTower A M) [Module.Projective A M]

/-- The open changes can be taken to be the identity plus a multiple of h. -/
theorem exists_congruent_changes (D : ∀ n, LocalComparison A (T.B n) M) (hn : ∀ n, (D (n+1)).Normalized T.h n) (hc : T.Compatible D)
    (hk : ∀ (v : M) i, (D 1).k i (1 ⊗ₜ[A] v) ∈ LinearMap.range ((D 1).j i)) :
    ∃ b : ∀ m, T.B m ⊗[A] M ≃ₗ[T.B m] T.B m ⊗[A] M,
      (∀ m (v : M), ∃ w : T.B m ⊗[A] M, b m (1 ⊗ₜ[A] v) = 1 ⊗ₜ[A] v + T.h • w) ∧
      (∀ v : M, b 1 (1 ⊗ₜ[A] v) = 1 ⊗ₜ[A] v) ∧
      (∀ m (v : M), (D m).Integral (b m (1 ⊗ₜ[A] v))) ∧
      (∀ m (v : M), T.r m (b (m+1) (1 ⊗ₜ[A] v)) = T.w m (b m (1 ⊗ₜ[A] v))) := by
  have hs (n) (a : M →ₗ[A] T.B n ⊗[A] M) (ha : T.Admissible D n a) :
      ∃ b, (T.Admissible D (n+1) b ∧ ((n=0 → b=0) ∧ T.Agrees n a b)) := by
    cases n with
    | zero => exact ⟨0,T.first D (hn 0) hk,fun _ => rfl,T.from_zero a 0⟩
    | succ n =>
      obtain ⟨b,hb,hab⟩ := T.step D hn hc n a ha
      exact ⟨b,hb,by simp,hab⟩
  obtain ⟨s,_,had,hag⟩ := successive (T.Admissible D)
    (fun n a b => (n=0 → b=0) ∧ T.Agrees n a b) 0 (T.at_zero D) hs
  refine ⟨fun n => change T.h (s n) (T.nil n),?_,?_,had,fun n => (hag n).2⟩
  · exact fun n v => ⟨s n v,change_apply _ _ _ _⟩
  intro v
  have he : s 1 = 0 := (hag 0).1 rfl
  change change T.h (s 1) (T.nil 1) (1 ⊗ₜ[A] v) = _
  rw [he,change_apply,LinearMap.zero_apply,smul_zero,add_zero]

end Masullo.ADII.Scholze.Patching.OpenTower
