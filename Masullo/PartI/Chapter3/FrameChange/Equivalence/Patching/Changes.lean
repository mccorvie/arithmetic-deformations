module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Compatible
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Successive

/-! Complete I.3.5.7. Simultaneous choice of the open changes of
lattice at every precision, starting with the prescribed special fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching.OpenTower
open scoped TensorProduct
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (T : OpenTower A M)

theorem at_zero (D : ∀ n, LocalComparison A (T.B n) M) : T.Admissible D 0 0 := by
  intro v i
  rw [T.zero (change T.h 0 (T.nil 0) (1 ⊗ₜ[A] v)),map_zero]
  exact Submodule.zero_mem _

theorem from_zero (b : M →ₗ[A] T.B 0 ⊗[A] M) (c : M →ₗ[A] T.B 1 ⊗[A] M) :
    T.Agrees 0 b c := by
  have hz (x : T.V 0) : x = 0 := by simpa only [pow_zero,one_smul] using T.trunc 0 x
  exact fun _ => (hz _).trans (hz _).symm

theorem first (D : ∀ n, LocalComparison A (T.B n) M) (hn : (D 1).Normalized T.h 0)
    (hk : ∀ (v : M) i, (D 1).k i (1 ⊗ₜ[A] v) ∈ LinearMap.range ((D 1).j i)) :
    T.Admissible D 1 0 := by
  intro v i
  have he (x) : (D 1).g i x = (D 1).k i x := by simpa only [pow_zero,one_smul] using hn i x
  rw [change_apply,LinearMap.zero_apply,smul_zero,add_zero,he]
  exact hk v i

variable [Module.Projective A M]

/-- The whole family agrees on the larger localizations. At precision
one the open identification fixes the given generators. -/
theorem exists_changes (D : ∀ n, LocalComparison A (T.B n) M) (hn : ∀ n, (D (n+1)).Normalized T.h n) (hc : T.Compatible D)
    (hk : ∀ (v : M) i, (D 1).k i (1 ⊗ₜ[A] v) ∈ LinearMap.range ((D 1).j i)) :
    ∃ b : ∀ m, T.B m ⊗[A] M ≃ₗ[T.B m] T.B m ⊗[A] M,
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
  refine ⟨fun n => change T.h (s n) (T.nil n),?_,had,fun n => (hag n).2⟩
  intro v
  have he : s 1 = 0 := (hag 0).1 rfl
  change change T.h (s 1) (T.nil 1) (1 ⊗ₜ[A] v) = _
  rw [he,change_apply,LinearMap.zero_apply,smul_zero,add_zero]

end Masullo.ADII.Scholze.Patching.OpenTower
