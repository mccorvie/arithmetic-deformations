module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.LocalComparison
import Masullo.PartI.Chapter3.FrameChange.Equivalence.Patching.Successive

/-! Complete I.3.5.7. Changes of lattice in a system of truncations with
enlarged localizations for the transition maps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Patching
open scoped TensorProduct

/-- The open factors B have two maps to the common overring V at each
step. No reduction from one B to the previous B is required. -/
structure OpenTower (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] where
  h : A
  B : ℕ → Type
  [ring : ∀ m, CommRing (B m)]
  [alg : ∀ m, Algebra A (B m)]
  V : ℕ → ModuleCat.{0} A
  r : ∀ m, B (m+1) ⊗[A] M →ₗ[A] V m
  w : ∀ m, B m ⊗[A] M →ₗ[A] V m
  nil : ∀ m, IsNilpotent (algebraMap A (B m) h)
  zero : ∀ x : B 0 ⊗[A] M, x = 0
  surj : ∀ m, Function.Surjective (r m)
  trunc : ∀ m (x : V m), h ^ m • x = 0
  unit : ∀ m (v : M), r m (1 ⊗ₜ[A] v) = w m (1 ⊗ₜ[A] v)

namespace OpenTower
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (T : OpenTower A M)

attribute [instance] ring alg


/-- For each step the integrality on the old factors implies integrality
at the enlarged set of primes modulo the old power of h. -/
@[expose] def Compatible (D : ∀ n, LocalComparison A (T.B n) M) : Prop :=
  ∀ m x y, (D m).Integral x → T.r m y = T.w m x → (D (m+1)).IntegralMod T.h m y

@[expose] def Admissible (D : ∀ n, LocalComparison A (T.B n) M) (m : ℕ) (b : M →ₗ[A] T.B m ⊗[A] M) : Prop :=
  ∀ v : M, (D m).Integral (change T.h b (T.nil m) (1 ⊗ₜ[A] v))

@[expose] def Agrees (m : ℕ) (b : M →ₗ[A] T.B m ⊗[A] M) (c : M →ₗ[A] T.B (m+1) ⊗[A] M) : Prop :=
  ∀ v : M, T.r m (change T.h c (T.nil (m+1)) (1 ⊗ₜ[A] v)) =
    T.w m (change T.h b (T.nil m) (1 ⊗ₜ[A] v))

private theorem widen (m : ℕ) (b : M →ₗ[A] T.B m ⊗[A] M) (v : M) :
    T.w m (change T.h b (T.nil m) (1 ⊗ₜ[A] v)) =
      T.r m (1 ⊗ₜ[A] v) + T.h • T.w m (b v) := by
  rw [change_apply,map_add,map_smul,T.unit]

variable [Module.Projective A M]

theorem step (D : ∀ n, LocalComparison A (T.B n) M) (hn : ∀ n, (D (n+1)).Normalized T.h n) (hc : T.Compatible D)
    (m : ℕ) (b : M →ₗ[A] T.B (m+1) ⊗[A] M) (hb : T.Admissible D (m+1) b) :
    ∃ c, T.Admissible D (m+2) c ∧ T.Agrees (m+1) b c := by
  let U := D (m+2)
  obtain ⟨c,hc'⟩ := lift_change (k := U.k) (j := U.j) U.g T.h m (T.nil (m+2)) U.approx (hn (m+1))
    (T.r (m+1)) (T.surj (m+1)) (T.trunc (m+1)) ((T.w (m+1)).comp b)
    (fun v y hy => hc (m+1) _ y (hb v) (hy.trans (T.widen (m+1) b v).symm))
  exact ⟨c,fun v => (hc' v).2, fun v => (hc' v).1.trans (T.widen (m+1) b v).symm⟩

end OpenTower
end Masullo.ADII.Scholze.Patching
