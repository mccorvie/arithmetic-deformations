module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Complete I.3.5.7. Semilinear extensions from the two precision
modules into their common overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open CategoryTheory ModuleCat MixedTest
open scoped TensorProduct
variable {A B C M N : Type} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module C N]
  (k : B →+* C) (u : M →+ N)

/-- The semilinear extension of a family of sections. -/
theorem tensor_family (hu : ∀ a x, u (a • x) = k (algebraMap A B a) • u x) :
    ∃ e : B ⊗[A] M →+ N, (∀ x, e ((1 : B) ⊗ₜ[A] x) = u x) ∧
      ∀ b x, e (b • x) = k b • e x := by
  let : Module B N := Module.compHom N k
  let : Module A N := Module.compHom N (k.comp (algebraMap A B))
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : M →ₗ[A] N := { u with map_smul' := hu }
  exact ⟨(l.liftBaseChange B).toAddMonoidHom,l.liftBaseChange_one_tmul B,map_smul (l.liftBaseChange B)⟩

theorem tensor_family_ext {e g : B ⊗[A] M →+ N}
    (he : ∀ b x, e (b • x) = k b • e x)
    (hg : ∀ b x, g (b • x) = k b • g x)
    (h : ∀ x, e ((1 : B) ⊗ₜ[A] x) = g ((1 : B) ⊗ₜ[A] x)) :
    e = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [TensorProduct.tmul_eq_smul_one_tmul,he,hg,h]
  | add v w hv hw => rw [map_add,map_add,hv,hw]

theorem tensor_test {e g : B ⊗[A] M →+ N}
    (hd : ∀ b : B, ∃ (n : ℕ) (a : A), IsUnit (n : C) ∧ (n : B) * b = algebraMap A B a)
    (h : ∀ x, e ((1 : B) ⊗ₜ[A] x) = g ((1 : B) ⊗ₜ[A] x)) :
    e = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add,map_add,hv,hw]
  | tmul b v =>
    obtain ⟨n,a,hn,ha⟩ := hd b
    have hv : n • (b ⊗ₜ[A] v) = (1 : B) ⊗ₜ[A] (a • v) := by
      rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,← ha,
        ← nsmul_eq_mul,TensorProduct.smul_tmul']
    apply hn.smul_left_cancel.mp
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← map_nsmul,← map_nsmul,hv,h]

end Masullo.ADII.Scholze.TaylorCrystal
