module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogEval
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogAction

/-! Complete I.3.5.7. The ordinary Leibniz rule for a divided logarithm
after evaluating the integral series on the rational overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
variable {S C B M : Type} [CommRing S] [CommRing C] [CommRing B]
  [Algebra S C] [Algebra S B] [AddCommGroup M] [Module S M] [Module B M] [IsScalarTower S B M]
  {N : Type} [AddCommGroup N] [Module C N] [Module S N] [IsScalarTower S C N]

theorem LogData.eval_rule {m : ℕ} (P : LogData m C)
    (f : B →ₐ[S] C) (g : M →ₗ[S] N) (hg : ∀ b v, g (b • v) = f b • g v)
    (h : S) (t : B) (hp : P.h = algebraMap S C h)
    (D : B →ₗ[S] B) (T : M →ₗ[S] M)
    (hl : ∀ b v, T (b • v) = D b • v + b • T v + (h • t) • (D b • T v))
    (b : B) (v : M) :
    P.eval g.toAddMonoidHom t T.toAddMonoidHom (b • v) =
      P.eval f.toRingHom.toAddMonoidHom t D.toAddMonoidHom b • g v +
      f b • P.eval g.toAddMonoidHom t T.toAddMonoidHom v := by
  let := logModule S C B M
  let k := AlgHom.liftEquiv S C B C f
  let a := algebraMap C (C ⊗[S] B)
  let u := (1 : C) ⊗ₜ[S] t
  let d := (D.baseChange C).toAddMonoidHom
  let r := (T.baseChange C).toAddMonoidHom
  let e := g.liftBaseChange C
  have hk : k.toRingHom.comp a = RingHom.id _ := RingHom.ext fun z => k.commutes z
  have hd (y) : d ((P.map a).h • y) = (P.map a).h • d y := by
    change D.baseChange C (a P.h * y) = a P.h * D.baseChange C y
    rw [← Algebra.smul_def,← Algebra.smul_def,map_smul]
  have ht (y) : r ((P.map a).h • y) = (P.map a).h • r y := by
    change r (a P.h • y) = a P.h • r y
    rw [hp]
    exact logModule_h (B := B) C h T y
  have hu : (P.map a).h * u = (1 : C) ⊗ₜ[S] (h • t) := by
    change a P.h * u = _
    rw [hp,← Algebra.smul_def,IsScalarTower.algebraMap_smul]
    exact TensorProduct.tmul_smul h _ _ |>.symm
  have hx := (P.map a).log_rule u d r hd ht
    (fun x y => by rw [hu]; exact logModule_rule C h t D T hl x y)
    ((1 : C) ⊗ₜ[S] b) ((1 : C) ⊗ₜ[S] v)
  have h1 (z : M) : e ((1 : C) ⊗ₜ[S] z) = g z := g.liftBaseChange_one_tmul C z
  have h2 (z : B) : k ((1 : C) ⊗ₜ[S] z) = f z :=
    (AlgHom.liftEquiv_tmul f 1 z).trans (one_smul _ _)
  have h3 (z : M) : e ((P.map a).log u r ((1 : C) ⊗ₜ[S] z)) =
      P.eval g.toAddMonoidHom t T.toAddMonoidHom z :=
    P.eval_log a k.toRingHom hk e.toAddMonoidHom (logModule_eval f g hg)
      (fun y => (1 : C) ⊗ₜ[S] y) t u T.toAddMonoidHom r
      (fun y => by unfold u; rw [logModule_smul,one_mul])
      (T.baseChange_tmul (1 : C)) g.toAddMonoidHom h1 z
  have h4 : k ((P.map a).log u d ((1 : C) ⊗ₜ[S] b)) =
      P.eval f.toRingHom.toAddMonoidHom t D.toAddMonoidHom b :=
    P.eval_log a k.toRingHom hk k.toRingHom.toAddMonoidHom (map_mul k)
      (fun y => (1 : C) ⊗ₜ[S] y) t u D.toAddMonoidHom d
      (fun y => by change _ = u * _; unfold u; rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]; rfl)
      (D.baseChange_tmul (1 : C)) _ h2 b
  have he (x y) : e (x • y) = k x • e y := logModule_eval f g hg x y
  rw [logModule_smul,one_mul] at hx
  rw [← h3, hx, map_add, he, he, h1, h2, h3, h4]

end Masullo.ADII.Scholze.TaylorCrystal
