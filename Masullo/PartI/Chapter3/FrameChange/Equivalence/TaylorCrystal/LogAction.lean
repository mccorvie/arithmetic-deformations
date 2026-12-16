module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogBase

/-! Complete I.3.5.7. Extension of the integral twisted Leibniz rule to
arbitrary coefficient algebras of the formal parameter. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal
open scoped TensorProduct
variable {S C B M : Type} [CommRing S] [CommRing C] [CommRing B]
  [Algebra S C] [Algebra S B] [AddCommGroup M] [Module S M] [Module B M] [IsScalarTower S B M]
  {N : Type} [AddCommGroup N] [Module C N] [Module S N] [IsScalarTower S C N]

theorem logModule_eval (f : B →ₐ[S] C) (g : M →ₗ[S] N)
    (hg : ∀ b v, g (b • v) = f b • g v)
    (x : C ⊗[S] B) (v : C ⊗[S] M) :
    letI := logModule S C B M
    g.liftBaseChange C (x • v) = AlgHom.liftEquiv S C B C f x • g.liftBaseChange C v := by
  let := logModule S C B M
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_smul,map_add,hx,hy,map_add,add_smul]
  | tmul c b =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [smul_add,map_add,hv,hw,map_add,smul_add]
    | tmul a v =>
      rw [logModule_smul,AlgHom.liftEquiv_tmul]
      change (c*a) • g (b • v) = (c * f b) • (a • g v)
      rw [hg,mul_smul,mul_smul,smul_comm a]

theorem logModule_rule (C : Type) [CommRing C] [Algebra S C] (h : S) (t : B)
    (D : B →ₗ[S] B) (T : M →ₗ[S] M)
    (hl : ∀ b v, T (b • v) = D b • v + b • T v + (h • t) • (D b • T v))
    (x : C ⊗[S] B) (v : C ⊗[S] M) :
    letI := logModule S C B M
    T.baseChange C (x • v) = D.baseChange C x • v + x • T.baseChange C v +
      ((1 : C) ⊗ₜ[S] (h • t)) • (D.baseChange C x • T.baseChange C v) := by
  let := logModule S C B M
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,add_smul,smul_add,hx,hy]
    abel
  | tmul c b =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw =>
      simp only [map_add,smul_add,hv,hw]
      abel
    | tmul a v =>
      simp only [logModule_smul,LinearMap.baseChange_tmul,hl,one_mul,TensorProduct.tmul_add]

theorem logModule_h (C : Type) [CommRing C] [Algebra S C] (h : S)
    (T : M →ₗ[S] M) (v : C ⊗[S] M) :
    letI := logModule S C B M
    T.baseChange C ((algebraMap C (C ⊗[S] B) (algebraMap S C h)) • v) =
      (algebraMap C (C ⊗[S] B) (algebraMap S C h)) • T.baseChange C v := by
  let := logModule S C B M
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [smul_add,map_add,hv,hw,map_add,smul_add]
  | tmul a v =>
    rw [Algebra.TensorProduct.algebraMap_apply,logModule_smul,LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul,logModule_smul,one_smul,one_smul]

end Masullo.ADII.Scholze.TaylorCrystal
