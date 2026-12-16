module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.JacksonQuotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Complete I.3.5.6.1. Tensor product on the scalar extensions of
modules and its behavior under simultaneous semilinear maps. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.TensorSection
open CategoryTheory ModuleCat MixedTest MixedTriple
open scoped TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  (M N : ModuleCat.{0} A)

local notation "P" => ModuleCat.of A (M ⊗[A] N)

section Ordinary
variable (B : Type) [CommRing B] [Algebra A B]

@[expose] def combine (x : B ⊗[A] M) (y : B ⊗[A] N) : B ⊗[A] (M ⊗[A] N) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).symm (x ⊗ₜ[B] y)

theorem combine_one (v : M) (w : N) :
    combine M N B (1 ⊗ₜ[A] v) (1 ⊗ₜ[A] w) = 1 ⊗ₜ[A] (v ⊗ₜ[A] w) :=
  by
    symm
    exact (TensorProduct.AlgebraTensorModule.distribBaseChange A B M N).eq_symm_apply.mpr rfl

end Ordinary

variable (a : A →+* B)

/-- Tensor a pair of sections over the same scalar ring. -/
@[expose] def mul (x : ((extendScalars a).obj M)) (y : ((extendScalars a).obj N)) : ((extendScalars a).obj P) :=
  let := a.toAlgebra
  (tensorIso a rfl P).hom (combine M N B ((tensorIso a rfl M).inv x) ((tensorIso a rfl N).inv y))

theorem mul_gen (v : M) (w : N) :
    mul M N a (gen a M v) (gen a N w) = gen a P (v ⊗ₜ[A] w) := by
  let := a.toAlgebra
  dsimp only [mul]
  rw [← tensorIso_gen a rfl M, ← tensorIso_gen a rfl N,Iso.hom_inv_id_apply,
    Iso.hom_inv_id_apply,combine_one]
  exact tensorIso_gen _ _ _ _

variable (x x' : ((extendScalars a).obj M)) (y y' : ((extendScalars a).obj N)) (z : B)

theorem add_mul : mul M N a (x+x') y = mul M N a x y + mul M N a x' y := by
  let := a.toAlgebra
  dsimp only [mul,combine]
  rw [map_add,TensorProduct.add_tmul,map_add,map_add]

theorem mul_add : mul M N a x (y+y') = mul M N a x y + mul M N a x y' := by
  let := a.toAlgebra
  dsimp only [mul,combine]
  rw [map_add,TensorProduct.tmul_add,map_add,map_add]

theorem smul_mul : mul M N a (z • x) y = z • mul M N a x y := by
  let := a.toAlgebra
  dsimp only [mul,combine]
  rw [map_smul,← TensorProduct.smul_tmul',map_smul,map_smul]

theorem mul_smul : mul M N a x (z • y) = z • mul M N a x y := by
  let := a.toAlgebra
  dsimp only [mul,combine]
  rw [map_smul,TensorProduct.tmul_smul,map_smul,map_smul]

theorem mul_tensor [Algebra A B] (ha : a = algebraMap A B) (v : B ⊗[A] M) (w : B ⊗[A] N) :
    mul M N a ((tensorIso a ha M).hom v) ((tensorIso a ha N).hom w) =
      (tensorIso a ha P).hom (combine M N B v w) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy =>
    unfold combine at *
    rw [map_add,add_mul,hx,hy,TensorProduct.add_tmul,map_add,map_add]
  | tmul c x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,smul_mul,tensorIso_gen]
    unfold combine
    rw [← TensorProduct.smul_tmul',map_smul,map_smul]
    apply congrArg (c • ·)
    induction w using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,mul_add,hx,hy,TensorProduct.tmul_add,map_add,map_add]
    | tmul d y =>
      rw [TensorProduct.tmul_eq_smul_one_tmul,map_smul,mul_smul,tensorIso_gen,mul_gen,
        TensorProduct.tmul_smul,map_smul,map_smul]
      apply congrArg (d • ·)
      exact ((congrArg (tensorIso a ha P).hom (combine_one M N B x y)).trans
        (tensorIso_gen a ha P _)).symm

theorem semilinear (b : A →+* C) (f : B →+* C)
    (u : ((extendScalars a).obj M) →+ ((extendScalars b).obj M)) (v : ((extendScalars a).obj N) →+ ((extendScalars b).obj N)) (w : ((extendScalars a).obj P) →+ ((extendScalars b).obj P))
    (hu : ∀ z x, u (z • x) = f z • u x) (hv : ∀ z y, v (z • y) = f z • v y)
    (hw : ∀ z t, w (z • t) = f z • w t)
    (h : ∀ x y, w (gen a P (x ⊗ₜ[A] y)) = mul M N b (u (gen a M x)) (v (gen a N y)))
    (x : ((extendScalars a).obj M)) (y : ((extendScalars a).obj N)) :
    w (mul M N a x y) = mul M N b (u x) (v y) := by
  refine gen_induct a M (fun x => w (mul M N a x y) = mul M N b (u x) (v y)) ?_ ?_ x
  · intro x z hx hz
    rw [add_mul,map_add,hx,hz,map_add,add_mul]
  · intro r x
    rw [smul_mul,hw,hu,smul_mul]
    apply congrArg (f r • ·)
    refine gen_induct a N (fun y =>
      w (mul M N a (gen a M x) y) = mul M N b (u (gen a M x)) (v y)) ?_ ?_ y
    · intro y z hy hz
      rw [mul_add,map_add,hy,hz,map_add,mul_add]
    · intro s y
      rw [mul_smul,hw,hv,mul_smul,mul_gen,h]

theorem moved_mul (f : B →+* C) {b : A →+* C} (ha : f.comp a = b) (x : ((extendScalars a).obj M)) (y : ((extendScalars a).obj N)) :
    moved a f ha P (mul M N a x y) = mul M N b (moved a f ha M x) (moved a f ha N y) :=
  semilinear M N a b f _ _ _ (moved_scalar _ _ _ _) (moved_scalar _ _ _ _)
    (moved_scalar _ _ _ _) (fun x y => by rw [moved_gen,moved_gen,moved_gen,mul_gen]) x y

end Masullo.ADII.Scholze.TaylorCrystal.TensorSection
