module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogRule
import Mathlib.Algebra.Ring.Subring.Basic

/-! Complete I.3.5.7. Integral hypotheses for a logarithmic product rule
on the rational overlap. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.TaylorCrystal.LogData
variable {m : ℕ} {B C M N : Type} [CommRing B] [CommRing C]
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module C N]

private theorem scalar (h : B) (T : M →+ M) (ht : ∀ v, T (h • v) = h • T v)
    (b : B) (hb : b ∈ Subring.closure {h}) : ∀ v, T (b • v) = b • T v := by
  induction hb using Subring.closure_induction with
  | mem x hx => exact (Set.mem_singleton_iff.mp hx).symm ▸ ht
  | zero => intro v; rw [zero_smul,zero_smul,map_zero]
  | one => intro v; rw [one_smul,one_smul]
  | add _ _ _ _ hx hy => intro v; rw [add_smul,map_add,hx,hy,add_smul]
  | neg _ _ hx => intro v; rw [neg_smul,map_neg,hx,neg_smul]
  | mul _ _ _ _ hx hy => intro v; rw [mul_smul,hx,hy,mul_smul]

theorem integral_rule (P : LogData m C) (f : B →+* C) (g : M →+ N)
    (hg : ∀ b v, g (b • v) = f b • g v) (h t : B) (hp : P.h = f h)
    (D : B →+ B) (T : M →+ M)
    (hd : ∀ b, D (h * b) = h * D b) (ht : ∀ v, T (h • v) = h • T v)
    (hl : ∀ b v, T (b • v) = D b • v + b • T v + (h*t) • (D b • T v))
    (b : B) (v : M) :
    P.eval g t T (b • v) = P.eval f.toAddMonoidHom t D b • g v +
      f b • P.eval g t T v := by
  let S := Subring.closure ({h} : Set B)
  let := S.subtype.toAlgebra
  let := (f.comp S.subtype).toAlgebra
  let : Module S M := Module.compHom M S.subtype
  let : Module S N := Module.compHom N (f.comp S.subtype)
  have : IsScalarTower S B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S C N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let k : B →ₐ[S] C := { f with commutes' := fun _ => rfl }
  let l : M →ₗ[S] N := { g with map_smul' := fun a => hg a.val }
  let d : B →ₗ[S] B := { D with map_smul' := fun a => scalar h D hd a a.property }
  let r : M →ₗ[S] M := { T with map_smul' := fun a => scalar h T ht a a.property }
  let s : S := ⟨h,Subring.subset_closure rfl⟩
  exact P.eval_rule k l hg s t hp d r hl b v

end Masullo.ADII.Scholze.TaylorCrystal.LogData
