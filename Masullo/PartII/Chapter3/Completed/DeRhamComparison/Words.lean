module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Evaluation
public import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Free differential forms on a finite family of coordinates. -/
noncomputable section
namespace Masullo.ADIV.SlotKoszul
open scoped TensorProduct Classical
open exteriorPower
universe u
variable {R M ι : Type u} [CommRing R] [CommRing M] [Algebra R M]
local notation "Ω" B:arg p:arg => (⋀[B]^(p) (ι →₀ B))
local notation "e" B:arg => (fun j : ι => Finsupp.single j (1 : B))

/-- Free exterior powers after extension of the coefficient ring. -/
public theorem forms_equiv (R M ι : Type u) [CommRing R] [CommRing M] [Algebra R M] (p : ℕ) :
    ∃ a : M ⊗[R] (⋀[R]^p (ι →₀ R)) ≃ₗ[R] (⋀[M]^p (ι →₀ M)), ∀ x (v : Fin p → ι),
      a (x ⊗ₜ[R] ιMulti R p (fun k => Finsupp.single (v k) 1)) =
        x • ιMulti M p (fun k => Finsupp.single (v k) 1) := by
  let b := TensorProduct.finsuppScalarRight R M M ι
  let c : (⋀[M]^p (M ⊗[R] (ι →₀ R))) ≃ₗ[M] (⋀[M]^p (ι →₀ M)) :=
    { exteriorPower.map p b.toLinearMap with
      invFun := exteriorPower.map p b.symm.toLinearMap
      left_inv := by
        intro x
        change exteriorPower.map p b.symm.toLinearMap (exteriorPower.map p b.toLinearMap x) = x
        rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
          exteriorPower.map_id, LinearMap.id_apply]
      right_inv := by
        intro x
        change exteriorPower.map p b.toLinearMap (exteriorPower.map p b.symm.toLinearMap x) = x
        rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.comp_symm,
          exteriorPower.map_id, LinearMap.id_apply] }
  refine ⟨((baseChangeEquiv R (ι →₀ R) M p).trans c).restrictScalars R, fun x v => ?_⟩
  change exteriorPower.map p b.toLinearMap (baseChangeEquiv R (ι →₀ R) M p _) = _
  rw [baseChangeEquiv_tmul_ιMulti, map_smul, map_apply_ιMulti]
  congr 2
  funext j
  exact b.eq_symm_apply.mp (TensorProduct.finsuppScalarRight_symm_apply_single (v j) 1).symm

/-- Induction on free forms, keeping the coefficient in the induction step. -/
public theorem word_induction {p : ℕ} (P : Ω M p → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hw : ∀ (x : M) (w : Fin p → ι), P (x • ιMulti M p ((e M) ∘ w))) (z : Ω M p) : P z := by
  have hs : Submodule.span M (Set.range (e M)) = ⊤ := by
    rw [← Set.image_univ, ← Finsupp.supported_eq_span_single, Finsupp.supported_univ]
  have hm := (ιMulti_span_of_span M p _ hs).ge (show z ∈ (⊤ : Submodule M _) from Submodule.mem_top)
  suffices ∀ x : M, P (x • z) by simpa only [one_smul] using this 1
  induction hm using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,h,rfl⟩ := h
    choose v hv using fun k => h (Set.mem_range_self (f := a) k)
    exact fun x => by rw [← funext hv]; exact hw x v
  | zero => exact fun _ => by rw [smul_zero]; exact hz
  | add _ _ _ _ h k => exact fun x => by rw [smul_add]; exact ha _ _ (h x) (k x)
  | smul a _ _ h => exact fun x => by rw [smul_smul]; exact h _

variable [Fintype ι] (D : ι → M →ₗ[R] M)

/-- Gradient with respect to the given partial derivatives. -/
@[expose] public def grad (x : M) : ι →₀ M := ∑ i, D i x • (e M) i

private theorem left_sum (p : ℕ) (z : Ω M p) (a : ι → M) (v : ι → ι →₀ M) :
    wedgeLeft (∑ i, a i • v i) p z = ∑ i, a i • wedgeLeft (v i) p z := by
  apply Subtype.ext
  simp only [coe_wedgeLeft, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Submodule.coe_sum,
    Submodule.coe_smul_of_tower]

private theorem product
    (d : (p : ℕ) → Ω M p →ₗ[R] Ω M (p+1))
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hd : ∀ p x (w : Fin p → ι), d p (x • ιMulti M p ((e M) ∘ w)) =
      ∑ i, D i x • wedgeLeft ((e M) i) p (ιMulti M p ((e M) ∘ w)))
    (p : ℕ) (x : M) (z : Ω M p) :
    d p (x • z) = x • d p z + wedgeLeft (grad D x) p z := by
  induction z using word_induction with
  | hz => simp only [smul_zero, map_zero, add_zero]
  | ha u v hu hv =>
    rw [smul_add, map_add, hu, hv, map_add, map_add, smul_add]
    abel
  | hw y w =>
    rw [smul_smul, hd, hd, grad, left_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hD, add_smul, map_smul, smul_smul, smul_smul, mul_comm (D i x)]

/-- Exterior differentiation on wedges of arbitrary exact one-forms. -/
public theorem exact_step
    (d : (p : ℕ) → Ω M p →ₗ[R] Ω M (p+1))
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hd : ∀ p x (w : Fin p → ι), d p (x • ιMulti M p ((e M) ∘ w)) =
      ∑ i, D i x • wedgeLeft ((e M) i) p (ιMulti M p ((e M) ∘ w)))
    (hsq : ∀ p z, d (p+1) (d p z) = 0) (p : ℕ) (x : M) (w : Fin p → M) :
    d p (x • ιMulti M p (grad D ∘ w)) = wedgeLeft (grad D x) p (ιMulti M p (grad D ∘ w)) := by
  rw [product D d hD hd]
  suffices d p (ιMulti M p (grad D ∘ w)) = 0 by rw [this, smul_zero, zero_add]
  induction p with
  | zero =>
    have h : grad D ∘ w = (e M) ∘ (Fin.elim0 : Fin 0 → ι) := funext fun k => k.elim0
    rw [h, ← one_smul M (ιMulti M 0 _), hd]
    apply Finset.sum_eq_zero
    intro i _
    have he := hD i 1 1
    rw [mul_one, one_mul, eq_comm, add_eq_left] at he
    rw [he, zero_smul]
  | succ p ih =>
    let v := fun k : Fin p => w k.succ
    have he : grad D ∘ w = Fin.cons (grad D (w 0)) (grad D ∘ v) := by
      funext k
      cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, v]
    rw [he, ← wedgeLeft_ιMulti]
    have h := hsq p (w 0 • ιMulti M p (grad D ∘ v))
    rwa [product D d hD hd, ih v, smul_zero, zero_add] at h
end Masullo.ADIV.SlotKoszul
