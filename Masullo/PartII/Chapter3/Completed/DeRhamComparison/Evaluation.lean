module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Koszul
public import Mathlib.Algebra.Algebra.Basic
import StacksFrontier.LinearAlgebra.ExteriorPower.ScalarTower
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Substitution on the pure wedges of a free presentation. -/
noncomputable section
namespace Masullo.ADIV.SlotKoszul
open scoped TensorProduct Classical
open exteriorPower
universe u
variable {R M ι B L T : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing B] [Algebra R B] [AddCommGroup L] [Module B L] [AddCommGroup T] [Module R T]

/-- Linear substitution on words, with arbitrary images of the free differentials. -/
public theorem substitution (t : M →ₗ[R] B) (v : ι → L) (p : ℕ)
    (a : (⋀[B]^p L) →+ T)
    (ha : ∀ r w, a (algebraMap R B r • w) = r • a w) :
    ∃ u : M ⊗[R] (⋀[R]^p (ι →₀ R)) →ₗ[R] T,
      ∀ (x : M) (w : Fin p → ι), u (x ⊗ₜ[R] ιMulti R p (fun k => Finsupp.single (w k) 1)) =
        a (t x • ιMulti B p (v ∘ w)) := by
  let : Module R L := Module.compHom L (algebraMap R B)
  let : IsScalarTower R B L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let b : (⋀[B]^p L) →ₗ[R] T :=
    { a with map_smul' := fun r w => by rw [← IsScalarTower.algebraMap_smul B]; exact ha r w }
  let f := (towerMap R B L p).comp (exteriorPower.map p (Finsupp.linearCombination R v))
  let g : M →ₗ[R] (⋀[R]^p (ι →₀ R)) →ₗ[R] T :=
    { toFun := fun x => b.comp (t x • f)
      map_add' := fun x y => by rw [map_add, add_smul, LinearMap.comp_add]
      map_smul' := fun r x => by
        rw [map_smul, smul_assoc, LinearMap.comp_smul]
        rfl }
  refine ⟨TensorProduct.lift g, fun x w => ?_⟩
  change a (t x • f (ιMulti R p _)) = _
  have he : Finsupp.linearCombination R v ∘ (fun k => Finsupp.single (w k) 1) = v ∘ w := by
    funext k
    rw [Function.comp_apply, Finsupp.linearCombination_single, one_smul]
    rfl
  rw [LinearMap.comp_apply, map_apply_ιMulti, he, towerMap_ιMulti]

/-- Expansion of a differential in the first wedge slot. -/
public theorem differential_word [Fintype ι] (v : ι → L) (c : ι → B)
    (p : ℕ) (w : Fin p → L) :
    ιMulti B (p+1) (Fin.cons (∑ i, c i • v i) w) =
      ∑ i, c i • ιMulti B (p+1) (Fin.cons (v i) w) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, Matrix.vecTail, Fin.cons_comp_succ, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]

end Masullo.ADIV.SlotKoszul
