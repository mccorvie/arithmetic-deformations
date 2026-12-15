module

public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Words
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import StacksFrontier.LinearAlgebra.ExteriorPower.ScalarTower

/-! Cartan homotopy for a change in one coordinate of a free presentation. -/
noncomputable section
namespace Masullo.ADIV.SlotKoszul
open scoped TensorProduct Classical
open exteriorPower
universe u
variable {R M ι : Type u} [CommRing R] [CommRing M] [Algebra R M]
local notation "Ω" B:arg p:arg => (⋀[B]^(p) (ι →₀ B))
local notation "e" B:arg => (fun j : ι => Finsupp.single j (1 : B))
local notation "c" i:arg => contraction (Finsupp.lapply (R := R) (M := R) i)

private def pull (v : ι → ι →₀ M) (p : ℕ) : Ω R p →ₗ[R] Ω M p :=
  (towerMap R M (ι →₀ M) p).comp (exteriorPower.map p (Finsupp.linearCombination R v))

private theorem pull_word (v : ι → ι →₀ M) (p : ℕ) (w : Fin p → ι) :
    pull v p (ιMulti R p ((e R) ∘ w)) = ιMulti M p (v ∘ w) := by
  have he : Finsupp.linearCombination R v ∘ ((e R) ∘ w) = v ∘ w := by
    funext k
    simp only [Function.comp_apply, Finsupp.linearCombination_single, one_smul]
  rw [pull, LinearMap.comp_apply, map_apply_ιMulti, he, towerMap_ιMulti]

private theorem pull_wedge (v : ι → ι →₀ M) (j : ι) (p : ℕ) (w : Ω R p) :
    pull v (p+1) (wedgeLeft ((e R) j) p w) = wedgeLeft (v j) p (pull v p w) := by
  induction w using word_induction with
  | hz => simp only [map_zero]
  | ha _ _ h k => rw [map_add, map_add, map_add, map_add, h, k]
  | hw r w =>
    have he {U : Type u} (f : ι → U) :
        Fin.cons (f j) (f ∘ w) = f ∘ Fin.cons j w := by
      funext k
      cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    rw [map_smul, map_smul, map_smul, ← IsScalarTower.algebraMap_smul M r,
      ← IsScalarTower.algebraMap_smul M r, map_smul, wedgeLeft_ιMulti, he (e R), pull_word,
      pull_word, wedgeLeft_ιMulti, he]

private theorem cartan_step (i j : ι) (p : ℕ) (w : Ω R (p+1)) :
    (c i) (p+1) (wedgeLeft ((e R) j) (p+1) w) =
      (if j = i then w else 0) - wedgeLeft ((e R) j) p ((c i) p w) := by
  rw [eq_sub_iff_add_eq]
  have h := LinearMap.congr_fun
    (contraction_comp_wedgeLeft_add_wedgeLeft_comp_contraction
      (Finsupp.lapply (R := R) (M := R) i) ((e R) j) p) w
  by_cases hij : j = i <;> simpa only [hij, ite_false, ite_true, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.lapply_apply, Finsupp.single_apply, LinearMap.zero_apply,
    one_smul, zero_smul] using h

private theorem cartan_zero (i j : ι) (w : Ω R 0) :
    (c i) 0 (wedgeLeft ((e R) j) 0 w) = if j = i then w else 0 := by
  have h := LinearMap.congr_fun
    (contraction_comp_wedgeLeft_zero (Finsupp.lapply (R := R) (M := R) i) ((e R) j)) w
  by_cases hij : j = i <;> simpa only [hij, ite_false, ite_true, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.lapply_apply, Finsupp.single_apply, LinearMap.zero_apply, one_smul, zero_smul] using h

private theorem left_add (a b : ι →₀ M) (p : ℕ) (w : Ω M p) :
    wedgeLeft (a+b) p w = wedgeLeft a p w + wedgeLeft b p w := by
  apply Subtype.ext
  simp only [coe_wedgeLeft, map_add, add_mul, Submodule.coe_add]

private theorem left_switch (a b : ι →₀ M) (p : ℕ) (w : Ω M p) :
    wedgeLeft a (p+1) (wedgeLeft b p w) = -wedgeLeft b (p+1) (wedgeLeft a p w) := by
  apply eq_neg_of_add_eq_zero_left
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_wedgeLeft, ← mul_assoc, ← add_mul,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul, Submodule.coe_zero]

private theorem pull_empty (v v' : ι → ι →₀ M) (w : Ω R 0) : pull v 0 w = pull v' 0 w := by
  induction w using word_induction with
  | hz => rw [map_zero, map_zero]
  | ha _ _ h k => rw [map_add, map_add, h, k]
  | hw r w =>
    rw [map_smul, map_smul, pull_word, pull_word, show v ∘ w = v' ∘ w from funext fun k => k.elim0]

private theorem pull_change (i : ι) (v v' : ι → ι →₀ M) (s : ι →₀ M)
    (hv : ∀ j, v' j = v j + if j = i then s else 0)
    (p : ℕ) (w : Fin (p+1) → ι) :
    let z := ιMulti R (p+1) ((e R) ∘ w)
    pull v' (p+1) z = pull v (p+1) z + wedgeLeft s p (pull v p ((c i) p z)) := by
  induction p with
  | zero =>
    let t := ιMulti R 0 ((e R) ∘ (Fin.elim0 : Fin 0 → ι))
    have he : ιMulti R 1 ((e R) ∘ w) = wedgeLeft ((e R) (w 0)) 0 t := by
      unfold t
      rw [wedgeLeft_ιMulti]
      congr 1
      funext j
      exact Fin.cases rfl (fun k => k.elim0) j
    dsimp only
    rw [he, pull_wedge, pull_wedge, cartan_zero, hv, left_add, pull_empty v' v]
    split
    · rfl
    · simp only [map_zero, Subtype.ext_iff, coe_wedgeLeft, Submodule.coe_add, map_zero,
        zero_mul, Submodule.coe_zero]
  | succ p ih =>
    let u := fun k : Fin (p+1) => w k.succ
    let t := ιMulti R (p+1) ((e R) ∘ u)
    have he : ιMulti R (p+2) ((e R) ∘ w) = wedgeLeft ((e R) (w 0)) (p+1) t := by
      unfold t
      rw [wedgeLeft_ιMulti]
      congr 1
      funext j
      cases j using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, u]
    dsimp only
    rw [he, pull_wedge, pull_wedge, cartan_step, map_sub, pull_wedge, map_sub, hv, left_add,
      show pull v' (p+1) t = _ from ih u, map_add, left_switch (v (w 0)) s]
    split
    · rw [map_add, ← LinearMap.comp_apply (f := wedgeLeft s (p+1)) (g := wedgeLeft s p), wedgeLeft_comp_wedgeLeft, LinearMap.zero_apply]
      unfold t
      abel
    · rw [map_zero, map_zero]
      have hz (a : Ω M (p+1)) : wedgeLeft (0 : ι →₀ M) (p+1) a = 0 := by
        apply Subtype.ext
        rw [coe_wedgeLeft, map_zero, zero_mul]; rfl
      rw [hz]
      unfold t
      abel

variable [Fintype ι] (D : ι → M →ₗ[R] M)
  (d : ∀ p, (⋀[M]^p (ι →₀ M)) →ₗ[R] (⋀[M]^(p+1) (ι →₀ M)))

private theorem pull_d
    (hd : ∀ p x (w : Fin p → M), d p (x • ιMulti M p (grad D ∘ w)) =
      wedgeLeft (grad D x) p (ιMulti M p (grad D ∘ w)))
    (z : ι → M) (p : ℕ) (x : M) (w : Ω R p) :
    d p (x • pull (grad D ∘ z) p w) = wedgeLeft (grad D x) p (pull (grad D ∘ z) p w) := by
  induction w using word_induction with
  | hz => simp only [map_zero, smul_zero]
  | ha _ _ h k => rw [map_add, smul_add, map_add, h, k, map_add]
  | hw r w =>
    rw [map_smul (pull (grad D ∘ z) p) r, pull_word, smul_comm x r, map_smul, ← IsScalarTower.algebraMap_smul M r,
      ← IsScalarTower.algebraMap_smul M r, map_smul (wedgeLeft (grad D x) p)]
    exact congrArg (algebraMap R M r • ·) (hd p x (z ∘ w))

private theorem hom_exists (v : ι → ι →₀ M) (I : M →ₗ[R] M) (i : ι) (p : ℕ) :
    ∃ h : Ω M (p+1) →ₗ[R] Ω M p, ∀ x (w : Fin (p+1) → ι),
      h (x • ιMulti M (p+1) ((e M) ∘ w)) =
      I x • pull v p ((c i) p (ιMulti R (p+1) ((e R) ∘ w))) := by
  obtain ⟨a,ha⟩ := forms_equiv R M ι (p+1)
  let f := (pull v p (R := R)).comp ((c i) p)
  let g : M →ₗ[R] Ω R (p+1) →ₗ[R] Ω M p :=
    { toFun := fun x => I x • f
      map_add' := by intros; rw [map_add, add_smul]
      map_smul' := by intros; rw [map_smul, smul_assoc]; rfl }
  refine ⟨(TensorProduct.lift g).comp a.symm.toLinearMap, fun x w => ?_⟩
  have he : a.symm (x • ιMulti M (p+1) ((e M) ∘ w)) =
      x ⊗ₜ[R] ιMulti R (p+1) ((e R) ∘ w) := a.symm_apply_eq.mpr (ha x w).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, TensorProduct.lift.tmul]
  rfl

private theorem left_expand (a : ι → M) (v : ι → ι →₀ M) (b : M) (s : ι →₀ M)
    (p : ℕ) (w : Ω M p) :
    wedgeLeft ((∑ j, a j • v j) + b • s) p w =
      (∑ j, a j • wedgeLeft (v j) p w) + b • wedgeLeft s p w := by
  apply Subtype.ext
  simp only [coe_wedgeLeft, map_add, map_sum, map_smul, add_mul, Finset.sum_mul, smul_mul_assoc,
    Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower]

private theorem hom_d (i : ι) (I : M →ₗ[R] M) (v : ι → ι →₀ M) (p : ℕ)
    (w : Ω R (p+1)) (x : M) :
    ∑ j, I (D j x) • pull v (p+1) ((c i) (p+1) (wedgeLeft ((e R) j) (p+1) w)) =
      I (D i x) • pull v (p+1) w -
      ∑ j, I (D j x) • wedgeLeft (v j) p (pull v p ((c i) p w)) := by
  simp only [cartan_step, map_sub, pull_wedge, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i, ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj, map_zero, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem hom_d_zero (i : ι) (I : M →ₗ[R] M) (v : ι → ι →₀ M) (w : Ω R 0) (x : M) :
    ∑ j, I (D j x) • pull v 0 ((c i) 0 (wedgeLeft ((e R) j) 0 w)) =
      I (D i x) • pull v 0 w := by
  rw [Finset.sum_eq_single i, cartan_zero, ite_eq_left rfl]
  · intro j _ hj
    rw [cartan_zero, ite_eq_right hj, map_zero, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem one_move
    (hd : ∀ p x (w : Fin p → M), d p (x • ιMulti M p (grad D ∘ w)) =
      wedgeLeft (grad D x) p (ιMulti M p (grad D ∘ w)))
    (hd' : ∀ p x (w : Fin p → ι), d p (x • ιMulti M p ((e M) ∘ w)) =
      ∑ i, D i x • wedgeLeft ((e M) i) p (ιMulti M p ((e M) ∘ w)))
    (i : ι) (z z' : ι → M) (F G : M → M) (I : M →ₗ[R] M) (s : ι →₀ M)
    (hv : ∀ j, grad D (z' j) = grad D (z j) + if j = i then s else 0)
    (hI : ∀ x, I (D i x) = G x - F x)
    (hgrad : ∀ x, grad D (I x) = (∑ j, I (D j x) • grad D (z j)) + G x • s) :
    ∃ h : ∀ p, Ω M (p+1) →ₗ[R] Ω M p, ∀ p (x : M) (w : Fin p → ι),
      let a := x • ιMulti M p ((e M) ∘ w)
      h p (d p a) + (match p, a with
        | 0, _ => 0
        | q+1, b => d q (h q b)) =
        G x • ιMulti M p (grad D ∘ z' ∘ w) - F x • ιMulti M p (grad D ∘ z ∘ w) := by
  let v := grad D ∘ z
  let v' := grad D ∘ z'
  choose h hh using hom_exists v I i
  have hhd (p : ℕ) (x : M) (w : Fin p → ι) :
      h p (d p (x • ιMulti M p ((e M) ∘ w))) =
        ∑ j, I (D j x) • pull v p ((c i) p (wedgeLeft ((e R) j) p (ιMulti R p ((e R) ∘ w)))) := by
    rw [hd', map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have he (B : Type u) [CommRing B] :
        Fin.cons ((e B) j) ((e B) ∘ w) = (e B) ∘ Fin.cons j w := by
      funext k
      cases k using Fin.cases <;> simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    rw [wedgeLeft_ιMulti, he M, hh, wedgeLeft_ιMulti, he R]
  refine ⟨h, fun p x w => ?_⟩
  dsimp only
  rw [hhd]
  have hv' : ιMulti M p (grad D ∘ z' ∘ w) = pull v' p (ιMulti R p ((e R) ∘ w)) :=
    (pull_word v' _ _).symm
  have hv0 : ιMulti M p (grad D ∘ z ∘ w) = pull v p (ιMulti R p ((e R) ∘ w)) :=
    (pull_word v _ _).symm
  rw [hv', hv0]
  cases p with
  | zero =>
    simp only [hom_d_zero, hI, sub_smul, add_zero, pull_empty v' v]
  | succ p =>
    dsimp only
    rw [hom_d, hh, pull_d D d hd z, hgrad, left_expand, pull_change i v v' s hv,
      hI, sub_smul, smul_add]
    simp only [v, Function.comp_apply]
    abel

/-- The coordinate of the gradient is the corresponding partial derivative. -/
public theorem grad_eval (x : M) (j : ι) : grad D x j = D j x := by
  simp only [grad, Finset.sum_apply', Finsupp.smul_apply, Finsupp.single_apply,
    mul_ite, mul_zero, smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Compose the homotopies along a finite sequence of single-coordinate substitutions.
The endpoints on coefficients and the partial derivatives of the integrals suffice. -/
public theorem moves
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (hd : ∀ p x (w : Fin p → ι), d p (x • ιMulti M p ((e M) ∘ w)) =
      ∑ i, D i x • wedgeLeft ((e M) i) p (ιMulti M p ((e M) ∘ w)))
    (hsq : ∀ p z, d (p+1) (d p z) = 0)
    (z : Finset ι → ι → M) (F : Finset ι → M → M)
    (hz : ∀ S i j, j ≠ i → z (insert i S) j = z S j)
    (hI : ∀ S i, i ∉ S → ∃ I : M →ₗ[R] M, (∀ x, I (D i x) = F (insert i S) x - F S x) ∧
      ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z S j)) +
        F (insert i S) x * D k (z (insert i S) i - z S i))
    (S : Finset ι) :
    ∃ h : ∀ p, Ω M (p+1) →ₗ[R] Ω M p, ∀ p (x : M) (w : Fin p → ι),
      let a := x • ιMulti M p ((e M) ∘ w)
      h p (d p a) + (match p, a with
        | 0, _ => 0
        | q+1, b => d q (h q b)) =
        F S x • ιMulti M p (grad D ∘ z S ∘ w) - F ∅ x • ιMulti M p (grad D ∘ z ∅ ∘ w) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun p x w => ?_⟩
    cases p <;> simp only [LinearMap.zero_apply, map_zero, add_zero, sub_self]
  | @insert i S hi ih =>
    obtain ⟨h,hh⟩ := ih
    obtain ⟨I,hI,hg⟩ := hI S i hi
    let s := grad D (z (insert i S) i - z S i)
    have hv (j) : grad D (z (insert i S) j) = grad D (z S j) + if j = i then s else 0 := by
      split
      next he =>
        subst j
        ext k
        rw [Finsupp.add_apply, grad_eval, grad_eval, show s = grad D (z (insert i S) i - z S i) from rfl, grad_eval, map_sub]
        abel
      next he => rw [hz S i j he, add_zero]
    have hg' (x : M) : grad D (I x) =
        (∑ j, I (D j x) • grad D (z S j)) + F (insert i S) x • s := by
      ext k
      simp only [s, grad_eval, Finsupp.add_apply, Finset.sum_apply', Finsupp.smul_apply,
        smul_eq_mul, hg]
    obtain ⟨k,hk⟩ := one_move D d (exact_step D d hD hd hsq) hd i (z S) (z (insert i S))
      (F S) (F (insert i S)) I s hv hI hg'
    refine ⟨fun p => k p + h p, fun p x w => ?_⟩
    have he := congrArg₂ (· + ·) (hk p x w) (hh p x w)
    rw [sub_add_sub_cancel] at he
    refine Eq.trans ?_ he
    cases p <;> simp only [LinearMap.add_apply, map_add, add_zero]; abel
end Masullo.ADIV.SlotKoszul
