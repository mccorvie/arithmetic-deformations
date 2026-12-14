module

public import Masullo.GeneralBases.PDPoly
public import Masullo.Foundations.DividedPowers.Factorial
public import Masullo.Foundations.Completion.Module
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.AlgebraTower
public import StacksFrontier.AlgebraicGeometry.Crystalline.Differentials.DeRham
import Masullo.GeneralBases.Sec4_Contraction_Imports

/-! # Contractions and factorial bounds in the crystalline comparison

GB v1 §§4.2–4.4 and ADI v1 Appendix A.4. In a column the form degree is fixed
and the cofaces act on tensor slots. In a row the PD de Rham differential acts
on the variable differences. We use the universal PD differentials and their
exterior powers for the row, including for the mixed differential estimate.
-/

public section
noncomputable section

namespace Masullo.PDPoly

open Crystalline CategoryTheory
open scoped TensorProduct Simplicial Pointwise

namespace Column

universe u

variable {R : Type u} [CommRing R] (M : SimplexCategory ⥤ ModuleCat.{u} R)
variable (d μ : ℕ)

-- In cosimplicial degree r the coordinate one-forms are free on dt_i(e).
-- Moving the free factor across the tensor product leaves the coefficients M(r).
local notation:max "coords" r:arg => (Fin ((r) + 1) × Fin d →₀ R)
local notation:max "forms" r:arg => (⋀[R]^μ (coords r))
local notation:max "carrier" r:arg => (M.obj ⦋r⦌ ⊗[R] (forms r))

/-- Paper: ADI (A.4.13), p. 117. In chosen étale coordinates the column in degree
`r` has coefficient module `M(r)` tensored with the exterior power on the slots. -/
@[expose] def term (r : ℕ) : ModuleCat R :=
  ModuleCat.of R (carrier r)

/-- Paper: ADI Lemma A.4.2.2, p. 118. The alternating coface differential
inserts a slot in both coefficients and forms. -/
@[expose] def differential (r : ℕ) : carrier r →ₗ[R] carrier (r + 1) :=
  ∑ j : Fin (r + 2), (-1 : ℤ) ^ (j : ℕ) •
    TensorProduct.map (M.map (SimplexCategory.δ j)).hom
      (exteriorPower.map μ (Finsupp.lmapDomain R R
        (fun p : Fin (r + 1) × Fin d ↦ (j.succAbove p.1, p.2))))

/-- Paper: ADI (A.4.14), p. 118. In summand `i`, keep the differentials in slots
through `i`, then merge slots `i,i+1` by the codegeneracy on both factors.
The sign before totalization is `(-1)^(i+1)`. -/
@[expose] def homotopy (r : ℕ) : carrier (r + 1) →ₗ[R] carrier r :=
  ∑ i : Fin (r + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
    TensorProduct.map (M.map (SimplexCategory.σ i)).hom
      (exteriorPower.map μ (Finsupp.linearCombination R
        (fun p : Fin (r + 2) × Fin d ↦
          if p.1.val ≤ i.val then Finsupp.single (i.predAbove p.1, p.2) 1
          else 0)))

/-- Paper: ADI Lemma A.4.2.2, p. 118. In cosimplicial degree zero, the only
homotopy term is the homotopy after the differential, for positive form degree. -/
theorem homotopy_differential_zero (hμ : 0 < μ) :
    (homotopy M d μ 0).comp (differential M d μ 0) = LinearMap.id := by
  let K : coords 1 →ₗ[R] coords 0 := Finsupp.linearCombination R
    (fun p ↦ if p.1.val ≤ (0 : Fin 1).val then Finsupp.single ((0 : Fin 1).predAbove p.1, p.2) 1 else 0)
  let C (j : Fin 2) : coords 0 →ₗ[R] coords 1 :=
    Finsupp.lmapDomain R R (fun p ↦ (j.succAbove p.1, p.2))
  have hzero : K.comp (C 0) = 0 := by
    apply Finsupp.lhom_ext
    intro p c
    obtain ⟨j, k⟩ := p
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    simp [K, C, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single]
  have hone : K.comp (C 1) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p c
    obtain ⟨j, k⟩ := p
    have hj : j = 0 := Fin.ext (by omega)
    subst j
    simp [K, C, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single]
  have hz : exteriorPower.map μ (0 : coords 0 →ₗ[R] coords 0) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    let j : Fin μ := ⟨0, hμ⟩
    simpa only [exteriorPower.map_comp_ιMulti, AlternatingMap.compLinearMap_apply,
      LinearMap.zero_apply, Function.comp_apply, LinearMap.zero_compAlternatingMap,
      zero_apply] using
      (exteriorPower.ιMulti R μ).map_coord_zero (m := fun _ ↦ (0 : coords 0)) j rfl
  have hf (j : Fin 2) : (M.map (SimplexCategory.σ (0 : Fin 1))).hom.comp
      (M.map (SimplexCategory.δ j)).hom = LinearMap.id := by
    have hj : j = (0 : Fin 1).castSucc ∨ j = (0 : Fin 1).succ := by
      fin_cases j <;> decide
    rcases hj with rfl | rfl
    · simp only [← ModuleCat.hom_comp, ← M.map_comp, SimplexCategory.δ_comp_σ_self,
        M.map_id, ModuleCat.hom_id]
    · simp only [← ModuleCat.hom_comp, ← M.map_comp, SimplexCategory.δ_comp_σ_succ,
        M.map_id, ModuleCat.hom_id]
  rw [homotopy, differential, Fin.sum_univ_one, Fin.sum_univ_two]
  change ((-1 : ℤ) ^ ((0 : Fin 1).val + 1) •
    TensorProduct.map (M.map (SimplexCategory.σ (0 : Fin 1))).hom
      (exteriorPower.map μ K)).comp
    ((-1 : ℤ) ^ (0 : Fin 2).val •
      TensorProduct.map (M.map (SimplexCategory.δ (0 : Fin 2))).hom (exteriorPower.map μ (C 0)) +
      (-1 : ℤ) ^ (1 : Fin 2).val •
        TensorProduct.map (M.map (SimplexCategory.δ (1 : Fin 2))).hom
          (exteriorPower.map μ (C 1))) = _
  have h₀ : (-1 : ℤ) ^ (0 : Fin 2).val = 1 := by decide
  have h₁ : (-1 : ℤ) ^ (1 : Fin 2).val = -1 := by decide
  have hσ : (-1 : ℤ) ^ ((0 : Fin 1).val + 1) = -1 := by decide
  rw [h₀, h₁, hσ, one_zsmul, neg_one_zsmul, neg_one_zsmul, LinearMap.neg_comp,
    LinearMap.comp_add, LinearMap.comp_neg, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, ← exteriorPower.map_comp, ← exteriorPower.map_comp,
    hf, hf, hzero, hone, hz, exteriorPower.map_id, TensorProduct.map_zero_right,
    TensorProduct.map_id]
  simp only [zero_add, neg_neg]

section

open Opposite AlgebraicTopology

private def maskedCoordinates {a b : SimplexCategory} (u : a ⟶ b)
    (P : Fin (a.len + 1) → Prop) [DecidablePred P] : coords a.len →ₗ[R] coords b.len :=
  Finsupp.linearCombination R fun p ↦
    if P p.1 then Finsupp.single (u p.1, p.2) 1 else 0

private def maskedMap {a b : SimplexCategory} (u : a ⟶ b)
    (P : Fin (a.len + 1) → Prop) [DecidablePred P] : carrier a.len →ₗ[R] carrier b.len :=
  TensorProduct.map (M.map u).hom (exteriorPower.map μ (maskedCoordinates (R := R) d u P))

private theorem maskedMap_congr {a b : SimplexCategory} {u v : a ⟶ b} (hu : u = v)
    {P Q : Fin (a.len + 1) → Prop} [iP : DecidablePred P] [iQ : DecidablePred Q]
    (h : ∀ j, P j ↔ Q j) : maskedMap M d μ u P = maskedMap M d μ v Q := by
  subst v
  have hPQ : P = Q := funext fun j ↦ propext (h j)
  subst Q
  cases Subsingleton.elim iP iQ
  rfl

private theorem maskedMap_comp {a b c : SimplexCategory} (u : a ⟶ b) (v : b ⟶ c)
    (P : Fin (a.len + 1) → Prop) (Q : Fin (b.len + 1) → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (maskedMap M d μ v Q).comp (maskedMap M d μ u P) =
      maskedMap M d μ (u ≫ v) (fun j ↦ P j ∧ Q (u j)) := by
  simp only [maskedMap, ← TensorProduct.map_comp, ← exteriorPower.map_comp,
    ← ModuleCat.hom_comp, ← M.map_comp]
  congr 2
  apply Finsupp.lhom_ext
  intro p r
  by_cases hp : P p.1 <;> by_cases hq : Q (u p.1) <;>
    simp only [maskedCoordinates, LinearMap.comp_apply, Finsupp.linearCombination_single,
      hp, hq, true_and, false_and, ite_true, ite_false, map_smul, one_smul, map_zero,
      smul_zero]; rfl

private theorem maskedCoordinates_top {a b : SimplexCategory} (u : a ⟶ b) :
    maskedCoordinates (R := R) d u (fun _ ↦ True) =
      Finsupp.lmapDomain R R (fun p ↦ (u p.1, p.2)) := by
  apply Finsupp.lhom_ext
  intro p r
  simp only [maskedCoordinates, Finsupp.linearCombination_single, ite_true,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem maskedMap_id (a : SimplexCategory) :
    maskedMap M d μ (𝟙 a) (fun _ ↦ True) = LinearMap.id := by
  rw [maskedMap, maskedCoordinates_top, M.map_id, ModuleCat.hom_id]
  have h : (fun p : Fin (a.len + 1) × Fin d ↦ ((𝟙 a : a ⟶ a) p.1, p.2)) = id :=
    funext fun p ↦ rfl
  rw [h, Finsupp.lmapDomain_id, exteriorPower.map_id, TensorProduct.map_id]

private theorem maskedMap_zero (hμ : 0 < μ) {a b : SimplexCategory} (u : a ⟶ b) :
    maskedMap M d μ u (fun _ ↦ False) = 0 := by
  have hz : maskedCoordinates (R := R) d u (fun _ ↦ False) = 0 := by
    apply Finsupp.lhom_ext
    intro p r
    simp only [maskedCoordinates, Finsupp.linearCombination_single, ite_false, smul_zero,
      LinearMap.zero_apply]
  have hΛ : exteriorPower.map μ (0 : coords a.len →ₗ[R] coords b.len) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simpa only [exteriorPower.map_comp_ιMulti, AlternatingMap.compLinearMap_apply,
      LinearMap.zero_apply, LinearMap.zero_compAlternatingMap, zero_apply] using
      (exteriorPower.ιMulti R μ).map_coord_zero (m := fun _ ↦ (0 : coords b.len)) ⟨0, hμ⟩ rfl
  rw [maskedMap, hz, hΛ, TensorProduct.map_zero_right]

private def slotFunctor : SimplexCategory ⥤ ModuleCat.{u} R where
  obj a := term M d μ a.len
  map u := ModuleCat.ofHom (maskedMap M d μ u (fun _ ↦ True))
  map_id a := ModuleCat.hom_injective (maskedMap_id M d μ a)
  map_comp u v := ModuleCat.hom_injective (by
    change maskedMap M d μ (u ≫ v) (fun _ ↦ True) =
      (maskedMap M d μ v (fun _ ↦ True)).comp (maskedMap M d μ u (fun _ ↦ True))
    rw [maskedMap_comp]
    exact maskedMap_congr M d μ rfl (fun _ ↦ ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩))

private def slotCut {n : ℕ} (i : Fin (n + 1)) : carrier (n + 1) →ₗ[R] carrier n :=
  maskedMap M d μ (SimplexCategory.σ i) (fun j ↦ j.val ≤ i.val)

private def slotHomotopy (hμ : 0 < μ) :
    SimplicialObject.Homotopy (𝟙 (slotFunctor M d μ).op) 0 where
  h i := (ModuleCat.ofHom (slotCut M d μ i)).op
  h_zero_comp_δ_zero n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ (0 : Fin (n + 1))).comp
      (maskedMap M d μ (SimplexCategory.δ (0 : Fin (n + 2))) (fun _ ↦ True)) = 0
    rw [slotCut, maskedMap_comp]
    refine (maskedMap_congr M d μ (v := 𝟙 ⦋n⦌)
      (SimplexCategory.δ_comp_σ_self' (Fin.ext rfl)) (Q := fun _ ↦ False) ?_).trans
      (maskedMap_zero M d μ hμ _)
    intro j
    simp [SimplexCategory.δ_apply]
  h_last_comp_δ_last n := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ (Fin.last n)).comp
      (maskedMap M d μ (SimplexCategory.δ (Fin.last (n + 1))) (fun _ ↦ True)) = LinearMap.id
    rw [slotCut, maskedMap_comp]
    refine (maskedMap_congr M d μ (v := 𝟙 ⦋n⦌)
      (SimplexCategory.δ_comp_σ_succ' (by simp)) (Q := fun _ ↦ True) ?_).trans
      (maskedMap_id M d μ _)
    intro j
    simp only [true_and, iff_true, SimplexCategory.δ_apply, Fin.succAbove_last,
      Fin.val_castSucc, Fin.val_last]
    omega
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ j.succ).comp
      (maskedMap M d μ (SimplexCategory.δ i.castSucc) (fun _ ↦ True)) =
      (maskedMap M d μ (SimplexCategory.δ i) (fun _ ↦ True)).comp (slotCut M d μ j)
    rw [slotCut, slotCut, maskedMap_comp, maskedMap_comp]
    apply maskedMap_congr M d μ (SimplexCategory.δ_comp_σ_of_le hij)
    intro k
    simp only [true_and, and_true, SimplexCategory.δ_apply, Fin.succAbove,
      Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.le_def] at hij ⊢
    split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  h_succ_comp_δ_castSucc_succ j := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ j.succ).comp
      (maskedMap M d μ (SimplexCategory.δ j.castSucc.succ) (fun _ ↦ True)) =
      (slotCut M d μ j.castSucc).comp
        (maskedMap M d μ (SimplexCategory.δ j.castSucc.succ) (fun _ ↦ True))
    rw [slotCut, slotCut, maskedMap_comp, maskedMap_comp]
    apply maskedMap_congr M d μ
      ((SimplexCategory.δ_comp_σ_self' (Fin.succ_castSucc j)).trans
        (SimplexCategory.δ_comp_σ_succ (i := j.castSucc)).symm)
    intro k
    simp only [true_and, SimplexCategory.δ_apply, Fin.succAbove,
      Fin.val_castSucc, Fin.val_succ, Fin.lt_def]
    split_ifs <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ j.castSucc).comp
      (maskedMap M d μ (SimplexCategory.δ i.succ) (fun _ ↦ True)) =
      (maskedMap M d μ (SimplexCategory.δ i) (fun _ ↦ True)).comp (slotCut M d μ j)
    rw [slotCut, slotCut, maskedMap_comp, maskedMap_comp]
    apply maskedMap_congr M d μ (SimplexCategory.δ_comp_σ_of_gt hji)
    intro k
    simp only [true_and, and_true, SimplexCategory.δ_apply, Fin.succAbove,
      Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at hji ⊢
    split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at *
    case neg => omega
  h_comp_σ_castSucc_of_le i j hij := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ j).comp
      (maskedMap M d μ (SimplexCategory.σ i.castSucc) (fun _ ↦ True)) =
      (maskedMap M d μ (SimplexCategory.σ i) (fun _ ↦ True)).comp (slotCut M d μ j.succ)
    rw [slotCut, slotCut, maskedMap_comp, maskedMap_comp]
    apply maskedMap_congr M d μ (SimplexCategory.σ_comp_σ hij)
    intro k
    simp only [true_and, and_true, SimplexCategory.σ_apply, Fin.predAbove,
      Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.le_def] at hij ⊢
    split_ifs <;>
      simp only [Fin.val_pred, Fin.coe_castPred] at * <;> omega
  h_comp_σ_succ_of_lt i j hji := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_injective
    change (slotCut M d μ j).comp
      (maskedMap M d μ (SimplexCategory.σ i.succ) (fun _ ↦ True)) =
      (maskedMap M d μ (SimplexCategory.σ i) (fun _ ↦ True)).comp (slotCut M d μ j.castSucc)
    rw [slotCut, slotCut, maskedMap_comp, maskedMap_comp]
    apply maskedMap_congr M d μ (SimplexCategory.σ_comp_σ hji).symm
    intro k
    simp only [true_and, and_true, SimplexCategory.σ_apply, Fin.predAbove,
      Fin.val_castSucc, Fin.val_succ, Fin.lt_def, Fin.le_def] at hji ⊢
    split_ifs <;> simp only [Fin.val_pred, Fin.coe_castPred] at *
    case pos => omega

private theorem slotHomotopy_alternating (hμ : 0 < μ) (n : ℕ) :
    (((slotHomotopy M d μ hμ).toChainHomotopy).hom n (n + 1)).unop.hom =
      homotopy M d μ n := by
  change (SimplicialObject.Homotopy.ToChainHomotopy.hom
    (slotHomotopy M d μ hμ) n (n + 1)).unop.hom = _
  rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  simp only [unop_neg, unop_sum, unop_zsmul, ModuleCat.hom_neg, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, homotopy, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ, mul_neg, mul_one, neg_smul]
  rfl

private theorem slotDifferential_alternating (n : ℕ) :
    (((alternatingFaceMapComplex _).obj (slotFunctor M d μ).op).d (n + 1) n).unop.hom =
      differential M d μ n := by
  rw [alternatingFaceMapComplex_obj_d]
  simp only [AlternatingFaceMapComplex.objD, unop_sum, unop_zsmul, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, differential]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (-1 : ℤ) ^ i.val • maskedMap M d μ (SimplexCategory.δ i) (fun _ ↦ True) = _
  rw [maskedMap, maskedCoordinates_top]
  rfl

end

/-- Paper: ADI Lemma A.4.2.2, p. 118. The column homotopy contracts each
positive form degree. Multiplying both maps by `(-1)^μ` gives the totalization sign. -/
theorem differential_homotopy_add_homotopy_differential (hμ : 0 < μ) (r : ℕ) :
    (differential M d μ r).comp (homotopy M d μ r) +
      (homotopy M d μ (r + 1)).comp (differential M d μ (r + 1)) = LinearMap.id := by
  let H := (slotHomotopy M d μ hμ).toChainHomotopy
  have h := H.comm (r + 1)
  rw [dNext_eq _ (i' := r) (w := rfl), prevD_eq _ (j' := r + 2) (w := rfl)] at h
  have he := congrArg (fun f ↦ f.unop.hom) h
  simp only [H, AlgebraicTopology.alternatingFaceMapComplex_map_f, NatTrans.id_app, Limits.zero_app,
    unop_add, unop_comp, ModuleCat.hom_add, ModuleCat.hom_comp, add_zero, slotHomotopy_alternating,
    slotDifferential_alternating] at he
  exact he.symm

/-- Paper: ADI Lemma A.4.2.2, p. 118. The homotopy commutes with a morphism of
cosimplicial coefficients, in particular with every transition in precision. -/
theorem homotopy_natural {M' : SimplexCategory ⥤ ModuleCat.{u} R} (f : M ⟶ M') (r : ℕ)
    (x : carrier (r + 1)) :
    TensorProduct.map (f.app ⦋r⦌).hom (LinearMap.id : forms r →ₗ[R] forms r)
        (homotopy M d μ r x) =
      homotopy M' d μ r
        (TensorProduct.map (f.app ⦋r + 1⦌).hom (LinearMap.id : forms (r + 1) →ₗ[R] forms (r + 1)) x) := by
  simp only [homotopy, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (((-1 : ℤ) ^ (i.val + 1)) • ·) ?_
  have hn := congrArg ModuleCat.Hom.hom (f.naturality (SimplexCategory.σ i))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at hn
  rw [TensorProduct.map_map, TensorProduct.map_map, hn, LinearMap.id_comp, LinearMap.comp_id]

/-- Paper: ADI (A.4.14), p. 118. With constant integral coefficients and one
coordinate, the column identity recovers a nonzero one-form in slot zero. -/
theorem integral_slot_witness :
    let M := (Functor.const SimplexCategory).obj (ModuleCat.of ℤ ℤ)
    let x : M.obj ⦋0⦌ ⊗[ℤ] (⋀[ℤ]^1 (Fin 1 × Fin 1 →₀ ℤ)) :=
      (1 : ℤ) ⊗ₜ[ℤ] exteriorPower.ιMulti ℤ 1 (fun _ ↦ Finsupp.single ((0 : Fin 1), (0 : Fin 1)) (1 : ℤ))
    x ≠ 0 ∧ homotopy M 1 1 0 (differential M 1 1 0 x) = x := by
  dsimp only
  refine ⟨?_, DFunLike.congr_fun (homotopy_differential_zero _ 1 1 Nat.one_pos) _⟩
  intro h
  let e := TensorProduct.lid ℤ (⋀[ℤ]^1 (Fin 1 × Fin 1 →₀ ℤ))
  have he := congrArg e h
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at he
  have hc := congrArg (exteriorPower.oneEquiv ℤ (Fin 1 × Fin 1 →₀ ℤ)) he
  rw [exteriorPower.oneEquiv_ιMulti, map_zero] at hc
  have hcoeff := DFunLike.congr_fun hc ((0 : Fin 1), (0 : Fin 1))
  exact one_ne_zero (by simpa only [Finsupp.single_eq_same, Finsupp.zero_apply] using hcoeff)

end Column

namespace DeRham

open scoped Classical

variable (R : Type*) [CommRing R] (d : ℕ)

local notation "B" => PDPoly R d
local notation "Ω¹" => dividedPowerDifferentials (A := R) (gamma R d)
local notation:max "Ω" q:arg => dividedPowerDifferentialForms (A := R) (gamma R d) q
local notation:max "ΩR" q:arg => RestrictScalars R B (Ω q)
local notation:max "toR" q:arg => AddEquiv.symm (RestrictScalars.addEquiv R B (Ω q))
local notation:max "ofR" q:arg => RestrictScalars.addEquiv R B (Ω q)

/-- Paper: GB Example 4.3.1, p. 22. The PD de Rham complex relative to `R`,
with its canonical square-zero differential on exterior powers of PD one-forms. -/
@[expose] def complex : DividedPowerDeRhamComplex (A := R) (gamma R d) :=
  dividedPowerDeRhamComplex (gamma R d)

section

private theorem augmentation_isDPMorphism {I : Ideal B} (δ : DividedPowers I)
    (hI : augIdeal R d ≤ I) (hX : ∀ i n, δ.dpow n (X R d i) = (gamma R d).dpow n (X R d i)) :
    (gamma R d).IsDPMorphism δ (RingHom.id B) := by
  apply DividedPowers.IsDPMorphism.on_span _ _ (augIdeal_eq_span R d)
  · rintro x ⟨i, n, hn, rfl⟩
    exact hI ((gamma R d).dpow_mem (Nat.ne_of_gt hn) (X_mem_augIdeal R d i))
  · rintro m x ⟨i, n, hn, rfl⟩
    simp only [RingHom.id_apply]
    rw [← hX i n, δ.dpow_comp (Nat.ne_of_gt hn) (hI (X_mem_augIdeal R d i)),
      hX i n, (gamma R d).dpow_comp (Nat.ne_of_gt hn) (X_mem_augIdeal R d i), hX i (m * n)]

private theorem coordinateBasis_transport {S C ι : Type*} [CommRing S] [CommRing C]
    [Algebra S C] {I J : Ideal C} (γ : DividedPowers I) (δ : DividedPowers J)
    (h : I = J) (hd : γ.IsDPMorphism δ (RingHom.id C)) (v : ι → C)
    (b : Module.Basis ι C (dividedPowerDifferentials (A := S) δ))
    (hb : ∀ i, b i = dividedPowerDifferential (A := S) δ (v i)) :
    ∃ b : Module.Basis ι C (dividedPowerDifferentials (A := S) γ),
      ∀ i, b i = dividedPowerDifferential (A := S) γ (v i) := by
  subst J
  have he : δ = γ := DividedPowers.ext _ _ fun n x hx ↦ hd.dpow_comp x hx
  subst δ
  exact ⟨b, hb⟩

end

/-- Paper: GB Example 4.3.1, p. 22. The differentials of the chosen coordinates
form a basis of the universal PD one-forms over the polynomial algebra. -/
theorem exists_coordinateBasis :
    ∃ b : Module.Basis (Fin d) B Ω¹,
      ∀ i, b i = dividedPowerDifferential (A := R) (gamma R d) (X R d i) := by
  let D := coefficientDividedPowerRing R
  let δ : DividedPowers (DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin d) : Ideal B) :=
    DividedPowers.setIndexedDividedPowerPolynomialDividedPowers D (Fin d)
  have hv (i : Fin d) : X R d i = DividedPowers.dividedPowerPolynomialVariable D i :=
    ((gamma R d).dpow_one (X_mem_augIdeal R d i)).symm.trans (dpow_X R d 1 i)
  have hI : (DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin d) : Ideal B) = augIdeal R d := by
    have hbot : D.ideal = ⊥ := rfl
    rw [span_union_eq_dividedPowerPolynomialIdeal, hbot,
      Submodule.bot_coe, Set.image_singleton, map_zero, augIdeal_eq_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro x (hx | ⟨n, i, hn, rfl⟩)
      · rcases Set.mem_singleton_iff.mp hx with rfl
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨i, n, Nat.pos_of_ne_zero hn, (dpow_X R d n i).symm⟩
    · apply Ideal.span_le.mpr
      rintro x ⟨i, n, hn, rfl⟩
      exact Ideal.subset_span (Or.inr ⟨n, i, Nat.ne_of_gt hn, dpow_X R d n i⟩)
  have hX (i : Fin d) (n : ℕ) : δ.dpow n (X R d i) = (gamma R d).dpow n (X R d i) :=
    (congrArg (δ.dpow n) (hv i)).trans
      ((DividedPowers.setIndexedDividedPowerPolynomialDividedPowers_dpow_variable D i n).trans
        (dpow_X R d n i).symm)
  let : Algebra R D := Algebra.id R
  let e := dividedPowerDifferentialsDividedPowerPolynomialEquiv
    (A := R) D (Fin d)
  let P := DividedPowers.setIndexedDividedPowerPolynomialAlgebra D (Fin d)
  let : CommRing P := inferInstanceAs (CommRing (DividedPowerAlgebra D (Fin d →₀ D)))
  let : Algebra D P := inferInstanceAs (Algebra D (DividedPowerAlgebra D (Fin d →₀ D)))
  let : Subsingleton (KaehlerDifferential R D) :=
    KaehlerDifferential.subsingleton_of_surjective R D (fun x ↦ ⟨x, rfl⟩)
  let : Subsingleton (dividedPowerDifferentials (A := R) D.dividedPowers) :=
    (Submodule.mkQ_surjective _).subsingleton
  let : Unique (P ⊗[D] dividedPowerDifferentials (A := R) D.dividedPowers) := by
    refine ⟨⟨0⟩, fun z ↦ ?_⟩
    change z = 0
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, zero_add]
  let E := e.val.trans (LinearEquiv.uniqueProd (R := P))
  refine coordinateBasis_transport (gamma R d) δ hI.symm
    (augmentation_isDPMorphism R d δ hI.ge hX) (X R d) (.ofRepr E) ?_
  intro i
  apply E.injective
  have hw := congrArg Prod.snd (e.property.2 i)
  have hv' := congrArg (E ∘ dividedPowerDifferential (A := R) δ) (hv i)
  exact (Module.Basis.repr_self (.ofRepr E) i).trans (hv'.trans hw).symm

/-- Paper: GB Example 4.3.1, p. 22. The polynomial-linear basis in degree `q`
consists of wedges of distinct coordinate differentials in increasing order. -/
@[expose] def wedgeBasis (q : ℕ) : Module.Basis (Set.powersetCard (Fin d) q) B (Ω q) :=
  (exists_coordinateBasis R d).choose.exteriorPower q

/-- Paper: ADI Example A.4.1, p. 119. A divided monomial times a wedge of the
indicated coordinate differentials, in the supplied order. -/
@[expose] def monomialForm {q : ℕ} (a : Fin d →₀ ℕ) (v : Fin q → Fin d) : Ω q :=
  basis R d a • exteriorPower.ιMulti B q
    (fun j ↦ dividedPowerDifferential (A := R) (gamma R d) (X R d (v j)))

/-- Paper: GB Example 4.3.1, p. 23. The divided monomials times the increasing
coordinate wedges give a basis over the coefficient ring. -/
@[expose] def formBasis (q : ℕ) :
    Module.Basis ((Fin d →₀ ℕ) × Set.powersetCard (Fin d) q) R (ΩR q) :=
  letI := RestrictScalars.moduleOrig R B (Ω q)
  let e : Ω q ≃ₗ[B] ΩR q :=
    { toFun := toR q
      invFun := ofR q
      left_inv := (ofR q).right_inv
      right_inv := (ofR q).left_inv
      map_add' := (toR q).map_add
      map_smul' := fun _ _ ↦ rfl }
  (basis R d).smulTower ((wedgeBasis R d q).map e)

/-- Paper: GB Example 4.3.1, p. 23. The basis element at `(a,s)` has coefficient
`t^[a]` and the wedge of the coordinate differentials indexed by `s`. -/
theorem formBasis_apply (q : ℕ) (a : Fin d →₀ ℕ) (s : Set.powersetCard (Fin d) q) :
    formBasis R d q (a, s) =
      toR q (monomialForm R d a (Set.powersetCard.ofFinEmbEquiv.symm s)) := by
  let : Module B (ΩR q) := RestrictScalars.moduleOrig R B (Ω q)
  rw [formBasis, Module.Basis.smulTower_apply, Module.Basis.map_apply]
  change toR q (basis R d a • wedgeBasis R d q s) = _
  rw [wedgeBasis, exteriorPower.basis_apply]
  rw [monomialForm, exteriorPower.ιMulti_family]
  congr 3
  funext j
  exact (exists_coordinateBasis R d).choose_spec _

section

private theorem differential_basis (a : Fin d →₀ ℕ) :
    dividedPowerDifferential (A := R) (gamma R d) (basis R d a) =
      ∑ i ∈ a.support, basis R d (a - Finsupp.single i 1) •
        dividedPowerDifferential (A := R) (gamma R d) (X R d i) := by
  let p (i : Fin d) := (gamma R d).dpow (a i) (X R d i)
  let dx (i : Fin d) := dividedPowerDifferential (A := R) (gamma R d) (X R d i)
  rw [PDPoly.basis_apply, DividedPowerPolynomial.dividedPowerDifferential_finsetProd]
  change (∑ i ∈ Finset.univ, (∏ j ∈ Finset.univ.erase i, p j) •
    dividedPowerDifferential (A := R) (gamma R d) (p i)) =
    ∑ i ∈ a.support, basis R d (a - Finsupp.single i 1) • dx i
  rw [← Finset.sum_subset (Finset.subset_univ a.support) (f := fun i ↦
    (∏ j ∈ Finset.univ.erase i, p j) • dividedPowerDifferential (A := R) (gamma R d) (p i))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi₀ := Finsupp.mem_support_iff.mp hi
    have hi₁ : a i - 1 + 1 = a i := by omega
    have hdp : dividedPowerDifferential (A := R) (gamma R d) (p i) =
        (gamma R d).dpow (a i - 1) (X R d i) • dx i := by
      have hd := dividedPowerDifferential_dpow (A := R) (gamma R d)
        ⟨X R d i, X_mem_augIdeal R d i⟩ (a i - 1)
      rw [hi₁] at hd
      exact hd
    rw [hdp, smul_smul, mul_comm]
    congr 1
    let p' (j : Fin d) := (gamma R d).dpow ((a - Finsupp.single i 1 : Fin d →₀ ℕ) j) (X R d j)
    have hp'i : p' i = (gamma R d).dpow (a i - 1) (X R d i) := by
      simp only [p', Finsupp.tsub_apply, Finsupp.single_eq_same]
    have hp'j : (∏ j ∈ Finset.univ.erase i, p j) = ∏ j ∈ Finset.univ.erase i, p' j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [p, p', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, tsub_zero]
    rw [← hp'i, hp'j, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (PDPoly.basis_apply R d (a - Finsupp.single i 1)).symm
  · intro i _ hi
    have hi₀ := Finsupp.notMem_support_iff.mp hi
    have hp : p i = 1 := by
      dsimp only [p]
      rw [hi₀, (gamma R d).dpow_zero (X_mem_augIdeal R d i)]
    rw [hp, dividedPowerDifferential_one, smul_zero]

private theorem differential_smul_wedge {q : ℕ} (f : B) (v : Fin q → B) :
    (complex R d).differential q (toR q (f • exteriorPower.ιMulti B q
      (fun j ↦ dividedPowerDifferential (A := R) (gamma R d) (v j)))) =
      toR (q + 1) (leftWedge q (dividedPowerDifferential (A := R) (gamma R d) f)
        (exteriorPower.ιMulti B q (fun j ↦ dividedPowerDifferential (A := R) (gamma R d) (v j)))) := by
  let D := dividedPowerDifferential (A := R) (gamma R d)
  have hgen := (complex R d).differential_generator q (Fin.cons f v)
  have hc : (D ∘ Fin.cons f v) = Fin.cons (D f) (D ∘ v) :=
    funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  rw [leftWedge_ιMulti]
  change _ = toR (q + 1) (exteriorPower.ιMulti B (q + 1) (Fin.cons (D f) (D ∘ v)))
  rw [← hc]
  simp only [Fin.cons_zero, Fin.cons_succ] at hgen
  exact hgen

end

/-- Paper: ADI (A.4.21)–(A.4.23), pp. 119–120. Differentiate each positive
divided exponent once and wedge its differential on the left. Repetitions vanish
and the order of the wedge carries the sign. -/
theorem differential_monomialForm {q : ℕ} (a : Fin d →₀ ℕ) (v : Fin q → Fin d) :
    (complex R d).differential q (toR q (monomialForm R d a v)) =
      ∑ i ∈ a.support,
        toR (q + 1) (monomialForm R d (a - Finsupp.single i 1) (Fin.cons i v)) := by
  let dx (i : Fin d) := dividedPowerDifferential (A := R) (gamma R d) (X R d i)
  let w := exteriorPower.ιMulti B q (dx ∘ v)
  let L : Ω¹ →ₗ[B] Ω (q + 1) := (leftWedge q).flip w
  rw [monomialForm, differential_smul_wedge]
  change toR (q + 1) (L (dividedPowerDifferential (A := R) (gamma R d) (basis R d a))) = _
  rw [differential_basis, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, monomialForm]
  have hv : Fin.cons (dx i) (dx ∘ v) = dx ∘ Fin.cons i v :=
    funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  have hl : L (dx i) = exteriorPower.ιMulti B (q + 1) (dx ∘ Fin.cons i v) :=
    (leftWedge_ιMulti q (dx i) (dx ∘ v)).trans
      (congrArg (exteriorPower.ιMulti B (q + 1)) hv)
  rw [hl]
  rfl

/-- Paper: ADI (A.4.23), p. 120. Extend the tensor-product homotopy linearly on
the monomial basis. Only the first wedge index can contribute. All preceding
factors must be constant, and the surviving Koszul sign is positive. -/
@[expose] def homotopy (q : ℕ) : ΩR (q + 1) →ₗ[R] ΩR q :=
  (formBasis R d (q + 1)).constr R fun p ↦
    let v := Set.powersetCard.ofFinEmbEquiv.symm p.2
    if ∀ i < v 0, p.1 i = 0 then
      toR q (monomialForm R d (p.1 + Finsupp.single (v 0) 1) (fun j : Fin q ↦ v j.succ))
    else 0

section

private theorem homotopy_ordered {q : ℕ} (a : Fin d →₀ ℕ) (v : Fin (q + 1) → Fin d)
    (hv : StrictMono v) :
    homotopy R d q (toR (q + 1) (monomialForm R d a v)) =
      if ∀ i < v 0, a i = 0 then
        toR q (monomialForm R d (a + Finsupp.single (v 0) 1) (fun j ↦ v j.succ))
      else 0 := by
  let e := OrderEmbedding.ofStrictMono v hv
  let s := Set.powersetCard.ofFinEmbEquiv e
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e := Equiv.symm_apply_apply _ _
  have hb := formBasis_apply R d (q + 1) a s
  rw [he] at hb
  change formBasis R d (q + 1) (a, s) = toR (q + 1) (monomialForm R d a v) at hb
  rw [← hb, homotopy, Module.Basis.constr_basis]
  simp only [he]
  rfl

private theorem monomialForm_eq_zero_of_not_injective {q : ℕ} (a : Fin d →₀ ℕ)
    (v : Fin q → Fin d) (hv : ¬ Function.Injective v) : monomialForm R d a v = 0 := by
  obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.mp hv
  rw [monomialForm, (exteriorPower.ιMulti B q).map_eq_zero_of_eq _
    (congrArg (dividedPowerDifferential (A := R) (gamma R d) ∘ X R d) h) hij, smul_zero]

private theorem monomialForm_permute {q : ℕ} (a : Fin d →₀ ℕ) (v : Fin q → Fin d)
    (σ : Equiv.Perm (Fin q)) :
    toR q (monomialForm R d a (v ∘ σ)) =
      (σ.sign : ℤ) • toR q (monomialForm R d a v) := by
  let dv := (dividedPowerDifferential (A := R) (gamma R d) ∘ X R d) ∘ v
  have h := (exteriorPower.ιMulti B q).map_perm dv σ
  simp only [Units.smul_def] at h
  change toR q (basis R d a • exteriorPower.ιMulti B q (dv ∘ σ)) = _
  rw [h, smul_comm, map_zsmul, monomialForm]
  rfl

private theorem ordered_permutation {q : ℕ} (v : Fin q → Fin d) (hv : Function.Injective v) :
    ∃ (w : Fin q → Fin d), StrictMono w ∧ ∃ σ : Equiv.Perm (Fin q), v = w ∘ σ := by
  let f : Fin q ↪ Fin d := ⟨v, hv⟩
  let s := Set.powersetCard.ofFinEmb q (Fin d) f
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs : Set.powersetCard.ofFinEmb q (Fin d) f =
      Set.powersetCard.ofFinEmb q (Fin d) e.toEmbedding := by
    rw [← Set.powersetCard.ofFinEmbEquiv_apply, Equiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := (Set.powersetCard.ofFinEmb_eq_iff_exists_perm _ _).mp hs
  exact ⟨e, e.strictMono, σ, hσ⟩

private theorem homotopy_vanishes_before {q : ℕ} (a : Fin d →₀ ℕ) (v : Fin (q + 1) → Fin d)
    (i : Fin d) (ha : a i ≠ 0) (hi : ∀ j, i < v j) :
    homotopy R d q (toR (q + 1) (monomialForm R d a v)) = 0 := by
  by_cases hv : Function.Injective v
  · obtain ⟨w, hw, σ, hσ⟩ := ordered_permutation d v hv
    have hlt : i < w 0 := by
      simpa only [hσ, Function.comp_apply, Equiv.apply_symm_apply] using (hi (σ.symm 0))
    rw [hσ, monomialForm_permute, map_zsmul, homotopy_ordered R d a w hw,
      ite_eq_right (fun h ↦ ha (h i hlt)), smul_zero]
  · rw [monomialForm_eq_zero_of_not_injective R d a v hv, map_zero, map_zero]

private theorem homotopy_first {q : ℕ} (a : Fin d →₀ ℕ) (i : Fin d) (v : Fin q → Fin d)
    (hi : ∀ j, i < v j) (ha : ∀ j < i, a j = 0) :
    homotopy R d q (toR (q + 1) (monomialForm R d a (Fin.cons i v))) =
      toR q (monomialForm R d (a + Finsupp.single i 1) v) := by
  by_cases hv : Function.Injective v
  · obtain ⟨w, hw, σ, hσ⟩ := ordered_permutation d v hv
    let τ := Equiv.Perm.decomposeFin.symm (0, σ)
    have ht : Fin.cons i v = Fin.cons i w ∘ τ := by
      funext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp only [τ, Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cons_zero]
      · simp only [τ, hσ, Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ]
    have hw' : StrictMono (Fin.cons i w) := Fin.strictMono_cons.mpr
      ⟨fun j ↦ by simpa only [hσ, Function.comp_apply, Equiv.apply_symm_apply] using hi (σ.symm j), hw⟩
    have hsign : τ.sign = σ.sign := by
      simp only [τ, Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul]
    rw [ht, monomialForm_permute, map_zsmul, homotopy_ordered R d a _ hw', hsign]
    simp only [Fin.cons_zero, ite_eq_left ha, Fin.cons_succ]
    rw [hσ, monomialForm_permute]
  · have hn : ¬ Function.Injective (Fin.cons i v) :=
      fun h ↦ hv (fun x y hxy ↦ Fin.succ_injective _ (h (by simpa only [Fin.cons_succ] using hxy)))
    rw [monomialForm_eq_zero_of_not_injective R d a _ hn,
      monomialForm_eq_zero_of_not_injective R d _ v hv, map_zero, map_zero, map_zero]

private theorem monomialForm_cons_swap {q : ℕ} (a : Fin d →₀ ℕ) (i j : Fin d) (v : Fin q → Fin d) :
    toR (q + 2) (monomialForm R d a (Fin.cons i (Fin.cons j v))) =
      -toR (q + 2) (monomialForm R d a (Fin.cons j (Fin.cons i v))) := by
  let v' : Fin (q + 2) → Fin d := Fin.cons j (Fin.cons i v)
  let σ := Equiv.swap (0 : Fin (q + 2)) 1
  have hs : Fin.cons i (Fin.cons j v) = v' ∘ σ := by
    funext k
    refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun m ↦ ?_) l) k
    · simp [σ, v']
    · simp [σ, v']
    · have hm₀ : m.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have hm₁ : m.succ.succ ≠ 1 := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_one] at this
        omega
      simp only [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne hm₀ hm₁, v', Fin.cons_succ]
  have hsign : σ.sign = -1 := Equiv.Perm.sign_swap (by simp)
  rw [hs, monomialForm_permute, hsign, Units.val_neg, Units.val_one, neg_one_zsmul]

private theorem contraction_of_first_wedge {q : ℕ} (a : Fin d →₀ ℕ)
    (i : Fin d) (v : Fin q → Fin d) (hv : ∀ j, i < v j) (ha : ∀ j < i, a j = 0) :
    let x := toR (q + 1) (monomialForm R d a (Fin.cons i v))
    (complex R d).differential q (homotopy R d q x) +
      homotopy R d (q + 1) ((complex R d).differential (q + 1) x) = x := by
  dsimp only
  rw [homotopy_first R d a i v hv ha, differential_monomialForm, differential_monomialForm, map_sum]
  have hs : (a + Finsupp.single i 1).support = insert i (a.support.erase i) := by
    rw [Finsupp.support_add_eq_union, Finsupp.support_single i (show (1 : ℕ) ≠ 0 from one_ne_zero)]
    ext j
    by_cases h : j = i <;> simp [h]
  have hrepeat (b : Fin d →₀ ℕ) :
      monomialForm R d b (Fin.cons i (Fin.cons i v)) = 0 := by
    apply monomialForm_eq_zero_of_not_injective R d
    exact Function.not_injective_iff.mpr ⟨0, (0 : Fin (q + 1)).succ, rfl,
      (Fin.succ_ne_zero _).symm⟩
  have hrm : (∑ j ∈ a.support,
      homotopy R d (q + 1) (toR (q + 2)
        (monomialForm R d (a - Finsupp.single j 1) (Fin.cons j (Fin.cons i v))))) =
      ∑ j ∈ a.support.erase i,
        homotopy R d (q + 1) (toR (q + 2)
          (monomialForm R d (a - Finsupp.single j 1) (Fin.cons j (Fin.cons i v)))) := by
    symm
    apply Finset.sum_subset (Finset.erase_subset _ _)
    intro j hj hj'
    have hj₀ : j = i := by simpa only [Finset.mem_erase, hj, and_true, not_not] using hj'
    subst j
    rw [hrepeat, map_zero, map_zero]
  rw [hs, Finset.sum_insert (Finset.notMem_erase _ _), add_tsub_cancel_right, hrm, add_assoc]
  apply add_eq_left.mpr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
  have hj₀ := Finsupp.mem_support_iff.mp hj
  have hij : i < j := lt_of_le_of_ne (le_of_not_gt fun h ↦ hj₀ (ha j h)) hji.symm
  let w : Fin (q + 1) → Fin d := Fin.cons j v
  have hl (k : Fin (q + 1)) : i < w k := Fin.cases (motive := fun k ↦ i < w k) hij hv k
  have hsub : ∀ k < i, (a - Finsupp.single j 1 : Fin d →₀ ℕ) k = 0 := by
    intro k hk
    simp only [Finsupp.tsub_apply, ha k hk, zero_tsub]
  rw [monomialForm_cons_swap, map_neg, homotopy_first R d _ i (Fin.cons j v) hl hsub,
    Finsupp.sub_single_one_add hj₀, add_neg_cancel]

private theorem homotopy_differential_of_first_coefficient {q : ℕ} (a : Fin d →₀ ℕ)
    (v : Fin q → Fin d) (i : Fin d) (hi : i ∈ a.support)
    (hmin : ∀ j ∈ a.support, i ≤ j) (hl : ∀ j, i < v j) :
    let x := toR q (monomialForm R d a v)
    homotopy R d q ((complex R d).differential q x) = x := by
  dsimp only
  have hi₀ := Finsupp.mem_support_iff.mp hi
  rw [differential_monomialForm, map_sum]
  rw [Finset.sum_eq_single_of_mem i hi]
  · have hz : ∀ j < i, (a - Finsupp.single i 1 : Fin d →₀ ℕ) j = 0 := by
      intro j hj
      have hj₀ : a j = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ (not_le_of_gt hj) (hmin j hm)
      simp only [Finsupp.tsub_apply, hj₀, zero_tsub]
    rw [homotopy_first R d _ i v hl hz, Finsupp.sub_add_single_one_cancel hi₀]
  · intro j hj hji
    have hij : i < j := lt_of_le_of_ne (hmin j hj) hji.symm
    apply homotopy_vanishes_before R d _ _ i
    · simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji.symm, tsub_zero] using hi₀
    · exact fun k ↦ Fin.cases hij hl k


end

/-- Paper: ADI Example A.4.1, p. 120. On every positive-degree form the sum
of the two composites of the differential and the homotopy is the identity. -/
theorem differential_homotopy_add_homotopy_differential (q : ℕ) (ω : ΩR (q + 1)) :
    (complex R d).differential q (homotopy R d q ω) +
      homotopy R d (q + 1) ((complex R d).differential (q + 1) ω) = ω := by
  let f := ((complex R d).differential q).comp (homotopy R d q) +
    (homotopy R d (q + 1)).comp ((complex R d).differential (q + 1))
  have hf : f = LinearMap.id := by
    apply (formBasis R d (q + 1)).ext
    rintro ⟨a, s⟩
    let v := Set.powersetCard.ofFinEmbEquiv.symm s
    simp only [f, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, formBasis_apply]
    change
      (complex R d).differential q (homotopy R d q (toR (q + 1) (monomialForm R d a v))) +
        homotopy R d (q + 1) ((complex R d).differential (q + 1)
          (toR (q + 1) (monomialForm R d a v))) = toR (q + 1) (monomialForm R d a v)
    by_cases ha : ∀ i < v 0, a i = 0
    · have h := contraction_of_first_wedge R d a (v 0) (Fin.tail v)
        (fun j ↦ v.strictMono (Fin.succ_pos j)) ha
      dsimp only at h
      rwa [Fin.cons_self_tail] at h
    · push Not at ha
      obtain ⟨i, hi, hia⟩ := ha
      have hmi : i ∈ a.support := Finsupp.mem_support_iff.mpr hia
      let k := a.support.min' ⟨i, hmi⟩
      have hk : k ∈ a.support := Finset.min'_mem _ _
      have hl (j : Fin (q + 1)) : k < v j :=
        ((Finset.min'_le _ _ hmi).trans_lt hi).trans_le
          (v.strictMono.monotone (Fin.zero_le j))
      rw [homotopy_vanishes_before R d a v k (Finsupp.mem_support_iff.mp hk) hl, map_zero, zero_add]
      exact homotopy_differential_of_first_coefficient R d a v k hk
        (fun j hj ↦ Finset.min'_le _ _ hj) hl
  exact DFunLike.congr_fun hf ω

/-- Paper: GB Example 4.3.1, p. 23. In degree zero the homotopy after
differentiation subtracts the constant term. -/
theorem homotopy_differential_zero (f : B) :
    let e := exteriorPower.zeroEquiv B Ω¹
    e (ofR 0 (homotopy R d 0 ((complex R d).differential 0 (toR 0 (e.symm f))))) =
      f - algebraMap R B ((basis R d).repr f 0) := by
  let e := exteriorPower.zeroEquiv B Ω¹
  let E : ΩR 0 ≃ₗ[R] B :=
    { toFun := fun x ↦ e (ofR 0 x)
      invFun := fun x ↦ toR 0 (e.symm x)
      left_inv := fun x ↦ by simp only [LinearEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      right_inv := fun x ↦ by simp only [AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        rw [RestrictScalars.addEquiv_map_smul, map_smul, smul_eq_mul, ← Algebra.smul_def, RingHom.id_apply] }
  let L := E.toLinearMap.comp ((homotopy R d 0).comp
    (((complex R d).differential 0).comp E.symm.toLinearMap))
  let c := (Algebra.linearMap R B).comp ((basis R d).coord 0)
  have hL : L = LinearMap.id - c := by
    apply (basis R d).ext
    intro a
    let z : Fin 0 → Fin d := Fin.elim0
    have hE : E (toR 0 (monomialForm R d a z)) = basis R d a := by
      change e (ofR 0 (toR 0 (monomialForm R d a z))) = _
      rw [AddEquiv.apply_symm_apply, monomialForm, map_smul,
        exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    change E (homotopy R d 0 ((complex R d).differential 0 (E.symm (basis R d a)))) =
      basis R d a - algebraMap R B ((basis R d).repr (basis R d a) 0)
    rw [E.symm_apply_eq.mpr hE.symm, Module.Basis.repr_self]
    by_cases ha : a = 0
    · subst a
      rw [differential_monomialForm, Finsupp.support_zero, Finset.sum_empty, map_zero, map_zero,
        Finsupp.single_eq_same, map_one, PDPoly.basis_apply]
      simp only [Finsupp.zero_apply, (gamma R d).dpow_zero (X_mem_augIdeal R d _),
        Finset.prod_const_one, sub_self]
    · have hn := Finsupp.support_nonempty_iff.mpr ha
      let i := a.support.min' hn
      rw [homotopy_differential_of_first_coefficient R d a z i (Finset.min'_mem _ _)
        (fun j hj ↦ Finset.min'_le _ _ hj) (fun j ↦ Fin.elim0 j), hE,
        Finsupp.single_eq_of_ne' ha, map_zero, sub_zero]
  exact DFunLike.congr_fun hL f

/-- Paper: GB Example 4.3.1, p. 23. Every closed positive-degree form admits a
primitive, over any commutative coefficient ring. -/
theorem exact (q : ℕ) :
    LinearMap.range ((complex R d).differential q) =
      LinearMap.ker ((complex R d).differential (q + 1)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact DFunLike.congr_fun ((complex R d).differential_squared q) y
  · intro x hx
    have h := differential_homotopy_add_homotopy_differential R d q x
    rw [LinearMap.mem_ker.mp hx, map_zero, add_zero] at h
    exact ⟨homotopy R d q x, h⟩

section

private theorem monomialForm_mem_pdFiltration {q n : ℕ} {a : Fin d →₀ ℕ}
    (ha : n ≤ a.degree) (v : Fin q → Fin d) :
    monomialForm R d a v ∈ (gamma R d).pdFiltration n • (⊤ : Submodule B (Ω q)) := by
  have h : basis R d a ∈ ((gamma R d).pdFiltration n).restrictScalars R := by
    rw [pdFiltration_eq_span]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  rw [monomialForm]
  exact Submodule.smul_mem_smul h Submodule.mem_top

private theorem map_pdForms_of_basis {p q n : ℕ} (J : Ideal B) (f : ΩR p →ₗ[R] ΩR q)
    (hf : ∀ a : Fin d →₀ ℕ, n ≤ a.degree → ∀ s,
      ofR q (f (formBasis R d p (a, s))) ∈ J • (⊤ : Submodule B (Ω q)))
    (x : Ω p) (hx : x ∈ (gamma R d).pdFiltration n • (⊤ : Submodule B (Ω p))) :
    ofR q (f (toR p x)) ∈ J • (⊤ : Submodule B (Ω q)) := by
  let b := wedgeBasis R d p
  let g : Ω p →+ Ω q := (ofR q).toAddMonoidHom.comp (f.toAddMonoidHom.comp (toR p).toAddMonoidHom)
  have hgs (r : R) (z : Ω p) : g (algebraMap R B r • z) = algebraMap R B r • g z := by
    change ofR q (f (toR p (algebraMap R B r • z))) = algebraMap R B r • ofR q (f (toR p z))
    rw [RestrictScalars.addEquiv_symm_map_algebraMap_smul, map_smul, RestrictScalars.addEquiv_map_smul]
  have hx' : x ∈ (gamma R d).pdFiltration n • Submodule.span B (Set.range b) := by
    rw [b.span_eq]
    exact hx
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ b x).mp hx'
  change g (c.sum fun s u ↦ u • b s) ∈ _
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  have hcs : c s ∈ ((gamma R d).pdFiltration n).restrictScalars R := hc s
  rw [pdFiltration_eq_span] at hcs
  generalize hz : c s = z at hcs ⊢
  clear hz
  induction hcs using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    have hw : basis R d a • b s =
        monomialForm R d a (Set.powersetCard.ofFinEmbEquiv.symm s) := by
      rw [monomialForm]
      change (basis R d a) • wedgeBasis R d p s = _
      rw [wedgeBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      congr 2
      funext j
      exact (exists_coordinateBasis R d).choose_spec _
    have h := hf a ha s
    rw [formBasis_apply] at h
    rw [hw]
    exact h
  | zero => rw [zero_smul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_smul, map_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, mul_smul, hgs]
    exact Submodule.smul_mem _ _ hx

private theorem homotopy_increases_pdFiltration (n q : ℕ) (x : Ω (q + 1))
    (hx : x ∈ (gamma R d).pdFiltration n • (⊤ : Submodule B (Ω (q + 1)))) :
    ofR q (homotopy R d q (toR (q + 1) x)) ∈
      (gamma R d).pdFiltration (n + 1) • (⊤ : Submodule B (Ω q)) := by
  apply map_pdForms_of_basis R d _ (homotopy R d q) _ x hx
  intro a ha s
  let v := Set.powersetCard.ofFinEmbEquiv.symm s
  rw [formBasis_apply, homotopy_ordered R d a v v.strictMono]
  split_ifs
  · rw [AddEquiv.apply_symm_apply]
    apply monomialForm_mem_pdFiltration R d
    rw [map_add, Finsupp.degree_single]
    exact Nat.succ_le_succ ha
  · rw [map_zero]
    exact Submodule.zero_mem _

end

/-- Paper: GB Example 4.3.1, p. 23. Integration preserves the unweighted PD
filtration in all positive form degrees. -/
theorem homotopy_mem_pdFiltration (n q : ℕ) (ω : Ω (q + 1))
    (hω : ω ∈ (gamma R d).pdFiltration n • (⊤ : Submodule B (Ω (q + 1)))) :
    ofR q (homotopy R d q (toR (q + 1) ω)) ∈
      (gamma R d).pdFiltration n • (⊤ : Submodule B (Ω q)) := by
  exact Submodule.smul_mono ((gamma R d).pdFiltration_antitone (Nat.le_succ n)) le_rfl
    (homotopy_increases_pdFiltration R d n q ω hω)

section

private theorem factorialForms_eq (n q : ℕ) :
    (pdSystem (gamma R d)).level n • (⊤ : Submodule B (Ω q)) =
      (n.factorial : B) • ((gamma R d).pdFiltration n • (⊤ : Submodule B (Ω q))) := by
  change ((n.factorial : B) • (gamma R d).pdFiltration n) • (⊤ : Submodule B (Ω q)) = _
  rw [← Submodule.ideal_span_singleton_smul (n.factorial : B) ((gamma R d).pdFiltration n),
    Ideal.smul_eq_mul, Submodule.mul_smul, Submodule.ideal_span_singleton_smul]

private theorem map_factorialForms {p q n m : ℕ} (hm : m ≤ n) (f : ΩR p →ₗ[R] ΩR q)
    (hf : ∀ z : Ω p, z ∈ (gamma R d).pdFiltration n • (⊤ : Submodule B (Ω p)) →
      ofR q (f (toR p z)) ∈ (gamma R d).pdFiltration m • (⊤ : Submodule B (Ω q)))
    (x : Ω p) (hx : x ∈ (pdSystem (gamma R d)).level n • (⊤ : Submodule B (Ω p))) :
    ofR q (f (toR p x)) ∈ (pdSystem (gamma R d)).level m • (⊤ : Submodule B (Ω q)) := by
  rw [factorialForms_eq] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hm
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(c : B) • ofR q (f (toR p y)), Submodule.smul_mem _ _ (hf y hy), ?_⟩
  rw [smul_smul, ← Nat.cast_mul, ← hc]
  simp only [Nat.cast_smul_eq_nsmul B, map_nsmul]

end

/-- Paper: ADI Example A.4.1, p. 120. The homotopy preserves each factorial
level on forms, so it operates at the same precision on the quotient tower. -/
theorem homotopy_mem_level (n q : ℕ) (ω : Ω (q + 1))
    (hω : ω ∈ (pdSystem (gamma R d)).level n • (⊤ : Submodule B (Ω (q + 1)))) :
    ofR q (homotopy R d q (toR (q + 1) ω)) ∈
      (pdSystem (gamma R d)).level n • (⊤ : Submodule B (Ω q)) := by
  exact map_factorialForms R d le_rfl (homotopy R d q)
    (homotopy_mem_pdFiltration R d n q) ω hω

/-- Paper: ADI (A.4.33), p. 122. Differentiation sends the factorial level
`n+1` into level `n` on forms, giving the differential on the termwise limit. -/
theorem differential_mem_level (n q : ℕ) (ω : Ω q)
    (hω : ω ∈ (pdSystem (gamma R d)).level (n + 1) • (⊤ : Submodule B (Ω q))) :
    ofR (q + 1) ((complex R d).differential q (toR q ω)) ∈
      (pdSystem (gamma R d)).level n • (⊤ : Submodule B (Ω (q + 1))) := by
  refine map_factorialForms R d (Nat.le_succ n) ((complex R d).differential q) ?_ ω hω
  apply map_pdForms_of_basis R d
  intro a ha s
  rw [formBasis_apply, differential_monomialForm, map_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [AddEquiv.apply_symm_apply]
  apply monomialForm_mem_pdFiltration R d
  have h := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi))
  simp only [map_add, Finsupp.degree_single] at h
  omega

section

-- Specialize the same transports to the coefficient ring and dimension of each example.
local notation:max "ofR[" k "," m "]" q:arg =>
  RestrictScalars.addEquiv k (PDPoly k m) (dividedPowerDifferentialForms (A := k) (gamma k m) q)
local notation:max "toR[" k "," m "]" q:arg => AddEquiv.symm (ofR[k, m] q)

/-- Paper: GB Example 4.3.1, p. 23. On the PD line integration raises the
unweighted divided order by one. -/
theorem line_homotopy_mem_pdFiltration (n : ℕ)
    (ω : dividedPowerDifferentialForms (A := R) (gamma R 1) 1)
    (hω : ω ∈ (gamma R 1).pdFiltration n • (⊤ : Submodule (PDPoly R 1)
      (dividedPowerDifferentialForms (A := R) (gamma R 1) 1))) :
    ofR[R, 1] 0 (homotopy R 1 0 (toR[R, 1] 1 ω)) ∈ (gamma R 1).pdFiltration (n + 1) •
      (⊤ : Submodule (PDPoly R 1) (dividedPowerDifferentialForms (A := R) (gamma R 1) 0)) := by
  exact homotopy_increases_pdFiltration R 1 n 0 ω hω

section

private theorem monomialForm_nsmul_ne_zero {q : ℕ} (a : Fin d →₀ ℕ) (v : Fin q → Fin d)
    (hv : StrictMono v) (n : ℕ) (hn : (n : R) ≠ 0) : n • monomialForm R d a v ≠ 0 := by
  let e := OrderEmbedding.ofStrictMono v hv
  let s := Set.powersetCard.ofFinEmbEquiv e
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = e := Equiv.symm_apply_apply _ _
  have hb := formBasis_apply R d q a s
  rw [he] at hb
  change formBasis R d q (a, s) = toR q (monomialForm R d a v) at hb
  intro hz
  have ht := congrArg (toR q) hz
  rw [map_nsmul, map_zero, ← hb] at ht
  have hc := congrArg (fun x ↦ (formBasis R d q).repr x (a, s)) ht
  exact hn (by
    simpa only [map_nsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      nsmul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] using hc)

private theorem strictMono_fin_one {S : Type*} [Preorder S] (v : Fin 1 → S) : StrictMono v := by
  intro i j h
  exact False.elim ((ne_of_lt h) (Subsingleton.elim i j))

end

/-- Paper: GB §4.3, pp. 20–21. On the integral line, twice the divided square
has nonzero differential `2t dt`. Integration recovers the input. The two
elements witness factorial precision two and one, respectively. -/
theorem integral_line_witness :
    let f := monomialForm ℤ 1 (Finsupp.single 0 2) (Fin.elim0 : Fin 0 → Fin 1)
    let ω := monomialForm ℤ 1 (Finsupp.single 0 1) (fun _ : Fin 1 ↦ 0)
    let F := pdSystem (gamma ℤ 1)
    (2 • f ≠ 0 ∧ 2 • ω ≠ 0) ∧
      (2 • f ∈ F.level 2 • (⊤ : Submodule (PDPoly ℤ 1) _)) ∧
      (2 • ω ∈ F.level 1 • (⊤ : Submodule (PDPoly ℤ 1) _)) ∧
      (complex ℤ 1).differential 0 (toR[ℤ, 1] 0 (2 • f)) = toR[ℤ, 1] 1 (2 • ω) ∧
      homotopy ℤ 1 0 (toR[ℤ, 1] 1 (2 • ω)) = toR[ℤ, 1] 0 (2 • f) := by
  dsimp only
  let z : Fin 0 → Fin 1 := Fin.elim0
  let v : Fin 1 → Fin 1 := fun _ ↦ 0
  let a (n : ℕ) := (Finsupp.single (0 : Fin 1) n : Fin 1 →₀ ℕ)
  have hv : Fin.cons (0 : Fin 1) z = v := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  have hd : (complex ℤ 1).differential 0 (toR[ℤ, 1] 0 (monomialForm ℤ 1 (a 2) z)) =
      toR[ℤ, 1] 1 (monomialForm ℤ 1 (a 1) v) := by
    rw [differential_monomialForm]
    simp only [a, Finsupp.support_single _ (by decide : (2 : ℕ) ≠ 0), Finset.sum_singleton,
      ← Finsupp.single_tsub, Nat.reduceSub, hv]
  have hh : homotopy ℤ 1 0 (toR[ℤ, 1] 1 (monomialForm ℤ 1 (a 1) v)) =
      toR[ℤ, 1] 0 (monomialForm ℤ 1 (a 2) z) := by
    rw [← hv, homotopy_first ℤ 1 _ _ _ (fun j ↦ Fin.elim0 j)
      (fun j hj ↦ False.elim ((Fin.not_lt_zero j) hj))]
    simp only [a, ← Finsupp.single_add, Nat.reduceAdd]
  refine ⟨⟨monomialForm_nsmul_ne_zero ℤ 1 (a 2) z (fun j ↦ Fin.elim0 j) 2 (by decide),
    monomialForm_nsmul_ne_zero ℤ 1 (a 1) v (strictMono_fin_one v) 2 (by decide)⟩, ?_, ?_, ?_, ?_⟩
  · rw [factorialForms_eq]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨monomialForm ℤ 1 (a 2) z, monomialForm_mem_pdFiltration ℤ 1
        (by rw [Finsupp.degree_single]) z, Nat.cast_smul_eq_nsmul (PDPoly ℤ 1) 2 _⟩
  · rw [factorialForms_eq, show Nat.factorial 1 = 1 from rfl, Nat.cast_one, one_smul]
    have h := monomialForm_mem_pdFiltration ℤ 1 (a := a 1) (n := 1)
      (by rw [Finsupp.degree_single]) v
    rw [two_nsmul]
    exact Submodule.add_mem _ h h
  · simpa only [map_nsmul] using congrArg (2 • ·) hd
  · simpa only [map_nsmul] using congrArg (2 • ·) hh

/-- Paper: ADI (A.4.21)–(A.4.23), pp. 119–120. On the integral plane,
differentiating `t₂ dt₁` reverses the ordered wedge. Integrating `dt₁ ∧ dt₂`
gives `t₁ dt₂`, whose earlier nonconstant coefficient kills the next integration. -/
theorem integral_plane_witness :
    let η := monomialForm ℤ 2 0 (id : Fin 2 → Fin 2)
    let ω := monomialForm ℤ 2 (Finsupp.single 1 1) (fun _ : Fin 1 ↦ 0)
    let θ := monomialForm ℤ 2 (Finsupp.single 0 1) (fun _ : Fin 1 ↦ 1)
    η ≠ 0 ∧ θ ≠ 0 ∧ (complex ℤ 2).differential 1 (toR[ℤ, 2] 1 ω) = -(toR[ℤ, 2] 2 η) ∧
      homotopy ℤ 2 1 (toR[ℤ, 2] 2 η) = toR[ℤ, 2] 1 θ ∧
      homotopy ℤ 2 0 (toR[ℤ, 2] 1 θ) = 0 := by
  dsimp only
  let z : Fin 0 → Fin 2 := Fin.elim0
  let v (i : Fin 2) : Fin 1 → Fin 2 := fun _ ↦ i
  have hv (i : Fin 2) : Fin.cons i z = v i := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  have h01 : Fin.cons (0 : Fin 2) (v 1) = id := by
    funext j
    fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_nsmul] using
      monomialForm_nsmul_ne_zero ℤ 2 0 id strictMono_id 1 (by decide)
  · simpa only [one_nsmul] using
      monomialForm_nsmul_ne_zero ℤ 2 (Finsupp.single 0 1) (v 1) (strictMono_fin_one _) 1
        (by decide)
  · rw [differential_monomialForm, Finsupp.support_single _ (by decide : (1 : ℕ) ≠ 0),
      Finset.sum_singleton, tsub_self]
    have h := monomialForm_cons_swap ℤ 2 0 (1 : Fin 2) 0 z
    simpa only [hv, h01] using h
  · have h := homotopy_first ℤ 2 0 (0 : Fin 2) (v 1) (fun _ ↦ by decide)
      (fun _ _ ↦ Finsupp.zero_apply)
    simpa only [h01, zero_add] using h
  · exact homotopy_vanishes_before ℤ 2 (Finsupp.single 0 1) (v 1) 0
      (by rw [Finsupp.single_eq_same]; decide) (fun _ ↦ by decide)

end

section

private theorem sections_factor_at {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]
    {K : ℕ → Submodule S E} {hK : Antitone K} (x : System.sections K hK)
    {n m : ℕ} (hnm : n ≤ m) : Submodule.factor (hK hnm) (x.val m) = x.val n := by
  induction hnm with
  | refl =>
    obtain ⟨y, hy⟩ := (K n).mkQ_surjective (x.val n)
    rw [← hy, Submodule.factor_mk]
  | @step m hm ih =>
    rw [← Submodule.factor_comp_apply (hK (Nat.le_succ m)) (hK hm), x.property m, ih]

end

section Completion

local notation:max "level" q:arg n:arg =>
  (System.level (pdSystem (gamma R d)) n • (⊤ : Submodule B (Ω q)))
local notation:max "limitForms" q:arg => System.moduleLimit (pdSystem (gamma R d)) (Ω q)
local notation:max "Ωhat" q:arg => RestrictScalars R B ↥(limitForms q)

/-- Paper: GB §4.3, p. 23. A linear map of polynomial forms losing `s` levels
has a unique extension to the termwise completion. Its value at precision `n`
is computed on any representative at precision `n+s`. -/
theorem existsUnique_completionMap {p q : ℕ} (s : ℕ) (f : ΩR p →ₗ[R] ΩR q)
    (hf : ∀ n (y : Ω p), y ∈ level p (n + s) → ofR q (f (toR p y)) ∈ level q n) :
    ∃! g : Ωhat p →ₗ[R] Ωhat q, ∀ (x : Ωhat p) (n : ℕ) (y : Ω p),
      (RestrictScalars.addEquiv R B ↥(limitForms p) x).val (n + s) = (level p (n + s)).mkQ y →
      (RestrictScalars.addEquiv R B ↥(limitForms q) (g x)).val n =
        (level q n).mkQ (ofR q (f (toR p y))) := by
  let E (i : ℕ) := RestrictScalars.addEquiv R B ↥(limitForms i)
  let b (n : ℕ) (z : Ω p) := (level q n).mkQ (ofR q (f (toR p z)))
  have hb (n : ℕ) (y z : Ω p) (h : (level p (n + s)).mkQ y = (level p (n + s)).mkQ z) :
      b n y = b n z := by
    have hsub := (Submodule.Quotient.eq (level p (n + s))).mp h
    apply (Submodule.Quotient.eq (level q n)).mpr
    simpa only [map_sub] using hf n (y - z) hsub
  let a (x : Ωhat p) (n : ℕ) :=
    ((level p (n + s)).mkQ_surjective ((E p x).val (n + s))).choose
  have ha (x : Ωhat p) (n : ℕ) : (level p (n + s)).mkQ (a x n) = (E p x).val (n + s) :=
    ((level p (n + s)).mkQ_surjective ((E p x).val (n + s))).choose_spec
  let v (x : Ωhat p) (n : ℕ) := b n (a x n)
  have hv (x : Ωhat p) (n : ℕ) (y : Ω p) (hy : (E p x).val (n + s) = (level p (n + s)).mkQ y) :
      v x n = b n y := hb n _ _ ((ha x n).trans hy)
  have hc (x : Ωhat p) : v x ∈ limitForms q := by
    intro n
    have hle : n + s ≤ n + 1 + s := by omega
    have h := sections_factor_at (E p x) hle
    rw [← ha x (n + 1), Submodule.factor_mk] at h
    rw [hv x n _ h.symm]
    exact Submodule.factor_mk _ _
  let g : Ωhat p →ₗ[R] Ωhat q :=
    { toFun := fun x ↦ (E q).symm ⟨v x, hc x⟩
      map_add' := by
        intro x z
        apply (E q).injective
        simp only [AddEquiv.apply_symm_apply, map_add]
        apply Subtype.ext
        funext n
        change v (x + z) n = v x n + v z n
        have h : (E p (x + z)).val (n + s) = (level p (n + s)).mkQ (a x n + a z n) := by
          simp only [map_add, Submodule.coe_add, Pi.add_apply, ha]
        rw [hv _ _ _ h]
        simp only [b, v, map_add]
      map_smul' := by
        intro r x
        apply (E q).injective
        simp only [AddEquiv.apply_symm_apply, RingHom.id_apply]
        apply Subtype.ext
        funext n
        change v (r • x) n = algebraMap R B r • v x n
        have h : (E p (r • x)).val (n + s) =
            (level p (n + s)).mkQ (algebraMap R B r • a x n) := by
          simp only [E, RestrictScalars.addEquiv_map_smul, Submodule.coe_smul, Pi.smul_apply,
            map_smul, ha]
        rw [hv _ _ _ h]
        simp only [b, v, RestrictScalars.addEquiv_symm_map_algebraMap_smul,
          map_smul, RestrictScalars.addEquiv_map_smul] }
  have hg (x : Ωhat p) (n : ℕ) (y : Ω p)
      (hy : (E p x).val (n + s) = (level p (n + s)).mkQ y) :
      (E q (g x)).val n = b n y := by
    change (E q ((E q).symm ⟨v x, hc x⟩)).val n = _
    rw [AddEquiv.apply_symm_apply]
    exact hv x n y hy
  refine ⟨g, hg, fun g' hg' ↦ LinearMap.ext fun x ↦ ?_⟩
  apply (E q).injective
  apply Subtype.ext
  funext n
  exact (hg' x n (a x n) (ha x n).symm).trans (hg x n (a x n) (ha x n).symm).symm

/-- Paper: ADI (A.4.33), p. 122. The completed differential uses a
representative one precision higher than the requested output. -/
@[expose] def completedDifferential (q : ℕ) : Ωhat q →ₗ[R] Ωhat (q + 1) :=
  (existsUnique_completionMap R d 1 ((complex R d).differential q)
    (fun n ↦ differential_mem_level R d n q)).exists.choose

/-- Paper: ADI Example A.4.1, p. 120. Integration defines a map on compatible
quotient families in positive degree, evaluated at the same precision. -/
@[expose] def completedHomotopy (q : ℕ) : Ωhat (q + 1) →ₗ[R] Ωhat q :=
  (existsUnique_completionMap R d 0 (homotopy R d q)
    (fun n ↦ homotopy_mem_level R d n q)).exists.choose

section

local notation:max "transport" q:arg => RestrictScalars.addEquiv R B ↥(limitForms q)

private theorem completedDifferential_mk (q n : ℕ) (x : Ωhat q) (y : Ω q)
    (hy : (transport q x).val (n + 1) = (level q (n + 1)).mkQ y) :
    (transport (q + 1) (completedDifferential R d q x)).val n =
      (level (q + 1) n).mkQ (ofR (q + 1) ((complex R d).differential q (toR q y))) :=
  (existsUnique_completionMap R d 1 ((complex R d).differential q)
    (fun n ↦ differential_mem_level R d n q)).exists.choose_spec x n y hy

private theorem completedHomotopy_mk (q n : ℕ) (x : Ωhat (q + 1)) (y : Ω (q + 1))
    (hy : (transport (q + 1) x).val n = (level (q + 1) n).mkQ y) :
    (transport q (completedHomotopy R d q x)).val n =
      (level q n).mkQ (ofR q (homotopy R d q (toR (q + 1) y))) :=
  (existsUnique_completionMap R d 0 (homotopy R d q)
    (fun n ↦ homotopy_mem_level R d n q)).exists.choose_spec x n y hy

end

/-- Paper: GB Example 4.3.1, p. 23. The homotopy identity in positive degrees
holds for the induced maps on the termwise factorial completions. -/
theorem completed_contraction (q : ℕ) (x : Ωhat (q + 1)) :
    completedDifferential R d q (completedHomotopy R d q x) +
      completedHomotopy R d (q + 1) (completedDifferential R d (q + 1) x) = x := by
  let E := RestrictScalars.addEquiv R B ↥(limitForms (q + 1))
  apply E.injective
  apply Subtype.ext
  funext n
  obtain ⟨y, hy⟩ := (level (q + 1) (n + 1)).mkQ_surjective ((E x).val (n + 1))
  have hh := completedHomotopy_mk R d q (n + 1) x y hy.symm
  have hd := completedDifferential_mk R d (q + 1) n x y hy.symm
  have hdh := completedDifferential_mk R d q n _ _ hh
  have hhd := completedHomotopy_mk R d (q + 1) n _ _ hd
  change (E (completedDifferential R d q (completedHomotopy R d q x) +
    completedHomotopy R d (q + 1) (completedDifferential R d (q + 1) x))).val n = (E x).val n
  simp only [map_add, Submodule.coe_add, Pi.add_apply, E, hdh, hhd,
    AddEquiv.symm_apply_apply]
  rw [← map_add, ← map_add, differential_homotopy_add_homotopy_differential,
    AddEquiv.apply_symm_apply]
  have h := sections_factor_at (E x) (Nat.le_succ n)
  rwa [← hy, Submodule.factor_mk] at h

/-- Paper: GB §4.3, p. 21. The integral form `dt` gives a compatible family
with nonzero residue already at level one. Its completed primitive differentiates
back to the same family. -/
theorem completed_line_witness :
    let F := pdSystem (gamma ℤ 1)
    let V := dividedPowerDifferentialForms (A := ℤ) (gamma ℤ 1) 1
    let ω := monomialForm ℤ 1 0 (fun _ : Fin 1 ↦ 0)
    let e := RestrictScalars.addEquiv ℤ (PDPoly ℤ 1) ↥(F.moduleLimit V)
    ∃ x : F.moduleLimit V, (∀ n, x.val n = (F.level n • (⊤ : Submodule (PDPoly ℤ 1) V)).mkQ ω) ∧
      x.val 1 ≠ 0 ∧ completedDifferential ℤ 1 0 (completedHomotopy ℤ 1 0 (e.symm x)) = e.symm x := by
  dsimp only
  let F := pdSystem (gamma ℤ 1)
  let V := dividedPowerDifferentialForms (A := ℤ) (gamma ℤ 1) 1
  let U := dividedPowerDifferentialForms (A := ℤ) (gamma ℤ 1) 0
  let e := RestrictScalars.addEquiv ℤ (PDPoly ℤ 1) ↥(F.moduleLimit V)
  let e₀ := RestrictScalars.addEquiv ℤ (PDPoly ℤ 1) U
  let e₁ := RestrictScalars.addEquiv ℤ (PDPoly ℤ 1) V
  let v : Fin 1 → Fin 1 := fun _ ↦ 0
  let z : Fin 0 → Fin 1 := Fin.elim0
  let a : Fin 1 →₀ ℕ := Finsupp.single 0 1
  let ω := monomialForm ℤ 1 0 v
  let f := monomialForm ℤ 1 a z
  let K (n : ℕ) := F.level n • (⊤ : Submodule (PDPoly ℤ 1) V)
  let x : F.moduleLimit V := ⟨fun n ↦ (K n).mkQ ω, fun _ ↦ Submodule.factor_mk _ _⟩
  have hv : Fin.cons (0 : Fin 1) z = v := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  have hh : homotopy ℤ 1 0 (e₁.symm ω) = e₀.symm f := by
    have h := homotopy_first ℤ 1 0 (0 : Fin 1) z (fun j ↦ Fin.elim0 j)
      (fun j hj ↦ False.elim ((Fin.not_lt_zero j) hj))
    simpa only [hv, zero_add] using h
  have hd : (complex ℤ 1).differential 0 (e₀.symm f) = e₁.symm ω := by
    change (complex ℤ 1).differential 0 (e₀.symm (monomialForm ℤ 1 (Finsupp.single 0 1) z)) = _
    rw [differential_monomialForm, Finsupp.support_single _ (by decide : (1 : ℕ) ≠ 0),
      Finset.sum_singleton, tsub_self, hv]
  refine ⟨x, fun _ ↦ rfl, ?_, ?_⟩
  · intro hz
    have hω := (Submodule.Quotient.mk_eq_zero (K 1)).mp hz
    change ω ∈ F.level 1 • (⊤ : Submodule (PDPoly ℤ 1) V) at hω
    rw [factorialForms_eq, show Nat.factorial 1 = 1 from rfl, Nat.cast_one, one_smul] at hω
    have h := line_homotopy_mem_pdFiltration ℤ 1 ω hω
    change e₀ (homotopy ℤ 1 0 (e₁.symm ω)) ∈ _ at h
    rw [hh, AddEquiv.apply_symm_apply] at h
    let L := exteriorPower.zeroEquiv (PDPoly ℤ 1)
      (dividedPowerDifferentials (A := ℤ) (gamma ℤ 1))
    let I := (gamma ℤ 1).pdFiltration 2
    have hc := Submodule.smul_top_le_comap_smul_top I L.toLinearMap h
    change L f ∈ I • (⊤ : Submodule (PDPoly ℤ 1) (PDPoly ℤ 1)) at hc
    have ha : L f = basis ℤ 1 a := by
      rw [show f = monomialForm ℤ 1 a z from rfl, monomialForm, map_smul,
        exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ha] at hc
    change basis ℤ 1 a ∈ ((gamma ℤ 1).pdFiltration 2).restrictScalars ℤ at hc
    have hspan : basis ℤ 1 a ∈ Submodule.span ℤ ((basis ℤ 1) '' {b | 2 ≤ b.degree}) :=
      (pdFiltration_eq_span ℤ 1 2) ▸ hc
    have ht : 2 ≤ a.degree := (Module.Basis.self_mem_span_image (basis ℤ 1)).mp hspan
    rw [Finsupp.degree_single] at ht
    omega
  · apply e.injective
    apply Subtype.ext
    funext n
    have hx (m : ℕ) : (e (e.symm x)).val m = (K m).mkQ ω := by
      rw [AddEquiv.apply_symm_apply]
    have h₁ := completedHomotopy_mk ℤ 1 0 (n + 1) (e.symm x) ω (hx (n + 1))
    rw [hh, AddEquiv.apply_symm_apply] at h₁
    have h₂ := completedDifferential_mk ℤ 1 0 n _ f h₁
    rw [hd, AddEquiv.apply_symm_apply] at h₂
    exact h₂.trans (hx n).symm

end Completion

end DeRham

namespace Mixed

variable (D : DividedPowerRing) (d : ℕ)

local notation "W" => PDPoly D d
local notation "ι" => algebraMap D W

/-- Paper: ADI (A.4.17), p. 118. The canonical joint powers on the sum of the
extended coefficient ideal and the augmentation ideal in the PD polynomial algebra. -/
@[expose] def jointPowers :
    DividedPowers (DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin d) : Ideal W) :=
  DividedPowers.dividedPowerPolynomialDividedPowers D (Fin d)

/-- Paper: ADI Definition A.4.4.3, p. 121. The joint neighbourhood `Vₙ = n! L^[n]`
uses the factorial filtration for the canonical powers on the sum ideal. -/
@[expose] def jointLevel (n : ℕ) : Ideal W :=
  (pdSystem (jointPowers D d)).level n

/-- Paper: ADI Definition A.4.4.3, p. 121. The separated neighbourhood `Uₙ`
is the sum of the extended factorial coefficient ideal and the factorial variable ideal. -/
@[expose] def separateLevel (n : ℕ) : Ideal W :=
  ((pdSystem D.dividedPowers).level n).map ι + (pdSystem (gamma D d)).level n

section

private theorem jointPowers_augmentation :
    (gamma D d).IsDPMorphism (jointPowers D d) (RingHom.id W) := by
  have hv (i : Fin d) : X D d i = DividedPowers.dividedPowerPolynomialVariable D i :=
    ((gamma D d).dpow_one (X_mem_augIdeal D d i)).symm.trans (dpow_X D d 1 i)
  have hp (i : Fin d) (n : ℕ) : (jointPowers D d).dpow n (X D d i) =
      (gamma D d).dpow n (X D d i) :=
    (congrArg ((jointPowers D d).dpow n) (hv i)).trans
      ((DividedPowers.dividedPowerPolynomialDividedPowers_dpow_variable D (Fin d) i n).trans
        (dpow_X D d n i).symm)
  refine DeRham.augmentation_isDPMorphism D d _ ?_ hp
  rw [augIdeal_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, n, hn, rfl⟩
  rw [← hp]
  exact (jointPowers D d).dpow_mem (Nat.ne_of_gt hn)
    ((hv i).symm ▸ DividedPowers.variable_mem_polynomialIdeal D i)

end

section

variable {S T : Type*} [CommRing S] [CommRing T]
variable {I : Ideal S} {J K : Ideal T}
variable (g : DividedPowers I) (gvar : DividedPowers J) (k : DividedPowers K) (f : S →+* T)

private theorem pdSplit_word (hg : g.IsDPMorphism k f) (hh : gvar.IsDPMorphism k (RingHom.id T))
    (l : List (ℕ × T)) (hl : ∀ p ∈ l, p.2 ∈ f '' (I : Set S) ∪ (J : Set T)) :
    ∃ a b, a + b = (l.map Prod.fst).sum ∧
      (l.map fun p ↦ k.dpow p.1 p.2).prod ∈ (g.pdFiltration a).map f * gvar.pdFiltration b := by
  induction l with
  | nil =>
    refine ⟨0, 0, rfl, ?_⟩
    simp only [List.map_nil, List.prod_nil, DividedPowers.pdFiltration_zero, Ideal.map_top,
      Ideal.top_mul]
    exact Submodule.mem_top
  | cons p l ih =>
    obtain ⟨a, b, hab, hp⟩ := ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))
    rcases hl p List.mem_cons_self with ⟨x, hx, hx'⟩ | hx
    · have hxdp : k.dpow p.1 p.2 ∈ (g.pdFiltration p.1).map f := by
        rw [← hx', hg.dpow_comp x hx]
        exact Ideal.mem_map_of_mem _ (g.dpow_mem_pdFiltration hx)
      refine ⟨p.1 + a, b, by simp only [List.map_cons, List.sum_cons, add_assoc, hab], ?_⟩
      have hm := Ideal.mul_mem_mul hxdp hp
      rw [← mul_assoc] at hm
      have hc : (g.pdFiltration p.1).map f * (g.pdFiltration a).map f ≤
          (g.pdFiltration (p.1 + a)).map f := by
        rw [← Ideal.map_mul]
        exact Ideal.map_mono (g.pdFiltration_mul_le _ _)
      exact Ideal.mul_mono hc le_rfl hm
    · have hpow : k.dpow p.1 p.2 = gvar.dpow p.1 p.2 := hh.dpow_comp p.2 hx
      have hxdp : k.dpow p.1 p.2 ∈ gvar.pdFiltration p.1 := hpow.symm ▸ gvar.dpow_mem_pdFiltration hx
      refine ⟨a, p.1 + b, by simp only [List.map_cons, List.sum_cons, ← hab, add_left_comm], ?_⟩
      have hm := Ideal.mul_mem_mul hxdp hp
      rw [mul_left_comm] at hm
      exact Ideal.mul_mono le_rfl (gvar.pdFiltration_mul_le _ _) hm

private theorem pdSplit_factorial (hg : g.IsDPMorphism k f) (hh : gvar.IsDPMorphism k (RingHom.id T))
    (hK : K = I.map f + J) (n : ℕ) :
    (pdSystem k).level n = ∑ p ∈ Finset.antidiagonal n,
      (n.factorial : T) • ((g.pdFiltration p.1).map f * gvar.pdFiltration p.2) := by
  let F (p : ℕ × ℕ) := (g.pdFiltration p.1).map f * gvar.pdFiltration p.2
  have hs : K = Ideal.span (f '' (I : Set S) ∪ (J : Set T)) := by
    rw [hK, Ideal.span_union, Ideal.span_eq, Submodule.add_eq_sup]
    rfl
  have he : k.pdFiltration n = ∑ p ∈ Finset.antidiagonal n, F p := by
    rw [Ideal.sum_eq_sup]
    apply le_antisymm
    · rw [k.pdFiltration_le_iff_of_eq_span hs]
      intro l hl hn
      obtain ⟨a, b, hab, hp⟩ := pdSplit_word g gvar k f hg hh l hl
      let a' := min a n
      let b' := n - a'
      have ha : a' ≤ a := min_le_left _ _
      have hb : b' ≤ b := by dsimp only [a', b']; omega
      have hmem : (a', b') ∈ Finset.antidiagonal n :=
        Finset.mem_antidiagonal.mpr (by dsimp only [a', b']; omega)
      exact (Finset.le_sup (f := F) hmem) (Ideal.mul_mono
        (Ideal.map_mono (g.pdFiltration_antitone ha)) (gvar.pdFiltration_antitone hb) hp)
    · apply Finset.sup_le
      intro p hp
      have hc : (g.pdFiltration p.1).map f ≤ k.pdFiltration p.1 := hg.map_pdFiltration_le p.1
      have hv : gvar.pdFiltration p.2 ≤ k.pdFiltration p.2 := by
        simpa only [Ideal.map_id] using hh.map_pdFiltration_le p.2
      exact (Ideal.mul_mono hc hv).trans
        ((Finset.mem_antidiagonal.mp hp) ▸ k.pdFiltration_mul_le p.1 p.2)
  change (n.factorial : T) • k.pdFiltration n = _
  rw [he, Finset.smul_sum]

end

section

private theorem jointIdeal_eq_sum :
    (DividedPowers.dividedPowerPolynomialIdeal D.ideal (Fin d) : Ideal W) =
      D.ideal.map ι + augIdeal D d := by
  have hgen : Ideal.span (DividedPowerAlgebra.dpVariableGenerators D (Fin d)) =
      augIdeal D d := by
    rw [augIdeal_eq_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨n, i, hn, rfl⟩
      exact Ideal.subset_span ⟨i, n, Nat.pos_of_ne_zero hn, (dpow_X D d n i).symm⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, n, hn, rfl⟩
      exact Ideal.subset_span ⟨n, i, Nat.ne_of_gt hn, dpow_X D d n i⟩
  have h := span_union_eq_dividedPowerPolynomialIdeal D.ideal (Fin d)
  rw [Ideal.span_union, hgen] at h
  exact h


end

/-- Paper: ADI (A.4.29), p. 121. The joint level is the sum of products with
base and variable orders adding to `n`, each weighted by the single factor `n!`. -/
theorem jointLevel_eq_sum (n : ℕ) :
    jointLevel D d n = ∑ ab ∈ Finset.antidiagonal n,
      (n.factorial : W) • (((D.dividedPowers.pdFiltration ab.1).map ι) *
        (gamma D d).pdFiltration ab.2) := by
  exact @pdSplit_factorial D W _ _ D.ideal (augIdeal D d) _ D.dividedPowers (gamma D d)
    (jointPowers D d) ι (DividedPowers.dividedPowerPolynomialCoefficient_isDPMorphism D (Fin d))
    (jointPowers_augmentation D d) (jointIdeal_eq_sum D d) n

section

private theorem map_factorial_smul {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (n : ℕ) (I : Ideal S) :
    ((n.factorial : S) • I).map f = (n.factorial : T) • I.map f := by
  rw [← Submodule.ideal_span_singleton_smul (n.factorial : S) I, Ideal.smul_eq_mul,
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_natCast,
    ← Ideal.smul_eq_mul, Submodule.ideal_span_singleton_smul]

private theorem factorial_smul_le {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]
    {n r : ℕ} (hn : r ≤ n) {U V : Submodule S E} (h : U ≤ V) :
    (n.factorial : S) • U ≤ (r.factorial : S) • V := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(c : S) • y, V.smul_mem _ (h hy), ?_⟩
  rw [smul_smul, ← Nat.cast_mul, ← hc]

private theorem mixed_sum_le {T : Type*} [CommRing T] (F G : ℕ → Ideal T)
    (hF : Antitone F) (hG : Antitone G) {n r : ℕ} (hn : r ≤ n) (h : 2 * r ≤ n + 1) :
    (∑ p ∈ Finset.antidiagonal n, (n.factorial : T) • (F p.1 * G p.2)) ≤
      (r.factorial : T) • F r + (r.factorial : T) • G r := by
  rw [Ideal.sum_eq_sup, Submodule.add_eq_sup]
  apply Finset.sup_le
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  by_cases ha : r ≤ p.1
  · exact (factorial_smul_le hn (Ideal.mul_le_left.trans (hF ha))).trans le_sup_left
  · have hb : r ≤ p.2 := by omega
    exact (factorial_smul_le hn (Ideal.mul_le_right.trans (hG hb))).trans le_sup_right

private theorem separateLevel_eq_weighted (r : ℕ) :
    separateLevel D d r =
      (r.factorial : W) • ((D.dividedPowers.pdFiltration r).map ι) +
        (r.factorial : W) • (gamma D d).pdFiltration r := by
  exact congrArg (fun J : Ideal W ↦ J + (pdSystem (gamma D d)).level r)
    (map_factorial_smul ι r (D.dividedPowers.pdFiltration r))

private theorem jointLevel_le_separateLevel_of_weights {n r : ℕ} (hn : r ≤ n) (h : 2 * r ≤ n + 1) :
    jointLevel D d n ≤ separateLevel D d r := by
  refine (jointLevel_eq_sum D d n).le.trans ?_
  refine le_trans (@mixed_sum_le W _ (fun i ↦ (D.dividedPowers.pdFiltration i).map ι)
    (gamma D d).pdFiltration (fun _ _ hij ↦ Ideal.map_mono (D.dividedPowers.pdFiltration_antitone hij))
    (gamma D d).pdFiltration_antitone n r hn h) (separateLevel_eq_weighted D d r).ge

end

/-- Paper: ADI Lemma A.4.4.4, p. 121. At doubled precision the joint ideal
lies in the separated ideal, inducing the first quotient map of (A.4.30). -/
theorem jointLevel_double_le_separateLevel (r : ℕ) :
    jointLevel D d (2 * r) ≤ separateLevel D d r := by
  exact jointLevel_le_separateLevel_of_weights D d (by omega) (Nat.le_succ _)

/-- Paper: ADI Lemma A.4.4.4, p. 121. At the same precision the separated
ideal lies in the joint ideal, inducing the second quotient map of (A.4.30). -/
theorem separateLevel_le_jointLevel (r : ℕ) :
    separateLevel D d r ≤ jointLevel D d r := by
  rw [separateLevel, Submodule.add_eq_sup]
  apply sup_le
  · exact Ideal.map_le_iff_le_comap.mpr
      (pd_le (DividedPowers.dividedPowerPolynomialCoefficient_isDPMorphism D (Fin d)) r)
  · exact pd_le (jointPowers_augmentation D d) r

section

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
variable {I : Ideal C} (ε : DividedPowers I)

private def pdDifferentialAdd : C →+ dividedPowerDifferentials (A := A) ε :=
  AddMonoidHom.mk' (dividedPowerDifferential (A := A) ε) (dividedPowerDifferential_add ε)

private theorem differential_prod_mem_order {Index : Type*} [DecidableEq Index]
    (s : Finset Index) (e : Index → ℕ) (z : Index → C) (hz : ∀ i ∈ s, z i ∈ I)
    (n : ℕ) (hn : n + 1 ≤ ∑ i ∈ s, e i) :
    dividedPowerDifferential (A := A) ε (∏ i ∈ s, ε.dpow (e i) (z i)) ∈
      ε.pdFiltration n • (⊤ : Submodule C (dividedPowerDifferentials (A := A) ε)) := by
  rw [DividedPowerPolynomial.dividedPowerDifferential_finsetProd]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  cases he : e i with
  | zero =>
    rw [ε.dpow_zero (hz i hi), dividedPowerDifferential_one, smul_zero]
    exact Submodule.zero_mem _
  | succ j =>
    have hsum := Finset.add_sum_erase s e hi
    have hn' : n ≤ j + ∑ k ∈ s.erase i, e k := by omega
    have hd := dividedPowerDifferential_dpow (A := A) ε ⟨z i, hz i hi⟩ j
    rw [hd, smul_smul]
    exact Submodule.smul_mem_smul (ε.pdFiltration_antitone hn'
      (ε.pdFiltration_mul_le _ _ (Ideal.mul_mem_mul_rev (ε.dpow_mem_pdFiltration (hz i hi))
        (ε.prod_dpow_mem_pdFiltration (fun k hk ↦ hz k (Finset.mem_of_mem_erase hk)) le_rfl))))
      Submodule.mem_top

private theorem differential_mem_pdOrder (n : ℕ) (x : C) (hx : x ∈ ε.pdFiltration (n + 1)) :
    dividedPowerDifferential (A := A) ε x ∈
      ε.pdFiltration n • (⊤ : Submodule C (dividedPowerDifferentials (A := A) ε)) := by
  obtain ⟨m, c, l, hl, hm, rfl⟩ := ε.mem_pdFiltration_iff.mp hx
  change pdDifferentialAdd (A := A) ε (∑ i, c i * (List.map (fun p ↦ ε.dpow p.1 p.2) (l i)).prod) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  change dividedPowerDifferential (A := A) ε (c i * (List.map (fun p ↦ ε.dpow p.1 p.2) (l i)).prod) ∈ _
  rw [dividedPowerDifferential_mul]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
    apply differential_prod_mem_order ε
    · intro j _
      exact hl i _ (List.getElem_mem j.isLt)
    · simpa only [← List.ofFn_getElem_eq_map, Fin.sum_ofFn] using hm i
  · exact Submodule.smul_mem_smul
      (ε.list_prod_dpow_mem_pdFiltration (l i) (hl i) ((Nat.le_succ n).trans (hm i))) Submodule.mem_top

private theorem differential_mem_factorial_succ (n : ℕ) (x : C)
    (hx : x ∈ (pdSystem ε).level (n + 1)) :
    dividedPowerDifferential (A := A) ε x ∈
      (pdSystem ε).level n • (⊤ : Submodule C (dividedPowerDifferentials (A := A) ε)) := by
  let V : Submodule C (dividedPowerDifferentials (A := A) ε) := ⊤
  change x ∈ ((n + 1).factorial : C) • ε.pdFiltration (n + 1) at hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hd : pdDifferentialAdd (A := A) ε (((n + 1).factorial : C) • y) =
      ((n + 1).factorial : C) • dividedPowerDifferential (A := A) ε y := by
    simp only [Nat.cast_smul_eq_nsmul C, map_nsmul]
    rfl
  change pdDifferentialAdd (A := A) ε (((n + 1).factorial : C) • y) ∈
    (((n.factorial : C) • ε.pdFiltration n) • V)
  rw [hd, ← Submodule.ideal_span_singleton_smul (n.factorial : C) (ε.pdFiltration n),
    Ideal.smul_eq_mul, Submodule.mul_smul, Submodule.ideal_span_singleton_smul]
  exact factorial_smul_le (Nat.le_succ n) le_rfl
    ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨_, differential_mem_pdOrder ε n y hy, rfl⟩)

end

/-- Paper: ADI Lemma A.4.4.4, p. 121. The universal PD differential relative
to `A` of a joint-level `2r` element lies in `Uᵣ Ω¹`. The coefficient ring
`D` may itself have nonzero differentials over `A`. -/
theorem differential_jointLevel_double_mem (A : Type*) [CommRing A] [Algebra A D]
    [Algebra A W] [IsScalarTower A D W]
    (r : ℕ) (hr : 0 < r) (x : W) (hx : x ∈ jointLevel D d (2 * r)) :
    dividedPowerDifferential (A := A) (B := W) (jointPowers D d) x ∈
      separateLevel D d r •
        (⊤ : Submodule W (dividedPowerDifferentials (A := A) (B := W) (jointPowers D d))) := by
  let n := 2 * r - 1
  have hn : n + 1 = 2 * r := by dsimp only [n]; omega
  have hx' : x ∈ (pdSystem (jointPowers D d)).level (n + 1) :=
    hn.symm ▸ hx
  have hd := differential_mem_factorial_succ (A := A) (C := W) (jointPowers D d) n x hx'
  exact Submodule.smul_mono (jointLevel_le_separateLevel_of_weights D d
    (by dsimp only [n]; omega) (hn.ge)) le_rfl hd

/-- Paper: ADI (A.4.6), p. 117. Relations on degree-`q` PD forms for a quotient
by `I` include coefficient multiples in all degrees and wedges with a differential
of an element of `I` in positive degrees. -/
@[expose] def quotientRelations {S : Type*} [CommRing S] (A : Type*) [CommRing A]
    [Algebra A S] {J : Ideal S} (δ : DividedPowers J) (I : Ideal S) :
    (q : ℕ) → Submodule S (dividedPowerDifferentialForms (A := A) δ q)
  | 0 => I • ⊤
  | q + 1 => I • ⊤ ⊔ Submodule.span S
      {z | ∃ (a : I) (ω : dividedPowerDifferentialForms (A := A) δ q),
        z = leftWedge q (dividedPowerDifferential (A := A) δ a) ω}

/-- Paper: ADI (A.4.30), p. 121. Two decreasing quotient towers have a linear
isomorphism on compatible families induced by the identity on representatives
at every common precision. -/
@[expose] def HasQuotientLimitEquiv {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]
    (U V : ℕ → Submodule S E) : Prop :=
  ∃ (hU : Antitone U) (hV : Antitone V)
    (e : System.sections U hU ≃ₗ[S] System.sections V hV),
    ∀ (x : System.sections U hU) (n : ℕ) (y : E),
      x.val n = (U n).mkQ y → (e x).val n = (V n).mkQ y

section

variable {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E]

private def sectionsFactorMap {U V : ℕ → Submodule S E} (hU : Antitone U) (hV : Antitone V)
    (j : ℕ → ℕ) (hj : Monotone j) (h : ∀ n, U (j n) ≤ V n) :
    System.sections U hU →ₗ[S] System.sections V hV where
  toFun x := ⟨fun n ↦ Submodule.factor (h n) (x.val (j n)), by
    intro n
    change Submodule.factor (hV (Nat.le_succ n)) (Submodule.factor (h (n + 1)) (x.val (j (n + 1)))) =
      Submodule.factor (h n) (x.val (j n))
    rw [Submodule.factor_comp_apply, ← Submodule.factor_comp_apply (hU (hj (Nat.le_succ n))) (h n),
      DeRham.sections_factor_at x (hj (Nat.le_succ n))]⟩
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (Submodule.factor (h n)) (x.val (j n)) (y.val (j n)))
  map_smul' r x := Subtype.ext (funext fun n ↦ map_smul (Submodule.factor (h n)) r (x.val (j n)))

private theorem HasQuotientLimitEquiv_of_interlacing {U V : ℕ → Submodule S E}
    (hU : Antitone U) (hV : Antitone V) (j : ℕ → ℕ) (hj : Monotone j)
    (hj₀ : ∀ n, n ≤ j n) (hUV : ∀ n, U n ≤ V n) (hVU : ∀ n, V (j n) ≤ U n) :
    HasQuotientLimitEquiv U V := by
  let f := sectionsFactorMap hU hV id monotone_id hUV
  let g := sectionsFactorMap hV hU j hj hVU
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change Submodule.factor (hUV n) (Submodule.factor (hVU n) (x.val (j n))) = x.val n
    rw [Submodule.factor_comp_apply]
    exact DeRham.sections_factor_at x (hj₀ n)
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    change Submodule.factor (hVU n) (Submodule.factor (hUV (j n)) (x.val (j n))) = x.val n
    rw [Submodule.factor_comp_apply]
    exact DeRham.sections_factor_at x (hj₀ n)
  refine ⟨hU, hV, LinearEquiv.ofLinearMap f g hfg hgf, ?_⟩
  intro x n y hx
  change Submodule.factor (hUV n) (x.val n) = _
  rw [hx, Submodule.factor_mk]

end

section

variable {S A : Type*} [CommRing S] [CommRing A] [Algebra A S]
variable {J : Ideal S} (δ : DividedPowers J)

private theorem smul_top_le_quotientRelations (I : Ideal S) (q : ℕ) :
    I • (⊤ : Submodule S (dividedPowerDifferentialForms (A := A) δ q)) ≤ quotientRelations A δ I q := by
  cases q with
  | zero => exact le_rfl
  | succ q => exact le_sup_left

private theorem quotientRelations_mono {I K : Ideal S} (h : I ≤ K) (q : ℕ) :
    quotientRelations A δ I q ≤ quotientRelations A δ K q := by
  cases q with
  | zero => exact Submodule.smul_mono h le_rfl
  | succ q =>
    apply sup_le_sup (Submodule.smul_mono h le_rfl)
    apply Submodule.span_mono
    rintro _ ⟨a, ω, rfl⟩
    exact ⟨⟨a, h a.property⟩, ω, rfl⟩

private theorem quotientRelations_le_smul_top {I K : Ideal S} (h : I ≤ K)
    (hd : ∀ x ∈ I, dividedPowerDifferential (A := A) δ x ∈
      K • (⊤ : Submodule S (dividedPowerDifferentials (A := A) δ))) (q : ℕ) :
    quotientRelations A δ I q ≤ K • (⊤ : Submodule S (dividedPowerDifferentialForms (A := A) δ q)) := by
  cases q with
  | zero => exact Submodule.smul_mono h le_rfl
  | succ q =>
    apply sup_le (Submodule.smul_mono h le_rfl)
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ω, rfl⟩
    exact Submodule.smul_top_le_comap_smul_top K ((leftWedge q).flip ω) (hd a a.property)

end

/-- Paper: ADI Lemma A.4.4.4, p. 121. In every degree, the two towers of forms
of the quotient rings have canonically isomorphic limits. Using the conormal
presentation (A.4.6), the map sends each representative to itself at that level. -/
theorem quotientForms_limit_equiv (A : Type*) [CommRing A] [Algebra A D]
    [Algebra A W] [IsScalarTower A D W] (q : ℕ) :
    let rel := fun I ↦ quotientRelations (S := W) A (jointPowers D d) I q
    HasQuotientLimitEquiv (fun n ↦ rel (separateLevel D d n)) (fun n ↦ rel (jointLevel D d n)) := by
  dsimp only
  let U (n : ℕ) := quotientRelations (S := W) A (jointPowers D d) (separateLevel D d n) q
  let V (n : ℕ) := quotientRelations (S := W) A (jointPowers D d) (jointLevel D d n) q
  have hU : Antitone U := by
    intro i j hij
    apply quotientRelations_mono (S := W) (A := A)
    have ha : ((pdSystem D.dividedPowers).level j).map ι ≤
        ((pdSystem D.dividedPowers).level i).map ι :=
      Ideal.map_mono ((pdSystem D.dividedPowers).anti hij)
    have hb : ((pdSystem (gamma D d)).level j : Ideal W) ≤ (pdSystem (gamma D d)).level i :=
      (pdSystem (gamma D d)).anti hij
    exact sup_le_sup (α := Ideal W) ha hb
  have hV : Antitone V := by
    intro i j hij
    apply quotientRelations_mono (S := W) (A := A)
    exact (pdSystem (jointPowers D d)).anti hij
  suffices HasQuotientLimitEquiv U V by exact this
  refine HasQuotientLimitEquiv_of_interlacing hU hV (fun n ↦ 2 * (n + 1))
    (fun _ _ hab ↦ Nat.mul_le_mul_left 2 (Nat.succ_le_succ hab))
    (fun n ↦ show n ≤ 2 * (n + 1) by omega) ?_ ?_
  · intro n
    apply quotientRelations_mono (S := W) (A := A)
    exact separateLevel_le_jointLevel D d n
  · intro n
    have h := quotientRelations_le_smul_top (S := W) (A := A) (jointPowers D d)
      (jointLevel_double_le_separateLevel D d (n + 1))
      (fun a ha ↦ differential_jointLevel_double_mem D d A (n + 1) (Nat.succ_pos _) a ha) q
    exact h.trans ((smul_top_le_quotientRelations (S := W) (A := A) (jointPowers D d) _ q).trans
      (hU (Nat.le_succ n)))

section

private theorem line_coord_zero_of_level (R : Type*) [CommRing R] (n j : ℕ) (hj : j < n)
    (x : PDPoly R 1) (hx : x ∈ (pdSystem (gamma R 1)).level n) :
    (lineBasis R).coord j x = 0 := by
  change x ∈ (n.factorial : PDPoly R 1) • (gamma R 1).pdFiltration n at hx
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  have hspan : y ∈ Submodule.span R (lineBasis R '' Set.Ici n) :=
    (line_pdFiltration_eq_span R n) ▸
      (show y ∈ ((gamma R 1).pdFiltration n).restrictScalars R from hy)
  have hz : (lineBasis R).coord j y = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hc
    exact (not_le_of_gt hj) ((lineBasis R).repr_support_subset_of_mem_span _ hspan hc)
  rw [Nat.cast_smul_eq_nsmul (PDPoly R 1), map_nsmul, hz, nsmul_zero]

private theorem line_coord_x (R : Type*) [CommRing R] :
    (lineBasis R).coord 1 (X R 1 0) = 1 := by
  rw [← (gamma R 1).dpow_one (X_mem_augIdeal R 1 0), ← lineBasis_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem line_coord_one (R : Type*) [CommRing R] : (lineBasis R).coord 0 1 = 1 := by
  rw [← lineBasis_zero R, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem separateLine_coord_mem (n j : ℕ) (hj : j < n)
    (x : PDPoly D 1) (hx : x ∈ separateLevel D 1 n) :
    (lineBasis D).coord j x ∈ (pdSystem D.dividedPowers).level n := by
  let I := (pdSystem D.dividedPowers).level n
  let f : D →+* PDPoly D 1 := algebraMap D (PDPoly D 1)
  let l := (lineBasis D).coord j
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have hz0 : l z = 0 := line_coord_zero_of_level D n j hj z hz
  change l (y + z) ∈ I
  rw [map_add, hz0, add_zero]
  change y ∈ Ideal.span (f '' (I : Set D)) at hy
  obtain ⟨m, c, b, rfl⟩ := Submodule.mem_span_set'.mp hy
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨v, hv, he⟩ := (b i).property
  have hmul : c i • (b i : PDPoly D 1) = v • c i := by
    rw [← he, smul_eq_mul, Algebra.smul_def, mul_comm]
  rw [hmul, map_smul, smul_eq_mul]
  exact I.mul_mem_right _ hv

private theorem exists_integral_coordinate_projection (i : Fin d) :
    ∃ p : dividedPowerDifferentials (A := ℤ) (B := W) (jointPowers D d) →ₗ[W] W,
      (∀ x : D, p (dividedPowerDifferential (A := ℤ) (B := W) (jointPowers D d) (ι x)) = 0) ∧
        p (dividedPowerDifferential (A := ℤ) (B := W) (jointPowers D d) (X D d i)) = 1 := by
  let δ := DividedPowers.setIndexedDividedPowerPolynomialDividedPowers D (Fin d)
  have he : δ = jointPowers D d :=
    DividedPowers.dividedPowerPolynomialDividedPowers_unique D (Fin d) δ
      (fun j n ↦ DividedPowers.setIndexedDividedPowerPolynomialDividedPowers_dpow_variable D j n)
      (DividedPowers.setIndexedDividedPowerPolynomialCoefficient_isDPMorphism D (Fin d))
  have result : ∃ p : dividedPowerDifferentials (A := ℤ) (B := W) δ →ₗ[W] W,
      (∀ x : D, p (dividedPowerDifferential (A := ℤ) (B := W) δ (ι x)) = 0) ∧
        p (dividedPowerDifferential (A := ℤ) (B := W) δ (X D d i)) = 1 := by
    let e := dividedPowerDifferentialsDividedPowerPolynomialEquiv (A := ℤ) D (Fin d)
    let P := DividedPowers.setIndexedDividedPowerPolynomialAlgebra D (Fin d)
    let : CommRing P := inferInstanceAs (CommRing (DividedPowerAlgebra D (Fin d →₀ D)))
    let : Algebra D P := inferInstanceAs (Algebra D (DividedPowerAlgebra D (Fin d →₀ D)))
    let p := (Finsupp.lapply i).comp ((LinearMap.snd P _ _).comp e.val.toLinearMap)
    refine ⟨p, ?_, ?_⟩
    · intro x
      exact congrArg (fun z ↦ z.2 i) (e.property.1 x)
    · have hv : X D d i = DividedPowers.dividedPowerPolynomialVariable D i :=
        ((gamma D d).dpow_one (X_mem_augIdeal D d i)).symm.trans (dpow_X D d 1 i)
      exact (congrArg (p ∘ dividedPowerDifferential (A := ℤ) δ) hv).trans
        ((congrArg (fun z ↦ z.2 i) (e.property.2 i)).trans Finsupp.single_eq_same)
  exact he ▸ result

private theorem mem_factorial_of_weight {T : Type*} [CommRing T] {I : Ideal T}
    (ε : DividedPowers I) {n : ℕ} {x : T} (hx : x ∈ ε.pdFiltration n) :
    (n.factorial : T) * x ∈ (pdSystem ε).level n :=
  (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hx, rfl⟩

end

/-- Paper: ADI (A.4.29)–(A.4.30), p. 121. On adjoining `t` to the integral
PD line in `u`, the mixed element `2ut` belongs to `V₂` and lies outside `U₂`.
Its differential over the integers is nonzero and lies in `U₁ Ω¹`. The class
of `dt` survives in the quotient by the relations for `U₂`, and the two
towers of one-forms have the canonical limit comparison. -/
theorem integral_mixed_witness :
    let D := DividedPowerRing.of (PDPoly ℤ 1) (augIdeal ℤ 1) (gamma ℤ 1)
    let S := PDPoly D 1
    let x : S := 2 * algebraMap D S (X ℤ 1 0) * X D 1 0
    let dx := dividedPowerDifferential (A := ℤ) (B := S) (jointPowers D 1) x
    let dt : dividedPowerDifferentialForms (A := ℤ) (B := S) (jointPowers D 1) 1 :=
      (exteriorPower.oneEquiv S _).symm
        (dividedPowerDifferential (A := ℤ) (B := S) (jointPowers D 1) (X D 1 0))
    let rel1 := fun I ↦ quotientRelations (S := S) ℤ (jointPowers D 1) I 1
    x ∈ jointLevel D 1 2 ∧ x ∉ separateLevel D 1 2 ∧ dx ≠ 0 ∧
      dx ∈ separateLevel D 1 1 • (⊤ : Submodule S _) ∧
      dt ∉ rel1 (separateLevel D 1 2) ∧
      HasQuotientLimitEquiv
        (fun n ↦ rel1 (separateLevel D 1 n))
        (fun n ↦ rel1 (jointLevel D 1 n)) := by
  let D := DividedPowerRing.of (PDPoly ℤ 1) (augIdeal ℤ 1) (gamma ℤ 1)
  let S := PDPoly D 1
  let tower : IsScalarTower ℤ D (PDPoly D 1) := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  let u : D := X ℤ 1 0
  let t : S := X D 1 0
  let x : S := 2 * algebraMap D S u * t
  let δ := jointPowers D 1
  let Dx := dividedPowerDifferential (A := ℤ) (B := S) δ
  let e := exteriorPower.oneEquiv S (dividedPowerDifferentials (A := ℤ) (B := S) δ)
  let dt := e.symm (Dx t)
  let rel := fun I ↦ quotientRelations (S := S) ℤ δ I 1
  change x ∈ jointLevel D 1 2 ∧ x ∉ separateLevel D 1 2 ∧ Dx x ≠ 0 ∧
    Dx x ∈ separateLevel D 1 1 • (⊤ : Submodule S _) ∧
    dt ∉ rel (separateLevel D 1 2) ∧
    HasQuotientLimitEquiv (fun n ↦ rel (separateLevel D 1 n)) (fun n ↦ rel (jointLevel D 1 n))
  have hu : u ∈ D.ideal := X_mem_augIdeal ℤ 1 0
  have hu' : algebraMap D S u ∈ δ.pdFiltration 1 :=
    ((DividedPowers.dividedPowerPolynomialCoefficient_isDPMorphism D (Fin 1)).map_pdFiltration_le 1)
      (Ideal.mem_map_of_mem _ ((D.dividedPowers.pdFiltration_one).symm ▸ hu))
  have ht : t ∈ δ.pdFiltration 1 :=
    ((jointPowers_augmentation D 1).map_pdFiltration_le 1)
      (Ideal.mem_map_of_mem _ (((gamma D 1).pdFiltration_one).symm ▸ X_mem_augIdeal D 1 0))
  have hx' := δ.pdFiltration_mul_le 1 1 (Ideal.mul_mem_mul hu' ht)
  have hx : x ∈ jointLevel D 1 2 := by
    dsimp only [x]
    rw [mul_assoc]
    exact mem_factorial_of_weight (T := S) δ hx'
  have hc : x = algebraMap D S (2 * u) * t := by
    dsimp only [x]
    rw [map_mul, map_ofNat]
  have h2coef : (lineBasis ℤ).coord 1 ((2 : PDPoly ℤ 1) * u) = 2 := by
    change (lineBasis ℤ).coord 1 ((2 : PDPoly ℤ 1) * X ℤ 1 0) = 2
    rw [two_mul, map_add, line_coord_x]
    rfl
  obtain ⟨π, hπc, hπt⟩ := exists_integral_coordinate_projection D 1 0
  have hπc' (v : D) : π (Dx (algebraMap D S v)) = 0 := hπc v
  have hπt' : π (Dx t) = 1 := hπt
  have hdx : π (Dx x) = algebraMap D S (2 * u) := by
    have hd : Dx (algebraMap D S (2 * u) * t) =
        algebraMap D S (2 * u) • Dx t + t • Dx (algebraMap D S (2 * u)) :=
      @dividedPowerDifferential_mul ℤ S _ _ _ _ δ _ _
    rw [hc, hd, map_add, map_smul, map_smul, hπc', smul_zero, add_zero,
      hπt', smul_eq_mul, mul_one]
  refine ⟨hx, ?_, ?_, @differential_jointLevel_double_mem D 1 ℤ _ _ _ tower 1 Nat.one_pos x hx, ?_,
    @quotientForms_limit_equiv D 1 ℤ _ _ _ tower 1⟩
  · intro h
    have hv := separateLine_coord_mem D 2 1 (by decide) x h
    have hs : (lineBasis D).coord 1 x = 2 * u := by
      rw [hc, ← Algebra.smul_def, map_smul, line_coord_x, smul_eq_mul, mul_one]
    rw [hs] at hv
    have hzero := line_coord_zero_of_level ℤ 2 1 (by decide) (2 * u) hv
    rw [h2coef] at hzero
    exact (by decide : (2 : ℤ) ≠ 0) hzero
  · intro hz
    rw [hz, map_zero] at hdx
    have hu0 : (2 : D) * u = 0 :=
      (Function.LeftInverse.injective (DividedPowers.dividedPowerPolynomialAugmentation D (Fin 1)).commutes)
        (hdx.symm.trans (map_zero (algebraMap D S)).symm)
    have hh := congrArg ((lineBasis ℤ).coord 1) hu0
    rw [h2coef, map_zero] at hh
    exact (by decide : (2 : ℤ) ≠ 0) hh
  · intro h
    have hle := separateLevel_le_jointLevel D 1 2
    have hle' := jointLevel_double_le_separateLevel D 1 1
    have hr := quotientRelations_le_smul_top (S := S) (A := ℤ) δ (hle.trans hle')
      (fun y hy ↦ @differential_jointLevel_double_mem D 1 ℤ _ _ _ tower 1 Nat.one_pos y (hle hy)) 1
    let p := π.comp e.toLinearMap
    have hp := Submodule.smul_top_le_comap_smul_top (separateLevel D 1 1) p (hr h)
    change π (e (e.symm (Dx t))) ∈ separateLevel D 1 1 • (⊤ : Submodule S S) at hp
    rw [LinearEquiv.apply_symm_apply, hπt', Ideal.smul_eq_mul, Ideal.mul_top] at hp
    have hbase := separateLine_coord_mem D 1 0 Nat.one_pos 1 hp
    rw [line_coord_one] at hbase
    have hzero := line_coord_zero_of_level ℤ 1 0 Nat.one_pos 1 hbase
    rw [line_coord_one] at hzero
    exact one_ne_zero hzero

end Mixed

end Masullo.PDPoly
