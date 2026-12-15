module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Diagonals
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! The staircase differentiates the last polynomial factor first. After
merging the last two vertices the derivative forms the new suffix. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.Poincare
open CategoryTheory exteriorPower
open scoped TensorProduct Classical

universe u

open Crystalline DividedPowers SimplexCategory MvPolynomial
open scoped Simplicial Pointwise
attribute [local instance] tensorPowerEnvelopeAlgebra dpMorphismRingHomClass

variable (s : AffineCrystallineSituation.{u,u}) {ι : Type u} [Fintype ι]
    (f : MvPolynomial ι s.A →ₐ[s.A] s.C)

local notation "S" => DividedPowerRing.carrier s.A
local notation:max "E" n:arg => tensorPowerEnvelope s f n
local notation:max "R" n:arg => DividedPowerRing.carrier (DividedPowerEnvelope.object (E n))
local notation:max "P" n:arg => Ideal.span {(s.p : R n)}
local notation:max "T" n:arg => (R n ⧸ P n)
local notation:max "d" n:arg => lastD s f n
local notation:max "D" n:arg => modLastD s f n
local notation:max "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "K" => Functor.obj (affineCochains S) (ordinaryPDChart s f)
local notation "red" => Functor.mapHomologicalComplex
  (scalarReduction (s.p : S)) (ComplexShape.up ℕ)
local notation "u₀" => ιMulti S 0 (Fin.elim0 : Fin 0 → ι →₀ S)

local notation "Pol" => MvPolynomial ι S
local notation:max "j" n:arg => IdealPair.Hom.toRingHom (DividedPowerEnvelope.algebraMap (E n))
local notation "w" => crystallineWord s f
local notation "r" => envelopeReindexAlgHom s f
local notation:max "m" n:arg => r (σ (Fin.last n))
local notation:max "J" n:arg => r (δ (Fin.last (n+1)))
local notation:max "l" n:arg => r (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))
local notation "v₀" => fun z : Pol => j 0 (mvPolynomialCoprojection S (0 : Fin 1) z)
local notation:max "C₀" k:arg => column (d k) (lastD_comm s f k)
local notation:max "C₁" k:arg => column (D k) (modLastD_comm s f k)
local notation "merge" => fun k q => LinearMap.rTensor (Ω q) (AlgHom.toLinearMap (m k))
local notation "mergeₚ" => fun k q => LinearMap.rTensor (Ω q)
  (reduce s.p (AlgHom.toLinearMap (m k)))

private theorem last_pull (n : ℕ) (i : ι) (x : R 0) :
    d n i (l n x) = l n (d 0 i x) := by
  apply lastD_map
  intro k
  exact iff_of_true rfl (Fin.ext (by have hk : k.val < 1 := k.isLt; omega))

private theorem merge_skip (n : ℕ) (z : R n) : m n (J n z) = z := by
  have h := envelopeReindex_comp s f (δ (Fin.last (n+1))) (σ (Fin.last n)) z
  rw [δ_comp_σ_succ' (show Fin.last (n+1) = (Fin.last n).succ from rfl), envelopeReindex_id] at h
  exact h.symm

private theorem merge_last (n : ℕ) (z : R 0) : m n (l (n+1) z) = l n z := by
  have h := envelopeReindex_comp s f (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ (Fin.last (n+1)))
    (σ (Fin.last n)) z
  rw [SimplexCategory.const_comp] at h
  have he : (σ (Fin.last n)).toOrderHom (Fin.last (n+1)) = Fin.last n :=
    Fin.predAbove_right_last
  rw [he] at h
  exact h.symm

private theorem pull_zero (q : ℕ) (z : R 0 ⊗[S] Ω q) :
    (l 0).toLinearMap.rTensor (Ω q) z = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    have h : l 0 x = x := by
      change r (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) x = x
      rw [SimplexCategory.const_eq_id]
      exact envelopeReindex_id s f _ _
    rw [h]

private theorem split_word (n : ℕ) (b : Fin (n+2) → Pol) :
    w b = J n (w (b ∘ Fin.castSucc)) * l (n+1) ((v₀) (b (Fin.last (n+1)))) := by
  unfold crystallineWord
  rw [Fin.prod_univ_castSucc, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    symm
    refine (envelopeReindex_polynomial s f (δ (Fin.last (n+1))) _).trans ?_
    simp only [mvPolynomialCoprojection, rename_rename, Function.comp_apply]
    apply congrArg (j (n+1))
    suffices h : simplexVariableMap (ι := ι) (δ (Fin.last (n+1))) ∘ (fun i => (k,i)) =
        fun i => (k.castSucc,i) by rw [h]
    exact funext fun i => Prod.ext (Fin.succAbove_last_apply k) rfl
  · symm
    refine (envelopeReindex_polynomial s f
      (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ (Fin.last (n+1))) _).trans ?_
    simp only [mvPolynomialCoprojection, rename_rename]
    rfl

private theorem merge_deriv (n q : ℕ) (x : R n) (z : R 0 ⊗[S] Ω q) :
    (merge) n (q+1) (slotD (d (n+1)) q
      (J n x • (l (n+1)).toLinearMap.rTensor (Ω q) z)) =
      x • (l n).toLinearMap.rTensor _ (slotD (d 0) q z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | tmul y t =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.smul_tmul', smul_eq_mul, slotD_apply,
      AlgHom.toLinearMap_apply, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [lastD_mul, lastD_skip s f n, last_pull s f (n+1), mul_zero, add_zero, map_mul,
      merge_skip s f n, merge_last s f n]

private theorem word_step (n q : ℕ) (b : Fin (n+2) → Pol) (z : R 0 ⊗[S] Ω q) :
    (merge) n (q+1) (slotD (d (n+1)) q
      (w b • (l (n+1)).toLinearMap.rTensor (Ω q) z)) =
      w (b ∘ Fin.castSucc) • (l n).toLinearMap.rTensor _
        (slotD (d 0) q ((v₀) (b (Fin.last (n+1))) • z)) := by
  have h (x : R 0) : (l (n+1)).toLinearMap.rTensor (Ω q) (x • z) =
      l (n+1) x • (l (n+1)).toLinearMap.rTensor (Ω q) z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul y t => simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul,
        smul_eq_mul, AlgHom.toLinearMap_apply, map_mul]
  rw [split_word, mul_smul, ← h, merge_deriv]

variable {L : Type u} [CommRing L] [Algebra s.A L]
local notation "DR" => KaehlerDifferential.deRhamComplex S L
local notation "diffL" => KaehlerDifferential.D S L
local notation "F" => staircase (Y := DR) (fun k => C₀ k) (merge)
local notation "Fₚ" => staircase (Y := Functor.obj (red) DR) (fun k => C₁ k) (mergeₚ)
local notation:max "ι₀" k:arg => Ideal.Quotient.mkₐ S (P k)
local notation:max "Q" k:arg => Submodule.mkQ ((s.p : S) •
  (⊤ : Submodule S (⋀[L]^k Ω[L⁄S])))

variable (v : ι → L)
local notation "ev" => aeval («R» := S) v

private theorem succ_integral (a : C₀ 0 ⟶ DR) (t n q : ℕ) (e : q+(n+1)=t)
    (z : R (n+1) ⊗[S] Ω q) :
    F a t (n+1) q e z =
      F a t n (q+1) (by omega) ((merge) n (q+1) (slotD (d (n+1)) q z)) := by
  erw [staircase, LinearMap.comp_apply, LinearMap.comp_apply, column_d]
  rfl

private theorem succ_reduced (a' : C₁ 0 ⟶ (red).obj DR) (t n q : ℕ) (e : q+(n+1)=t)
    (z : T (n+1) ⊗[S] Ω q) :
    Fₚ a' t (n+1) q e z =
      Fₚ a' t n (q+1) (by omega) ((mergeₚ) n (q+1) (slotD (D (n+1)) q z)) := by
  erw [staircase, LinearMap.comp_apply, LinearMap.comp_apply, column_d]
  rfl

-- The suffix after position n is already represented by the q-form z.
-- Prepending the differential of the next factor preserves this invariant.
private theorem staircase_word (a : column (d 0) (lastD_comm s f 0) ⟶ DR)
    (hm : ∀ q (x : Pol) (z : R 0 ⊗[S] Ω q),
      a.f q ((v₀) x • z) = (fun y : ↥(⋀[L]^q Ω[L⁄S]) => ev x • y) (a.f q z))
    (t : ℕ) (b : Fin (t+1) → Pol) (n q : ℕ) (e : q+n=t)
    (z : R 0 ⊗[S] Ω q)
    (hz : a.f q z = ιMulti L q (fun i => diffL (ev (b ⟨n+1+i.val,by omega⟩)))) :
    F a t n q e (w (fun i : Fin (n+1) => b ⟨i.val, by omega⟩) •
        (l n).toLinearMap.rTensor (Ω q) z) =
      ev (b 0) • ιMulti L t (fun i => diffL (ev (b i.succ))) := by
  induction n generalizing q with
  | zero =>
    subst t
    erw [staircase]
    have he : w (fun i : Fin (0+1) => b ⟨i.val, by omega⟩) = (v₀) (b 0) := by
      unfold crystallineWord
      rw [Fin.prod_univ_one]
      rfl
    rw [he, pull_zero]
    refine (hm q _ _).trans ?_
    rw [hz]
    have h : (fun i : Fin q => diffL (ev (b ⟨0+1+i.val, by omega⟩))) =
        (fun i => diffL (ev (b i.succ))) := by
      funext i
      exact congrArg (fun k => diffL (ev (b k))) (Fin.ext (by simp only [Fin.val_succ]; omega))
    rw [h]
    rfl
  | succ n ih =>
    refine (succ_integral s f a t n q e _).trans ?_
    refine (congrArg (F a t n (q+1) (by omega)) (word_step s f n q
      (fun i : Fin (n+2) => b ⟨i.val,by omega⟩) z)).trans ?_
    apply ih (q+1) (by omega)
    let y (i : Fin (q+1)) := ev (b ⟨n+1+i.val, by omega⟩)
    let x := b ⟨n+1,by omega⟩
    have he : a.f q ((v₀) x • z) =
        y 0 • ιMulti L q (fun i => diffL (y i.succ)) := by
      rw [hm, hz]
      have h : (fun i : Fin q => diffL (ev (b ⟨n+1+1+i.val, by omega⟩))) =
          (fun i => diffL (y i.succ)) := by
        funext i
        exact congrArg (fun k => diffL (ev (b k))) (Fin.ext (by simp only [Fin.val_succ]; omega))
      rw [h]
      rfl
    have hc := ConcreteCategory.congr_hom (a.comm q (q+1)) ((v₀) x • z)
    change (DR).d q (q+1) (a.f q ((v₀) x • z)) =
      a.f (q+1) (((C₀ 0).d q (q+1)).hom ((v₀) x • z)) at hc
    rw [he, column_d] at hc
    exact hc.symm.trans (KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := S) q y)

private theorem forms_regular [Algebra.Smooth S L]
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S)) (n k : ℕ) :
    IsSMulRegular (⋀[L]^n Ω[L⁄S]) (k.factorial : S) := by
  have : Module.Projective L (⋀[L]^n Ω[L⁄S]) := exteriorPower.instProjective n
  have : Module.Flat L (⋀[L]^n Ω[L⁄S]) := Module.Flat.of_projective
  have : Module.Flat S (⋀[L]^n Ω[L⁄S]) := Module.Flat.trans S L _
  exact Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp (hr k))

private theorem integral_eq [Algebra.Smooth S L] (a : column (d 0) (lastD_comm s f 0) ⟶ DR)
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (h0 : a.f 0 ((1 : R 0) ⊗ₜ[S] u₀) = ιMulti L 0 (Fin.elim0 : Fin 0 → Ω[L⁄S]))
    (hm : ∀ q (x : Pol) (z : R 0 ⊗[S] Ω q),
      a.f q ((v₀) x • z) = (fun y : ↥(⋀[L]^q Ω[L⁄S]) => ev x • y) (a.f q z))
    (g : K ⟶ DR)
    (hg : ∀ n (b : Fin (n+1) → Pol), g.f n (w b) =
      ev (b 0) • ιMulti L n (fun i => diffL (ev (b i.succ))))
    (n : ℕ) (x : R n) :
    g.f n x = F a n n 0 (Nat.zero_add n) (x ⊗ₜ[S] u₀) := by
  let t : R n →ₗ[S] ⋀[L]^n Ω[L⁄S] :=
    (F a n n 0 (Nat.zero_add n)).comp ((TensorProduct.mk S (R n) (Ω 0)).flip u₀)
  have h : (g.f n).hom = t := by
    apply crystallineEnvelope_ext s f (forms_regular s (L := L) hr n)
    intro b
    refine (hg n b).trans ?_
    have H := staircase_word s f v a hm n b n 0 (Nat.zero_add n) ((1 : R 0) ⊗ₜ[S] u₀)
      (h0.trans (congrArg (ιMulti L 0) (funext fun i => i.elim0)))
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one] at H
    exact H.symm
  exact DFunLike.congr_fun h x

private theorem reduce_merge (n q : ℕ) (z : R (n+1) ⊗[S] Ω q) :
    (mergeₚ) n q ((ι₀ (n+1)).toLinearMap.rTensor _ z) =
      (ι₀ n).toLinearMap.rTensor _ ((merge) n q z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul]
    exact congrArg (fun a => a ⊗ₜ[S] y) (reduce_mk s.p (m n).toLinearMap x)

private theorem commute (a : column (d 0) (lastD_comm s f 0) ⟶ DR) (a' : C₁ 0 ⟶ (red).obj DR)
    (ha' : ∀ q (z : R 0 ⊗[S] Ω q),
      a'.f q ((ι₀ 0).toLinearMap.rTensor _ z) = Q q (a.f q z))
    (t n q : ℕ) (e : q+n=t) (z : R n ⊗[S] Ω q) :
    Fₚ a' t n q e ((ι₀ n).toLinearMap.rTensor _ z) = Q t (F a t n q e z) := by
  induction n generalizing q with
  | zero =>
    subst t
    erw [staircase, staircase]
    exact ha' _ _
  | succ n ih =>
    refine (succ_reduced s f a' t n q e _).trans ?_
    refine Eq.trans ?_ (congrArg (Q t) (succ_integral s f a t n q e z).symm)
    refine Eq.trans ?_ (ih (q+1) (by omega) _)
    apply congrArg (Fₚ a' t n (q+1) (by omega))
    rw [slotD_map (d (n+1)) (D (n+1)) (ι₀ (n+1)).toLinearMap (modLastD_mk s f (n+1)),
      reduce_merge]

/-- A comparison with the prescribed ordered word values is the staircase
of the last-vertex columns. It suffices to compare the one-vertex column. -/
public theorem comparison [Algebra.Smooth S L] (a : column (d 0) (lastD_comm s f 0) ⟶ DR)
    (hr : ∀ k : ℕ, IsSMulRegular S (k.factorial : S))
    (h0 : a.f 0 ((1 : R 0) ⊗ₜ[S] u₀) = ιMulti L 0 (Fin.elim0 : Fin 0 → Ω[L⁄S]))
    (hm : ∀ q (x : Pol) (z : R 0 ⊗[S] Ω q),
      a.f q ((v₀) x • z) = (fun y : ↥(⋀[L]^q Ω[L⁄S]) => ev x • y) (a.f q z))
    (g : K ⟶ DR)
    (hg : ∀ n (b : Fin (n+1) → Pol), g.f n (w b) =
      ev (b 0) • ιMulti L n (fun i => diffL (ev (b i.succ))))
    (a' : C₁ 0 ⟶ (red).obj DR) (hq : QuasiIso a')
    (ha' : ∀ q (z : R 0 ⊗[S] Ω q),
      a'.f q ((ι₀ 0).toLinearMap.rTensor _ z) = Q q (a.f q z)) :
    QuasiIso ((red).map g) := by
  apply diagonal_quasi s f a' hq
  intro n x
  have h := commute s f a a' ha' n n 0 (Nat.zero_add n) (x ⊗ₜ[S] u₀)
  rw [LinearMap.rTensor_tmul] at h
  exact (congrArg (Q n) (integral_eq s f v a hr h0 hm g hg n x)).trans h.symm

end Masullo.ADIV.PrimeComparison.Poincare
