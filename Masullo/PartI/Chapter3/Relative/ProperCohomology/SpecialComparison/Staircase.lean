module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.SpecialComparison.Columns

/-! The connecting map obtained by differentiating and merging agrees
with ordered evaluation on the full factorial completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.SpecialComparison

open CategoryTheory Crystalline RelativeNerve RelativeTotal
open Affine.ClassicalCech (complete completeMap completeMap_comp completeMap_val)
open scoped Simplicial PiTensorProduct
variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "A₀" => MvPolynomial (Fin d) ℤ
local notation "Z₀" => botDPRing A₀
variable {E E' E'' : (smoothAlgebras R).FullSubcategory}
local notation "D(" E "," n ")" =>
  CompatibleTarget.object (Presentation.envelope (identity F E) n)
local notation "Z(" E "," a ")" => (Functor.obj (Functor.obj (diagonalAlgebras F) E) a : CommAlgCat R)

open KaehlerDifferential
local notation "Ω(" E "," n ")" =>
  ⋀[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)]^n
    (KaehlerDifferential R ((ObjectProperty.FullSubcategory.obj E : CommAlgCat R)))
local notation "V(" E "," n ")" => Z(E,⦋n⦌)

open AlgebraicTopology HomologicalComplex
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "X(" E ")" => Functor.obj (diagonalModules F) E
local notation "DR(" E ")" => deRhamComplex R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)

open scoped TensorProduct
variable (E : (smoothAlgebras R).FullSubcategory)
local notation "K" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) X(E)
local notation "C" => Functor.obj (diagonalAlgebras F) E

attribute [local instance] lastAlgebra lastTower
local notation "L(" n "," q ")" => V(E,n) ⊗[(ObjectProperty.FullSubcategory.obj E : CommAlgCat R)] Ω(E,q)
local notation "u₀" => exteriorPower.ιMulti (ObjectProperty.FullSubcategory.obj E : CommAlgCat R)
  0 (Fin.elim0 : Fin 0 → KaehlerDifferential R (ObjectProperty.FullSubcategory.obj E : CommAlgCat R))

open ADIV.PrimeComparison.Poincare
namespace LastDifferential
variable {F E} (v : LastDifferential F E)

private theorem separated_zero (x : V(E,0)) (h : readLevel D(E,0) 1 x = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := (vertex_zero_bijective F E).surjective x
  have he := forms_level F E 0 (vertex F E ⦋0⦌ 0 a) 0
    (h.trans (map_zero (readLevel D(E,0) 1)).symm)
  have ha : a = 0 := by
    rw [← forms_zero F E a, he, map_zero, map_zero]
  rw [ha, map_zero]

/-- The finite-precision assertion is proved for the entire connecting map.
This avoids assuming density for an arbitrary linear map on a completion. -/
theorem descend_level (t n q : ℕ) (e : q+n = t) :
    ∃ k, ∀ (x : V(E,n)) (w : Ω(E,q)), readLevel D(E,n) k x = 0 →
      v.descend t n q e (x ⊗ₜ[E.obj] w) = 0 := by
  induction n generalizing q with
  | zero =>
    refine ⟨1, fun x w h => ?_⟩
    rw [separated_zero x h, TensorProduct.zero_tmul, map_zero]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (q+1) (by omega)
    obtain ⟨m,hm⟩ := v.continuous n q k
    have h : columnLevel F E (n+1) (q+1) k ≤
        LinearMap.ker ((v.descend t n (q+1) (by omega)).comp (fold F E n (q+1))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,w,hy,rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, fold_tmul]
      apply hk
      have h' := merge_level F E n k
        (hy.trans (map_zero (readLevel D(E,n+1) k)).symm)
      erw [map_zero, map_zero] at h'
      exact h'
    refine ⟨m, fun x w hx => ?_⟩
    rw [descend_succ]
    exact LinearMap.mem_ker.mp (h (hm x w hx))

private def tailForms (E : Sm) (a : ℕ → E.obj) (n q : ℕ) : Ω(E,q) :=
  exteriorPower.ιMulti E.obj q (fun i => D R E.obj (a (n+1+i.val)))

private theorem tail_d (a : ℕ → E.obj) (n q : ℕ) :
    deRhamDifferential (A := R) q (a (n+1) • tailForms E a (n+1) q) =
      tailForms E a n (q+1) := by
  have h := deRhamDifferential_smul_ιMulti_D (A := R) q
    (fun i => a (n+1+i.val))
  simpa only [tailForms, Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_succ,
    Nat.succ_add] using h

private theorem word_step (a : ℕ → E.obj) (n q : ℕ) :
    fold F E n (q+1) (v.diff (n+1) q
      (word F E (n := n+1) (fun i => a i.val) ⊗ₜ[E.obj] tailForms E a (n+1) q)) =
        word F E (n := n) (fun i => a i.val) ⊗ₜ[E.obj] tailForms E a n (q+1) := by
  rw [word_last, TensorProduct.smul_tmul, v.relative, Fin.val_last, tail_d, fold_tmul, merge_old]
  rfl

private theorem word_eval (a : ℕ → E.obj) (t n q : ℕ) (e : q+n = t) :
    v.descend t n q e (word F E (n := n) (fun i => a i.val) ⊗ₜ[E.obj] tailForms E a n q) =
      a 0 • tailForms E a 0 t := by
  induction n generalizing q with
  | zero =>
    subst t
    erw [descend_zero]
    apply (start F E q).symm_apply_eq.mpr
    rw [start_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      word, Fin.prod_univ_one]
    rfl
  | succ n ih =>
    rw [descend_succ, word_step]
    exact ih _ _

theorem descend_word (n : ℕ) (a : Fin (n+1) → E.obj) :
    v.descend n n 0 (Nat.zero_add n) (unit F E n (word F E a)) = forms F E n (word F E a) := by
  let b (i : ℕ) := if h : i < n+1 then a ⟨i,h⟩ else 0
  have hb (i : Fin (n+1)) : b i.val = a i := dite_eq_left i.isLt
  have ht : tailForms E b n 0 = u₀ :=
    congrArg (exteriorPower.ιMulti E.obj 0) (Subsingleton.elim _ _)
  have h := v.word_eval b n n 0 (Nat.zero_add n)
  rw [ht, show (fun i : Fin (n+1) => b i.val) = a from funext hb,
    show b 0 = a 0 from hb 0] at h
  rw [forms_word]
  refine h.trans (congrArg (a 0 • ·) (congrArg (exteriorPower.ιMulti E.obj n) ?_))
  funext i
  refine congrArg (D R E.obj) ?_
  rw [Nat.add_comm (0+1)]
  exact hb i.succ

/-- The comparison produced by the contraction has no residual dependence
on the choice of distinguished-variable differential. -/
theorem descend_eq (n : ℕ) (x : V(E,n)) :
    v.descend n n 0 (Nat.zero_add n) (unit F E n x) = forms F E n x := by
  obtain ⟨k,hk⟩ := v.descend_level n n 0 (Nat.zero_add n)
  have h : (v.descend n n 0 (Nat.zero_add n)).comp (unit F E n) = forms F E n := by
    apply word_ext F E _ _ (max k (2^n))
    · intro a b e
      have he := readLevel_mono (le_max_left _ _) e
      apply sub_eq_zero.mp
      erw [← map_sub]
      exact hk (a-b) (u₀) (by erw [map_sub, he, sub_self])
    · intro a b e
      exact forms_level F E n a b (readLevel_mono (le_max_right _ _) e)
    · exact v.descend_word n
  exact DFunLike.congr_fun h x

end LastDifferential
end Masullo.ADII.Scholze.SpecialComparison
