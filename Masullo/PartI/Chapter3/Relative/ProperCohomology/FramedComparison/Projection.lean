module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Normalize
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Finite

/-! Complete I.3.5.5.1. Adapt the projection of ADII §6.1 to allow
different base rings and additive operators. This permits the choice of
primitives before imposing the codegeneracy equations. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory SimplexCategory
open scoped Simplicial
variable {S T : Type} [CommRing S] [CommRing T]
section
variable (A : CosimplicialObject (ModuleCat.{0} S))

private theorem comp_eval {i j k : SimplexCategory} (f : i ⟶ j) (g : j ⟶ k) (v : A.obj i) :
    A.map g (A.map f v) = A.map (f ≫ g) v := by rw [A.map_comp]; rfl

private def killDeg {a : ℕ} (i : Fin (a+1)) :
    A.obj ⦋a+1⦌ →ₗ[S] A.obj ⦋a+1⦌ :=
  LinearMap.id - (A.map (σ i ≫ δ i.succ)).hom

private lemma killDeg_apply {a : ℕ} (i : Fin (a+1)) (x : A.obj ⦋a+1⦌) :
    killDeg A i x = x - A.map (δ i.succ) (A.map (σ i) x) := by
  rw [comp_eval]; rfl

private theorem killDeg_self {a : ℕ} (i : Fin (a+1)) (x : A.obj ⦋a+1⦌) :
    A.map (σ i) (killDeg A i x) = 0 := by
  rw [killDeg_apply, map_sub, comp_eval, δ_comp_σ_succ, A.map_id]; exact sub_self _

private theorem killDeg_before {a : ℕ} (i j : Fin (a+1)) (hji : j < i)
    (x : A.obj ⦋a+1⦌) (hx : A.map (σ j) x = 0) : A.map (σ j) (killDeg A i x) = 0 := by
  cases a with
  | zero => omega
  | succ n =>
    let j' : Fin (n+1) := j.castLT (by have := i.isLt; omega)
    let i' : Fin (n+1) := i.pred (Fin.ne_zero_of_lt hji)
    have hj : j'.castSucc = j := rfl
    have hi : i'.succ = i := Fin.succ_pred _ _
    have hle : j' ≤ i' := by
      change j.val ≤ i'.val
      have hv := congrArg Fin.val hi
      simp only [Fin.val_succ] at hv
      omega
    have he : σ i ≫ δ i.succ ≫ σ j = σ j ≫ σ i' ≫ δ i := by
      rw [← hj, δ_comp_σ_of_gt (show j'.castSucc < i from hj ▸ hji), ← Category.assoc, ← Category.assoc,
        ← hi, ← σ_comp_σ hle]
    rw [killDeg_apply, map_sub, hx, comp_eval, comp_eval, he,
      ← comp_eval, hx, map_zero, sub_self]

private def partialProj (a : ℕ) : ℕ → A.obj ⦋a+1⦌ →ₗ[S] A.obj ⦋a+1⦌
  | 0 => LinearMap.id
  | k+1 => if hk : k < a+1 then (killDeg A ⟨k, hk⟩).comp (partialProj a k) else partialProj a k

private theorem partialProj_mem (a k : ℕ) (x : A.obj ⦋a+1⦌) :
    ∀ i : Fin (a+1), i.val < k → A.map (σ i) (partialProj A a k x) = 0 := by
  induction k with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    intro i hi
    unfold partialProj
    split_ifs with hk
    · change A.map (σ i) (killDeg A ⟨k, hk⟩ (partialProj A a k x)) = 0
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact killDeg_before A _ i h _ (ih i h)
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h
        exact killDeg_self A _ _
    · exact ih i (lt_of_lt_of_le i.isLt (Nat.le_of_not_gt hk))

private theorem partialProj_fixed (a k : ℕ) (x : term A (a+1)) :
    partialProj A a k x.val = x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold partialProj
    split_ifs with hk
    · erw [LinearMap.comp_apply, ih, killDeg_apply, (mem_term A a x.val).mp x.property,
        map_zero, sub_zero]
    · exact ih

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Successive removal of the
codegenerate terms, fixing all elements of the joint kernel. -/
def normProj : (a : ℕ) → A.obj ⦋a⦌ →ₗ[S] term A a
  | 0 => LinearMap.id.codRestrict _ (fun _ => Submodule.mem_top)
  | a+1 => (partialProj A a (a+1)).codRestrict _ (fun x => (mem_term A a _).mpr
      (fun i => partialProj_mem A a (a+1) x i i.isLt))

theorem normProj_fixed (a : ℕ) (x : term A a) : normProj A a x.val = x := by
  apply Subtype.ext
  cases a with
  | zero => rfl
  | succ a => exact partialProj_fixed A a _ x

theorem normProj_natural (B : CosimplicialObject (ModuleCat.{0} T)) (a : ℕ)
    (g : A.obj ⦋a⦌ →+ B.obj ⦋a⦌)
    (hg : ∀ (φ : ⦋a⦌ ⟶ ⦋a⦌) x, g (A.map φ x) = B.map φ (g x)) (x : A.obj ⦋a⦌) :
    (normProj B a (g x)).val = g (normProj A a x).val := by
  cases a with
  | zero => rfl
  | succ a =>
    suffices H : ∀ k, partialProj B a k (g x) = g (partialProj A a k x) by exact H _
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold partialProj
      split_ifs with hk
      · change partialProj B a k (g x) - B.map (σ (⟨k,hk⟩ : Fin (a+1)) ≫ δ (Fin.succ (⟨k,hk⟩ : Fin (a+1))))
          (partialProj B a k (g x)) =
          g (partialProj A a k x - A.map (σ ⟨k,hk⟩ ≫ δ (Fin.succ (⟨k,hk⟩ : Fin (a+1)))) (partialProj A a k x))
        rw [ih, map_sub, hg]
      · exact ih
end

/-- The joint codegeneracy kernel is itself complete. -/
theorem term_complete (A : CosimplicialObject (ModuleCat.{0} S)) (n : ℕ)
    (I : Ideal S) (hc : IsAdicComplete I (A.obj ⦋n⦌)) : IsAdicComplete I (term A n) where
  toIsHausdorff := inferInstance
  toIsPrecomplete := IsPrecomplete.of_surjective I (normProj A n)
    (fun x => ⟨x.val, normProj_fixed A n x⟩)

/-- Transferring completeness between two actions only requires
agreement of the principal parameter on all elements. -/
theorem complete_transfer {M : Type} [AddCommGroup M] [Module S M] [Module T M] (s : S) (t : T)
    (h : ∀ x : M, s • x = t • x) (hc : IsAdicComplete (Ideal.span {s}) M) :
    IsAdicComplete (Ideal.span {t}) M := by
  have he (n : ℕ) (x : M) : s^n • x = t^n • x := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, h, ih]
  have hq (n : ℕ) (x y : M) :
      x ≡ y [SMOD ((Ideal.span {s})^n • ⊤ : Submodule S M)] ↔
      x ≡ y [SMOD ((Ideal.span {t})^n • ⊤ : Submodule T M)] := by
    simp only [SModEq.sub_mem, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    constructor
    · rintro ⟨z, -, hz⟩
      exact ⟨z, Submodule.mem_top, (he n z).symm.trans hz⟩
    · rintro ⟨z, -, hz⟩
      exact ⟨z, Submodule.mem_top, (he n z).trans hz⟩
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · exact isHausdorff_iff.mpr fun x hx => hc.toIsHausdorff.haus x (fun n => (hq n x _).mpr (hx n))
  · apply isPrecomplete_iff.mpr
    intro f hf
    obtain ⟨x,hx⟩ := hc.toIsPrecomplete.prec (f := f) fun {m n} hmn =>
      (hq m _ _).mpr (hf hmn)
    exact ⟨x,fun n => (hq n _ _).mp (hx n)⟩

end Masullo.ADII.Scholze.RelativeTotal.Framed
