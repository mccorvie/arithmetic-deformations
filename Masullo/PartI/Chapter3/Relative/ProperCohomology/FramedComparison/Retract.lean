module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Star
import Masullo.PartI.Chapter3.Relative.ProperCohomology.FramedComparison.Selection

/-! Complete I.3.5.5.1. Use a moving copy of each new variable to
retract the full starred block onto the relative variables. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.RelativeTotal.Framed

open CategoryTheory ToricPresentation
local notation "S" => Polynomial ℤ
variable {e k m : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation m R)

variable (W : ToricPresentation k R)
open MvPolynomial

private theorem congr_rename (f g : Fin m → Fin k)
    (hf : ∀ i, W.ε (X (f i)) = U.ε (X i)) (hg : ∀ i, W.ε (X (g i)) = U.ε (X i))
    (he : ∀ i, f i = g i) (x : U.coeff) :
    U.rename W f hf x = U.rename W g hg x := by
  cases funext he
  rfl

private theorem ev (n : ℕ) (y : Fin ((n+1)*k)) :
    (W.blocks n).ε (X y) = W.ε (X (finProdFinEquiv.symm y).2) := by
  simp only [blocks_eval, blockEval, aeval_X]

variable (a : Fin e ↪o Fin k) (b : Fin m → Fin k) (c : Fin k → Fin m)
open Classical in
private def pick (x : Fin k) : Fin ((0+1+1)*k) :=
  finProdFinEquiv ((if x ∈ Set.range a then Fin.last (0+1) else 0), x)

private def put (y : Fin ((0+1+1)*k)) : Fin k :=
  if (finProdFinEquiv.symm y).1 = Fin.last (0+1) then (finProdFinEquiv.symm y).2
  else b (c (finProdFinEquiv.symm y).2)

private theorem put_unique (hm : ∀ i j, b i ≠ a j) (j : Fin e) (y : Fin ((0+1+1)*k)) :
    put b c y = a j ↔ y = finProdFinEquiv (Fin.last (0+1), a j) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective y
  simp only [put, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split
  · simp_all only [true_and]
  · simp_all only [false_and]

private theorem pick_unique (j : Fin e) (y : Fin k) :
    pick a y = finProdFinEquiv (Fin.last (0+1), a j) ↔ y = a j := by
  simp only [pick, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  exact ⟨And.right,fun h => ⟨ite_eq_left ⟨j,h.symm⟩,h⟩⟩

private theorem pick_miss (t : Fin k) (ht : ∀ j, a j ≠ t) (y : Fin k) :
    pick a y ≠ finProdFinEquiv (Fin.last (0+1), t) := by
  intro he
  obtain ⟨h1,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
  rw [ite_eq_right (show y ∉ Set.range a from fun ⟨j,h⟩ => ht j h)] at h1
  contradiction

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. Exactness for a block
of fresh coordinates whose values already occur among the old ones. -/
theorem selected_star (hb : ∀ i, W.ε (X (b i)) = U.ε (X i))
    (hc : ∀ i, U.ε (X (c i)) = W.ε (X i)) (cb : ∀ i, c (b i) = i)
    (hm : ∀ i j, b i ≠ a j) (cover : ∀ x, x ∈ Set.range b ∨ x ∈ Set.range a) :
    FibreExact (X := U.coeff) (Y := W.coeff) (U.rename W b hb)
      (fun j x => W.partialOp (a j) x) (h • ·) (h • ·) := by
  let s (x : Fin m) := finProdFinEquiv ((0 : Fin 1), b x)
  let r (y : Fin ((0+1)*k)) := c (finProdFinEquiv.symm y).2
  have hs (x) : (W.blocks 0).ε (X (s x)) = U.ε (X x) := by
    rw [ev]; simp only [s, Equiv.symm_apply_apply, hb]
  have hr (y) : U.ε (X (r y)) = (W.blocks 0).ε (X y) := (hc _).trans (ev W _ _).symm
  have ht (x) : (W.blocks (0+1)).ε (X (pick a x)) = W.ε (X x) := by
    rw [ev]; simp only [pick, Equiv.symm_apply_apply]
  have hu (y) : W.ε (X (put b c y)) = (W.blocks (0+1)).ε (X y) := by
    rw [ev, put]; split
    · rfl
    · rw [hb, hc]
  let p := (W.blocks 0).rename U r hr
  let q := (W.blocks (0+1)).rename W (put b c) hu
  let i := U.rename (W.blocks 0) s hs
  let j := W.rename (W.blocks (0+1)) (pick a) ht
  have hip (x) : p (i x) = x := by
    refine (rename_comp U (W.blocks 0) U s r hs hr x).trans
      ((congr_rename U U _ id _ (fun _ => rfl) ?_ x).trans (rename_self U x))
    intro t
    simp only [Function.comp_apply, r, s, Equiv.symm_apply_apply, cb, id_eq]
  have hjq (x) : q (j x) = x := by
    refine (rename_comp W (W.blocks (0+1)) W _ _ ht hu x).trans
      ((congr_rename W W _ id _ (fun _ => rfl) ?_ x).trans (rename_self W x))
    intro t
    rcases cover t with ⟨l,rfl⟩|⟨l,rfl⟩
    · have hh : b l ∉ Set.range a := fun ⟨z,hz⟩ => hm l z hz.symm
      simp only [Function.comp_apply, pick, ite_eq_right hh, put, Equiv.symm_apply_apply,
        show (0 : Fin 2) ≠ Fin.last (0+1) by decide, ↓reduceIte, cb, id_eq]
    · exact (put_unique a b c hm l _).mpr ((pick_unique a l _).mpr rfl)
  let f := W.blockMap (a := 0) (b := 0+1) Fin.castSucc
  have hq (x) : q (f x) = U.rename W b hb (p x) := by
    refine (rename_comp (W.blocks 0) (W.blocks (0+1)) W _ _ (W.blockIndex_eval Fin.castSucc)
      hu x).trans ((congr_rename _ _ _ _ _ _ ?_ x).trans
        (rename_comp (W.blocks 0) U W _ _ hr hb x).symm)
    intro t
    simp only [Function.comp_apply, put, blockIndex, Equiv.symm_apply_apply,
      Fin.castSucc_ne_last, ↓reduceIte, r]
  have hj (x) : j (U.rename W b hb x) = f (i x) := by
    refine (rename_comp U W (W.blocks (0+1)) _ _ hb ht x).trans
      ((congr_rename _ _ _ _ _ _ ?_ x).trans (rename_comp U (W.blocks 0) (W.blocks (0+1))
        _ _ hs (W.blockIndex_eval Fin.castSucc) x).symm)
    intro t
    have hh : b t ∉ Set.range a := fun ⟨z,hz⟩ => hm t z hz.symm
    simp only [Function.comp_apply, pick, ite_eq_right hh, s, blockIndex, Equiv.symm_apply_apply]
    rfl
  exact fibreExact_select a (f' := f) (u' := (h • ·))
    (fun k => (W.starPartial 0 k).toAddMonoidHom)
    (DistribSMul.toAddMonoidHom (W.blocks (0+1)).coeff h)
    p.toLinearMap.toAddMonoidHom q.toLinearMap.toAddMonoidHom
    i.toLinearMap.toAddMonoidHom j.toLinearMap.toAddMonoidHom hip hjq
    (map_smul p h) (map_smul q h) (map_smul j h) hq hj
    (fun k x => (rename_one _ _ _ hu _ _ (put_unique a b c hm k) x).symm)
    (fun k x => (rename_one _ _ _ ht _ _ (pick_unique a k) x).symm)
    (fun k hk => rename_partial_zero _ _ _ _ (pick_miss a k hk) ht)
    (full_star W 0)

end Masullo.ADII.Scholze.RelativeTotal.Framed
