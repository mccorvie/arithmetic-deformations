module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Equations
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Substitutions

/-! Complete I.3.5.3.1, p. 102. Use a finite regular presentation
at every extension of its finite generating set and in every degree
of the actual Čech–Alexander nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open RingTheory.Sequence MvPolynomial CategoryTheory _root_.Masullo.ADII.Affine
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" e "]" => MvPolynomial (Fin e) S

variable {R : Type} [CommRing R] [Algebra S R] {e k : ℕ}
    {U : ToricPresentation e R} {V : ToricPresentation k R}

private theorem split_labels (i : Fin e → Fin k) (hi : Function.Injective i) :
    ∃ (n : ℕ) (s : Fin n ⊕ Fin e ≃ Fin k), ∀ x, s (.inr x) = i x := by
  classical
  let T := (Set.range i)ᶜ
  let u := (Equiv.sumCongr (Fintype.equivFin T).symm (Equiv.ofInjective i hi)).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range i)))
  exact ⟨_, u, fun _ => rfl⟩

private theorem enlarge_of_split (q : Equations U) {n : ℕ} (s : Fin n ⊕ Fin e ≃ Fin k)
    (hs : ∀ j, V.ε (X (s (.inr j))) = U.ε (X j)) : Nonempty (Equations V) := by
  let w := (sumAlgEquiv S (Fin n) (Fin e)).symm.trans (renameEquiv S s)
  have hx (j : Fin n) : w (X j) = X (s (.inl j)) := by
    rw [AlgEquiv.trans_apply, ← sumAlgEquiv_X_inl S (Fin n) (Fin e) j,
      AlgEquiv.symm_apply_apply, renameEquiv_apply, rename_X]
  have hy (j : Fin e) : w (C (X j)) = X (s (.inr j)) := by
    rw [AlgEquiv.trans_apply, ← sumAlgEquiv_X_inr S (Fin n) (Fin e) j,
      AlgEquiv.symm_apply_apply, renameEquiv_apply, rename_X]
  have hc : (V.ε.comp w.toAlgHom).comp (IsScalarTower.toAlgHom S P[e]
      (MvPolynomial (Fin n) P[e])) = U.ε := by
    apply MvPolynomial.algHom_ext
    intro j
    change V.ε (w (C (X j))) = U.ε (X j)
    rw [hy, hs]
  choose b hb using fun j : Fin n => U.onto (V.ε (X (s (.inl j))))
  refine ⟨q.ofGraph w b ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, eval_C]
    exact DFunLike.congr_fun hc a
  · intro j
    change V.ε (w (X j)) = U.ε (eval b (X j))
    rw [hx, eval_X, hb]

/-- Extend a regular presentation by any finite family of labels.
Surjectivity supplies their polynomial expressions in the old labels. -/
theorem Equations.enlarge (q : Equations U) (i : Fin e → Fin k) (hi : Function.Injective i)
    (he : ∀ j, V.ε (X (i j)) = U.ε (X j)) : Nonempty (Equations V) := by
  obtain ⟨_, s, hs⟩ := split_labels i hi
  exact enlarge_of_split q s (fun j => by rw [hs]; exact he j)

/-- A finite relatively regular list in one presentation provides one
in every Čech–Alexander degree, including degree zero. -/
theorem Equations.blocks (q : Equations U) (a : ℕ) :
    Nonempty (Equations (U.blocks a)) := by
  let i : Fin e → Fin ((a + 1) * e) := fun x => finProdFinEquiv (0, x)
  apply q.enlarge i
  · exact fun x y h => congrArg Prod.snd (finProdFinEquiv.injective h)
  intro j
  rw [ToricPresentation.blocks_eval, ToricPresentation.blockEval, aeval_X]
  simp only [i, Equiv.symm_apply_apply]

/-- Over the directed system of generating sets, regular stages persist
under all inclusions. -/
theorem stage_equations {A : smoothRings.FullSubcategory} {V W : generatingSets A.obj}
    (q : Equations (stage A V)) (h : V ≤ W) : Nonempty (Equations (stage A W)) := by
  let i := labelMap (𝟙 A) V W (fun _ hx => h hx)
  have he (j : Fin V.val.card) :
      (W.val.equivFin.symm (i j)).val = (V.val.equivFin.symm j).val :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply
      ⟨_, h (V.val.equivFin.symm j).property⟩)
  refine q.enlarge i ?_ ?_
  · intro x y hxy
    apply V.val.equivFin.symm.injective
    apply Subtype.ext
    rw [← he, ← he, hxy]
  · intro j
    rw [stage_eval, stage_eval, he]

end Masullo.ADII.Scholze.ToricNerve
