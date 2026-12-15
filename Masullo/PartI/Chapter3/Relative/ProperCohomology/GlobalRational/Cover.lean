module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalRational.Opens

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 27, and Complete, Theorem I.3.5.5.1,
p. 108. Construct the same finite diagram for every coefficient system
by repeatedly separating the first open from the union of the rest. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity.GlobalRational

open CategoryTheory Limits Opposite HomologicalComplex CochainComplex

variable {I : Type} [SmallCategory I] {L : Type} [Order.Frame L]

private theorem op_ext {U V : I ⥤ Lᵒᵖ} (h : ∀ i, (U.obj i).unop = (V.obj i).unop) :
    U = V :=
  CategoryTheory.Functor.ext (fun i => congrArg op (h i)) (fun _ _ _ => Subsingleton.elim _ _)

private def joined {n : ℕ} (U : Fin n → I ⥤ Lᵒᵖ) : I ⥤ Lᵒᵖ where
  obj i := op (⨆ k, ((U k).obj i).unop)
  map f := (homOfLE (iSup_mono fun k => ((U k).map f).unop.le)).op

private theorem split_first {n : ℕ} (U : Fin (n+1) → I ⥤ Lᵒᵖ) :
    joined U = unions (U 0) (joined fun k : Fin n => U k.succ) := by
  apply op_ext
  intro i
  let a := fun k => ((U k).obj i).unop
  change (⨆ k, a k) = a 0 ⊔ ⨆ k : Fin n, a k.succ
  refine le_antisymm (iSup_le ?_)
    (sup_le (le_iSup a 0) (iSup_le fun k => le_iSup a k.succ))
  intro k
  cases k using Fin.cases with
  | zero => exact le_sup_left
  | succ j => exact (le_iSup (fun k : Fin n => a k.succ) j).trans le_sup_right

private theorem pairs_joined {n : ℕ} (U : I ⥤ Lᵒᵖ) (V : Fin (n+1) → I ⥤ Lᵒᵖ) :
    pairs U (joined V) = joined (fun k => pairs U (V k)) := by
  apply op_ext
  rintro ⟨i, j⟩
  rcases j with ⟨⟩ | ⟨⟨⟩⟩
  · exact inf_iSup_eq (U.obj i).unop (fun k => ((V k).obj i).unop)
  · exact (iSup_const (ι := Fin (n+1))).symm
  · rfl

private theorem on_pairs (B : L → Prop)
    (hb : ∀ u v, B u → B v → B (u ⊓ v))
    {U V : I ⥤ Lᵒᵖ} (hu : ∀ i, B (U.obj i).unop) (hv : ∀ i, B (V.obj i).unop) :
    ∀ i, B ((pairs U V).obj i).unop := by
  rintro ⟨i, j⟩
  rcases j with ⟨⟩ | ⟨⟨⟩⟩
  · exact hb _ _ (hu i) (hv i)
  · exact hu i
  · exact hv i

/-- The integral section comparison realized by a diagram of opens. -/
@[expose] def Computes (W : I ⥤ Lᵒᵖ) (n : ℕ) (F : cube n I ⥤ Lᵒᵖ) : Prop :=
  ∀ (A : Type) [CommRing A] (P : Lᵒᵖ ⥤ CochainComplex (ModuleCat.{0} A) ℤ),
    ExactOnPairs P → ∃ u : W ⋙ P ⟶ (total _ n I).obj (F ⋙ P), ∀ i, QuasiIso (u.app i)

private theorem computes_step (U V : I ⥤ Lᵒᵖ) (n : ℕ)
    {F : cube n (I × WalkingCospan) ⥤ Lᵒᵖ}
    (h : Computes (pairs U V) n F) : Computes (unions U V) (n+1) F := by
  intro A _ P hP
  obtain ⟨a, ha⟩ := quasi_unions P hP U V
  obtain ⟨b, hb⟩ := h A P hP
  refine ⟨a ≫ (step I _).map b, fun i => ?_⟩
  change QuasiIso (a.app i ≫ ((step I _).map b).app i)
  have := ha i
  have := step_quasi b hb i
  infer_instance

private theorem joined_total (B : L → Prop)
    (hb : ∀ u v, B u → B v → B (u ⊓ v))
    (n : ℕ) (U : Fin (n+1) → I ⥤ Lᵒᵖ) (hu : ∀ k i, B ((U k).obj i).unop) :
    ∃ F : cube n I ⥤ Lᵒᵖ, (∀ i, B (F.obj i).unop) ∧ Computes (joined U) n F := by
  induction n generalizing I with
  | zero =>
    have e : joined U = U 0 := op_ext fun i =>
      iSup_unique (fun k : Fin 1 => ((U k).obj i).unop)
    rw [e]
    refine ⟨U 0, hu 0, ?_⟩
    intro A _ P _
    exact ⟨𝟙 _, fun i => inferInstanceAs (QuasiIso (𝟙 (P.obj ((U 0).obj i))))⟩
  | succ n ih =>
    let V := fun k : Fin (n+1) => U k.succ
    obtain ⟨F, hF, h⟩ := ih (fun k => pairs (U 0) (V k))
      (fun k => on_pairs B hb (hu 0) (hu k.succ))
    rw [← pairs_joined] at h
    rw [split_first]
    exact ⟨F, hF, computes_step (U 0) (joined V) n h⟩

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. For a finite nonempty cover by
members of an intersection-stable basis, a single finite diagram of basis
opens computes integral sections of every complex exact on open pairs.
This also works for covers of a diagram of opens. -/
theorem finite_cover (B : L → Prop) (hb : ∀ u v, B u → B v → B (u ⊓ v))
    (W : I ⥤ Lᵒᵖ) (n : ℕ) (U : Fin (n+1) → I ⥤ Lᵒᵖ)
    (hu : ∀ k i, B ((U k).obj i).unop)
    (hw : ∀ i, (⨆ k, ((U k).obj i).unop) = (W.obj i).unop) :
    ∃ F : cube n I ⥤ Lᵒᵖ, (∀ i, B (F.obj i).unop) ∧ Computes W n F := by
  rw [← show joined U = W from op_ext hw]
  exact joined_total B hb n U hu

end Masullo.ADII.Scholze.Projectivity.GlobalRational
