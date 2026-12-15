module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Rings
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Restrict
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Tower

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6. Restriction to diagonal precision. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open AlgebraicGeometry CategoryTheory Opposite ModuleCat ChartDescent
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
universe u
variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Prec" => PrecisionIndex B.toBase
local notation "R" => unopUnop _ ⋙ completed B
local notation "W" => unopUnop _ ⋙ coeff B

section Precision
local notation "Seq" => (DiagonalChart B.toBase × SimplexCategory) × ℕᵒᵈ

/-- Forget the two precision indices. -/
@[expose] def base : Prec ⥤ J := CategoryTheory.Prod.fst _ _

/-- Natural quotient to finite coefficient rings. -/
@[expose] def quotient : (base B).op.op ⋙ (R) ⟶ W where
  app i := CommRingCat.ofHom (proj B i.unop.unop)
  naturality _ _ t := CommRingCat.hom_ext (RingHom.ext fun x =>
    (proj_natural B t.unop.unop x).symm)

/-- The cofinal diagonal of positive precision pairs. -/
@[expose] def diagonalIndex : Seq ⥤ Prec where
  obj i := (i.1, OrderDual.toDual ((OrderDual.ofDual i.2).succPNat, (OrderDual.ofDual i.2).succPNat))
  map t := (t.1, homOfLE (show _ ≤ _ from
    ⟨Nat.succPNat_mono (leOfHom t.2), Nat.succPNat_mono (leOfHom t.2)⟩))

/-- Restriction to the diagonal retains all finite cartesian systems.
The maximum of the two precisions gives the terminal factorization. -/
theorem diag_equiv : (res (diagonalIndex B).op (W)).IsEquivalence := by
  apply res_factor
  intro Y
  let y := Y.unop.unop
  let k := max y.2.1.natPred y.2.2.natPred
  let i : Seq := (y.1, OrderDual.toDual k)
  have h₁ : y.2.1 ≤ k.succPNat := (PNat.succPNat_natPred y.2.1) ▸ Nat.succPNat_mono (le_max_left _ _)
  have h₂ : y.2.2 ≤ k.succPNat := (PNat.succPNat_natPred y.2.2) ▸ Nat.succPNat_mono (le_max_right _ _)
  let f : (diagonalIndex B).obj i ⟶ y := (𝟙 _, homOfLE ⟨h₁,h₂⟩)
  refine ⟨op (op i), f.op.op, fun j g => ?_⟩
  have h : k ≤ OrderDual.ofDual j.unop.unop.2 := by
    have a : y.2.1.val ≤ (OrderDual.ofDual j.unop.unop.2)+1 := (leOfHom g.unop.unop.2).1
    have b : y.2.2.val ≤ (OrderDual.ofDual j.unop.unop.2)+1 := (leOfHom g.unop.unop.2).2
    exact max_le (Nat.sub_le_iff_le_add.mpr a) (Nat.sub_le_iff_le_add.mpr b)
  let l : j.unop.unop ⟶ i := (g.unop.unop.1, homOfLE h)
  refine ⟨l.op.op, ?_, fun u hu => ?_⟩
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.comp_id _) (Subsingleton.elim _ _)
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext ((Category.comp_id u.unop.unop.1).symm.trans
      (congrArg (fun t => t.unop.unop.1) hu)) (Subsingleton.elim _ _)

open Tower
local notation "D" => Functor.op (Functor.op (diagonalIndex B)) ⋙ (W)
local notation "P" => Functor.whiskerLeft (Functor.op (Functor.op (diagonalIndex B))) (quotient B)

/-- Evaluation at one diagonal stage of the completed envelope. -/
@[expose] def diagonalEval (a : J) (n : ℕ) : (R).obj (op (op a)) →+* (D).obj (idx a n) :=
  let F := a.1.precisionSystem a.2.len B.normalization
  (Pi.evalRingHom (fun k => a.1.envelope a.2.len B.normalization ⧸ F.level k) n).comp F.limit.subtype

/-- On the diagonal the projection is the corresponding coordinate. -/
theorem diag_proj (a : J) : π («R» := R) («W» := D) (P) a = diagonalEval B a := by
  funext n
  exact RingHom.ext (a.1.precisionProjection_diag B.normalization a.2.len n)

/-- A vertical arrow on the diagonal is the transition of the defining tower. -/
theorem diag_step (a : J) (n : ℕ) :
    ((D).map (vert a n)).hom = (a.1.precisionSystem a.2.len B.normalization).step n := by
  let F := a.1.precisionSystem a.2.len B.normalization
  apply RingHom.ext
  intro x
  obtain ⟨y,rfl⟩ := a.1.precisionProjection_onto B.normalization a.2.len
    (n+1).succPNat (n+1).succPNat x
  have h := proj_natural B ((diagonalIndex B).map (vert a n).unop.unop) y
  have hv := congrArg (proj B ((diagonalIndex B).obj (a, OrderDual.toDual n)))
    (ConcreteCategory.congr_hom ((completed B).map_id a) y)
  refine h.trans (hv.trans ?_)
  exact (a.1.precisionProjection_diag B.normalization a.2.len n y).trans
    ((F.compat y (Nat.le_succ n)).symm.trans (congrArg (F.step n)
      (a.1.precisionProjection_diag B.normalization a.2.len (n+1) y).symm))

end Precision
end Masullo.ADIV.AdicComparison
