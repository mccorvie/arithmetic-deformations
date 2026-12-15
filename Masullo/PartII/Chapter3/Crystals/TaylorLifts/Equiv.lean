module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Diagonal
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals

/-! Complete, Part II, Chapter 3.

ADIV v1, Lemma 4.1.3. Effectivity at finite precision. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open AlgebraicGeometry CategoryTheory Opposite ModuleCat ChartDescent
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
universe u
variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "R" => unopUnop _ ⋙ completed B
local notation "W" => unopUnop _ ⋙ coeff B

section Precision
open Tower
local notation "D" => Functor.op (Functor.op (diagonalIndex B)) ⋙ (W)
local notation "P" => Functor.whiskerLeft (Functor.op (Functor.op (diagonalIndex B))) (quotient B)

private theorem diag_limit (a : J) :
    ScalarLimit (A := (R).obj (op (op a))) (B := fun n => (D).obj (idx a n))
      (π («R» := R) («W» := D) (P) a) := by
  rw [diag_proj]
  let F := a.1.precisionSystem a.2.len B.normalization
  constructor
  · intro n y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := F.level n) y
    exact ⟨F.of z, rfl⟩
  · intro y hy
    let z : ∀ n, a.1.envelope a.2.len B.normalization ⧸ F.level n := fun n => (y n).val n
    have hz : z ∈ F.limit := TauCeti.mem_ringTowerLimit.mpr (fun n =>
      (F.compat (y (n+1)) (Nat.le_succ n)).trans (hy n))
    exact ⟨⟨z,hz⟩, fun _ => rfl, fun x hx => Subtype.ext (funext hx)⟩

private def HasLifts {A : CommRingCat.{u}} {T : ℕ → CommRingCat.{u}}
    (q : ∀ n, A →+* T n) (s : ∀ n, T (n+1) →+* T n) : Prop :=
  ∀ (M : ∀ n, ModuleCat.{u} (T n)) (t : ∀ n, M (n+1) ⟶ (restrictScalars (s n)).obj (M n)),
    (∀ n, Module.Finite (T n) (M n) ∧ Module.Projective (T n) (M n)) →
    (∀ n, IsIso (((extendRestrictScalarsAdj (s n)).homEquiv _ _).symm (t n))) →
      Nonempty (Lift (A := A) (B := T) q M (fun n => t n))

private theorem diagonal_values (C : DiagonalChart B.toBase) (a : ℕ)
    (hc : B.prism.IsICrystalline) :
    let S := C.precisionSystem a B.normalization
    let T := fun n => CommRingCat.of (C.envelope a B.normalization ⧸ S.level n)
    let q := fun n => (Pi.evalRingHom (fun j => T j) n).comp S.limit.subtype
    HasLifts (A := CommRingCat.of S.limit) (T := T) q S.step := by
  intro S T q M t hf ht
  obtain ⟨L,hL,hp,e,he,_⟩ := C.finiteProjective_effective B.normalization a hc M t hf ht
  exact ⟨⟨L, ⟨hL,hp⟩, e, he⟩⟩

private theorem diag_lifts (hc : B.prism.IsICrystalline) (a : J) :
    HasLifts (A := (R).obj (op (op a))) (T := fun n => (D).obj (idx a n))
      (π («R» := R) («W» := D) (P) a) (fun n => ((D).map (vert a n)).hom) := by
  have h : (fun n => ((D).map (vert a n)).hom) =
      (a.1.precisionSystem a.2.len B.normalization).step := funext (diag_step B a)
  rw [diag_proj, h]
  exact diagonal_values B a.1 a.2.len hc

private theorem diag_effective (hc : B.prism.IsICrystalline)
    (F : ObjectProperty.FullSubcategory (FiniteCartesian D)) (a : J) :
    Nonempty (Values («R» := R) («W» := D) (P) F a) := by
  apply diag_lifts B hc a (fun n => F.obj.obj (idx a n))
    (fun n => F.obj.map (vert a n)) (fun n => F.property.1 (idx a n))
  intro n
  have h := F.property.2 (vert a n)
  rw [chartPullback_eq] at h
  exact h

/-- Paper: Complete Lemma II.3.4.1.2, p. 182. Reduction of completed cartesian systems
to the independent finite precisions is an equivalence. -/
theorem quotient_equiv (hc : B.prism.IsICrystalline) :
    (changeSystem (base B).op.op (quotient B)).IsEquivalence := by
  apply (change_equiv_iff (diagonalIndex B).op (W) _ _ (diag_equiv B)).mpr
  exact effective («R» := R) («W» := D) (P) (diag_limit B) (diag_effective B hc)
end Precision
end Masullo.ADIV.AdicComparison
