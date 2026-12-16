module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TiltCechShift
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-! Complete II.3.8.4.1. Acyclicity for sections from a basis of
positive Čech exactness. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
universe u

open CategoryTheory Limits Opposite
variable {C : Type (u+1)} [Category.{u} C] {J : GrothendieckTopology Cᵒᵖ}
    [HasSheafify J AddCommGrpCat.{u+1}]

local notation "F(" A ")" => opOp C ⋙ A

open Stacks.Cohomology.RightDerivedDelta
variable [EnoughInjectives (Sheaf J AddCommGrpCat.{u+1})]

private theorem epi_zero {D E : Type*} [Category* D] [Category* E]
    [Abelian D] [Abelian E] [EnoughInjectives D]
    (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T] {X Y : D}
    (g : X ⟶ Y) (h : Epi (T.map g)) : Epi ((T.rightDerived 0).map g) := by
  have eq : (T.rightDerived 0).map g =
      (T.rightDerivedZeroIsoSelf.hom.app X ≫ T.map g) ≫ T.rightDerivedZeroIsoSelf.inv.app Y := by
    rw [← T.rightDerivedZeroIsoSelf.hom.naturality g, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  rw [eq]
  infer_instance

/-- The basis condition effaces cohomology of sections in every
positive degree. At the first step use surjectivity on sections,
then shift the degree while retaining the basis condition. -/
public theorem CechBasis.acyclic {A : Sheaf J AddCommGrpCat.{u+1}}
    (ha : CechBasis J (F(A.obj))) (Z : C) (n : ℕ) (hn : 0 < n) :
    IsZero ((((sheafSections J AddCommGrpCat.{u+1}).obj (op (op Z))).rightDerived n).obj A) := by
  let T := (sheafSections J AddCommGrpCat.{u+1}).obj (op (op Z))
  have : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf J AddCommGrpCat.{u+1} ⋙ (evaluation _ _).obj (op (op Z))))
  induction n generalizing A with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A)) (cokernel.condition _)
    have hs : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have : Injective S.X₂ := Injective.injective_under A
    obtain ⟨hg, hb⟩ := ha.shift hs
    have hI := T.isZero_rightDerived_obj_injective_succ n S.X₂
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact isZero_rightDerived_succ_X₁_of_epi hs T 0 (epi_zero T S.g (hg Z)) hI
    · exact isZero_rightDerived_succ_X₁ hs T n (ih hb h) hI

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.TiltCochain
