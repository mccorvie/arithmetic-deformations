module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Rings
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Restrict

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6. The power reductions of a completed system. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open AlgebraicGeometry CategoryTheory Opposite ModuleCat ChartDescent
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
universe u
variable (B : CrystalSpace.{u})
local notation "J" => DiagonalChart B.toBase × SimplexCategory
local notation "Joint" => (DiagonalChart B.toBase × SimplexCategory) × (WithTop ℕ+)ᵒᵈ
local notation "Powers" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "R" => unopUnop _ ⋙ completed B
local notation "S" => AdicDiagram.system B.toBase B.normalization

private def finite : ObjectProperty (Joint)ᵒᵖ := fun i => OrderDual.ofDual i.unop.2 ≠ ⊤

private def identify : (Powers)ᵒᵖ ⥤ (finite B).FullSubcategory :=
  ObjectProperty.lift _ (positive B).op (fun _ => WithTop.coe_ne_top)

private theorem identify_equiv : (identify B).IsEquivalence := by
  have : (identify B).Full := by
    constructor
    intro i j t
    have h : (↑(OrderDual.ofDual i.unop.2) : WithTop ℕ+) ≤ ↑(OrderDual.ofDual j.unop.2) :=
      leOfHom t.hom.unop.2
    have k : OrderDual.ofDual i.unop.2 ≤ OrderDual.ofDual j.unop.2 := WithTop.coe_le_coe.mp h
    let f : j.unop ⟶ i.unop := (t.hom.unop.1, homOfLE k)
    exact ⟨f.op, ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
      (Prod.ext rfl (Subsingleton.elim _ _)))⟩
  have : (identify B).Faithful := by
    constructor
    intro i j f g h
    apply Quiver.Hom.unop_inj
    exact Prod.ext (congrArg (fun t => t.hom.unop.1) h) (Subsingleton.elim _ _)
  have : (identify B).EssSurj := by
    constructor
    intro i
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (show OrderDual.ofDual i.obj.unop.2 ≠ ⊤ from i.property)
    let a : Powers := (i.obj.unop.1, OrderDual.toDual k)
    have he : (positive B).obj a = i.obj.unop :=
      Prod.ext rfl (congrArg OrderDual.toDual hk)
    exact ⟨op a, ⟨ObjectProperty.isoMk _ (eqToIso (congrArg op he))⟩⟩
  exact {}

/-- Reindex the finite part of the joint diagram by positive integers. -/
theorem positive_equiv : (res (positive B).op (S)).IsEquivalence := by
  have := identify_equiv B
  have h := res_equiv (finite B).ι (S)
    (AdicDiagram.restriction B.toBase B.normalization _ (.inl rfl))
  have k := res_of_equivalence (identify B) ((finite B).ι.op ⋙ (S))
  exact inferInstanceAs (res (finite B).ι (S) ⋙
    res (identify B) ((finite B).ι.op ⋙ (S))).IsEquivalence

private def top : J ⥤ Joint where
  obj a := (a, OrderDual.toDual ⊤)
  map t := (t, 𝟙 _)

private theorem top_equiv : (res (top B).op (S)).IsEquivalence := by
  apply res_factor
  intro Y
  let y := Y.unop.unop
  let f : (top B).obj y.1 ⟶ y :=
    (𝟙 _, homOfLE (show OrderDual.ofDual y.2 ≤ ⊤ from le_top))
  refine ⟨op (op y.1), f.op.op, fun j g => ⟨g.unop.unop.1.op.op, ?_, fun t ht => ?_⟩⟩
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Category.comp_id _) (Subsingleton.elim _ _)
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact (Category.comp_id t.unop.unop).symm.trans (congrArg (fun z => z.unop.unop.1) ht)

private def forgetPower : Joint ⥤ J := CategoryTheory.Prod.fst _ _

private def joint : (forgetPower B).op.op ⋙ (R) ⟶ S where
  app i := CommRingCat.ofHom (AdicDiagram.projection B.toBase B.normalization i.unop.unop)
  naturality _ _ t := CommRingCat.hom_ext
    (AdicDiagram.projection_natural B.toBase B.normalization t.unop.unop).symm

private theorem joint_equiv : (changeSystem (forgetPower B).op.op (joint B)).IsEquivalence := by
  apply (change_equiv_iff (top B).op (S) _ _ (top_equiv B)).mpr
  let T := (top B).op.op ⋙ (S)
  let p : (R) ⟶ T := Functor.whiskerLeft (top B).op.op (joint B)
  have hi (i : (J)ᵒᵖᵒᵖ) : IsIso (p.app i) := by
    let j := (top B).obj i.unop.unop
    let e := RingEquiv.ofBijective (AdicDiagram.projection B.toBase B.normalization j)
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (AdicDiagram.ker_top B.toBase B.normalization j rfl),
       AdicDiagram.projection_surjective B.toBase B.normalization j⟩
    exact ⟨CommRingCat.ofHom e.symm.toRingHom, CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply),
      CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply)⟩
  have : IsIso p := NatIso.isIso_of_isIso_app p
  exact change_iso (asIso p)

/-- Natural projection to positive powers. -/
@[expose] def powerProjection :
    (CategoryTheory.Prod.fst (J) ℕ+ᵒᵈ).op.op ⋙ (R) ⟶ (positive B).op.op ⋙ (S) where
  app i := CommRingCat.ofHom (AdicDiagram.projection B.toBase B.normalization
    ((positive B).obj i.unop.unop))
  naturality _ _ t := CommRingCat.hom_ext
    (AdicDiagram.projection_natural B.toBase B.normalization ((positive B).map t.unop.unop)).symm

/-- Paper: Complete Corollary II.3.4.2.1, p. 184. The actual reduction functor from
completed modules to the system indexed by all positive powers is an equivalence. -/
theorem power_equiv :
    (changeSystem (CategoryTheory.Prod.fst (J) ℕ+ᵒᵈ).op.op (powerProjection B)).IsEquivalence :=
  (change_equiv_iff (positive B).op (S) _ (joint B) (positive_equiv B)).mp (joint_equiv B)

end Masullo.ADIV.AdicComparison
