module

public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Rings
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Restrict

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.6. Finite chart sections of a crystal. -/

public section
noncomputable section
namespace Masullo.ADIV.AdicComparison
open AlgebraicGeometry CategoryTheory Opposite ModuleCat ChartDescent
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth
universe u
variable (B : CrystalSpace.{u})
local notation "W" => unopUnop _ ⋙ coeff B
local notation "O" => PrismaticOpen.crystalRings B.toBase B.normalization

local notation "Γc" => Functor.op (whole B) ⋙ (O)
local notation "Bundle" => ObjectProperty.FullSubcategory
  (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)
local notation "Charts" => ObjectProperty.FullSubcategory (FiniteCartesian Γc)

/-- The natural affine identification of the finite chart rings. -/
@[expose] def affineIso : (W) ≅ Γc :=
  NatIso.ofComponents (fun i => (Scheme.ΓSpecIso ((coeff B).obj i.unop.unop)).symm)
    (fun {i j} t => CommRingCat.hom_ext (RingHom.ext fun x =>
      (sections_natural B (i := i.unop.unop) (j := j.unop.unop)
        ((whole B).map t.unop) x).symm))

private theorem whole_equiv : (res (whole B) (O)).IsEquivalence := by
  apply res_factor
  intro Y
  let i := Y.unop.index
  let f : Y.unop ⟶ (whole B).obj (op i) := ⟨𝟙 _, le_top⟩
  refine ⟨op (op i), f.op, fun j g => ⟨g.unop.indices.op.op, ?_, fun t ht => ?_⟩⟩
  · apply Quiver.Hom.unop_inj
    apply (PrismaticOpen.Hom.eq_iff _ _).mpr
    exact Category.comp_id g.unop.indices
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact (Category.comp_id t.unop.unop).symm.trans (congrArg (fun z => z.unop.indices) ht)

/-- The underlying coefficients of a bundle crystal are finite cartesian. -/
theorem forget_sheaf :
    PrismaticOpen.IsBundleCrystal B.toBase B.normalization ≤ FiniteCartesian (O) :=
  fun _ h => h.2

/-- Evaluation of a crystal on all whole charts, retaining both precisions. -/
@[expose] def restrictCrystal : Bundle ⥤ Charts :=
  ObjectProperty.ιOfLE (forget_sheaf B) ⋙ res (whole B) (O)

/-- Paper: Complete §II.2.2 (related results). Earlier formulation in ADIV Theorem 4.1.2, p. 19. Restriction to all the whole charts
is an equivalence. Every open is reached from its own whole chart and
the resulting cartesian coefficients are sheaves. -/
theorem restrictCrystal_equiv : (restrictCrystal B).IsEquivalence := by
  have : (ObjectProperty.ιOfLE (forget_sheaf B)).EssSurj := by
    constructor
    intro M
    exact ⟨⟨M.obj, PrismaticOpen.cartesian_sheaf B.toBase B.normalization M.obj M.property,
      M.property⟩, ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩
  have : (ObjectProperty.ιOfLE (forget_sheaf B)).IsEquivalence := {}
  have := whole_equiv B
  exact inferInstanceAs (ObjectProperty.ιOfLE (forget_sheaf B) ⋙ res (whole B) (O)).IsEquivalence

end Masullo.ADIV.AdicComparison
