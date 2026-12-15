module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Taylor
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Coordinates
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Closed

/-! The Zariski connection of the common crystal, with all its Taylor evaluations. -/

public section
noncomputable section
namespace Masullo.ADIV.FibreConnection
open AlgebraicGeometry CategoryTheory Crystalline Opposite GlobalCris
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "Bundle" => ObjectProperty.FullSubcategory (PrismaticOpen.IsBundleCrystal B.toBase B.normalization)

section Finiteness

/-- All chart sections of the descended module are finite projective. -/
theorem ClosedSections.finite {G : GlobalCris.Crystal Sp} {M : (Sp).X.Modules}
    (s : ClosedSections G M) (hG : FiniteCrystal G) (c : Chart Sp) :
    Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M) := by
  let N : ModuleCat.{u} c.base.R := moduleAt G (closed c)
  let e : N ≃ₗ[c.base.R] c.sections M :=
    { (s.value (closed c) Function.bijective_id) with
      map_smul' := s.scalar (closed c) Function.bijective_id }
  have : Module.Finite c.base.R N := (hG (closed c)).1
  have : Module.Projective c.base.R N := (hG (closed c)).2
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv' e⟩

end Finiteness

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The common crystal yields a
quasi-coherent module with an integrable quasi-nilpotent connection on
all of X. Every adic realization has the associated Taylor fibre. -/
theorem Evaluation.connection {F : Bundle} {P : Presentation B} {G : GlobalCris.Crystal Sp}
    (v : Evaluation P F G) (hG : FiniteCrystal G) :
    ∃ (M : (Sp).X.Modules) (s : ClosedSections G M) (u : Glued s),
      M.IsQuasicoherent ∧ GlobalCris.Integrable u.conn ∧ GlobalCris.QuasiNilpotent M u.conn ∧
      (∀ c : Chart Sp, Module.Finite c.base.R (c.sections M) ∧ Module.Projective c.base.R (c.sections M)) ∧
      ∀ (D : AdicCharts B) (e : ObjectProperty.FullSubcategory (FiniteCartesian D.rings) ≌ Bundle),
        IsAdicRealization D e.functor → IsTaylorFibre D M u.conn ((e.inverse ⋙ firstLevel D).obj F) := by
  have : IsAffine (Sp).S.scheme := inferInstanceAs (IsAffine (Spec (CommRingCat.of (B.ring ⧸ B.prism.I))))
  obtain ⟨M, hM, ⟨s⟩⟩ := closedSections_exists G
  obtain ⟨u⟩ := s.glue
  obtain ⟨hi, hq⟩ := u.properties
  obtain ⟨V, hV⟩ := factorialCharts_exists B
  obtain ⟨r⟩ := v.restrict V hV
  exact ⟨M, s, u, hM, hi, hq, s.finite hG, fun D e he => r.taylor D hV u.association e he⟩

end Masullo.ADIV.FibreConnection
