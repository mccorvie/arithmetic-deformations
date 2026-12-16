module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoverRowIso
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoverRowExtra

/-! Complete II.3.8.4.1. The ordinary Čech complex of an arc cover
resolves the free abelian sheaf on the base. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial
universe u

namespace Liftable

variable {C : Type (u+1)} [Category.{u} C] [HasColimits C] (f : Arrow C)

/-- The free abelian presheaves with restricted augmentation. -/
@[expose] public def chains : SimplicialObject.Augmented (Cᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight _ _ _).obj Global.linearize)).obj (reduced f)

/-- The restricted augmentation is a quasi-isomorphism already on presheaves. -/
public theorem chains_exact : QuasiIso (AlternatingFaceMapComplex.ε.app (chains f)) := by
  apply (quasiIso_iff_evaluation _).mpr
  intro U
  apply (map_iff _ _).mpr
  exact ((extra f (Y := U.unop.unop)).map Global.linearize).homotopyEquiv.quasiIso_hom

end Liftable

open Liftable
variable {p : ℕ} [HasSheafify (topology.{u} p) AddCommGrpCat.{u+1}]
    (f : Arrow CommRingCat.{u})

private def restricted (p : ℕ) [HasSheafify (topology.{u} p) AddCommGrpCat.{u+1}]
    (f : Arrow CommRingCat.{u}) :
    SimplicialObject.Augmented (Sheaf (topology.{u} p) AddCommGrpCat.{u+1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    (presheafToSheaf (topology p) AddCommGrpCat.{u+1})).obj (chains f)

private theorem restricted_exact :
    QuasiIso (AlternatingFaceMapComplex.ε.app (restricted p f)) := by
  apply (map_iff (presheafToSheaf (topology p) AddCommGrpCat.{u+1}) (chains f)).mp
  have := chains_exact f
  infer_instance

private theorem augmentation_factor :
    AlternatingFaceMapComplex.ε.app (restricted p f) ≫
      (ChainComplex.single₀ _).map ((presheafToSheaf (topology p) _).map (Liftable.inclusion f)) =
    AlternatingFaceMapComplex.ε.app (sheafNerve p f) := by
  apply to_single_hom_ext
  erw [comp_f, AlternatingFaceMapComplex.ε_app_f_zero, ChainComplex.single₀_map_f_zero,
    AlternatingFaceMapComplex.ε_app_f_zero]
  let S := presheafToSheaf (topology p) AddCommGrpCat.{u+1}
  refine (S.map_comp ((chains f).hom.app (op ⦋0⦌)) (Liftable.inclusion f)).symm.trans ?_
  apply congrArg S.map
  apply NatTrans.ext
  funext U
  exact (Global.linearize.map_comp (((reduced f).hom.app (op ⦋0⦌)).app U) ((incl f).app U)).symm

/-- The augmented free abelian sheaf complex is exact for every arc cover. -/
public theorem coverExact (hf : IsArcAt p f.hom.hom) :
    QuasiIso (AlternatingFaceMapComplex.ε.app (sheafNerve p f)) := by
  rw [← augmentation_factor]
  let S := presheafToSheaf (topology p) AddCommGrpCat.{u+1}
  have hi : IsIso (S.map (Liftable.inclusion f)) := inclusion_iso f hf
  let u := (ChainComplex.single₀ _).mapIso (asIso (S.map (Liftable.inclusion f)))
  exact (quasiIso_iff_comp_right _ u.hom).mpr (restricted_exact f)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
