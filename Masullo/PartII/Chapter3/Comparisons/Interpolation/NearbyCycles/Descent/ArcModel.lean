module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcDescent
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericEdge
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

/-! Complete II.3.8.4.1. An injective model for the arc sheafification
of the integral generic étale cochain complex. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
open CategoryTheory Limits Opposite TauCeti AlgebraicTopology
open scoped Simplicial
universe u

open HomologicalComplex

variable (q : ℕ)

/-- Regard the big-site generic cochains as a complex of presheaves on
the affine arc site, without assuming any descent. -/
@[expose] public def presheaves :
    CochainComplex (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ where
  X i := unopUnop _ ⋙ Generic.cochains q ⋙ eval _ (.up ℕ) i
  d i j :=
    { app := fun U ↦ ((Generic.cochains q).obj U.unop.unop).d i j
      naturality := fun _ _ f ↦ ((Generic.cochains q).map f.unop.unop).comm i j }
  shape i j h := NatTrans.ext (funext fun U ↦
    ((Generic.cochains q).obj U.unop.unop).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦
    ((Generic.cochains q).obj U.unop.unop).d_comp_d i j k)

/-- Degreewise sheafification of the integral cochains. -/
@[expose] public def sheaves :
    CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℕ :=
  ((presheafToSheaf (topology q) _).mapHomologicalComplex _).obj (presheaves q)

/-- A resolution in nonnegative degrees, retaining the comparison map. -/
public theorem exists_injective :
    ∃ I : CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℕ,
      (∀ n, Injective (I.X n)) ∧ ∃ t : sheaves q ⟶ I, QuasiIso t := by
  have : EssentiallySmall.{u+1} CommRingCat.{u}ᵒᵖ := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1} (topology.{u} q) AddCommGrpCat.{u+1}
  have : EnoughInjectives (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) :=
    IsGrothendieckAbelian.enoughInjectives
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hi, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
      ((sheaves.{u} q).extend e) 0
  let s : (sheaves q).extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let F := e.extendFunctor (Sheaf (topology.{u} q) AddCommGrpCat.{u+1})
  let k := F.preimage s
  refine ⟨L.restriction e, fun n ↦ hi (n : ℤ), k, (quasiIso_extendMap_iff k e).mp ?_⟩
  have hk : extendMap k e = s := F.map_preimage s
  rw [hk]
  unfold s
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution
