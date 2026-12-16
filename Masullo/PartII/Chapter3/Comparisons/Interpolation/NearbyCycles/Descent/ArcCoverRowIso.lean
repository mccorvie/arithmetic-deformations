module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcCoverRowPoints
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSections

/-! Complete II.3.8.4.1. The inclusion of liftable base points induces
an isomorphism of free abelian sheaves along any arc cover. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.Liftable
open CategoryTheory Opposite
universe u

private theorem free_mono {X Y : Type u} (g : X ⟶ Y) (hg : Function.Injective g) :
    Mono (Global.linearize.map g) := by
  let l : ULift.{u+1} X → ULift.{u+1} Y := fun x ↦ ⟨g x.down⟩
  have hl : Function.Injective l := fun _ _ h ↦ ULift.ext (hg (congrArg ULift.down h))
  let r : Global.linearize.obj Y ⟶ Global.linearize.obj X :=
    AddCommGrpCat.ofHom (FreeAddCommGroup.lift
      (Function.extend l FreeAddCommGroup.of (fun _ ↦ 0)))
  apply mono_of_mono_fac (f := r) (h := 𝟙 _)
  apply AddCommGrpCat.hom_ext
  refine FreeAddCommGroup.lift_ext _ _ (fun x ↦ ?_)
  exact (FreeAddCommGroup.lift_apply_of _ (l x)).trans (hl.extend_apply _ _ x)

variable {p : ℕ} [HasSheafify (topology.{u} p) AddCommGrpCat.{u+1}]
    (f : Arrow CommRingCat.{u})

/-- The inclusion on free presheaves. -/
@[expose] public def inclusion : points f ⋙ Global.linearize ⟶ ab f.left :=
  Functor.whiskerRight (incl f) _

private theorem inclusion_mono : Mono (inclusion f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  exact free_mono ((incl f).app U) (fun _ _ h ↦ Subtype.ext h)

private def through : represented f.right ⟶ points f where
  app _ := ↾fun x ↦ ⟨f.hom ≫ x, x, rfl⟩
  naturality _ _ g := by
    ext x
    exact Subtype.ext (Category.assoc f.hom x g.unop.unop).symm

private theorem factor :
    Functor.whiskerRight (through f) Global.linearize ≫ inclusion f = abMap f.hom := by
  apply NatTrans.ext
  funext U
  exact (Global.linearize.map_comp ((through f).app U) ((incl f).app U)).symm


private theorem epi_cover (hf : IsArcAt p f.hom.hom) :
    Epi ((presheafToSheaf (topology p) AddCommGrpCat.{u+1}).map (abMap f.hom)) := by
  constructor
  intro J a b h
  apply (sectionsEquiv J f.left).injective
  apply (AddCommGrpCat.mono_iff_injective _).mp (mono_restriction J f.hom.op hf)
  rw [← sections_pre J f.hom a, ← sections_pre J f.hom b, h]

/-- Separation of every sheaf along the cover makes the map from the
free sheaf of liftable points epimorphic. Its monicity is pointwise
before sheafification. -/
public theorem inclusion_iso (hf : IsArcAt p f.hom.hom) :
    IsIso ((presheafToSheaf (topology p) AddCommGrpCat.{u+1}).map (inclusion f)) := by
  let S := presheafToSheaf (topology p) AddCommGrpCat.{u+1}
  have hm := inclusion_mono f
  have he : Epi (S.map (abMap f.hom)) := epi_cover f hf
  have he' : Epi (S.map (inclusion f)) := by
    refine @epi_of_epi_fac _ _ _ _ _
      (S.map (Functor.whiskerRight (through f) Global.linearize)) _ _ he ?_
    exact (S.map_comp _ _).symm.trans (congrArg S.map (factor f))
  exact Balanced.isIso_of_mono_of_epi _

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.Liftable
