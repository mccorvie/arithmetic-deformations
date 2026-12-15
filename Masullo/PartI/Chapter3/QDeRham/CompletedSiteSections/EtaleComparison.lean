module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections_Imports
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.UnderlyingLimit

/-! # Étale comparison for the underlying complex and its affine calculation -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory Limits AlgebraicGeometry Opposite Descent Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The underlying comparison identifies the two
actual derived global section objects. -/
theorem site_etale (Y : SmSch) : Nonempty (derivedSections Y ≅ etaleSections Y cochains) := by
  exact site_etale_underlying Y

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. Normalizing any one finite generating stage
computes the structure sheaf on the affine scheme. -/
theorem affine_sections (A : smoothRings.FullSubcategory) (Y : SmSch) (_ : Y.obj ≅ Spec A.obj)
    (V : generatingSets A.obj) : Nonempty (derivedSections Y ≅ DerivedCategory.Q.obj
      ((normalize (finiteCech (stage A V))).extend ComplexShape.embeddingUpNat)) := by
  have iso : Y.obj ≅ Spec A.obj := by assumption
  have hS : smoothSchemes (Spec A.obj) := by
    have : Smooth (specZIsTerminal.from Y.obj) := Y.property
    change Smooth (specZIsTerminal.from (Spec A.obj))
    rw [show specZIsTerminal.from (Spec A.obj) = iso.inv ≫ specZIsTerminal.from Y.obj from
      specZIsTerminal.hom_ext _ _]
    infer_instance
  -- The étale side of (8.2.1) on Y, transported to the affine scheme Spec A.
  obtain ⟨s⟩ := site_etale Y
  obtain ⟨G, hG, e, -⟩ := global_pullbacks
  let j : Y ≅ (⟨Spec A.obj, hS⟩ : SmSch) := smoothSchemes.fullyFaithfulι.preimageIso iso
  -- Theorem 7.3.1: étale sections on Spec A are the normalized diagonal of any affine
  -- hypercover, which the common algebra of A computes by affine hyperdescent.
  obtain ⟨U⟩ := exists_cover (⟨Spec A.obj, hS⟩ : SmSch)
  obtain ⟨η, hη, -⟩ := affine_hyperdescent A U
  -- Lemma 7.1.2: any one generating set computes the common algebra.
  have hg : QuasiIso (normalizeMap (colimit.ι (stages A) V)) := quasiIso_stage A V
  have h1 : IsIso ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q).map
      (normalizeMap (colimit.ι (stages A) V))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hg)
  have h2 : IsIso ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q).map
      (normalizeMap η)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hη)
  exact ⟨s ≪≫ (hG Y).symm ≪≫ (G.mapIso j.op).symm ≪≫ e _ U ≪≫ (@asIso _ _ _ _ _ h2).symm ≪≫
    (@asIso _ _ _ _ _ h1).symm⟩

end Masullo.ADII.Site
