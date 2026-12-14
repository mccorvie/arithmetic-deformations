module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.HyperResolution
import Masullo.PartI.Chapter3.EtaleDescent.Affine.HyperEdge

/-! Theorem I.3.2.1.4, p. 84. Hypercover calculation for bounded-below resolutions. -/

public section
noncomputable section
namespace Masullo.ADII.Descent.EtaleNerve

open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII.Affine
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainProducts

variable {B : Type} [CommRing B] {X : Scheme.{0}}
    (J : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} B)) ℕ)

/-- Paper: Theorem I.3.2.1.4, p. 84. Each injective coefficient computes the
sections of the base by the augmented row of the hypercover. -/
theorem quasiIso_injective_row (U : AffineHypercover X) (q : ℕ) (hq : Injective (J.X q)) :
    QuasiIso (rowAugmentation (sectionsAugmentation J U) q) := by
  apply (quasiIso_rowAugmentation_iff J U q (sectionAugmentation U (J.X q)) ?_).mpr
  · exact quasiIso_sectionAugmentation U (J.X q)
  · exact sectionAugmentation_f_zero U (J.X q)

/-- Paper: Theorem I.3.2.1.4, p. 84. Totalizing the level sections of a complex
of injectives computes its sections on the base. -/
theorem quasiIso_injective_total (U : AffineHypercover X) (hJ : ∀ q, Injective (J.X q)) :
    QuasiIso (totalAugmentation (sectionsAugmentation J U)) :=
  totalAugmentation_quasiIso _ (fun q => quasiIso_injective_row J U q (hJ q))

variable {Y : smoothSchemes.FullSubcategory}
    {F : smoothRings.FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ}
    {I : CochainComplex (Sheaf Y.obj.smallEtaleTopology (ModuleCat.{0} B)) ℕ}
    (α : chartComplex Y F ⟶ ((restrictCharts Y B).mapHomologicalComplex upN).obj I)

/-- The map into the hypercover calculation for a resolution is a
quasi-isomorphism if the comparison holds on affine charts. -/
theorem quasiIso_affine_total (U : AffineHypercover Y.obj)
    (ha : ∀ T, QuasiIso ((chartComparison α).app T)) :
    QuasiIso ((additiveTotal B).map (affineComparison α U)) :=
  quasiIso_additiveTotal_map _ (fun p => quasiIso_affineComparison_app α U p (fun _ => ha _))

/-- Paper: Theorem I.3.2.1.4, p. 84. A chartwise resolution suffices to prove
refinement invariance on every pair of covers of the smooth scheme. -/
theorem quasiIso_additivePullback_of_resolution {U V : AffineHypercover Y.obj}
    (f : U.U ⟶ V.U)
    (hf : Functor.whiskerRight f realizeFamily ≫ V.augmentation = U.augmentation)
    (hI : ∀ q, Injective (I.X q)) (ha : ∀ T, QuasiIso ((chartComparison α).app T)) :
    QuasiIso (additivePullback F f) :=
  quasiIso_additivePullback_of_chartComparison α f hf
    (fun q => quasiIso_injective_row I U q (hI q))
    (fun q => quasiIso_injective_row I V q (hI q))
    (fun _ _ => ha _) (fun _ _ => ha _)

end Masullo.ADII.Descent.EtaleNerve
