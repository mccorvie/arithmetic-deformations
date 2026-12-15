module

public import Masullo.PartI.Chapter3.Relative.ProperCohomology.GlobalComplete.Slice
public import Masullo.PartI.Chapter3.EtaleDescent.Affine.QCAffineSections
import Masullo.PartI.Chapter3.EtaleDescent.Affine.ModuleAcyclic
import Masullo.PartI.Chapter3.EtaleDescent.Affine.ModuleAcyclic_Imports

/-! Complete, Part I, Chapter 3.

ADII v1, Theorem 9.3.1, p. 26. A quasi-coherent sheaf on the
small étale site of the chart gives an acyclic coefficient row. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Projectivity

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Descent EtaleNerve

local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "forgetZ" => forget₂ ModZ Ab
local notation "single" => CochainComplex.single₀ ModZ

variable {A : CommRingCat.{0}} (M : ModuleCat.{0} A)

private def qcModules : Sheaf (Spec A).smallEtaleTopology ModZ :=
  (sheafCompose (Spec A).smallEtaleTopology (forgetZ).inv).obj (qcEtaleSheaf M)

private def qcForget :
    (sheafCompose (Spec A).smallEtaleTopology forgetZ).obj (qcModules M) ≅ qcEtaleSheaf M :=
  ObjectProperty.isoMk _ (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (forgetZ).asEquivalence.counitIso ≪≫ Functor.rightUnitor _)

variable {F : Sheaf (Spec A).smallEtaleTopology ModZ} (I : InjectiveResolution F)
local notation "sp" => Scheme.AffineEtale.Spec (Spec A)

private def comparisonQC :
    (sp).op ⋙ F.obj ⋙ single ⟶ (sp).op ⋙ (sectionSheaf I.cocomplex).obj where
  app W := moduleResolutionSectionsMap I ((sp).obj W.unop)
  naturality _ _ g := moduleResolutionSectionsMap_naturality I ((sp).map g.unop)

private theorem quasiIso_comparisonQC (I : InjectiveResolution (qcModules M))
    (W : (Spec A).AffineEtaleᵒᵖ) : QuasiIso ((comparisonQC I).app W) := by
  let T := (sp).obj W.unop
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec W.unop.left.unop))
  exact quasiIso_moduleResolutionSectionsMap_of_iso.{0} I T (qcForget M) (isZero_qcEtaleSheaf_H' M T)

variable {Y : smoothSchemes.FullSubcategory} (U : Y.obj.AffineEtale)
    (V : AffineHypercover (Scheme.Spec.obj U.left)) {B : Type} [CommRing B]
    (K : CochainComplex (Y.obj.AffineEtaleᵒᵖ ⥤ ModuleCat.{0} B) ℕ) (q : ℕ)
local notation "res" => ModuleCat.restrictScalars (algebraMap ℤ B)

/-- Paper: Complete Theorem I.3.5.5.1, p. 107. It suffices to identify the coefficient
presheaf on the chart, as abelian groups, with the pullbacks of a module
on its affine base. -/
theorem quasiIso_chartRow_of_qc (N : ModuleCat.{0} U.left.unop)
    (e : (chartCompose U).op ⋙ K.X q ⋙ res ⋙ forgetZ ≅
      (Scheme.AffineEtale.Spec (Spec U.left.unop)).op ⋙ (qcEtaleSheaf N).obj) :
    QuasiIso (rowAugmentation ((chartTest U V).augmentation K) q) := by
  let I := injectiveResolution (qcModules N)
  let F := (Scheme.AffineEtale.Spec (Spec U.left.unop)).op
  let j := (sheafToPresheaf _ _).mapIso (qcForget N)
  let u : (chartCompose U).op ⋙ K.X q ⋙ res ≅ F ⋙ (qcModules N).obj :=
    ((Functor.whiskeringRight _ _ _).obj forgetZ).preimageIso
      (e ≪≫ Functor.isoWhiskerLeft F j.symm)
  let v := (Functor.isoWhiskerRight u single).hom
  refine quasiIso_chartRow_of_resolution U V K q I.cocomplex (v ≫ comparisonQC I)
    (fun W => ?_) (fun _ => by infer_instance)
  exact quasiIso_comp (v.app W) ((comparisonQC I).app W)
    (hφ' := quasiIso_comparisonQC N I W)

end Masullo.ADII.Scholze.Projectivity
