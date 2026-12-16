module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLinearTransition.RestrictedValue
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Model

/-! Identifying the tensor model of the chart comparison with the one
used for reduction. The common sheafification unit determines the base action. -/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Linear Linear.Transition
universe u

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  instHasSheafifyAddCommGrpCat instWEqualsLocallyBijectiveAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat
attribute [local instance high] composeModules sheafifyModules enoughModules

variable {S : GlobalCrystallineSituation.{u}}
local notation "A" => CommRingCat.carrier (Functor.obj
  (PresheafedSpace.presheaf (SheafedSpace.toPresheafedSpace
    (LocallyRingedSpace.toSheafedSpace (Scheme.toLocallyRingedSpace
      (DividedPowerScheme.scheme (GlobalCrystallineSituation.S S)))))) (op ⊤))
local notation "V" => underlying A (smallTopology S)

variable {F : SheafOfModules.{u} (structureSheaf S)}

private theorem modelNat_linear (hF : F.IsQuasicoherentOnSite) (i : ℕ) (r : A) :
    (Model.formsAction F i r).asHom ≫ (modelNatForget hF).inv.f i =
      (modelNatForget hF).inv.f i ≫ (action ((modelNat hF).X i) r).asHom := by
  refine Sheaf.hom_ext (sheafify_hom_ext (smallTopology S) _ _
    ((V).obj ((modelNat hF).X i)).property ?_)
  refine NatTrans.ext (funext fun X => AddCommGrpCat.ext fun x => ?_)
  exact (congrArg (((modelNatForget hF).inv.f i).hom.app X)
      (Model.formsAction_apply F i r X.unop x.down)).trans
    (modelNatForget_smul hF i r X.unop x.down).symm

private def modelTermHom (hF : F.IsQuasicoherentOnSite) (i : ℕ) : Model.forms F i ⟶ (modelNat hF).X i :=
  ObjectProperty.homMk
    { app X := ModuleCat.homMk (((modelNatForget hF).inv.f i).hom.app X) fun r =>
        NatTrans.congr_app (congrArg (fun g => g.hom) (modelNat_linear hF i r).symm) X
      naturality _ _ k := (ab A).map_injective (((modelNatForget hF).inv.f i).hom.naturality k) }

private def modelNatHom (hF : F.IsQuasicoherentOnSite) : Model.natComplex hF ⟶ modelNat hF where
  f := modelTermHom hF
  comm' := by
    rintro i j (rfl : i+1 = j)
    apply (forgetAction.{u+1} (smallTopology S) A).map_injective
    erw [Functor.map_comp, Functor.map_comp]
    have h := (modelNatForget hF).inv.comm i (i+1)
    simp only [Model.natComplex, CrystalDeRhamSheafData.natComplex, CochainComplex.of_d] at h ⊢
    exact h

private def chartNatForget (hF : F.IsQuasicoherentOnSite) :
    ((V).mapHomologicalComplex _).obj (Model.natComplex hF) ≅ (crystalDeRhamSheafData hF).natComplex :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro i j (rfl : i + 1 = j)
    simp only [Functor.mapHomologicalComplex_obj_d, Iso.refl_hom, Model.natComplex,
      CrystalDeRhamSheafData.natComplex, CochainComplex.of_d]
    rfl)

private instance modelNatHom_isIso (hF : F.IsQuasicoherentOnSite) : IsIso (modelNatHom hF) := by
  have : (V).ReflectsIsomorphisms := reflectsForgetAction.{u+1} (smallTopology S) A
  have h : ((V).mapHomologicalComplex _).map (modelNatHom hF) =
      (chartNatForget hF).hom ≫ (modelNatForget hF).inv := by
    refine HomologicalComplex.Hom.ext (funext fun i => ?_)
    change _ = 𝟙 _ ≫ _
    erw [Category.id_comp]
    rfl
  have : IsIso (((V).mapHomologicalComplex _).map (modelNatHom hF)) := by
    rw [h]
    infer_instance
  exact isIso_of_reflects_iso _ ((V).mapHomologicalComplex _)

/-- The actual isomorphism of the two complexes of linear sheaves. -/
public def tensorModelIso (hF : F.IsQuasicoherentOnSite) : Model.natComplex hF ≅ modelNat hF :=
  asIso (modelNatHom hF)

/-- The same linear comparison extended by zero to integer degrees. -/
@[expose] public def tensorExtendedIso (hF : F.IsQuasicoherentOnSite) : Model.complex hF ≅ model hF :=
  ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (tensorModelIso hF))

local notation "O" => SheafOfModules.unit (structureSheaf S)
local notation "hO" => SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S)

/-- A section in the explicit affine tensor model determines a section of
the extended linear model, over the entire base ring. -/
@[expose] public def asModelIso (S : GlobalCrystallineSituation.{u}) (d : ℕ) :
    Model.forms (SheafOfModules.unit (structureSheaf S)) d ≅
      (model (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S))).obj.X (d : ℤ) :=
  (HomologicalComplex.eval _ _ d).mapIso
    (tensorModelIso (SheafOfModules.isQuasicoherentOnSite_unit (structureSheaf S))) ≪≫
      (modelTerm S d).symm

/-- The isomorphism on sections is the map used by ambient reduction. -/
public theorem asModelIso_apply (B : CrystallineThickening S) (d : ℕ)
    (x : (Model.forms O d).obj.obj (op B)) :
    (asModelIso S d).hom.hom.app (op B) x = asModel S B d x := by rfl

/-- The extended comparison has the prescribed component in each
nonnegative degree. -/
public theorem tensorExtendedIso_term (d : ℕ) :
    (tensorExtendedIso hO).hom.hom.f (d : ℤ) =
      ((Model.natComplex hO).extendXIso ComplexShape.embeddingUpNat
        (i := d) (i' := (d : ℤ)) rfl).hom ≫ (asModelIso S d).hom :=
  HomologicalComplex.extendMap_f (tensorModelIso hO).hom ComplexShape.embeddingUpNat
    (i := d) (i' := (d : ℤ)) rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
