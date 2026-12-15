module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Diagrams
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.Algebra.Homology.Factorizations.CM5a

/-! Complete, Part II, Chapter 3.

ADIV v1, Corollary 4.1.5. Coefficients and the two resolutions. -/

public section
noncomputable section
namespace Masullo.ADIV
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}

namespace CoefficientSheaf

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Restrict the coefficient modules along
the chart algebra maps. Restrictions are linear since they lie over A. -/
def ofBundle (F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory) : CoefficientSheaf F := by
  let P := F.obj.presheaf
  let V (i : (PrismaticOpen N f)ᵒᵖ) : ModuleCat.{u} A :=
    (ModuleCat.restrictScalars (algebraMap A i.unop.sections)).obj (F.obj.obj i)
  let Q : (PrismaticOpen N f)ᵒᵖ ⥤ ModuleCat.{u} A :=
    { obj := V
      map := fun {i j} g => ModuleCat.ofHom (X := V i) (Y := V j)
        { toFun := P.map g
          map_add' := map_add (P.map g).hom
          map_smul' := fun z x =>
            letI : Module j.unop.sections (F.obj.obj j) := (F.obj.obj j).isModule
            (F.obj.map_smul g (algebraMap A i.unop.sections z) x).trans
              (congrArg (fun b : j.unop.sections =>
                b • (show F.obj.obj j from F.obj.map g x))
                (((PrismaticOpen.structurePresheaf f N).map g).hom.commutes z)) }
      map_id := fun i => by
        ext x
        exact ConcreteCategory.congr_hom (P.map_id i) x
      map_comp := fun g h => by
        ext x
        exact ConcreteCategory.congr_hom (P.map_comp g h) x }
  have hQ : Presheaf.IsSheaf (PrismaticOpen.topology f N) Q := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ Q (forget₂ (ModuleCat.{u} A) AddCommGrpCat)
    exact F.property.1
  exact ⟨⟨Q, hQ⟩, Iso.refl _, fun _ _ _ => rfl⟩

variable (H H' : CoefficientSheaf F)

/-- The unique linear change of realization inducing the identity on the
original additive presheaf, expressed in the two given coordinates. -/
def changeMap : H.sheaf ⟶ H'.sheaf := by
  let e := H.forgetIso ≪≫ H'.forgetIso.symm
  have he (i : (PrismaticOpen N f)ᵒᵖ) (x : H.sheaf.obj.obj i) :
      H'.forgetIso.hom.app i (e.hom.app i x) = H.forgetIso.hom.app i x :=
    (H'.forgetIso.app i).inv_hom_id_apply _
  refine ⟨{
    app := fun i => ModuleCat.ofHom (X := H.sheaf.obj.obj i) (Y := H'.sheaf.obj.obj i)
      { toFun := e.hom.app i
        map_add' := map_add (e.hom.app i).hom
        map_smul' := ?_ }
    naturality := ?_ }⟩
  · intro z x
    let : Module i.unop.sections (F.obj.obj i) := (F.obj.obj i).isModule
    have hinj : Function.Injective (H'.forgetIso.hom.app i) :=
      Function.LeftInverse.injective (g := H'.forgetIso.inv.app i)
        ((H'.forgetIso.app i).hom_inv_id_apply)
    apply hinj
    exact (he i (z • x)).trans (((H.scalars i.unop z x).trans
      (congrArg (fun y : F.obj.obj i => (algebraMap A i.unop.sections z) • y)
        (he i x).symm)).trans (H'.scalars i.unop z (e.hom.app i x)).symm)
  · intro i j g
    ext x
    exact ConcreteCategory.congr_hom (e.hom.naturality g) x

/-- The canonical linear isomorphism between two coefficient sheaves. -/
def changeIso : H.sheaf ≅ H'.sheaf where
  hom := H.changeMap H'
  inv := H'.changeMap H
  hom_inv_id := by
    ext i x
    exact ((H.forgetIso ≪≫ H'.forgetIso.symm).app i).hom_inv_id_apply x
  inv_hom_id := by
    ext i x
    exact ((H.forgetIso ≪≫ H'.forgetIso.symm).app i).inv_hom_id_apply x

/-- The comparison commutes with the prescribed additive identifications. -/
theorem changeIso_forget :
    Functor.whiskerRight (H.changeIso H').hom.hom (forget₂ _ AddCommGrpCat) ≫
      H'.forgetIso.hom = H.forgetIso.hom := by
  ext i x
  exact (H'.forgetIso.app i).inv_hom_id_apply (H.forgetIso.hom.app i x)

/-- Compatibility with the additive identifications characterizes the comparison. -/
theorem changeIso_unique (e : H.sheaf ≅ H'.sheaf)
    (he : Functor.whiskerRight e.hom.hom (forget₂ _ AddCommGrpCat) ≫
      H'.forgetIso.hom = H.forgetIso.hom) : e = H.changeIso H' := by
  apply Iso.ext
  have h := (cancel_mono H'.forgetIso.hom).mp (he.trans (H.changeIso_forget H').symm)
  ext i x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h i) x

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. An injective resolution in A-module
sheaves on the essentially small prismatic site. -/
theorem resolution_exists :
    letI : HasZeroObject (Sheaf (PrismaticOpen.topology f N) (ModuleCat.{u} A)) :=
      hasZeroObject_of_hasTerminal_object
    Nonempty (InjectiveResolution H.sheaf) := by
  let J := PrismaticOpen.topology f N
  let K := (equivSmallModel (PrismaticOpen N f)).inverse.inducedTopology J
  have : ((equivSmallModel (PrismaticOpen N f)).functor.sheafPushforwardContinuous
      (ModuleCat.{u} A) J K).IsEquivalence := by
    change (((equivSmallModel (PrismaticOpen N f)).sheafCongr J K
      (ModuleCat.{u} A)).inverse).IsEquivalence
    infer_instance
  have : HasSheafify K (ModuleCat.{u} A) :=
    Functor.IsDenseSubsite.hasSheafify_of_isEquivalence J K
      (equivSmallModel (PrismaticOpen N f)).functor
  have : IsGrothendieckAbelian.{u} (Sheaf J (ModuleCat.{u} A)) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall J (ModuleCat.{u} A)
  have : EnoughInjectives (Sheaf J (ModuleCat.{u} A)) :=
    IsGrothendieckAbelian.enoughInjectives.{u}
  exact ⟨InjectiveResolution.of H.sheaf⟩

end CoefficientSheaf

end

namespace CoefficientReduction

/-- A nonnegative injective replacement without changing the degree range.
This is the argument of ADIV §3 for an arbitrary input complex. -/
theorem injectiveReplacement {D : Type*} [Category D] [Abelian D]
    [EnoughInjectives D] (K : CochainComplex D ℕ) :
    ∃ (L : CochainComplex D ℕ) (q : K ⟶ L), QuasiIso q ∧ ∀ n, Injective (L.X n) := by
  let _ := HasDerivedCategory.standard D
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hL, hLge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
      (K.extend ComplexShape.embeddingUpNat) 0
  let _ : L.IsStrictlyGE 0 := hLge
  let ι := L.ιStupidTrunc ComplexShape.embeddingUpNat
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv ι
  let F := e.extendFunctor D
  let k : K ⟶ L.restriction e := F.preimage s
  refine ⟨L.restriction e, k, ?_, fun n => hL (n : ℤ)⟩
  apply (HomologicalComplex.quasiIso_extendMap_iff k e).mp
  have hk : HomologicalComplex.extendMap k e = s := F.map_preimage s
  rw [hk]
  dsimp only [s]
  infer_instance

section

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Compute hypercohomology of any enriched
complex by a nonnegative complex of injective inverse-image modules. -/
theorem formResolution (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ) :
    ∃ (L : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ) (q : Ω ⟶ L),
      QuasiIso q ∧ ∀ n, Injective (L.X n) := by
  let _ : EnoughInjectives (_root_.SheafOfModules.{u} (deRhamBaseRing f)) :=
    IsGrothendieckAbelian.enoughInjectives
  exact injectiveReplacement Ω

end

/-- Transport the augmentation, keeping the entire cochain complex fixed. -/
theorem transportResolution {D : Type*} [Category D] [HasZeroObject D] [HasZeroMorphisms D]
    {X Y : D} (e : X ≅ Y) (I : InjectiveResolution Y) :
    ∃ J : InjectiveResolution X, J.cocomplex = I.cocomplex := by
  refine ⟨{ cocomplex := I.cocomplex
            injective := I.injective
            ι := (CochainComplex.single₀ D).map e.hom ≫ I.ι
            quasiIso := ?_ }, rfl⟩
  infer_instance

end CoefficientReduction
end Masullo.ADIV
