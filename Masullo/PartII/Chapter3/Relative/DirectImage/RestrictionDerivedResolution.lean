module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFibre
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Homotopy

/-! Complete, Part II, Chapter 3.

ADIV v1, §4.2.2, p. 23. Comparison on all finite chart opens. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

section Resolution
open HomologicalComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesZeroMorphisms]
    {X : C} {Y : D} (I : InjectiveResolution X) (J : InjectiveResolution Y)

private theorem resolution_quasi (e : F.obj X ≅ Y)
    (r : (F.mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex)
    (h : F.map ((singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0) ≫ r.f 0 =
      e.hom ≫ (singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0) : QuasiIso r := by
  have : F.Additive := F.additive_of_preserves_binary_products
  have h' : (singleMapHomologicalComplex F (.up ℕ) 0).inv.app X ≫
      (F.mapHomologicalComplex _).map I.ι ≫ r =
      (single D (.up ℕ) 0).map e.hom ≫ J.ι := by
    apply from_single_hom_ext
    rw [comp_f, comp_f, comp_f, singleMapHomologicalComplex_inv_app_self, single_map_f_self]
    change _ ≫ F.map (I.ι.f 0) ≫ _ = _
    rw [Category.assoc, ← F.map_comp_assoc, h, Category.assoc, Category.assoc]
  rw [← quasiIso_iff_comp_left ((F.mapHomologicalComplex _).map I.ι),
    ← quasiIso_iff_comp_left ((singleMapHomologicalComplex F (.up ℕ) 0).inv.app X), h']
  infer_instance

end Resolution

section Sheaves
variable {A : Type u} [CommRing A] {C : Type u} {D : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [EssentiallySmall.{u} D]
    {P : GrothendieckTopology C} {Q : GrothendieckTopology D}

private theorem sheafify_large (J : GrothendieckTopology D) : HasSheafify J (ModuleCat.{u} A) := by
  let K := (equivSmallModel.{u} D).inverse.inducedTopology J
  have : HasSheafify K (ModuleCat.{u} A) := by infer_instance
  exact (equivSmallModel.{u} D).hasSheafify J K _

variable (H : C ⥤ D) [H.IsContinuous P Q] [H.IsCocontinuous P Q]
    [HasZeroObject (Sheaf P (ModuleCat.{u} A))] [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    {X : Sheaf Q (ModuleCat.{u} A)} {Y : Sheaf P (ModuleCat.{u} A)}
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)
    (hd : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
      r n ≫ (J.cocomplex.d n m).hom)

include hd in
private def pushMap :
    let F := H.sheafPushforwardContinuous (ModuleCat.{u} A) P Q
    letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    (F.mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex :=
  ⟨fun n => ⟨r n⟩, fun n m _ => Sheaf.hom_ext (hd n m).symm⟩


include hd in
private theorem push_quasi (e : H.op ⋙ X.obj ≅ Y.obj)
    (hr : Functor.whiskerLeft H.op
        ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0).hom ≫ r 0 =
      e.hom ≫ ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0).hom) :
    QuasiIso (pushMap H I J r hd) := by
  have := sheafify_large (A := A) Q
  let F := H.sheafPushforwardContinuous (ModuleCat.{u} A) P Q
  have (w : Dᵒᵖ) : HasLimitsOfShape (StructuredArrow w H.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : F.IsLeftAdjoint := (H.sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let e' : F.obj X ≅ Y :=
    ⟨⟨e.hom⟩, ⟨e.inv⟩, Sheaf.hom_ext e.hom_inv_id, Sheaf.hom_ext e.inv_hom_id⟩
  exact resolution_quasi F I J e' (pushMap H I J r hd) (Sheaf.hom_ext hr)

/-- The comparison in the presheaf category, with the given components in every degree. -/
@[expose] public def restrictionCochainMap
    (comm : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
      r n ≫ (J.cocomplex.d n m).hom) :
    let U := sheafToPresheaf Q (ModuleCat.{u} A) ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj H.op
    let V := sheafToPresheaf P (ModuleCat.{u} A)
    (U.mapHomologicalComplex _).obj I.cocomplex ⟶ (V.mapHomologicalComplex _).obj J.cocomplex :=
  ⟨r, fun n m _ => (comm n m).symm⟩

include hd in
private theorem push_homotopy
    (hI : ∀ (M : Dᵒᵖ ⥤ ModuleCat.{u} A) [Injective M], Injective (H.op ⋙ M))
    (e : H.op ⋙ X.obj ≅ Y.obj)
    (hr : Functor.whiskerLeft H.op
        ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0).hom ≫ r 0 =
      e.hom ≫ ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0).hom) :
    HomologicalComplex.homotopyEquivalences _ _ (restrictionCochainMap H I J r hd) := by
  have := sheafify_large (A := A) Q
  let F := H.sheafPushforwardContinuous (ModuleCat.{u} A) P Q
  have hi (n : ℕ) : Injective (F.obj (I.cocomplex.X n)) := by
    have : Injective (I.cocomplex.X n).obj :=
      (sheafificationAdjunction Q _).map_injective _ (I.injective n)
    exact (sheafificationAdjunction P _).injective_of_map_injective _ (@hI _ this)
  have ht := (@CochainComplex.quasiIso_iff_of_injective _ _ _ _ _ hi J.injective
    (pushMap H I J r hd)).mp (push_quasi H I J r hd e hr)
  exact (sheafToPresheaf P (ModuleCat.{u} A)).homotopyEquivalences_mapHomologicalComplex_map _ ht

end Sheaves

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For the restriction from smooth tests the
comparison extending the coefficient isomorphism is a homotopy equivalence
on the entire underlying diagram, hence remains so after taking sections. -/
public theorem restrictionCochainMap_homotopy [Smooth g] (T : SmoothSite g N) :
    letI := T.category
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [H.IsContinuous (PrismaticOpen.topology g N) T.topology]
      [H.IsCocontinuous (PrismaticOpen.topology g N) T.topology]
      [EssentiallySmall.{u} (SmoothOpen g N)]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))]
      [HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A))]
      {X : Sheaf T.topology (ModuleCat.{u} A)}
      {Y' : Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A)}
      (I : InjectiveResolution X) (J : InjectiveResolution Y')
      (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)
      (hd : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
        r n ≫ (J.cocomplex.d n m).hom)
      (e : H.op ⋙ X.obj ≅ Y'.obj),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
      Functor.whiskerLeft H.op
        ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0).hom ≫ r 0 =
        e.hom ≫ ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0).hom →
      HomologicalComplex.homotopyEquivalences _ _ (restrictionCochainMap H I J r hd) := by
  let := T.category
  intro H hf hi hc hk hs hZ hZ' X Y' I J r hd e him hr
  exact push_homotopy H I J r hd (ChartFibre.restrict_injective T H him) e hr

end Masullo.ADIV.RelativeDiagonal.SmoothTests
