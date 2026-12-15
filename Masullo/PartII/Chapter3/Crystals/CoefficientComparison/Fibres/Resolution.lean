module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Restriction
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Precision
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The finite coefficient diagram from a single site resolution

ADIV v1, Corollary 4.1.5, p. 21. We apply the affine vanishing theorem to
the restriction of the given injective resolution. The resulting augmentation
is a quasi-isomorphism of diagrams, before taking any limits.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
universe u

section
variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  (A : Type u) [CommRing A]
local notation "U" => forget₂ (ModuleCat A) AddCommGrpCat

private theorem extend_mono [IsAddTorsionFree A] :
    (ModuleCat.extendScalars.{0,u,u} (Int.castRingHom A)).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    have : HasUniqueDiv A := ⟨fun _ hn _ _ h =>
      eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) h⟩
    have : Module.Flat ℤ A := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp
        (Module.isTorsionFree_int_iff_hasUniqueDiv.mpr ‹HasUniqueDiv A›))
    let M := (ModuleCat.restrictScalars (Int.castRingHom A)).obj (ModuleCat.of A A)
    let e : M ≃+ A := AddEquiv.refl A
    have : Module.Flat ℤ M := Module.Flat.of_linearEquiv e.toIntLinearEquiv
    exact (ModuleCat.mono_iff_injective _).mpr
      (Module.Flat.lTensor_preserves_injective_linearMap (M := M) f.hom
        ((ModuleCat.mono_iff_injective _).mp hf))

private theorem forget_injective [IsAddTorsionFree A] :
    (sheafCompose J (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).PreservesInjectiveObjects := by
  let E := (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence
  let L := E.inverse ⋙ ModuleCat.extendScalars.{0,u,u} (Int.castRingHom A)
  let adj : L ⊣ U := E.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{u,0,u} (Int.castRingHom A))
  have := extend_mono A
  have : ((Functor.whiskeringRight Cᵒᵖ _ _).obj L).PreservesMonomorphisms := by
    constructor
    intro X Y g hg
    exact (NatTrans.mono_iff_mono_app _).mpr fun i => by
      have := (NatTrans.mono_iff_mono_app _).mp hg i
      exact L.map_mono (g.app i)
  have : (Sheaf.composeAndSheafify J L).PreservesMonomorphisms := by
    have : (sheafToPresheaf J AddCommGrpCat.{u}).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf J (ModuleCat.{u} A)).PreservesMonomorphisms := inferInstance
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J adj)

private theorem forget_additive :
    (sheafCompose J (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).Additive := ⟨by intros; rfl⟩

attribute [local instance] forget_additive

private theorem forget_exact :
    (sheafCompose J (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})).PreservesHomology := by
  let V := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  let W := forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{u,0,u} (Int.castRingHom A)).comp
    (Adjunction.ofIsLeftAdjoint W)
  let e : Sheaf.composeAndSheafify J V ≅ sheafCompose J V :=
    Functor.isoWhiskerLeft (sheafCompose J V)
      (asIso (sheafificationAdjunction J AddCommGrpCat.{u}).counit)
  have : (sheafCompose J V).IsLeftAdjoint :=
    ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  have : (sheafCompose J V).IsRightAdjoint :=
    (Sheaf.adjunction J ((Adjunction.ofIsRightAdjoint W).comp
      (ModuleCat.extendRestrictScalarsAdj.{u,0,u} (Int.castRingHom A)))).isRightAdjoint
  exact Functor.preservesHomologyOfExact (sheafCompose J V)

end

section
open Stacks.RightDerivedComp
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] {X : C}

/-- The augmentation with source concentrated in degree zero differs from
the image of the original augmentation only by the canonical source isomorphism. -/
theorem quasiIso_mapι_iff (T : C ⥤ D) [T.Additive] (I : InjectiveResolution X) :
    QuasiIso (mapι T I) ↔ QuasiIso ((T.mapHomologicalComplex (.up ℕ)).map I.ι) := by
  let s := (singleMapHomologicalComplex T (.up ℕ) 0).inv.app X
  have hs : mapι T I = s ≫ (T.mapHomologicalComplex (.up ℕ)).map I.ι := by
    apply from_single_hom_ext
    simp only [mapι_f_zero, s, comp_f, singleMapHomologicalComplex_inv_app_self,
      CochainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Category.id_comp]
    change T.map (I.ι.f 0) = T.map (𝟙 _) ≫ T.map (I.ι.f 0)
    rw [T.map_id, Category.id_comp]
  rw [hs]
  exact ⟨fun h => quasiIso_of_comp_left s _, fun h => quasiIso_comp _ _⟩

/-- Check a composite augmentation on the resolution obtained by applying
an exact functor preserving injectives. This applies to restriction to a
chart and to evaluation at a fixed chart and simplex. -/
theorem quasiIso_after_exact (S : C ⥤ D) [S.Additive] [S.PreservesHomology]
    [S.PreservesInjectiveObjects] (T : D ⥤ E) [T.Additive] (I : InjectiveResolution X)
    (h : QuasiIso (mapι T (S.mapInjectiveResolution I))) :
    QuasiIso (((S ⋙ T).mapHomologicalComplex (.up ℕ)).map I.ι) := by
  have ht := (quasiIso_mapι_iff _ _).mp h
  let s := (singleMapHomologicalComplex S (.up ℕ) 0).inv.app X
  let V := T.mapHomologicalComplex (.up ℕ)
  change QuasiIso (V.map (s ≫ (S.mapHomologicalComplex (.up ℕ)).map I.ι)) at ht
  rw [V.map_comp] at ht
  exact quasiIso_of_comp_left (V.map s) (V.map ((S.mapHomologicalComplex (.up ℕ)).map I.ι))

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}
local notation "K" => PrismaticOpen.topology f N

attribute [local instance] restrictChart_additive restrictChart_exact restrictChart_injectives
  forget_additive forget_exact forget_injective

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Apply sections on the whole finite
chart to the given site augmentation. This is a quasi-isomorphism over A. -/
theorem finiteChart_quasiIso (H : CoefficientSheaf F) (I : InjectiveResolution H.sheaf)
    (i : PrecisionIndex f) :
    QuasiIso (((sheafToPresheaf K (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj ((CoverCharts.chart f N).obj i)).mapHomologicalComplex (.up ℕ)).map I.ι) := by
  let J := Opens.grothendieckTopology (i.scheme N)
  let U := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  let S := restrictChart f N i ⋙ sheafCompose J U
  let E := sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op ⊤)
  have : IsAddTorsionFree A := normalized_torsion_free N
  have : S.Additive := inferInstance
  have := (restrictChart f N i).preservesFiniteLimits_of_preservesHomology
  have := (restrictChart f N i).preservesFiniteColimits_of_preservesHomology
  have := (sheafCompose J U).preservesFiniteLimits_of_preservesHomology
  have := (sheafCompose J U).preservesFiniteColimits_of_preservesHomology
  have : S.PreservesHomology := inferInstance
  have : S.PreservesInjectiveObjects := inferInstance
  have : E.Additive := ⟨by intros; rfl⟩
  have : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := {}
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.enoughInjectives.{u}
  obtain ⟨P, ⟨e⟩, hz⟩ := coefficient_affine_acyclic H i
  let a : P ≅ S.obj H.sheaf := ObjectProperty.isoMk _ e
  apply (quasiIso_map_iff_of_preservesHomology _ U).mp
  refine quasiIso_after_exact S E I (Stacks.RightDerivedComp.quasiIso_mapι _ _ ?_)
  rintro (_ | n) hn
  · exact (Nat.lt_irrefl _ hn).elim
  let J' := InjectiveResolution.of P
  exact (hz J' n).of_iso ((E.rightDerived (n+1)).mapIso a.symm ≪≫ J'.isoRightDerivedObj E (n+1))

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) [Smooth f]
local notation "K" => PrismaticOpen.topology f N

/-- Forget the choice of open in a finite thickening. -/
@[expose] def chartIndex : (PrismaticOpen N f)ᵒᵖ ⥤ PrecisionIndex f where
  obj Y := Y.unop.index
  map g := g.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each arrow of indices gives a unique arrow into the whole thickening
in the site, with no condition on the source open. -/
def wholeChartAdjunction : CoverCharts.chart f N ⊣ chartIndex f N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun i Y =>
        { toFun := fun g => g.unop.indices
          invFun := fun h => Quiver.Hom.op (⟨h, le_top⟩ : Y.unop ⟶ ⟨i, ⊤⟩)
          left_inv := fun _ => Quiver.Hom.unop_inj ((PrismaticOpen.Hom.eq_iff _ _).2 rfl)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Over a whole chart the counit is the identity. -/
theorem wholeChartAdjunction_counit (i : PrecisionIndex f) :
    (wholeChartAdjunction f N).counit.app ((CoverCharts.chart f N).obj i) =
      𝟙 ((CoverCharts.chart f N).obj i) := by
  apply Quiver.Hom.unop_inj
  exact (PrismaticOpen.Hom.eq_iff _ _).2 rfl

/-- The diagram of whole-chart sections, including all changes of simplex,
chart, and both precisions. -/
@[expose] def finiteSections :
    Sheaf K (ModuleCat.{u} A) ⥤ PrecisionIndex f ⥤ ModuleCat.{u} A :=
  sheafToPresheaf K _ ⋙ (Functor.whiskeringLeft _ _ _).obj (CoverCharts.chart f N)

/-- Evaluation on whole finite charts is additive. -/
theorem finiteSections_additive : (finiteSections f N).Additive := ⟨by intros; rfl⟩

/-- The left adjoint is precomposition with the index projection followed
by sheafification. Both functors preserve monomorphisms. -/
theorem finiteSections_injectives : (finiteSections f N).PreservesInjectiveObjects := by
  let adj := ((wholeChartAdjunction f N).whiskerLeft (ModuleCat.{u} A)).comp
    (sheafificationAdjunction K (ModuleCat.{u} A))
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

attribute [local instance] finiteSections_additive finiteSections_injectives
variable {f N} {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}
  (H : CoefficientSheaf F) (I : InjectiveResolution H.sheaf)

/-- The actual finite coefficient modules and their restriction maps. -/
@[expose] def finiteDiagram : PrecisionIndex f ⥤ ModuleCat.{u} A :=
  CoverCharts.chart f N ⋙ H.sheaf.obj

/-- The module at a finite index is the given bundle value with scalars
restricted along the chart algebra map. -/
def finiteModuleIso (i : PrecisionIndex f) :
    (finiteDiagram H).obj i ≅ (ModuleCat.restrictScalars
      (algebraMap A ((CoverCharts.chart f N).obj i).unop.sections)).obj
        (F.obj.obj ((CoverCharts.chart f N).obj i)) := by
  let Y := (CoverCharts.chart f N).obj i
  let V := (ModuleCat.restrictScalars (algebraMap A Y.unop.sections)).obj (F.obj.obj Y)
  let e := H.forgetIso.app Y
  let t : (finiteDiagram H).obj i ≃ₗ[A] V :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := e.hom_inv_id_apply
      right_inv := e.inv_hom_id_apply
      map_add' := map_add e.hom.hom
      map_smul' := H.scalars Y.unop }
  exact t.toModuleIso

/-- The linear identification uses the specified additive coordinates. -/
theorem finiteModuleIso_apply (i : PrecisionIndex f) (x : (finiteDiagram H).obj i) :
    (finiteModuleIso H i).hom x = H.forgetIso.hom.app ((CoverCharts.chart f N).obj i) x := by
  rfl

/-- For every chart, simplex or precision arrow the linear map is the
given bundle restriction in these coordinates. -/
theorem finiteModuleIso_map {i j : PrecisionIndex f} (g : i ⟶ j) (x : (finiteDiagram H).obj i) :
    (finiteModuleIso H j).hom ((finiteDiagram H).map g x) =
      F.obj.presheaf.map ((CoverCharts.chart f N).map g) ((finiteModuleIso H i).hom x) :=
  ConcreteCategory.congr_hom (H.forgetIso.hom.naturality ((CoverCharts.chart f N).map g)) x

/-- The simultaneous augmentation is a quasi-isomorphism of diagrams. -/
theorem finiteDiagram_quasiIso :
    QuasiIso (((finiteSections f N).mapHomologicalComplex (.up ℕ)).map I.ι) := by
  rw [quasiIso_iff_evaluation]
  exact finiteChart_quasiIso H I

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. A single injective resolution of the
finite diagram, given term by term by the input resolution on the site. -/
@[expose] def finiteResolution : InjectiveResolution (finiteDiagram H) where
  cocomplex := ((finiteSections f N).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := (finiteSections f N).injective_obj_of_injective (I.injective n)
  ι := Stacks.RightDerivedComp.mapι (finiteSections f N) I
  quasiIso := (quasiIso_mapι_iff _ _).mpr (finiteDiagram_quasiIso H I)

/-- The augmentation in degree zero is the given one at every chart. -/
theorem finiteResolution_zero (i : PrecisionIndex f) :
    ((finiteResolution H I).ι.f 0).app i = (I.ι.f 0).hom.app ((CoverCharts.chart f N).obj i) :=
  NatTrans.congr_app (Stacks.RightDerivedComp.mapι_f_zero (finiteSections f N) I) i

end
end Masullo.ADIV.CoefficientReduction
