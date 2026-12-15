module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Continuous
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Restricting the prismatic resolution to the opens of a finite chart

ADIV v1, Corollary 4.1.5, p. 21. We use the argument of ADII
Sec8d_AffineFibres_Restriction with the ADIV indices and arbitrary universe.
A pointwise left Kan extension splits by the index arrow. Each summand is
a filtered colimit over neighbourhoods of the image of the given open.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  (i : PrecisionIndex f)

private theorem fibreCompatible.{w} :
    CompatiblePreserving.{w} (PrismaticOpen.topology f N) (fibreInclusion f N i) where
  compatible P W T x hx U V Y a b g h hg hh e := by
    have hab : a.indices = b.indices := by
      have he := congrArg PrismaticOpen.Hom.indices e
      change 𝟙 i ≫ a.indices = 𝟙 i ≫ b.indices at he
      exact (Category.id_comp _).symm.trans (he.trans (Category.id_comp _))
    let k : Y ⟶ (fibreInclusion f N i).obj (U ⊓ V) :=
      ⟨a.indices, fun y hy => ⟨a.carries hy, by rw [hab]; exact b.carries hy⟩⟩
    have ea : a = k ≫ (fibreInclusion f N i).map (homOfLE inf_le_left) :=
      (PrismaticOpen.Hom.eq_iff _ _).2 (Category.id_comp _).symm
    have eb : b = k ≫ (fibreInclusion f N i).map (homOfLE inf_le_right) :=
      (PrismaticOpen.Hom.eq_iff _ _).2 ((Category.id_comp _).trans hab).symm
    have hc := hx (homOfLE (inf_le_left : U ⊓ V ≤ U)) (homOfLE inf_le_right) hg hh
      (Subsingleton.elim _ _)
    rw [ea, eb, op_comp, op_comp, P.obj.map_comp, P.obj.map_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg (P.obj.map k.op) hc

/-- The inclusion of the small Zariski site of one chart is continuous. -/
theorem fibreContinuous :
    (fibreInclusion f N i).IsContinuous (Opens.grothendieckTopology (i.scheme N))
      (PrismaticOpen.topology f N) := by
  apply Functor.isContinuous_of_coverPreserving (fibreCompatible i)
  constructor
  intro W S hS
  rw [PrismaticOpen.mem_topology]
  intro x hx
  obtain ⟨V, g, hg, hv⟩ := hS x hx
  exact ⟨V, leOfHom g, hv, Sieve.image_mem_functorPushforward (fibreInclusion f N i) S hg⟩

private theorem fibreCocontinuous :
    (fibreInclusion f N i).IsCocontinuous (Opens.grothendieckTopology (i.scheme N))
      (PrismaticOpen.topology f N) where
  cover_lift {W S} hS := by
    rw [PrismaticOpen.mem_topology] at hS
    intro x hx
    obtain ⟨V, h, hxV, hV⟩ := hS x hx
    exact ⟨V, homOfLE h, hV, hxV⟩

end

section

private theorem lan_mono (A : Type u) [CommRing A] {C D : Type u}
    [SmallCategory C] [SmallCategory D] (L : C ⥤ D)
    (h : ∀ d, (colim : (CostructuredArrow L d ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms) :
    (L.lan : (C ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms where
  preserves {F F'} α hα := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro d
    let e : (L.lan.obj F).obj d ≅ colimit (CostructuredArrow.proj L d ⋙ F) :=
      L.leftKanExtensionObjIsoColimit F d
    let e' : (L.lan.obj F').obj d ≅ colimit (CostructuredArrow.proj L d ⋙ F') :=
      L.leftKanExtensionObjIsoColimit F' d
    have he : (L.lan.map α).app d = e.hom ≫
        colim.map (Functor.whiskerLeft (CostructuredArrow.proj L d) α) ≫ e'.inv := by
      rw [← Iso.inv_comp_eq]
      apply colimit.hom_ext
      intro g
      have hu := congr_app (L.lanUnit.naturality α) g.left
      change α.app g.left ≫ (L.lanUnit.app F').app g.left =
        (L.lanUnit.app F).app g.left ≫ (L.lan.map α).app (L.obj g.left) at hu
      have h1 : colimit.ι _ g ≫ e.inv =
          (L.lanUnit.app F).app g.left ≫ (L.lan.obj F).map g.hom :=
        L.ι_leftKanExtensionObjIsoColimit_inv F d g
      have h2 : colimit.ι (CostructuredArrow.proj L d ⋙ F') g ≫ e'.inv =
          (L.lanUnit.app F').app g.left ≫ (L.lan.obj F').map g.hom :=
        L.ι_leftKanExtensionObjIsoColimit_inv F' d g
      rw [← Category.assoc, h1, colim_map, ι_colimMap_assoc, Functor.whiskerLeft_app, h2]
      erw [Category.assoc, (L.lan.map α).naturality g.hom]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (L.lan.obj F').map g.hom)
        hu.symm).trans (Category.assoc _ _ _))
    have hw : Mono (Functor.whiskerLeft (CostructuredArrow.proj L d) α) :=
      (NatTrans.mono_iff_mono_app _).mpr fun g => (NatTrans.mono_iff_mono_app α).mp hα g.left
    have hc : Mono (colim.map (Functor.whiskerLeft (CostructuredArrow.proj L d) α)) :=
      (h d).preserves _
    rw [he]
    infer_instance

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  (i : PrecisionIndex f) (Z : (PrismaticOpen N f)ᵒᵖ)

private def indexArrow :
    CostructuredArrow (fibreInclusion f N i).op Z ⥤ Discrete (i ⟶ Z.unop.index) where
  obj g := ⟨g.hom.unop.indices⟩
  map {a b} t := Discrete.eqToHom (by
    have e := congrArg (fun g => g.unop.indices) (CostructuredArrow.w t)
    exact e.symm.trans (Category.id_comp _))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private instance filteredIndexArrow (s : Discrete (i ⟶ Z.unop.index)) :
    IsFiltered (CostructuredArrow (indexArrow i Z) s) := by
  have hsub : ∀ {a b : CostructuredArrow (indexArrow i Z) s} (g h : a ⟶ b), g = h := by
    intro a b g h
    apply CostructuredArrow.hom_ext
    apply CostructuredArrow.hom_ext
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let mk (V : (i.scheme N).Opens) (hV : Z.unop.W ≤ PrecisionIndex.schemeMap N s.as ⁻¹ᵁ V) :
      CostructuredArrow (indexArrow i Z) s :=
    CostructuredArrow.mk (Y := CostructuredArrow.mk (Y := op V)
      (show Z.unop ⟶ (fibreInclusion f N i).obj V from ⟨s.as, hV⟩).op) (𝟙 _)
  have hind : ∀ a : CostructuredArrow (indexArrow i Z) s, a.left.hom.unop.indices = s.as :=
    fun a => Discrete.eq_of_hom a.hom
  have toMk : ∀ (a : CostructuredArrow (indexArrow i Z) s) (V : (i.scheme N).Opens)
      (hV : Z.unop.W ≤ PrecisionIndex.schemeMap N s.as ⁻¹ᵁ V) (hle : V ≤ a.left.left.unop),
      Nonempty (a ⟶ mk V hV) :=
    fun a V hV hle => ⟨CostructuredArrow.homMk (CostructuredArrow.homMk (homOfLE hle).op
      (Quiver.Hom.unop_inj ((PrismaticOpen.Hom.eq_iff _ _).2
        ((Category.id_comp _).trans (hind a).symm)))) (Subsingleton.elim _ _)⟩
  refine { nonempty := ⟨mk ⊤ le_top⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro a b
    have hV : Z.unop.W ≤ PrecisionIndex.schemeMap N s.as ⁻¹ᵁ
        (a.left.left.unop ⊓ b.left.left.unop) := by
      intro y hy
      refine ⟨?_, ?_⟩
      · have h := a.left.hom.unop.carries hy
        rwa [hind a] at h
      · have h := b.left.hom.unop.carries hy
        rwa [hind b] at h
    exact ⟨mk _ hV, (toMk a _ hV inf_le_left).some, (toMk b _ hV inf_le_right).some, trivial⟩
  · intro a b g h
    exact ⟨b, 𝟙 b, hsub _ _⟩

private theorem fibreColim_mono :
    (colim : (CostructuredArrow (fibreInclusion f N i).op Z ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms := by
  have : ((indexArrow i Z).lan (H := ModuleCat.{u} A)).PreservesMonomorphisms :=
    lan_mono A _ (fun s => inferInstance)
  have : (colim : (Discrete (i ⟶ Z.unop.index) ⥤ ModuleCat.{u} A) ⥤ _).PreservesMonomorphisms :=
    inferInstance
  exact Functor.PreservesMonomorphisms.of_iso ((indexArrow i Z).lanCompColimIso (H := ModuleCat.{u} A))

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) [Smooth f]
  (i : PrecisionIndex f)

attribute [local instance] fibreContinuous fibreCocontinuous
local notation "J" => Opens.grothendieckTopology (i.scheme N)
local notation "K" => PrismaticOpen.topology f N

/-- Restrict an A-module sheaf to all Zariski opens of a fixed finite chart. -/
@[expose] def restrictChart : Sheaf K (ModuleCat.{u} A) ⥤ Sheaf J (ModuleCat.{u} A) :=
  (fibreInclusion f N i).sheafPushforwardContinuous (ModuleCat.{u} A) J K

/-- Restriction is additive on morphisms of coefficient sheaves. -/
theorem restrictChart_additive : (restrictChart f N i).Additive := ⟨by intros; rfl⟩

attribute [local instance] restrictChart_additive

/-- Restriction preserves homology because the inclusion is both continuous
and cocontinuous and hence restriction has both adjoints. -/
theorem restrictChart_exact : (restrictChart f N i).PreservesHomology := by
  let L := fibreInclusion f N i
  have : (restrictChart f N i).IsLeftAdjoint := (L.sheafAdjunctionCocontinuous (ModuleCat.{u} A) J K).isLeftAdjoint
  have : (restrictChart f N i).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous L (ModuleCat.{u} A) J K).isRightAdjoint
  infer_instance

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The injectives in a single resolution
on the total site restrict to injectives on every finite chart. -/
theorem restrictChart_injectives : (restrictChart f N i).PreservesInjectiveObjects := by
  let L := fibreInclusion f N i
  have : (L.op.lan (H := (ModuleCat.{u} A))).PreservesMonomorphisms :=
    lan_mono A _ (fibreColim_mono i)
  have : (Functor.sheafPullbackConstruction.sheafPullback L (ModuleCat.{u} A) J K).PreservesMonomorphisms := by
    have : (sheafToPresheaf J (ModuleCat.{u} A)).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf K (ModuleCat.{u} A)).PreservesMonomorphisms := inferInstance
    unfold Functor.sheafPullbackConstruction.sheafPullback
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous L (ModuleCat.{u} A) J K)

end
end Masullo.ADIV.CoefficientReduction
