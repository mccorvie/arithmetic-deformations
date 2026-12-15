module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections

/-!
# Restriction to one Zariski fibre with module coefficients

ADII v1, Theorem 8.2.1, Equation (8.2.2), p. 18, lines 1122–1144.
The Kan extension argument in Sec8d is private there. Here it is given for modules
over any small commutative ring. Cocontinuity also proves exactness of restriction.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.AffineFibres
open CategoryTheory Limits Opposite AlgebraicGeometry Descent
local notation "SmSch" => smoothSchemes.FullSubcategory

/-- Paper: ADII Equation (8.2.2), p. 18. Taking sections on every affine
thickening retains the restriction maps between the modules over a fixed coefficient ring. -/
@[expose] def moduleFiberSections (R : Type) [CommRing R] (Y : SmSch) :=
  sheafToPresheaf (zariski Y) (ModuleCat.{0} R) ⋙ (Functor.whiskeringLeft _ _ _).obj (whole Y).op

instance instModuleFiberSectionsZero (R : Type) [CommRing R] (Y : SmSch) :
    (moduleFiberSections R Y).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The index of a site object, left adjoint to `whole`. -/
def indexFunctor (Y : SmSch) : Object Y ⥤ Index Y where
  obj X := X.index
  map f := f.index
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Arrows into a whole thickening are exactly arrows of indices. -/
def indexWholeAdj (Y : SmSch) : indexFunctor Y ⊣ whole Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := ⟨f, fun _ _ => trivial⟩
          invFun g := g.index
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- Paper: ADII Equation (8.2.2), p. 18. The fibre-section presheaf of an injective sheaf is injective,
since `moduleFiberSections` is right adjoint to sheafified restriction along `indexFunctor`. -/
theorem injective_moduleFiberSections (R : Type) [CommRing R] (Y : SmSch)
    (E : Sheaf (zariski Y) (ModuleCat.{0} R)) [Injective E] : Injective ((moduleFiberSections R Y).obj E) :=
  ((Adjunction.whiskerLeft (C := ModuleCat.{0} R) (indexWholeAdj Y).op).comp
    (sheafificationAdjunction (zariski Y) (ModuleCat.{0} R))).map_injective _ ‹_›

/-- Paper: ADII Equation (8.2.2), p. 18. `whole` is final, so global sections of any complex of
sheaves are the limit of its fibre sections, naturally in degree. -/
theorem limit_moduleFiberSections (R : Type) [CommRing R] (Y : SmSch)
    (I : CochainComplex (Sheaf (zariski Y) (ModuleCat.{0} R)) ℕ) :
    Nonempty ((((sheafToPresheaf (zariski Y) (ModuleCat.{0} R) ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I) ≅
        (((moduleFiberSections R Y ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I)) := by
  have : (whole Y).Final := Functor.final_of_adjunction (indexWholeAdj Y)
  exact ⟨(NatIso.mapHomologicalComplex
    (Functor.isoWhiskerLeft _ (Functor.Initial.limIso (whole Y).op).symm) (.up ℕ)).app I⟩

/-- Basic open covers of one thickening are basic covers of the site. -/
theorem fiberOpens_coverPreserving {Y : SmSch} (i : Index Y) :
    CoverPreserving (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y) (fiberOpens i) where
  cover_preserve {U S} hS := by
    rw [covering_iff]
    intro x hx
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    exact ⟨V, leOfHom f, hxV, Sieve.image_mem_functorPushforward (fiberOpens i) S hf⟩

/-- Two arrows into a fibre object that agree after inclusion factor through the intersection. -/
theorem fiberOpens_compatiblePreserving.{w} {Y : SmSch} (i : Index Y) :
    CompatiblePreserving.{w} (zariski Y) (fiberOpens i) where
  compatible ℱ Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ h := by
    have hk : f₁.index = f₂.index := by
      have := congrArg Object.Hom.index h
      change f₁.index ≫ 𝟙 i = f₂.index ≫ 𝟙 i at this
      exact (Category.comp_id _).symm.trans (this.trans (Category.comp_id _))
    let k : X ⟶ (fiberOpens i).obj (Y₁ ⊓ Y₂) :=
      ⟨f₁.index, fun y hy => ⟨f₁.over hy, by rw [hk]; exact f₂.over hy⟩⟩
    have e₁ : f₁ = k ≫ (fiberOpens i).map (homOfLE inf_le_left) :=
      Object.Hom.ext (Category.comp_id _).symm
    have e₂ : f₂ = k ≫ (fiberOpens i).map (homOfLE inf_le_right) :=
      Object.Hom.ext ((Category.comp_id _).trans hk).symm
    have hc := hx (homOfLE (inf_le_left : Y₁ ⊓ Y₂ ≤ Y₁)) (homOfLE inf_le_right) hg₁ hg₂ (Subsingleton.elim _ _)
    rw [e₁, e₂]
    rw [op_comp, op_comp, ℱ.obj.map_comp, ℱ.obj.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    exact congrArg (ℱ.obj.map k.op) hc

/-- The inclusion of one thickening's opens is continuous. -/
theorem fiberOpens_isContinuous {Y : SmSch} (i : Index Y) :
    (fiberOpens i).IsContinuous (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y) :=
  Functor.isContinuous_of_coverPreserving (fiberOpens_compatiblePreserving i) (fiberOpens_coverPreserving i)

/-- A covering sieve of the total site over this fibre already contains an open cover
inside the fibre. This supplies the other adjunction for restriction. -/
theorem fiberOpens_isCocontinuous {Y : SmSch} (i : Index Y) :
    (fiberOpens i).IsCocontinuous (Opens.grothendieckTopology ((thickening Y).obj i).carrier)
      (zariski Y) where
  cover_lift {U S} hS := by
    rw [covering_iff] at hS
    intro x hx
    obtain ⟨V, e, hxV, hV⟩ := hS x hx
    exact ⟨V, homOfLE e, hV, hxV⟩

attribute [local instance] fiberOpens_isContinuous fiberOpens_isCocontinuous

/-- A left Kan extension preserves monomorphisms of presheaves of modules when every
pointwise colimit does. -/
theorem lan_preservesMonomorphisms (R : Type) [CommRing R] {C D : Type} [SmallCategory C] [SmallCategory D] (L : C ⥤ D)
    (h : ∀ d, (colim : (CostructuredArrow L d ⥤ ModuleCat.{0} R) ⥤ _).PreservesMonomorphisms) :
    (L.lan : (C ⥤ ModuleCat.{0} R) ⥤ _).PreservesMonomorphisms where
  preserves {F F'} α hα := by
    have hα' : ∀ X, Mono (α.app X) := fun X => (NatTrans.mono_iff_mono_app α).mp hα X
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ (fun d => ?_)
    have hw : Mono (Functor.whiskerLeft (CostructuredArrow.proj L d) α) :=
      @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ (fun X => hα' X.left)
    have hc : Mono (colim.map (Functor.whiskerLeft (CostructuredArrow.proj L d) α)) :=
      (h d).preserves _
    let e : (L.lan.obj F).obj d ≅ colimit (CostructuredArrow.proj L d ⋙ F) :=
      L.leftKanExtensionObjIsoColimit F d
    let e' : (L.lan.obj F').obj d ≅ colimit (CostructuredArrow.proj L d ⋙ F') :=
      L.leftKanExtensionObjIsoColimit F' d
    have key : (L.lan.map α).app d = e.hom ≫
        colim.map (Functor.whiskerLeft (CostructuredArrow.proj L d) α) ≫ e'.inv := by
      rw [← Iso.inv_comp_eq]
      apply colimit.hom_ext
      intro f
      have hu := congr_app (L.lanUnit.naturality α) f.left
      simp only [Functor.id_obj, Functor.comp_obj, Functor.whiskeringLeft_obj_obj, Functor.id_map,
        NatTrans.comp_app, Functor.comp_map, Functor.whiskeringLeft_obj_map,
        Functor.whiskerLeft_app] at hu
      have h1 : colimit.ι _ f ≫ e.inv =
          (L.leftKanExtensionUnit F).app f.left ≫ (L.lan.obj F).map f.hom :=
        L.ι_leftKanExtensionObjIsoColimit_inv F d f
      have h2 : colimit.ι (CostructuredArrow.proj L d ⋙ F') f ≫ e'.inv =
          (L.leftKanExtensionUnit F').app f.left ≫ (L.lan.obj F').map f.hom :=
        L.ι_leftKanExtensionObjIsoColimit_inv F' d f
      rw [← Category.assoc, h1, colim_map, ι_colimMap_assoc, Functor.whiskerLeft_app,
        h2]
      have hn := (L.lan.map α).naturality f.hom
      calc _ = (L.lanUnit.app F).app f.left ≫ ((L.lan.obj F).map f.hom ≫ (L.lan.map α).app d) :=
            Category.assoc _ _ _
        _ = (L.lanUnit.app F).app f.left ≫ ((L.lan.map α).app _ ≫ (L.lan.obj F').map f.hom) := by
            rw [hn]
        _ = _ := by
            rw [← Category.assoc, ← hu, Category.assoc]
            rfl
    rw [key]
    infer_instance

/-- The index part of an arrow into a fibre object. -/
def fiberIndex {Y : SmSch} (i : Index Y) (Z : (Object Y)ᵒᵖ) :
    CostructuredArrow (fiberOpens i).op Z ⥤ Discrete (Z.unop.index ⟶ i) where
  obj c := ⟨c.hom.unop.index⟩
  map {c c'} f := Discrete.eqToHom (by
    have := congrArg (fun g => g.unop.index) (CostructuredArrow.w f)
    exact this.symm.trans (Category.comp_id _))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Arrows into fibre objects with a fixed index form a filtered category (intersect opens). -/
instance fiberIndex_isFiltered {Y : SmSch} (i : Index Y) (Z : (Object Y)ᵒᵖ)
    (s : Discrete (Z.unop.index ⟶ i)) : IsFiltered (CostructuredArrow (fiberIndex i Z) s) := by
  have hsub : ∀ {a b : CostructuredArrow (fiberIndex i Z) s} (f g : a ⟶ b), f = g := by
    intro a b f g
    apply CostructuredArrow.hom_ext
    apply CostructuredArrow.hom_ext
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  let mk (V : ((thickening Y).obj i).Opens) (hV : Z.unop.W ≤ (thickening Y).map s.as ⁻¹ᵁ V) :
      CostructuredArrow (fiberIndex i Z) s :=
    CostructuredArrow.mk (Y := CostructuredArrow.mk (Y := op V)
      (show Z.unop ⟶ (fiberOpens i).obj V from ⟨s.as, hV⟩).op) (𝟙 _)
  have hidx : ∀ a : CostructuredArrow (fiberIndex i Z) s, a.left.hom.unop.index = s.as :=
    fun a => Discrete.eq_of_hom a.hom
  have toMk : ∀ (a : CostructuredArrow (fiberIndex i Z) s) (V : ((thickening Y).obj i).Opens)
      (hV : Z.unop.W ≤ (thickening Y).map s.as ⁻¹ᵁ V) (hle : V ≤ a.left.left.unop), Nonempty (a ⟶ mk V hV) :=
    fun a V hV hle => ⟨CostructuredArrow.homMk (CostructuredArrow.homMk (homOfLE hle).op
      (Quiver.Hom.unop_inj (Object.Hom.ext ((Category.comp_id _).trans (hidx a).symm))))
      (Subsingleton.elim _ _)⟩
  refine { nonempty := ⟨mk ⊤ (fun _ _ => trivial)⟩, cocone_objs := ?_, cocone_maps := ?_ }
  · intro a b
    have hV : Z.unop.W ≤ (thickening Y).map s.as ⁻¹ᵁ (a.left.left.unop ⊓ b.left.left.unop) := by
      intro y hy
      refine ⟨?_, ?_⟩
      · have := a.left.hom.unop.over hy
        rw [hidx a] at this
        exact this
      · have := b.left.hom.unop.over hy
        rw [hidx b] at this
        exact this
    exact ⟨mk _ hV, (toMk a _ hV inf_le_left).some, (toMk b _ hV inf_le_right).some, trivial⟩
  · intro a b f g
    exact ⟨b, 𝟙 b, hsub _ _⟩

/-- Colimits over arrows into the fibre split over index maps into filtered colimits (AB4, AB5),
so they preserve monomorphisms. -/
theorem colim_fiber_preservesMonomorphisms (R : Type) [CommRing R] {Y : SmSch} (i : Index Y) (Z : (Object Y)ᵒᵖ) :
    (colim : (CostructuredArrow (fiberOpens i).op Z ⥤ ModuleCat.{0} R) ⥤ _).PreservesMonomorphisms := by
  have h1 : ((fiberIndex i Z).lan : (_ ⥤ ModuleCat.{0} R) ⥤ _).PreservesMonomorphisms :=
    lan_preservesMonomorphisms R _ (fun s => inferInstance)
  have h2 : (colim : (Discrete (Z.unop.index ⟶ i) ⥤ ModuleCat.{0} R) ⥤ _).PreservesMonomorphisms :=
    inferInstance
  exact Functor.PreservesMonomorphisms.of_iso ((fiberIndex i Z).lanCompColimIso (H := ModuleCat.{0} R))

/-- Paper: ADII Equation (8.2.2), p. 18. Restriction to the opens of one thickening preserves injective sheaves,
as its left adjoint (sheafified left Kan extension) preserves monomorphisms. -/
theorem injective_fiber (R : Type) [CommRing R] {Y : SmSch} (i : Index Y)
    (E : Sheaf (zariski Y) (ModuleCat.{0} R)) [Injective E] :
    Injective (((fiberOpens i).sheafPushforwardContinuous (ModuleCat.{0} R)
      (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y)).obj E) := by
  have : ((fiberOpens i).op.lan : (_ ⥤ ModuleCat.{0} R) ⥤ _).PreservesMonomorphisms :=
    lan_preservesMonomorphisms R _ (colim_fiber_preservesMonomorphisms R i)
  have : (Functor.sheafPullbackConstruction.sheafPullback (fiberOpens i) (ModuleCat.{0} R)
      (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y)).PreservesMonomorphisms :=
    have a1 : (sheafToPresheaf (Opens.grothendieckTopology ((thickening Y).obj i).carrier)
      (ModuleCat.{0} R)).PreservesMonomorphisms := inferInstance
    have a2 : (presheafToSheaf (zariski Y) (ModuleCat.{0} R)).PreservesMonomorphisms := inferInstance
    inferInstanceAs ((sheafToPresheaf _ _ ⋙ (fiberOpens i).op.lan ⋙
      presheafToSheaf (zariski Y) (ModuleCat.{0} R)).PreservesMonomorphisms)
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (fiberOpens i) (ModuleCat.{0} R)
    (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y)).map_injective _ ‹_›

section
variable (R : Type) [CommRing R] {Y : SmSch} (i : Index Y)

/-- Paper: ADII Equation (8.2.2), p. 18. The restriction of a sheaf of modules
to all opens of a single thickening. -/
@[expose] def restrictModules :
    Sheaf (zariski Y) (ModuleCat.{0} R) ⥤
      Sheaf (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (ModuleCat.{0} R) :=
  (fiberOpens i).sheafPushforwardContinuous _ _ _

instance restrictModules_additive : (restrictModules R i).Additive := ⟨by intros; rfl⟩

/-- Restriction is exact. It has a left adjoint by continuity and a right
adjoint by cocontinuity. -/
theorem restrictModules_exact : (restrictModules R i).PreservesHomology := by
  let J := Opens.grothendieckTopology ((thickening Y).obj i).carrier
  have : (restrictModules R i).IsLeftAdjoint :=
    ((fiberOpens i).sheafAdjunctionCocontinuous (ModuleCat.{0} R) J (zariski Y)).isLeftAdjoint
  have : (restrictModules R i).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (fiberOpens i)
      (ModuleCat.{0} R) J (zariski Y)).isRightAdjoint
  infer_instance

/-- Injectives of the total module category remain injective over the fibre. -/
theorem restrictModules_injectives : (restrictModules R i).PreservesInjectiveObjects where
  injective_obj {E} _hE := injective_fiber R i E

end

end Masullo.ADII.Site.AffineFibres
