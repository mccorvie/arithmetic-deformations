module

public import Masullo.ArithmeticDeformations.II.Sec8c
public import Masullo.GeneralBases.Sec6
public import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.TrivialDividedPowers
import Masullo.ArithmeticDeformations.II.Sec8d_Imports

/-! Derived sections of the labelled site and its first parameter level. -/

public section
noncomputable section
namespace Masullo.ADII.Site
open CategoryTheory Limits AlgebraicGeometry Opposite Descent Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "SmSch" => smoothSchemes.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Equation (8.2.1), p. 18. Forget multiplication but retain the action
of the completed base on the finite and open coefficient algebras. -/
@[expose] def modules : CommAlgCat.{0} Sh ⥤ ModuleCat.{0} Sh where
  obj B := ModuleCat.of Sh B
  map f := ModuleCat.ofHom f.hom.toLinearMap

/-- Paper: Theorem 8.2.1, p. 18. The underlying completed-base modules of open
sections satisfy descent for the topology of Definition 8.1.2. -/
theorem modules_isSheaf (Y : SmSch) : Presheaf.IsSheaf (zariski Y) (openAlgebras Y ⋙ modules) := by
  obtain ⟨e, -⟩ := openAlgebras_spec Y
  have hr : Presheaf.IsSheaf (zariski Y) (rings Y ⋙ forget CommRingCat) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ (rings_isSheaf Y)
  have e' : (openAlgebras Y ⋙ modules) ⋙ forget (ModuleCat.{0} Sh) ≅ rings Y ⋙ forget CommRingCat :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) ≪≫
      Functor.isoWhiskerRight e (forget CommRingCat)
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := forget (ModuleCat.{0} Sh))]
  exact (Presheaf.isSheaf_of_iso_iff e').2 hr

/-- Paper: Equation (8.2.2), p. 18. A nonnegative injective resolution of the
structure sheaf as a sheaf of completed-base modules. -/
theorem exists_resolution (Y : SmSch) :
    let O : Sheaf (zariski Y) (ModuleCat.{0} Sh) := ⟨_, modules_isSheaf Y⟩
    ∃ (I : CochainComplex (Sheaf (zariski Y) (ModuleCat.{0} Sh)) ℕ)
      (u : (CochainComplex.single₀ _).obj O ⟶ I), QuasiIso u ∧ ∀ j, Injective (I.X j) := by
  intro O
  let R : InjectiveResolution O := injectiveResolution O
  exact ⟨R.cocomplex, R.ι, R.quasiIso, R.injective⟩

/-- Paper: Equation (8.2.1), p. 18. Derived sections on the left are computed
by global sections of an injective resolution on the labelled site. -/
def derivedSections (Y : SmSch) : DerivedCategory (ModuleCat.{0} Sh) :=
  let Γ := sheafToPresheaf (zariski Y) (ModuleCat.{0} Sh) ⋙ lim
  let K := (Γ.mapHomologicalComplex (.up ℕ)).obj (exists_resolution Y).choose
  DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)

/-- Paper: Equation (8.2.2), p. 18. Include all opens of a single thickening
in the total site, with identity index and ordinary inclusions. -/
@[expose] def fiberOpens {Y : SmSch} (i : Index Y) : ((thickening Y).obj i).Opens ⥤ Object Y where
  obj V := ⟨i,V⟩
  map g := inclusion i (leOfHom g)
  map_id _ := rfl
  map_comp _ _ := Object.Hom.ext (Category.id_comp (𝟙 i)).symm

/-- Paper: Equation (8.2.2), p. 18. Taking sections on every affine
thickening retains the restriction maps between the abelian groups. -/
@[expose] def fiberSections (Y : SmSch) :=
  sheafToPresheaf (zariski Y) AddCommGrpCat.{0} ⋙ (Functor.whiskeringLeft _ _ _).obj (whole Y).op

instance instFiberSectionsZeroSec8 (Y : SmSch) : (fiberSections Y).PreservesZeroMorphisms where
  map_zero _ _ := rfl

section FiberLimitHelpers

/-- The index of a site object; left adjoint to `whole`. -/
private def indexFunctor (Y : SmSch) : Object Y ⥤ Index Y where
  obj X := X.index
  map f := f.index
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Arrows into a whole thickening are exactly arrows of indices. -/
private def indexWholeAdj (Y : SmSch) : indexFunctor Y ⊣ whole Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := ⟨f, fun _ _ => trivial⟩
          invFun g := g.index
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- Part of (8.2.2): the fibre-section presheaf of an injective sheaf is injective,
since `fiberSections` is right adjoint to sheafified restriction along `indexFunctor`. -/
private theorem injective_fiberSections (Y : SmSch) (E : Sheaf (zariski Y) AddCommGrpCat.{0})
    [Injective E] : Injective ((fiberSections Y).obj E) :=
  ((Adjunction.whiskerLeft (C := AddCommGrpCat.{0}) (indexWholeAdj Y).op).comp
    (sheafificationAdjunction (zariski Y) AddCommGrpCat.{0})).map_injective _ ‹_›

/-- Part of (8.2.2): `whole` is final, so global sections of any complex of
sheaves are the limit of its fibre sections, naturally in degree. -/
private theorem limit_fiberSections (Y : SmSch) (I : CochainComplex (Sheaf (zariski Y) AddCommGrpCat.{0}) ℕ) :
    Nonempty ((((sheafToPresheaf (zariski Y) AddCommGrpCat.{0} ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I) ≅
        (((fiberSections Y ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I)) := by
  have : (whole Y).Final := Functor.final_of_adjunction (indexWholeAdj Y)
  exact ⟨(NatIso.mapHomologicalComplex
    (Functor.isoWhiskerLeft _ (Functor.Initial.limIso (whole Y).op).symm) (.up ℕ)).app I⟩

/-- Basic open covers of one thickening are basic covers of the site. -/
private theorem fiberOpens_coverPreserving {Y : SmSch} (i : Index Y) :
    CoverPreserving (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y) (fiberOpens i) where
  cover_preserve {U S} hS := by
    rw [covering_iff]
    intro x hx
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    exact ⟨V, leOfHom f, hxV, Sieve.image_mem_functorPushforward (fiberOpens i) S hf⟩

/-- Two arrows into a fibre that agree after inclusion factor through the intersection. -/
private theorem fiberOpens_compatiblePreserving.{w} {Y : SmSch} (i : Index Y) :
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
private instance fiberOpens_isContinuous {Y : SmSch} (i : Index Y) :
    (fiberOpens i).IsContinuous (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y) :=
  Functor.isContinuous_of_coverPreserving (fiberOpens_compatiblePreserving i) (fiberOpens_coverPreserving i)


/-- A left Kan extension preserves monomorphisms of abelian presheaves when every
pointwise colimit does. -/
private theorem lan_preservesMonomorphisms {C D : Type} [SmallCategory C] [SmallCategory D] (L : C ⥤ D)
    (h : ∀ d, (colim : (CostructuredArrow L d ⥤ AddCommGrpCat.{0}) ⥤ _).PreservesMonomorphisms) :
    (L.lan : (C ⥤ AddCommGrpCat.{0}) ⥤ _).PreservesMonomorphisms where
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
private noncomputable def fiberIndex {Y : SmSch} (i : Index Y) (Z : (Object Y)ᵒᵖ) :
    CostructuredArrow (fiberOpens i).op Z ⥤ Discrete (Z.unop.index ⟶ i) where
  obj c := ⟨c.hom.unop.index⟩
  map {c c'} f := Discrete.eqToHom (by
    have := congrArg (fun g => g.unop.index) (CostructuredArrow.w f)
    exact this.symm.trans (Category.comp_id _))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Arrows into fibre objects with a fixed index form a filtered category (intersect opens). -/
private instance fiberIndex_isFiltered {Y : SmSch} (i : Index Y) (Z : (Object Y)ᵒᵖ)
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
private theorem colim_fiber_preservesMonomorphisms {Y : SmSch} (i : Index Y) (Z : (Object Y)ᵒᵖ) :
    (colim : (CostructuredArrow (fiberOpens i).op Z ⥤ AddCommGrpCat.{0}) ⥤ _).PreservesMonomorphisms := by
  have h1 : ((fiberIndex i Z).lan : (_ ⥤ AddCommGrpCat.{0}) ⥤ _).PreservesMonomorphisms :=
    lan_preservesMonomorphisms _ (fun s => inferInstance)
  have h2 : (colim : (Discrete (Z.unop.index ⟶ i) ⥤ AddCommGrpCat.{0}) ⥤ _).PreservesMonomorphisms :=
    inferInstance
  exact Functor.PreservesMonomorphisms.of_iso ((fiberIndex i Z).lanCompColimIso (H := AddCommGrpCat.{0}))

/-- Part of (8.2.2): restriction to the opens of one thickening preserves injective sheaves,
as its left adjoint (sheafified left Kan extension) preserves monomorphisms. -/
private theorem injective_fiber {Y : SmSch} (i : Index Y) (E : Sheaf (zariski Y) AddCommGrpCat.{0}) [Injective E] :
    Injective (((fiberOpens i).sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y)).obj E) := by
  have : ((fiberOpens i).op.lan : (_ ⥤ AddCommGrpCat.{0}) ⥤ _).PreservesMonomorphisms :=
    lan_preservesMonomorphisms _ (colim_fiber_preservesMonomorphisms i)
  have : (Functor.sheafPullbackConstruction.sheafPullback (fiberOpens i) AddCommGrpCat.{0}
      (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y)).PreservesMonomorphisms :=
    have a1 : (sheafToPresheaf (Opens.grothendieckTopology ((thickening Y).obj i).carrier)
      AddCommGrpCat.{0}).PreservesMonomorphisms := inferInstance
    have a2 : (presheafToSheaf (zariski Y) AddCommGrpCat.{0}).PreservesMonomorphisms := inferInstance
    inferInstanceAs ((sheafToPresheaf _ _ ⋙ (fiberOpens i).op.lan ⋙
      presheafToSheaf (zariski Y) AddCommGrpCat.{0}).PreservesMonomorphisms)
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (fiberOpens i) AddCommGrpCat.{0}
    (Opens.grothendieckTopology ((thickening Y).obj i).carrier) (zariski Y)).map_injective _ ‹_›

end FiberLimitHelpers

/-- Paper: Equation (8.2.2), p. 18. Derived sections are the derived limit of
the Zariski derived sections. On a single injective resolution, restriction
to each fibre is injective, the diagram of fibre sections in each degree is
injective, and its limit complex is the global-sections complex. -/
theorem fiber_limits (Y : SmSch) (E : Sheaf (zariski Y) AddCommGrpCat.{0}) :
    ∃ (I : CochainComplex (Sheaf (zariski Y) AddCommGrpCat.{0}) ℕ)
      (u : (CochainComplex.single₀ _).obj E ⟶ I), QuasiIso u ∧ (∀ j, Injective (I.X j)) ∧
      (∀ j, Injective ((fiberSections Y).obj (I.X j))) ∧
      (∀ (i : Index Y) j,
        let J := Opens.grothendieckTopology ((thickening Y).obj i).carrier
        ∃ hs : Presheaf.IsSheaf J ((fiberOpens i).op ⋙ (I.X j).obj),
          Injective (⟨_, hs⟩ : Sheaf J AddCommGrpCat.{0})) ∧
      Nonempty ((((sheafToPresheaf (zariski Y) AddCommGrpCat.{0} ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I) ≅
        (((fiberSections Y ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I)) := by
  let R : InjectiveResolution E := injectiveResolution E
  refine ⟨R.cocomplex, R.ι, R.quasiIso, R.injective, fun j => injective_fiberSections Y _,
    fun i j => ⟨_, injective_fiber i (R.cocomplex.X j)⟩, limit_fiberSections Y _⟩

/-- Paper: Theorem 8.2.1, p. 18. The §7 global étale algebra represents coherent
cones to the discrete finite chart algebras. This is the multiplicative
total-site formula (8.2.2) on the structure sheaf. -/
theorem algebra_sections {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T) (Y : SmSch) :
    IsHomotopyLimit weakEquivalences (finiteDiagram Y ⋙ M.embed) (G.value.obj (op Y)) := by sorry

/-- Paper: Theorem 8.2.1, p. 18. The underlying comparison identifies the two
actual derived global section objects. -/
theorem site_etale (Y : SmSch) : Nonempty (derivedSections Y ≅ etaleSections Y cochains) := by sorry

/-- Paper: Theorem 8.2.1, p. 18. Normalizing any one finite generating stage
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

/-- Paper: Theorem 8.2.1, p. 18. Restricting the chart diagram to an open of Y
computes the value of the same étale hypersheaf on that open. -/
theorem open_sections {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)
    (Y : SmSch) (U : Y.obj.Opens) (hu : smoothSchemes U.toScheme) :
    let P : ObjectProperty (Index Y) := fun i => i.U.val ≤ U
    IsHomotopyLimit weakEquivalences (P.ι.op ⋙ finiteDiagram Y ⋙ M.embed)
      (G.value.obj (op ⟨_, hu⟩)) := by sorry

/-- Paper: Theorem 8.2.1, p. 18. The restriction to m = 1 retains all
factorial precisions, all simplex operators and the basic open covers. -/
@[expose] def firstLevel (Y : SmSch) : ObjectProperty (Object Y) := fun X => X.index.m = 1

/-- Paper: Theorem 8.2.1, p. 18. Basic covers of a first-level object are
already on the first level, so the structure rings restrict as a sheaf. -/
theorem first_isSheaf (Y : SmSch) :
    let i := (firstLevel Y).ι
    Presheaf.IsSheaf (i.inducedTopology (zariski Y))
      (i.op ⋙ rings Y ⋙ forget₂ _ RingCat ⋙ forget₂ _ AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{1}) := by
  intro i
  have h0 := Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ CommRingCat RingCat) (rings_isSheaf Y)
  have h1 := Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ RingCat AddCommGrpCat) h0
  have h2 := Presheaf.isSheaf_comp_of_isSheaf _ _ AddCommGrpCat.uliftFunctor.{1} h1
  exact Functor.op_comp_isSheaf i _ (zariski Y) ⟨_, h2⟩

/-- Paper: Theorem 8.2.1, p. 18. Abelian groups on the first-level site
admit sheafification in the universe of the classical site. -/
theorem first_sheafify (Y : SmSch) :
    HasSheafify ((firstLevel Y).ι.inducedTopology (zariski Y)) AddCommGrpCat.{1} :=
  hasSheafifyEssentiallySmallSite.{0, 1, 0, 2, 1} _ _

/-- Paper: Theorem 8.2.1, p. 18. At m = 1 the structure sheaf computes the
derived sections of the classical crystalline structure crystal over the
integers with the zero divided power ideal. Both sides live in D⁺(Ab). -/
theorem first_classical (Y : SmSch) (H : GlobalCris.Situation.{0})
    (_ : H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ))) (_ : H.X ≅ Y.obj) :
    let J := (firstLevel Y).ι.inducedTopology (zariski Y)
    letI : HasSheafify J AddCommGrpCat.{1} := first_sheafify Y
    let O : Sheaf J AddCommGrpCat.{1} := ⟨_, first_isSheaf Y⟩
    ∃ (I : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℕ)
      (u : (CochainComplex.single₀ _).obj O ⟶ I), QuasiIso u ∧ (∀ j, Injective (I.X j)) ∧
      Nonempty ((GlobalCris.toDerivedPlus _).obj
        (((sheafToPresheaf J AddCommGrpCat.{1} ⋙ lim).mapHomologicalComplex (.up ℕ)).obj I) ≅
        (GlobalCris.crystallineSections H).obj (GlobalCris.structureCrystal H)) := by sorry

section PointWitnessHelpers

/-- A nontrivial open structure algebra forces nonzero derived sections: the unit
section `1` is a cocycle of the global-sections complex whose image in `H⁰` is nonzero. -/
private theorem derivedSections_not_isZero (Y : SmSch) (X : Object Y)
    [Nontrivial ((openAlgebras Y).obj (op X))] : ¬ IsZero (derivedSections Y) := by
  intro hz
  let Γ := sheafToPresheaf (zariski Y) (ModuleCat.{0} Sh) ⋙ lim
  obtain ⟨u, hq, -⟩ := (exists_resolution Y).choose_spec
  let I := (exists_resolution Y).choose
  let K := (Γ.mapHomologicalComplex (.up ℕ)).obj I
  have hK : K.ExactAt 0 := by
    have h1 : (K.extend ComplexShape.embeddingUpNat).ExactAt 0 := by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact ((DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0).map_isZero hz).of_iso
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _).symm
    exact (HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).mp h1
  let R : InjectiveResolution (⟨_, modules_isSheaf Y⟩ : Sheaf (zariski Y) (ModuleCat.{0} Sh)) :=
    { cocomplex := I, ι := u, quasiIso := hq, injective := (exists_resolution Y).choose_spec.choose_spec.2 }
  have : Mono (R.ι.f 0) := mono_of_isLimit_fork R.isLimitKernelFork
  have hm : Mono (Γ.map (u.f 0)) := Functor.map_mono Γ (R.ι.f 0)
  let c : Cone (openAlgebras Y ⋙ modules) :=
    { pt := ModuleCat.of Sh Sh
      π := { app := fun Z => ModuleCat.ofHom (Algebra.linearMap Sh ((openAlgebras Y).obj Z))
             naturality := fun Z Z' f => by
               ext
               exact (((openAlgebras Y).map f).hom.commutes 1).symm } }
  let φ : ModuleCat.of Sh Sh ⟶ K.X 0 := limit.lift _ c ≫ Γ.map (u.f 0)
  have hd : φ ≫ K.d 0 1 = 0 := by
    have h := R.ι_f_zero_comp_complex_d
    simp only [φ, K, Functor.mapHomologicalComplex_obj_d, Category.assoc, ← Functor.map_comp]
    change limit.lift _ c ≫ Γ.map (u.f 0 ≫ I.d 0 1) = 0
    rw [h, Functor.map_zero, comp_zero]
  have hex := (HomologicalComplex.exactAt_iff' K 0 0 1 (by simp) (by simp)).mp hK
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex (φ 1) (by
    change (φ ≫ K.d 0 1) 1 = 0
    rw [hd]; rfl)
  have h0 : φ 1 = 0 := by
    rw [← hy]
    change (K.d 0 0) y = 0
    rw [K.shape 0 0 (by simp)]; rfl
  have hinj : Function.Injective (Γ.map (u.f 0)) := (ModuleCat.mono_iff_injective _).mp hm
  have h1 : limit.lift _ c (1 : Sh) = 0 := hinj (by
    change φ 1 = _
    rw [h0, map_zero])
  have h2 := congrArg (limit.π (openAlgebras Y ⋙ modules) (op X)) h1
  rw [← ModuleCat.comp_apply, limit.lift_π, map_zero] at h2
  have h3 : (algebraMap Sh ((openAlgebras Y).obj (op X)) 1 : (openAlgebras Y).obj (op X)) = 0 := h2
  rw [map_one] at h3
  exact one_ne_zero h3

private theorem pointPdFromZero {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (γ : DividedPowers I) (δ : DividedPowers J)
    (f : A →+* B) (h : I = ⊥) : γ.IsDPMorphism δ f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

/-- The integral point over the integers with the zero divided power ideal. -/
private def pointBase : GlobalCris.Situation.{0} where
  S := Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ))
  X := Spec (CommRingCat.of ℤ)
  f := 𝟙 _
  extends_pd V U h := by
    let X := Spec (CommRingCat.of ℤ)
    let A := (Crystalline.trivialDividedPowerScheme X).dividedPowers.toDividedPowerRing (op V.1)
    let f := ((𝟙 X : X ⟶ X).appLE V.1 U.1 h).hom
    have hA : A.ideal = ⊥ :=
      SheafOfModules.Submodule.bot_obj _ _
    have he : A.ideal.map f = ⊥ := (congrArg (Ideal.map f) hA).trans Ideal.map_bot
    let δ : DividedPowers (A.ideal.map f) := he.symm ▸ dividedPowersBot _
    change A.dividedPowers.Extends f
    exact ⟨δ, pointPdFromZero _ _ f hA⟩

/-- The integral point as a smooth integral scheme. -/
private def pointScheme : SmSch :=
  ⟨Spec (CommRingCat.of ℤ), by
    change Smooth (specZIsTerminal.from _)
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (𝟙 _)]
    infer_instance⟩

private def pointTop : pointScheme.obj.affineOpens := ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of ℤ))⟩

/-- Some index of the point, on the whole affine with any generating set. -/
private def pointIndex : Index pointScheme :=
  ⟨pointTop,
    Classical.choice (generatingSets_filtered ⟨_, smooth_open pointScheme pointTop⟩).nonempty,
    SimplexCategory.mk 0, 1, 1⟩

/-- The whole thickening of the point index has a nonzero algebra of sections. -/
private theorem point_nontrivial : Nontrivial ((openAlgebras pointScheme).obj (op ⟨pointIndex, ⊤⟩)) := by
  obtain ⟨e, -⟩ := openAlgebras_spec pointScheme
  have : Nonempty (pointScheme.obj : Scheme) := inferInstanceAs (Nonempty (PrimeSpectrum ℤ))
  have : Nonempty ↥(pointTop.val) := by
    obtain ⟨x⟩ := ‹Nonempty (pointScheme.obj : Scheme)›
    exact ⟨⟨x, trivial⟩⟩
  have h1 : Nontrivial pointIndex.stage.A.obj := inferInstanceAs (Nontrivial Γ(pointScheme.obj, ⊤))
  have h2 : Nontrivial pointIndex.stage.ring :=
    pointIndex.stage.augmentation_surjective.nontrivial
  have h3 : Nonempty ((thickening pointScheme).obj pointIndex) :=
    inferInstanceAs (Nonempty (PrimeSpectrum pointIndex.stage.ring))
  let X : Object pointScheme := ⟨pointIndex, ⊤⟩
  have h4 : Nonempty ↥(⊤ : X.W.toScheme.Opens) := by
    obtain ⟨x⟩ := h3
    exact ⟨⟨⟨x, trivial⟩, trivial⟩⟩
  have h5 : Nontrivial ((rings pointScheme).obj (op X)) := inferInstanceAs (Nontrivial Γ(X.W.toScheme, ⊤))
  exact (e.app (op X)).commRingCatIsoToRingEquiv.surjective.nontrivial

end PointWitnessHelpers

/-- Paper: Theorem 8.2.1, p. 18. On the integral point the multiplicative
limit and the injective-resolution calculation have nonzero underlying sections;
the first-level comparison has the classical integral base as an instance. -/
theorem point_sections_witness : ∃ (M : DiscreteModel) (T : Totalization M) (G : GlobalModel T)
    (Y : SmSch) (H : GlobalCris.Situation.{0}) (_ : Y.obj ≅ Spec (CommRingCat.of ℤ)),
    H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)) ∧ Nonempty (H.X ≅ Y.obj) ∧
    ¬ IsZero (derivedSections Y) ∧
    IsHomotopyLimit weakEquivalences (finiteDiagram Y ⋙ M.embed) (G.value.obj (op Y)) := by
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨G⟩ := globalization T
  have := point_nontrivial
  exact ⟨M, T, G, pointScheme, pointBase, Iso.refl _, rfl, ⟨Iso.refl _⟩,
    derivedSections_not_isZero pointScheme ⟨pointIndex, ⊤⟩, algebra_sections G pointScheme⟩

end Masullo.ADII.Site
