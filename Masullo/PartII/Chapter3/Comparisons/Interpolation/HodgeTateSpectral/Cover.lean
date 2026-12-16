module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagram
public import StacksFrontier.Topology.Sheaves.Modules.DeRhamExistence
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicGlobalSections
import StacksFrontier.Algebra.Homology.RightDerivedEdgeIso
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.RestrictScalarsCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Evaluation
import StacksFrontier.Topology.Sheaves.Modules.Skyscraper
import StacksFrontier.Topology.Sheaves.Modules.Colimits

/-!
# Descent along a family of opens with filtered refinements at each point

The opens need not form a basis. In particular one can take the inverse
images of charts along an arbitrary morphism. We only need the limit over
this family. The point functors and the product of stalks below are from
the private proof of chart descent in ADIV §3 (Sec3, lines 3818–4030 and
4111–4135). Here we prove acyclicity for the limit itself, for any sheaf
of rings and any restriction of its global scalars.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.HodgeTateSpectral
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Classical
attribute [local instance] HasDerivedCategory.standard diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

universe u

section Glue
variable {Y : TopCat.{u}} {I : Type u} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)

private theorem glue (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : TopCat.Sheaf AddCommGrpCat.{u} Y)
    (s : ∀ i, M.obj.obj (r.obj i))
    (hs : ∀ {i j : I} (a : i ⟶ j), M.obj.map (r.map a) (s i) = s j) :
    ∃! x : M.obj.obj (op ⊤), ∀ i, M.obj.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op x =
      s i := by
  let U := fun i => (r.obj i).unop
  have hc : ⊤ ≤ iSup U := by
    intro x _
    obtain ⟨i, hi⟩ := (hf x).nonempty.some
    exact (le_iSup U i) hi
  apply M.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hc s
  intro i j
  let V := U i ⊓ U j
  let B := {k : I // i ≤ k ∧ j ≤ k}
  let L : B → Opens Y := fun k => U k.val
  have hl (k : B) : L k ≤ V := le_inf (leOfHom (r.map (homOfLE k.property.1)).unop)
    (leOfHom (r.map (homOfLE k.property.2)).unop)
  have hcov : V ≤ iSup L := by
    intro x hx
    obtain ⟨k, a, b, _⟩ := (hf x).cocone_objs ⟨i, hx.1⟩ ⟨j, hx.2⟩
    exact (le_iSup L ⟨k.val, leOfHom a, leOfHom b⟩) k.property
  apply M.eq_of_locally_eq' L V (fun k => homOfLE (hl k)) hcov
  intro k
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← M.obj.map_comp]
  exact (hs (homOfLE k.property.1)).trans (hs (homOfLE k.property.2)).symm

end Glue

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section

open TopologicalSpace

variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]

section
variable {B : Type u} [SmallCategory B] (p : B ⥤ (Opens Y)ᵒᵖ)

/-- Discontinuous sections of a family of modules, evaluated on the opens of a diagram. -/
private def pointSections (R : Type u) [CommRing R] :
    (Discrete Y ⥤ ModuleCat.{u} R) ⥤ B ⥤ ModuleCat.{u} R where
  obj M :=
    { obj := fun c => ModuleCat.of R ((x : Y) → PLift (x ∈ (p.obj c).unop) → M.obj ⟨x⟩)
      map := fun {_ _} i => ModuleCat.ofHom
        { toFun := fun s x h => s x ⟨leOfHom (p.map i).unop h.down⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun s x h => g.app ⟨x⟩ (s x h)
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem pointSections_epi (R : Type u) [CommRing R] :
    (pointSections p R).PreservesEpimorphisms where
  preserves {M M'} g hg := by
    rw [NatTrans.epi_iff_epi_app']
    intro c
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro s
    choose t ht using fun (x : Y) (h : PLift (x ∈ (p.obj c).unop)) =>
      (ModuleCat.epi_iff_surjective (g.app ⟨x⟩)).mp inferInstance (s x h)
    exact ⟨t, funext fun x => funext fun h => ht x h⟩

end

private def throughPoint (x : Y) : {c : C // x ∈ (r.obj c).unop} ⥤ C where
  obj c := c.val
  map i := homOfLE (leOfHom i)

/-- The family of colimits over charts containing each point. -/
private def pointGerms : (C ⥤ ModuleCat.{u} R) ⥤ Discrete Y ⥤ ModuleCat.{u} R where
  obj D := Discrete.functor fun x => colimit (throughPoint r x ⋙ D)
  map g := Discrete.natTrans fun x => colim.map (Functor.whiskerLeft (throughPoint r x.as) g)
  map_id D := NatTrans.ext (funext fun x => by
    change colim.map (Functor.whiskerLeft _ (𝟙 D)) = 𝟙 _
    exact colim.map_id _)
  map_comp g h := NatTrans.ext (funext fun x => by
    change colim.map (Functor.whiskerLeft (throughPoint r x.as) (g ≫ h)) = _ ≫ _
    rw [Functor.whiskerLeft_comp, Functor.map_comp]
    rfl)

variable {R}
private def pointLift {D : C ⥤ ModuleCat.{u} R} {M : Discrete Y ⥤ ModuleCat.{u} R}
    (g : (pointGerms r R).obj D ⟶ M) : D ⟶ (pointSections r R).obj M where
  app c := ModuleCat.ofHom
    { toFun := fun s x h =>
        (colimit.ι (throughPoint r x ⋙ D) ⟨c, h.down⟩ ≫ g.app ⟨x⟩) s
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
  naturality c d i := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => funext fun x => funext fun h => ?_
    let j : (⟨c, leOfHom (r.map i).unop h.down⟩ : {c : C // x ∈ (r.obj c).unop}) ⟶
        ⟨d, h.down⟩ := homOfLE (leOfHom i)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (colimit.w_assoc (throughPoint r x ⋙ D) j (g.app ⟨x⟩))) s

private def pointCocone {D : C ⥤ ModuleCat.{u} R} {M : Discrete Y ⥤ ModuleCat.{u} R}
    (g : D ⟶ (pointSections r R).obj M) (x : Y) : Cocone (throughPoint r x ⋙ D) where
  pt := M.obj ⟨x⟩
  ι :=
    { app := fun c => ModuleCat.ofHom
        { toFun := fun s => g.app c.val s x ⟨c.property⟩
          map_add' := fun a b => congrFun (congrFun (map_add (g.app c.val).hom a b) x) _
          map_smul' := fun a b => congrFun (congrFun (map_smul (g.app c.val).hom a b) x) _ }
      naturality := by
        intro c d i
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun s => ?_
        exact congrFun (congrFun (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          (g.naturality ((throughPoint r x).map i))) s) x) ⟨d.property⟩ }

variable (R)
/-- Taking germs at all points is left adjoint to the product of skyscrapers. -/
private def pointAdj : pointGerms r R ⊣ pointSections r R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun D M =>
        { toFun := pointLift r
          invFun := fun g => Discrete.natTrans fun x =>
            colimit.desc _ (pointCocone r g x.as)
          left_inv := by
            intro g
            refine NatTrans.ext (funext fun x => ?_)
            change colimit.desc _ (pointCocone r (pointLift r g) x.as) = g.app x
            apply colimit.hom_ext
            intro c
            rw [colimit.ι_desc]
            rfl
          right_inv := by
            intro g
            refine NatTrans.ext (funext fun c => ModuleCat.hom_ext
              (LinearMap.ext fun s => funext fun x => funext fun h => ?_))
            exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
              (colimit.ι_desc (pointCocone r g x) ⟨c, h.down⟩)) s }
      homEquiv_naturality_left_symm := by
        intro D E M a g
        refine NatTrans.ext (funext fun x => ?_)
        change colimit.desc _ (pointCocone r (a ≫ g) x.as) =
          colim.map (Functor.whiskerLeft (throughPoint r x.as) a) ≫ colimit.desc _ (pointCocone r g x.as)
        apply colimit.hom_ext
        intro c
        erw [colimit.ι_desc, colimit.ι_map_assoc, colimit.ι_desc]
        rfl
      homEquiv_naturality_right := by
        intro D M M' g a
        rfl }

private theorem pointGerms_mono (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop}) :
    (pointGerms r R).PreservesMonomorphisms where
  preserves {D E} g hg := by
    rw [NatTrans.mono_iff_mono_app']
    intro x
    let := hf x.as
    have : Mono (Functor.whiskerLeft (throughPoint r x.as) g) :=
      (NatTrans.mono_iff_mono_app' _ _).mpr fun j => inferInstanceAs (Mono (g.app j.val))
    have : PreservesFiniteLimits (colim (J := {c : C // x.as ∈ (r.obj c).unop})
        (C := ModuleCat.{u} R)) := by infer_instance
    exact inferInstanceAs (Mono (colim.map (Functor.whiskerLeft (throughPoint r x.as) g)))

end

section

open TopologicalSpace AlgebraicGeometry.SheafOfModules
variable {Y : TopCat.{u}}

/-- The product of skyscrapers on a family of abelian groups. -/
private def allSections (M : Y → AddCommGrpCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} Y where
  obj :=
    { obj := fun U => AddCommGrpCat.of ((x : Y) → PLift (x ∈ U.unop) → M x)
      map := fun i => AddCommGrpCat.ofHom
        { toFun := fun s x h => s x ⟨leOfHom i.unop h.down⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι U s hs
    have h (x : Y) (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j) :
        s i x ⟨hi⟩ = s j x ⟨hj⟩ := congrFun (congrFun (hs i j) x) ⟨⟨hi, hj⟩⟩
    refine ⟨fun x hx => s _ x ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩,
      fun i => funext fun x => funext fun hx => h x _ _ _ hx.down, ?_⟩
    exact fun t ht => funext fun x => funext fun hx =>
      congrFun (congrFun (ht _) x) ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩

variable (O : TopCat.Sheaf RingCat.{u} Y) (M : _root_.SheafOfModules.{u} O)

private def germsSheaf : TopCat.Sheaf AddCommGrpCat.{u} Y :=
  allSections (fun x => AddCommGrpCat.of (stalkObj O x M))

@[instance_reducible] private def germsAction (U : (Opens Y)ᵒᵖ) :
    Module (O.obj.obj U) ((germsSheaf O M).obj.obj U) :=
  letI (x : Y) : Module (O.obj.obj U) (PLift (x ∈ U.unop) → stalkObj O x M) :=
    skyscraperModule O x (stalkObj O x M) U
  Pi.module Y (fun x => PLift (x ∈ U.unop) → stalkObj O x M) (O.obj.obj U)

/-- All families of germs, with the scalar action through the individual germ maps. -/
private def germProduct : _root_.SheafOfModules.{u} O :=
  letI := germsAction O M
  { val := PresheafOfModules.ofPresheaf (germsSheaf O M).obj (fun {_ _} i r s =>
      funext fun x => funext fun h => congrArg
        (fun t : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y) O.obj x =>
          t • (s x ⟨leOfHom i.unop h.down⟩ : stalkObj O x M))
        (TopCat.Presheaf.germ_res_apply O.obj i.unop x h.down r).symm)
    isSheaf := (germsSheaf O M).property }

private def allGerms : M ⟶ germProduct O M where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun s x h => (TopCat.Presheaf.germ M.val.presheaf U.unop x h.down).hom s
          map_zero' := funext fun _ => funext fun _ => map_zero _
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }
      naturality := by
        intro U V i
        ext s
        exact funext fun x => funext fun h =>
          TopCat.Presheaf.germ_res_apply M.val.presheaf i.unop x h.down s }
    (fun U a s => funext fun x => funext fun h => germ_hom_smul O x M.val U.unop h.down a s)

/-- Sections of a sheaf are determined by their germs. -/
private theorem allGerms_mono : Mono (allGerms O M) where
  right_cancellation {D} g h e := by
    apply _root_.SheafOfModules.hom_ext
    apply PresheafOfModules.Hom.ext
    ext U s
    let S : TopCat.Sheaf AddCommGrpCat.{u} Y := (_root_.SheafOfModules.toSheaf _).obj M
    apply TopCat.Presheaf.section_ext S U.unop
    intro x hx
    exact congrFun (congrFun (congrArg (fun t => t.val.app U s) e) x) ⟨hx⟩

end

open TopologicalSpace AlgebraicGeometry.SheafOfModules in
private theorem germProduct_restrict {Y : TopCat.{u}} (O : TopCat.Sheaf RingCat.{u} Y)
    (M : _root_.SheafOfModules.{u} O) {R : Type u} [CommRing R] (φ : R →+* O.obj.obj (op ⊤)) :
    ∃ D : Discrete Y ⥤ ModuleCat.{u} R, Nonempty
      (((PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).obj
        (germProduct O M).val ⋙ ModuleCat.restrictScalars φ) ≅
          (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D) := by
  let D : Discrete Y ⥤ ModuleCat.{u} R := Discrete.functor fun x =>
    (ModuleCat.restrictScalars ((TopCat.Presheaf.germ O.obj ⊤ x trivial).hom.comp φ)).obj
      (stalkObj O x M)
  let F := (PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).obj
        (germProduct O M).val ⋙ ModuleCat.restrictScalars φ
  let t : F ⟶ (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D :=
    { app := fun U => ModuleCat.ofHom (X := F.obj U)
        (Y := ((pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj D).obj U)
        { toFun := fun s => s
          map_add' := fun _ _ => rfl
          map_smul' := fun a s => funext fun x => funext fun h =>
            congrArg (fun z : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y) O.obj x =>
              z • (s x h : stalkObj O x M))
              (TopCat.Presheaf.germ_res_apply O.obj (homOfLE (le_top : U.unop ≤ ⊤)) x h.down (φ a)) }
      naturality := fun _ _ _ => rfl }
  have ht (U) : IsIso (t.app U) := (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
  have := NatIso.isIso_of_isIso_app t
  exact ⟨D, ⟨asIso t⟩⟩

variable {Y : TopCat.{u}} {I : Type u} [Preorder I] (r : I ⥤ (Opens Y)ᵒᵖ)
    {R : Type u} [CommRing R]

private def restrictionCone (F : (Opens Y)ᵒᵖ ⥤ ModuleCat.{u} R) : Cone (r ⋙ F) where
  pt := F.obj (op ⊤)
  π :=
    { app := fun i => F.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op
      naturality := by
        intro i j a
        erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← F.map_comp]
        rfl }

private theorem restriction_iso (F : (Opens Y)ᵒᵖ ⥤ ModuleCat.{u} R)
    (h : ∀ s : ∀ i, F.obj (r.obj i),
      (∀ {i j : I} (a : i ⟶ j), F.map (r.map a) (s i) = s j) →
      ∃! x : F.obj (op ⊤), ∀ i, F.map (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op x = s i) :
    IsIso (limit.lift _ (restrictionCone r F)) := by
  have hl : IsLimit (restrictionCone r F) := by
    apply isLimitOfReflects (forget (ModuleCat.{u} R))
    apply Nonempty.some
    apply (Types.isLimit_iff _).mpr
    intro s hs
    obtain ⟨x, hx, hu⟩ := h s (fun a => hs a)
    exact ⟨x, fun i => hx i, fun y hy => hu y (fun i => hy i)⟩
  exact (hl.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom

private theorem restrict_natural {F G : (Opens Y)ᵒᵖ ⥤ ModuleCat.{u} R} (a : F ⟶ G) :
    a.app (op ⊤) ≫ limit.lift _ (restrictionCone r G) =
      limit.lift _ (restrictionCone r F) ≫ lim.map (Functor.whiskerLeft r a) := by
  apply limit.hom_ext
  intro i
  erw [Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc]
  exact (a.naturality _).symm

private theorem epi_square {D : Type*} [Category* D] {I J K L : D}
    (a : I ⟶ J) (b : J ⟶ L) (c : I ⟶ K) (d : K ⟶ L)
    (h : a ≫ b = c ≫ d) (hc : Epi c) (hd : IsIso d) : Epi b := epi_of_epi_fac h

private theorem pointSections_lim_epi (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (R : Type u) [CommRing R] :
    (pointSections r R ⋙ lim).PreservesEpimorphisms where
  preserves {M M'} a ha := by
    let F := pointSections (𝟭 (Opens Y)ᵒᵖ) R
    have : F.PreservesEpimorphisms := pointSections_epi _ _
    have : IsIso (limit.lift _ (restrictionCone r (F.obj M'))) := by
      apply restriction_iso
      let H := allSections (Y := Y) fun x => AddCommGrpCat.of (M'.obj ⟨x⟩)
      exact fun s hs => glue r hf H s (fun a => hs a)
    have he : Epi ((F.map a).app (op ⊤)) := inferInstance
    exact epi_square _ _ _ _ (restrict_natural r (F.map a)).symm he this

private theorem pointSections_acyclic (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : Discrete Y ⥤ ModuleCat.{u} R) :
    lim.rightAcyclic ((pointSections r R).obj M) := by
  let P := pointSections r R
  have : P.IsRightAdjoint := (pointAdj r R).isRightAdjoint
  have : P.Additive := P.additive_of_preserves_binary_products
  have : P.PreservesEpimorphisms := pointSections_epi r R
  have : (P ⋙ lim).PreservesEpimorphisms := pointSections_lim_epi r hf R
  have := P.preservesHomology_of_preservesEpis_and_kernels
  have := (P ⋙ lim).preservesHomology_of_preservesEpis_and_kernels
  have := P.preservesFiniteColimits_of_preservesHomology
  have := (P ⋙ lim).preservesFiniteColimits_of_preservesHomology
  have := pointGerms_mono r R hf
  have : P.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pointAdj r R)
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived lim (P.obj M)).mpr
  intro n hn
  have := Stacks.Cohomology.RightDerivedEdgeIso.isIso_edge_app P lim M n
    (fun q hq _ => P.isZero_rightDerived_of_exact M q hq)
  exact IsZero.of_iso ((P ⋙ lim).isZero_rightDerived_of_exact M n hn)
    (asIso ((Stacks.Cohomology.RightDerivedEdge.edge P lim n).app M))

variable (O : TopCat.Sheaf RingCat.{u} Y) (φ : R →+* O.obj.obj (op ⊤))

/-- Evaluate a sheaf on an indexed family of opens and restrict scalars
via a homomorphism to global sections of the ring sheaf. -/
@[expose] public def coverEvaluation :
    _root_.SheafOfModules.{u} O ⥤ I ⥤ ModuleCat.{u} R :=
  SheafOfModules.forget _ ⋙ PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    isTerminalTop.op ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars φ) ⋙
      (Functor.whiskeringLeft _ _ _).obj r

/-- Gluing on an indexed family of opens whose indices through each point
are filtered computes global sections, naturally in the sheaf. -/
public def coverLimitIso (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop}) :
    (_root_.SheafOfModules.evaluation O (op ⊤) ⋙ ModuleCat.restrictScalars φ) ≅
      coverEvaluation r O φ ⋙ lim := by
  let F := SheafOfModules.forget O ⋙ PresheafOfModules.forgetToPresheafModuleCat (op ⊤)
    isTerminalTop.op ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars φ)
  have hi (M : _root_.SheafOfModules.{u} O) : IsIso (limit.lift _ (restrictionCone r (F.obj M))) := by
    apply restriction_iso
    let H := (_root_.SheafOfModules.toSheaf _).obj M
    exact fun s hs => glue r hf H s (fun a => hs a)
  let e (M : _root_.SheafOfModules.{u} O) :
      (ModuleCat.restrictScalars φ).obj (M.val.obj (op ⊤)) ≅ (F.obj M).obj (op ⊤) :=
    (ModuleCat.restrictScalars φ).mapIso
      (ModuleCat.restrictScalarsId'App (O.obj.map (𝟙 (op ⊤))).hom
        (by rw [O.obj.map_id]; rfl) (M.val.obj (op ⊤))).symm
  refine NatIso.ofComponents
    (fun M => e M ≪≫ @asIso _ _ _ _ (limit.lift _ (restrictionCone r (F.obj M))) (hi M)) ?_
  intro M N a
  have h : (_root_.SheafOfModules.evaluation O (op ⊤) ⋙ ModuleCat.restrictScalars φ).map a ≫
      (e N).hom = (e M).hom ≫ (F.map a).app (op ⊤) := rfl
  change _ ≫ (e N).hom ≫ limit.lift _ (restrictionCone r (F.obj N)) =
    ((e M).hom ≫ limit.lift _ (restrictionCone r (F.obj M))) ≫ _
  erw [← Category.assoc, h, Category.assoc, restrict_natural, Category.assoc]
  rfl


private theorem germProduct_acyclic (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : _root_.SheafOfModules.{u} O) :
    lim.rightAcyclic ((coverEvaluation r O φ).obj (germProduct O M)) := by
  obtain ⟨D, ⟨e⟩⟩ := germProduct_restrict O M φ
  exact lim.rightAcyclic.prop_of_iso (Functor.isoWhiskerLeft r e.symm) (pointSections_acyclic r hf D)

/-- Injective sheaves are acyclic for taking the limit of their sections
on a family of opens with filtered refinements at each point. -/
public theorem cover_injective_acyclic
    (hf : ∀ x : Y, IsFiltered {i : I // x ∈ (r.obj i).unop})
    (M : _root_.SheafOfModules.{u} O) (_hM : Injective M) :
    lim.rightAcyclic ((coverEvaluation r O φ).obj M) := by
  let V := coverEvaluation r O φ
  let j := allGerms O M
  have : Mono j := allGerms_mono _ _
  apply (Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived lim (V.obj M)).mpr
  intro n hn
  let L := V ⋙ lim.rightDerived n
  have : Mono (L.map j) := mono_of_mono_fac
    (show L.map j ≫ L.map (Injective.factorThru (𝟙 M) j) = 𝟙 _ by
      rw [← L.map_comp, Injective.comp_factorThru]
      exact L.map_id M)
  exact IsZero.of_mono (L.map j) ((Stacks.Cohomology.rightAcyclic_iff_isZero_rightDerived
    lim _).mp (germProduct_acyclic r O φ hf M) n hn)

end Masullo.ADIV.Interpolation.HodgeTateSpectral
