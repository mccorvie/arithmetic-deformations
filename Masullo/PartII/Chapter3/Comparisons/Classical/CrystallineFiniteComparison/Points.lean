module

public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Masullo.PartII.Chapter3.Completed.DeRhamComparison_Imports

/-!
Chart descent with coefficients in the module universe of the crystalline
site. Adapt the point adjunction from the private argument of ADIV §3.2,
using injective hulls of the stalks before taking discontinuous sections.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical
universe u

section

open TopologicalSpace

variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]

section
variable {B : Type u} [SmallCategory B] (p : B ⥤ (Opens Y)ᵒᵖ)

/-- Discontinuous sections of a family of modules, evaluated on the opens of a diagram. -/
private def pointSections (R : Type u) [CommRing R] :
    (Discrete Y ⥤ ModuleCat.{u+1} R) ⥤ B ⥤ ModuleCat.{u+1} R where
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

end

private def throughPoint (x : Y) : {c : C // x ∈ (r.obj c).unop} ⥤ C where
  obj c := c.val
  map i := homOfLE (leOfHom i)

/-- The family of colimits over charts containing each point. -/
private def pointGerms : (C ⥤ ModuleCat.{u+1} R) ⥤ Discrete Y ⥤ ModuleCat.{u+1} R where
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
private def pointLift {D : C ⥤ ModuleCat.{u+1} R} {M : Discrete Y ⥤ ModuleCat.{u+1} R}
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

private def pointCocone {D : C ⥤ ModuleCat.{u+1} R} {M : Discrete Y ⥤ ModuleCat.{u+1} R}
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
    have : AB5 (ModuleCat.{u+1} R) := ⟨fun I _ _ =>
      HasExactColimitsOfShape.domain_of_functor I (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1})⟩
    have : AB5OfSize.{u,u} (ModuleCat.{u+1} R) :=
      AB5OfSize_of_univLE.{u,u,u+1,u+1} _
    have : PreservesFiniteLimits (colim (J := {c : C // x.as ∈ (r.obj c).unop})
        (C := ModuleCat.{u+1} R)) := by infer_instance
    exact inferInstanceAs (Mono (colim.map (Functor.whiskerLeft (throughPoint r x.as) g)))

end


variable {Y : TopCat.{u}} {C : Type u} [Preorder C] (r : C ⥤ (Opens Y)ᵒᵖ)
  (R : Type u) [CommRing R]
local notation "J" => Opens.grothendieckTopology Y

/-- Evaluation of a sheaf of large modules on all the chart opens. -/
@[expose] public def onCharts :
    Sheaf J (ModuleCat.{u+1} R) ⥤ C ⥤ ModuleCat.{u+1} R :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj r

/-- Small limits in the larger module category. -/
public theorem openLimits : HasLimitsOfSize.{u,u} (ModuleCat.{u+1} R) :=
  ModuleCat.hasLimitsOfSize.{u,u,u+1,u}

attribute [local instance] openLimits

private def discontinuous (M : Discrete Y ⥤ ModuleCat.{u+1} R) :
    Sheaf J (ModuleCat.{u+1} R) where
  obj := (pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj M
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (C := ModuleCat.{u+1} R) (X := Y)
      ((pointSections (𝟭 (Opens Y)ᵒᵖ) R).obj M)).mpr
    intro ι U s hs
    have h (x : Y) (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j) :
        s i x ⟨hi⟩ = s j x ⟨hj⟩ := congrFun (congrFun (hs i j) x) ⟨⟨hi, hj⟩⟩
    refine ⟨fun x hx => s _ x ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩,
      fun i => funext fun x => funext fun hx => h x _ _ _ hx.down, ?_⟩
    exact fun t ht => funext fun x => funext fun hx =>
      congrFun (congrFun (ht _) x) ⟨(Opens.mem_iSup.mp hx.down).choose_spec⟩


variable {R} (F : Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{u+1} R))
private def neighbors (x : Y) : (OpenNhds x)ᵒᵖ ⥤ ModuleCat.{u+1} R :=
  (OpenNhds.inclusion x).op ⋙ F.obj

local notation:max "st" x:arg => colimit (neighbors F x)

private def germ (U : Opens Y) (x : Y) (hx : x ∈ U) : F.obj.obj (op U) ⟶ st x :=
  colimit.ι (neighbors F x) (op ⟨U,hx⟩)

private theorem separated (U : Opens Y) (s t : F.obj.obj (op U))
    (h : ∀ x (hx : x ∈ U), germ F U x hx s = germ F U x hx t) : s = t := by
  have : PreservesFilteredColimitsOfSize.{u,u} (forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u+1,u+1,u,u} (forget AddCommGrpCat.{u+1})
  have (y : Y) : PreservesColimitsOfShape (OpenNhds y)ᵒᵖ (forget (ModuleCat.{u+1} R)) := by
    exact inferInstanceAs (PreservesColimitsOfShape _
      (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1} ⋙ forget _))
  have aux (x : U) : ∃ (W : Opens Y) (_ : x.val ∈ W) (i : W ⟶ U),
      F.obj.map i.op s = F.obj.map i.op t := by
    obtain ⟨W,i,e⟩ := ((colimit.isColimit (neighbors F x.val)).eq_iff'
      (i := op ⟨U,x.property⟩) s t).mp (h x.val x.property)
    exact ⟨W.unop.val,W.unop.property,i.unop,e⟩
  choose W hw i hi using aux
  refine TopCat.Sheaf.eq_of_locally_eq' (C := ModuleCat.{u+1} R) F W U i ?_ s t hi
  exact fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hw _⟩

private def stalks : Discrete Y ⥤ ModuleCat.{u+1} R :=
  Discrete.functor fun x => Injective.under (st x)

private theorem injective_stalks : Injective (stalks F) where
  factors {D E} g f _ := by
    have (x : Discrete Y) : Injective ((stalks F).obj x) :=
      inferInstanceAs (Injective (Injective.under (st x.as)))
    let b (x : Discrete Y) : E.obj x ⟶ Injective.under (st x.as) :=
      Injective.factorThru (g.app x) (f.app x)
    exact ⟨Discrete.natTrans b, NatTrans.ext (funext fun x =>
      Injective.comp_factorThru (g.app x) (f.app x))⟩

private def germs : F ⟶ discontinuous R (stalks F) where
  hom :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s x h => (Injective.ι (st x))
            ((germ F U.unop x h.down) s)
          map_add' := fun _ _ => funext fun _ => funext fun _ => by simp only [map_add]; rfl
          map_smul' := fun _ _ => funext fun _ => funext fun _ => by simp only [map_smul]; rfl }
      naturality := by
        intro U W i
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun s => funext fun x => funext fun h => ?_
        exact congrArg (Injective.ι (st x))
          (ConcreteCategory.congr_hom (colimit.w (neighbors F x)
            (show op (⟨U.unop,leOfHom i.unop h.down⟩ : OpenNhds x) ⟶
              op (⟨W.unop,h.down⟩ : OpenNhds x) from i.unop.op)) s) }

private theorem germs_mono : Mono (germs F) where
  right_cancellation {D} g h e := by
    apply Sheaf.hom_ext
    refine NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
    apply separated F U.unop
    intro x hx
    apply (ModuleCat.mono_iff_injective (Injective.ι (st x))).mp inferInstance
    exact congrFun (congrFun (congrArg (fun t => t.hom.app U s) e) x) ⟨hx⟩

private def retractGerms [Injective F] : Retract F (discontinuous R (stalks F)) :=
  letI := germs_mono F
  ⟨germs F, Injective.factorThru (𝟙 F) (germs F), Injective.comp_factorThru _ _⟩

/-- A diagram of opens with filtered point neighborhoods carries injective
sheaves to injective diagrams. -/
public theorem onCharts_injective (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    [Injective F] : Injective ((onCharts r R).obj F) := by
  let := pointGerms_mono r R hf
  have h : Injective ((onCharts r R).obj (discontinuous R (stalks F))) :=
    (pointAdj r R).map_injective _ (injective_stalks F)
  exact ((retractGerms F).map (onCharts r R)).injective


/-- The cone of restriction maps from the whole space. -/
@[expose] public def chartCone : Cone ((onCharts r R).obj F) where
  pt := F.obj.obj (op ⊤)
  π :=
    { app := fun c => F.obj.map (homOfLE (le_top : (r.obj c).unop ≤ ⊤)).op
      naturality := by
        intro i j l
        exact (Category.id_comp _).trans (F.obj.map_comp
          (homOfLE (le_top : (r.obj i).unop ≤ ⊤)).op (r.map l)) }

/-- Restriction from global sections to the limit over chart opens. -/
@[expose] public def toChartLimit (R : Type u) [CommRing R] :
    (sheafSections J (ModuleCat.{u+1} R)).obj (op ⊤) ⟶ onCharts r R ⋙ lim where
  app H := limit.lift _ (chartCone r H)
  naturality {H H'} g := by
    apply limit.hom_ext
    intro c
    change (g.hom.app (op ⊤) ≫ limit.lift _ (chartCone r H')) ≫ _ =
      (limit.lift _ (chartCone r H) ≫ lim.map ((onCharts r R).map g)) ≫ _
    erw [Category.assoc, Category.assoc, limMap_π, limit.lift_π_assoc, limit.lift_π]
    exact (g.hom.naturality _).symm

private def pointLimit (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (M : Discrete Y ⥤ ModuleCat.{u+1} R) :
    IsLimit (chartCone r (discontinuous R M)) := by
  let d (x : Y) := (hf x).nonempty.some
  let v (s : Cone ((onCharts r R).obj (discontinuous R M))) :
      s.pt ⟶ (chartCone r (discontinuous R M)).pt := ModuleCat.ofHom
    { toFun := fun z x _ => s.π.app (d x).val z x ⟨(d x).property⟩
      map_add' := by
        intro z w
        exact funext fun x => funext fun _ =>
          congrFun (congrFun (map_add (s.π.app (d x).val).hom z w) x) ⟨(d x).property⟩
      map_smul' := by
        intro a z
        exact funext fun x => funext fun _ =>
          congrFun (congrFun (map_smul (s.π.app (d x).val).hom a z) x) ⟨(d x).property⟩ }
  refine ⟨v, ?_, ?_⟩
  · intro s c
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => funext fun x => funext fun hx => ?_
    obtain ⟨e,i,j,_⟩ := (hf x).cocone_objs (d x) ⟨c,hx.down⟩
    have w {a : C} (l : a ⟶ e.val) :=
      congrFun (congrFun (ConcreteCategory.congr_hom (s.w l) z) x) ⟨e.property⟩
    exact (w (homOfLE (leOfHom i))).trans (w (homOfLE (leOfHom j))).symm
  · intro s b hb
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => funext fun x => funext fun hx => ?_
    exact congrFun (congrFun (ConcreteCategory.congr_hom (hb (d x).val) z) x) ⟨(d x).property⟩


private theorem at_retract {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (t : F ⟶ G) {X Y : A} (e : Retract X Y) [IsIso (t.app Y)] : IsIso (t.app X) := by
  refine ⟨G.map e.i ≫ inv (t.app Y) ≫ F.map e.r, ?_, ?_⟩
  · rw [← t.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, e.retract, F.map_id]
  · rw [Category.assoc, Category.assoc, t.naturality, IsIso.inv_hom_id_assoc, ← G.map_comp,
      e.retract, G.map_id]

/-- For an injective sheaf the ordinary limit over the diagram is global
sections. It suffices that each point has a filtered diagram of charts. -/
public theorem toChartLimit_isIso (hf : ∀ x : Y, IsFiltered {c : C // x ∈ (r.obj c).unop})
    [Injective F] : IsIso ((toChartLimit r R).app F) := by
  have : IsIso ((toChartLimit r R).app (discontinuous R (stalks F))) :=
    (pointLimit r hf (stalks F)).conePointUniqueUpToIso (limit.isLimit _) |>.isIso_hom
  exact at_retract (toChartLimit r R) (retractGerms F)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
