module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedCharts
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedReindex
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedFinal
import Masullo.PartII.Chapter3.Relative.DirectImage.Small
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2. Canonical restriction to whole open-immersion charts. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

attribute [local instance] HasDerivedCategory.standard
namespace ChartDiagram

section
variable {A : Type u} [CommRing A] {C : Type u} [SmallCategory C]
    {D : Type (u+1)} [Category.{u} D] {Q : GrothendieckTopology D} (H : C ⥤ D)
    [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    [HasLimitsOfShape Dᵒᵖ (ModuleCat.{u} A)]
    {X : Sheaf Q (ModuleCat.{u} A)} (I : InjectiveResolution X)
    (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)

private theorem cone_pre
    (hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
    {E : Type*} [Category* E] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ E) :
    let U := sheafToPresheaf Q (ModuleCat.{u} A)
    IsIso (F.map (restrictionLimit H I K η hd)) ↔
      IsIso (F.map (pre H.op ((U.mapHomologicalComplex _).obj I.cocomplex))) := by
  intro U
  let M := (U.mapHomologicalComplex _).obj I.cocomplex
  let c n := Cone.mk (K.X n) (η n)
  let k : K ⟶ (lim.mapHomologicalComplex _).obj M :=
    { f n := limit.lift _ (c n)
      comm' n m _ := by
        apply limit.hom_ext
        intro w
        change (limit.lift _ (c n) ≫ limMap (I.cocomplex.d n m).hom) ≫ _ =
          (K.d n m ≫ limit.lift _ (c m)) ≫ _
        erw [Category.assoc, limMap_π, limit.lift_π_assoc, Category.assoc, limit.lift_π]
        exact (NatTrans.congr_app (hd n m) w).symm }
  have hi (n : ℕ) : IsIso (k.f n) :=
    ((limit.isLimit _).nonempty_isLimit_iff_isIso_lift (t := c n)).mp (hη n)
  have : IsIso k := HomologicalComplex.Hom.isIso_of_components _
  have eq : k ≫ pre H.op M = restrictionLimit H I K η hd := by
    ext1 n
    exact limit.lift_pre (I.cocomplex.X n).obj H.op (c n)
  rw [← eq, F.map_comp, isIso_comp_left_iff]

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

local notation "Orders" => SimplexCategory × (ℕ+ × ℕ+)ᵒᵈ

/-- The small diagram inside the smooth chart diagram, in ring direction. -/
@[expose] public def immersions (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    letI := charts g
    ObjectProperty (SmoothChart g × Orders) := by
  let := charts g
  exact fun s => IsOpenImmersion s.1.point

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On the given resolution the reduced
restriction of cones is invertible exactly when restriction on the diagram
of whole finite charts is invertible after derived reduction. The latter
comparison depends only on the smooth presentation and its resolution. -/
public theorem whole_iff [Smooth g] (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    letI := small_indices T
    letI : EssentiallySmall.{u} (immersions g).FullSubcategory :=
      essentiallySmall_of_fully_faithful (immersions g).ι
    letI : HasLimitsOfShape (SmoothChart g × Orders) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    letI : HasLimitsOfShape (immersions g).FullSubcategory (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))]
      {X : Sheaf T.topology (ModuleCat.{u} A)} (I : InjectiveResolution X)
      (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
      (_hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
      (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
      let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
      let U := sheafToPresheaf T.topology (ModuleCat.{u} A) ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (whole T)
      IsIso (F.map (restrictionLimit H I K η hd)) ↔
        IsIso (F.map (pre (immersions g).ι ((U.mapHomologicalComplex _).obj I.cocomplex))) := by
  let := T.category
  let := charts g
  let := small_indices T
  let : EssentiallySmall.{u} (immersions g).FullSubcategory :=
    essentiallySmall_of_fully_faithful (immersions g).ι
  let : HasLimitsOfShape (SmoothChart g × Orders) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  let : HasLimitsOfShape (immersions g).FullSubcategory (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro H hf hi hz X I K η hη hd him F U
  have := small T
  have : HasLimitsOfShape (SmoothOpen g N)ᵒᵖ (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  refine (cone_pre H I K η hη hd F).trans (reindex_iff H.op _ (whole_adjunction T).some
    (immersions g) ?_ ?_ F)
  · exact fun s => (him _).mp (H.obj_mem_essImage s.unop)
  · intro t
    obtain ⟨s, ⟨e⟩⟩ := (him ((whole T).obj t.obj).unop).mpr t.property
    exact ⟨op s, ⟨e.symm.op⟩⟩

end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
