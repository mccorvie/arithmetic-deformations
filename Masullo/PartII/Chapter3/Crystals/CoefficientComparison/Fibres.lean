module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Limits
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Fibres.Precision
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Comparison
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# The prismatic side of the comparison with coefficients

ADIV v1, Corollary 4.1.5, p. 21, and Complete, Corollary II.3.4.1.4, p. 184.
Over each open of X we take the derived limit of the finite chart modules.
Alternatively we first take the two precision limits, then the derived
limit over charts and simplices. Both comparisons are natural on opens
before passage to the derived category.
-/

public section
noncomputable section
namespace Masullo.ADIV.CoefficientReduction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
attribute [local instance] HasDerivedCategory.standard openLimits_additive
  finiteSections_additive precisionLimit_additive PrismaticOpen.sectionsOnOpens_preservesZero
universe u

section
variable {E C D : Type u} [SmallCategory E] [SmallCategory C] [SmallCategory D]
  {A : Type u} [CommRing A] (T : E ⥤ C) (π : C ⥤ D)
  {R : (E ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A}
  (a : (Functor.whiskeringLeft _ _ _).obj T ⊣ R)

private def combineLimits : (T ⋙ π).ran ≅ R ⋙ openLimits π A :=
  ((T ⋙ π).ranAdjunction _).rightAdjointUniq ((π.ranAdjunction _).comp a) ≪≫
    Functor.isoWhiskerLeft R (ranIsoOpenLimits π A)

private theorem combineLimits_π (M : E ⥤ ModuleCat.{u} A) (i : E)
    {W : D} (g : W ⟶ π.obj (T.obj i)) :
    ((combineLimits T π a).hom.app M).app W ≫
        limit.π (StructuredArrow.proj W π ⋙ R.obj M) (StructuredArrow.mk g) ≫
        (a.counit.app M).app i =
      ((T ⋙ π).ran.obj M).map g ≫ ((T ⋙ π).ranCounit.app M).app i := by
  let e := ((T ⋙ π).ranAdjunction (ModuleCat.{u} A)).rightAdjointUniq
    ((π.ranAdjunction _).comp a)
  have he := ((T ⋙ π).ranAdjunction (ModuleCat.{u} A)).rightAdjointUniq_hom_app_counit
    ((π.ranAdjunction _).comp a) M
  rw [Adjunction.comp_counit_app, Functor.ranAdjunction_counit,
    Functor.ranAdjunction_counit] at he
  have hi : (e.hom.app M).app (π.obj (T.obj i)) ≫
      (π.ranCounit.app (R.obj M)).app (T.obj i) ≫ (a.counit.app M).app i =
      ((T ⋙ π).ranCounit.app M).app i := NatTrans.congr_app he i
  change ((e.hom.app M).app W ≫ ((ranIsoOpenLimits π A).hom.app (R.obj M)).app W) ≫ _ = _
  erw [Category.assoc, ← Category.assoc _ (limit.π _ _), ranIsoOpenLimits_π]
  change (e.hom.app M).app W ≫
      ((π.ran.obj (R.obj M)).map g ≫ (π.ranCounit.app (R.obj M)).app (T.obj i)) ≫ _ = _
  have hn : ((T ⋙ π).ran.obj M).map g ≫ (e.hom.app M).app (π.obj (T.obj i)) =
      (e.hom.app M).app W ≫ (π.ran.obj (R.obj M)).map g := (e.hom.app M).naturality g
  let v := (π.ranCounit.app (R.obj M)).app (T.obj i) ≫ (a.counit.app M).app i
  exact (congrArg ((e.hom.app M).app W ≫ ·) (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ v).symm.trans ((congrArg (· ≫ v) hn.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (((T ⋙ π).ran.obj M).map g ≫ ·) hi))))

end

section
variable {A : Type u} [CommRing A] {D : Type u} [SmallCategory D]
  {C E : Type*} [Category* C] [Category* E] [Preadditive C] [Preadditive E]
  [HasZeroObject C] [HasZeroObject E]

/-- Apply a sections functor to a nonnegative complex extended by zero,
retaining all open restriction maps and all maps of complexes. -/
@[expose] def openCochains (T : C ⥤ D ⥤ ModuleCat.{u} A) [T.PreservesZeroMorphisms] :
    CochainComplex C ℕ ⥤ D ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  ComplexShape.embeddingUpNat.extendFunctor C ⋙ T.mapHomologicalComplex (.up ℤ) ⋙
    complexOfFunctorsToFunctorToComplex

private def openCochainsIso {T : C ⥤ D ⥤ ModuleCat.{u} A} [T.PreservesZeroMorphisms]
    {S : C ⥤ E} [S.Additive] {R : E ⥤ D ⥤ ModuleCat.{u} A} [R.Additive]
    (e : T ≅ S ⋙ R) :
    openCochains T ≅ S.mapHomologicalComplex (.up ℕ) ⋙ openCochains R :=
  Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor C)
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ))
      complexOfFunctorsToFunctorToComplex) ≪≫
    Functor.isoWhiskerRight (S.mapExtendNatIso ComplexShape.embeddingUpNat)
      (R.mapHomologicalComplex (.up ℤ) ⋙ complexOfFunctorsToFunctorToComplex)

private theorem openCochainsIso_f {T : C ⥤ D ⥤ ModuleCat.{u} A} [T.PreservesZeroMorphisms]
    {S : C ⥤ E} [S.Additive] {R : E ⥤ D ⥤ ModuleCat.{u} A} [R.Additive]
    (e : T ≅ S ⋙ R) (L : CochainComplex C ℕ) (W : D) (n : ℕ) :
    (((openCochainsIso e).hom.app L).app W).f n ≫
        (R.map (((S.mapHomologicalComplex (.up ℕ)).obj L).extendXIso
          ComplexShape.embeddingUpNat (i := n) rfl).hom).app W =
      (T.map (L.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom).app W ≫
        (e.hom.app (L.X n)).app W := by
  let j := ComplexShape.embeddingUpNat
  let d := (S.mapExtendIso L j).hom.f n
  let s := (((S.mapHomologicalComplex (.up ℕ)).obj L).extendXIso j (i := n) rfl).hom
  let t := (L.extendXIso j (i := n) rfl).hom
  have h : d ≫ s = S.map t := S.mapExtendIso_hom_f_comp_extendXIso L j (i := n) rfl
  change ((e.hom.app ((L.extend j).X n)).app W ≫ (R.map d).app W) ≫ (R.map s).app W = _
  rw [Category.assoc, ← NatTrans.comp_app, ← R.map_comp, h]
  exact (NatTrans.congr_app (e.hom.naturality t) W).symm

private theorem openCochainsIso_π {T : C ⥤ D ⥤ ModuleCat.{u} A} [T.PreservesZeroMorphisms]
    {P : Type u} [SmallCategory P] {π : P ⥤ D} {S : C ⥤ P ⥤ ModuleCat.{u} A} [S.Additive]
    (e : T ≅ S ⋙ openLimits π A) (L : CochainComplex C ℕ) (W : D) (n : ℕ)
    (i : StructuredArrow W π) :
    (((openCochainsIso e).hom.app L).app W).f n ≫
        limit.π (StructuredArrow.proj W π ⋙
          (((S.mapHomologicalComplex (.up ℕ)).obj L).extend ComplexShape.embeddingUpNat).X n) i ≫
        (((S.mapHomologicalComplex (.up ℕ)).obj L).extendXIso
          ComplexShape.embeddingUpNat (i := n) rfl).hom.app i.right =
      (T.map (L.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom).app W ≫
        (e.hom.app (L.X n)).app W ≫ limit.π (StructuredArrow.proj W π ⋙ S.obj (L.X n)) i := by
  let s := (((S.mapHomologicalComplex (.up ℕ)).obj L).extendXIso
    ComplexShape.embeddingUpNat (i := n) rfl).hom
  have h : ((openLimits π A).map s).app W ≫ limit.π (StructuredArrow.proj W π ⋙ S.obj (L.X n)) i =
      limit.π _ i ≫ s.app i.right :=
    limit.map_π (Functor.whiskerLeft (StructuredArrow.proj W π) s) i
  erw [← h, ← Category.assoc, openCochainsIso_f, Category.assoc]

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G) [Smooth f]
local notation "Pairs" => DiagonalChart f × SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "K" => PrismaticOpen.topology f N

/-- The underlying open of a chart with simplex degree. -/
@[expose] def chartProjection : Pairs ⥤ X.Opensᵒᵖ where
  obj p := op p.1.U
  map g := (homOfLE (DiagonalChart.Refines.subset (leOfHom g.1))).op

/-- The underlying open, retaining both precisions in the source. -/
@[expose] def finiteProjection : PrecisionIndex f ⥤ X.Opensᵒᵖ :=
  CategoryTheory.Prod.fst Pairs Prec ⋙ chartProjection f

/-- Sections over an open are the compatible families on all whole
finite charts contained in the open. -/
def siteFiniteIso :
    PrismaticOpen.sectionsOnOpens f N ≅ finiteSections f N ⋙ openLimits (finiteProjection f) A :=
  Functor.isoWhiskerLeft (sheafToPresheaf K (ModuleCat.{u} A))
    (combineLimits (chartIndex f N) (finiteProjection f)
      ((wholeChartAdjunction f N).whiskerLeft (ModuleCat.{u} A)))

/-- Projection to a finite chart agrees with restricting to its open and
then evaluating the original site section at the whole chart. -/
theorem siteFiniteIso_π (M : Sheaf K (ModuleCat.{u} A)) (W : X.Opensᵒᵖ)
    (i : PrecisionIndex f) (g : W ⟶ (finiteProjection f).obj i) :
    ((siteFiniteIso f N).hom.app M).app W ≫
        limit.π (StructuredArrow.proj W (finiteProjection f) ⋙ (finiteSections f N).obj M)
          (StructuredArrow.mk g) =
      ((PrismaticOpen.sectionsOnOpens f N).obj M).map g ≫
        ((PrismaticOpen.toOpens f N).op.ranCounit.app M.obj).app ((CoverCharts.chart f N).obj i) := by
  have h := combineLimits_π (chartIndex f N) (finiteProjection f)
    ((wholeChartAdjunction f N).whiskerLeft (ModuleCat.{u} A)) M.obj ((CoverCharts.chart f N).obj i) g
  erw [Adjunction.whiskerLeft_counit_app_app, wholeChartAdjunction_counit, M.obj.map_id,
    Category.comp_id] at h
  exact h

/-- Take precision limits first, compatibly with every restriction. -/
def finiteCompletedIso :
    openLimits (finiteProjection f) A ≅ precisionLimit Pairs A ⋙ openLimits (chartProjection f) A :=
  (ranIsoOpenLimits (finiteProjection f) A).symm ≪≫
    combineLimits (CategoryTheory.Prod.fst Pairs Prec) (chartProjection f) (precisionAdjunction Pairs A)

/-- First projecting to a chart and then to a precision is the projection
to that chart with the specified precision in the single limit. -/
theorem finiteCompletedIso_π (M : Pairs × Prec ⥤ ModuleCat.{u} A) (W : X.Opensᵒᵖ)
    (p : Pairs) (g : W ⟶ (chartProjection f).obj p) (r : Prec) :
    ((finiteCompletedIso f).hom.app M).app W ≫
        limit.π (StructuredArrow.proj W (chartProjection f) ⋙ (precisionLimit Pairs A).obj M)
          (StructuredArrow.mk g) ≫ limit.π ((Functor.curry.obj M).obj p) r =
      limit.π (StructuredArrow.proj W (finiteProjection f) ⋙ M)
        (StructuredArrow.mk (Y := (p, r)) g) := by
  have h := combineLimits_π (CategoryTheory.Prod.fst Pairs Prec) (chartProjection f)
    (precisionAdjunction Pairs A) M (p, r) g
  rw [precisionAdjunction_counit] at h
  let e := ranIsoOpenLimits (finiteProjection f) A
  have : IsIso ((e.hom.app M).app W) := ((e.app M).app W).isIso_hom
  apply (cancel_epi ((e.hom.app M).app W)).mp
  have he : (e.hom.app M).app W ≫ ((finiteCompletedIso f).hom.app M).app W =
      ((combineLimits (CategoryTheory.Prod.fst Pairs Prec) (chartProjection f)
        (precisionAdjunction Pairs A)).hom.app M).app W :=
    Iso.hom_inv_id_app_app_assoc e M W _
  erw [← Category.assoc, he]
  exact h.trans (ranIsoOpenLimits_π (finiteProjection f) M W (StructuredArrow.mk (Y := (p, r)) g)).symm

/-- The chart comparison is natural simultaneously in the open and
in the input complex of module sheaves. -/
def siteFiniteCochainsIso :
    openCochains (PrismaticOpen.sectionsOnOpens f N) ≅
      (finiteSections f N).mapHomologicalComplex (.up ℕ) ⋙
        openCochains (openLimits (finiteProjection f) A) :=
  openCochainsIso (siteFiniteIso f N)

/-- Taking precision limits before the chart limit is compatible with
maps of complexes of diagrams, as well as all open restrictions. -/
def finiteCompletedCochainsIso :
    openCochains (openLimits (finiteProjection f) A) ≅
      (precisionLimit Pairs A).mapHomologicalComplex (.up ℕ) ⋙
        openCochains (openLimits (chartProjection f) A) := by
  let π := CategoryTheory.Prod.fst Pairs Prec ⋙ chartProjection f
  let e : openLimits π A ≅ precisionLimit Pairs A ⋙ openLimits (chartProjection f) A :=
    finiteCompletedIso f
  let w := openCochainsIso e
  exact w

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}
  (H : CoefficientSheaf F) (I : InjectiveResolution H.sheaf)

/-- The prismatic complex K of the cochain criterion, using exactly
the supplied A-module sheaf and its supplied resolution. -/
@[expose] def coefficientCochains : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  (((PrismaticOpen.sectionsOnOpens f N).mapHomologicalComplex _).obj
    (I.cocomplex.extend ComplexShape.embeddingUpNat)).asFunctor

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The entire functor K is isomorphic
to the derived limits of the finite coefficient diagram. Its resolution
is obtained by evaluating I on all whole charts simultaneously. -/
@[expose] def finiteCochainsIso :
    coefficientCochains H I ≅ limitCochains (finiteProjection f) (finiteResolution H I) :=
  (siteFiniteCochainsIso f N).app I.cocomplex

/-- In each nonnegative degree the comparison followed by projection is
the restriction of the original cochain and evaluation at the whole chart.
The two extension isomorphisms identify the terms in that degree. -/
theorem finiteCochainsIso_π (W : X.Opensᵒᵖ) (n : ℕ) (i : PrecisionIndex f)
    (g : W ⟶ (finiteProjection f).obj i) :
    ((finiteCochainsIso H I).hom.app W).f n ≫
        limit.π (StructuredArrow.proj W (finiteProjection f) ⋙
          ((finiteResolution H I).cocomplex.extend ComplexShape.embeddingUpNat).X n)
          (StructuredArrow.mk g) ≫
        ((finiteResolution H I).cocomplex.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.app i =
      ((PrismaticOpen.sectionsOnOpens f N).map
        (I.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom).app W ≫
        ((PrismaticOpen.sectionsOnOpens f N).obj (I.cocomplex.X n)).map g ≫
        ((PrismaticOpen.toOpens f N).op.ranCounit.app (I.cocomplex.X n).obj).app
          ((CoverCharts.chart f N).obj i) := by
  rw [← siteFiniteIso_π f N (I.cocomplex.X n) W i g]
  exact openCochainsIso_π (siteFiniteIso f N) I.cocomplex W n (StructuredArrow.mk g)

/-- Taking the precision limits first gives the same complexes over all
opens, for an arbitrary global resolution of the finite diagram. -/
@[expose] def precisionCochainsIso (J : InjectiveResolution (finiteDiagram H)) :
    limitCochains (finiteProjection f) J ≅
      limitCochains (chartProjection f) (completedResolution H J) :=
  (finiteCompletedCochainsIso f).app J.cocomplex

/-- The comparison of single and iterated limits preserves the projections
to every finite module in the given resolution, in every nonnegative degree. -/
theorem precisionCochainsIso_π (J : InjectiveResolution (finiteDiagram H)) (W : X.Opensᵒᵖ)
    (n : ℕ) (p : DiagonalChart f × SimplexCategory) (g : W ⟶ (chartProjection f).obj p)
    (r : (ℕ+ × ℕ+)ᵒᵈ) :
    ((precisionCochainsIso H J).hom.app W).f n ≫
        limit.π (StructuredArrow.proj W (chartProjection f) ⋙
          ((completedResolution H J).cocomplex.extend ComplexShape.embeddingUpNat).X n)
          (StructuredArrow.mk g) ≫
        ((completedResolution H J).cocomplex.extendXIso
          ComplexShape.embeddingUpNat (i := n) rfl).hom.app p ≫
        limit.π ((Functor.curry.obj (J.cocomplex.X n)).obj p) r =
      limit.π (StructuredArrow.proj W (finiteProjection f) ⋙
          (J.cocomplex.extend ComplexShape.embeddingUpNat).X n)
          (StructuredArrow.mk (Y := (p, r)) g) ≫
        (J.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.app (p, r) := by
  let π := CategoryTheory.Prod.fst (DiagonalChart f × SimplexCategory) (ℕ+ × ℕ+)ᵒᵈ ⋙ chartProjection f
  let e : openLimits π A ≅ precisionLimit (DiagonalChart f × SimplexCategory) A ⋙
      openLimits (chartProjection f) A := finiteCompletedIso f
  let Z : CochainComplex ((DiagonalChart f × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} A) ℕ :=
    J.cocomplex
  have h := openCochainsIso_π e Z W n (StructuredArrow.mk g)
  have t := (reassoc_of% h) (limit.π ((Functor.curry.obj (Z.X n)).obj p) r)
  refine t.trans ((_ ≫= finiteCompletedIso_π f (Z.X n) W p g r).trans ?_)
  let d := (J.cocomplex.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom
  exact limit.map_π (Functor.whiskerLeft (StructuredArrow.proj W (finiteProjection f)) d)
    (StructuredArrow.mk (Y := (p, r)) g)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. First take the two precision limits,
as in Complete II.3.4.1.4. The remaining derived limit over charts and
simplices is naturally isomorphic to K at the level of complexes. -/
def completedCochainsIso :
    coefficientCochains H I ≅
      limitCochains (chartProjection f) (completedResolution H (finiteResolution H I)) :=
  finiteCochainsIso H I ≪≫ precisionCochainsIso H (finiteResolution H I)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. On each open the prismatic complex
is the limit of an injective resolution of the finite modules on the charts
of that open. All these resolutions are restrictions of one diagram. -/
def finiteOpenIso (W : X.Opensᵒᵖ) :
    (coefficientCochains H I).obj W ≅
      (lim.mapHomologicalComplex (.up ℤ)).obj
        ((openResolution (finiteProjection f) W (finiteResolution H I)).cocomplex.extend
          ComplexShape.embeddingUpNat) :=
  (finiteCochainsIso H I).app W ≪≫ limitCochains_obj _ _ W

/-- The same openwise calculation after taking the ordinary precision
limits, using the induced global injective resolution of those limits. -/
def completedOpenIso (W : X.Opensᵒᵖ) :
    (coefficientCochains H I).obj W ≅
      (lim.mapHomologicalComplex (.up ℤ)).obj
        ((openResolution (chartProjection f) W
          (completedResolution H (finiteResolution H I))).cocomplex.extend
            ComplexShape.embeddingUpNat) :=
  (completedCochainsIso H I).app W ≪≫ limitCochains_obj _ _ W

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Any global resolution of the finite
coefficient diagram computes K in the derived category on every open. -/
theorem finite_derived_limits (J : InjectiveResolution (finiteDiagram H)) :
    Nonempty (coefficientCochains H I ⋙ DerivedCategory.Q ≅
      limitCochains (finiteProjection f) J ⋙ DerivedCategory.Q) := by
  obtain ⟨e⟩ := limitCochains_compare (finiteProjection f) (finiteResolution H I) J
  exact ⟨Functor.isoWhiskerRight (finiteCochainsIso H I) DerivedCategory.Q ≪≫ e⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. The same computation with an arbitrary
global resolution of the ordinary precision limits. -/
theorem completed_derived_limits (J : InjectiveResolution (completedDiagram H)) :
    Nonempty (coefficientCochains H I ⋙ DerivedCategory.Q ≅
      limitCochains (chartProjection f) J ⋙ DerivedCategory.Q) := by
  obtain ⟨e⟩ := limitCochains_compare (chartProjection f)
    (completedResolution H (finiteResolution H I)) J
  exact ⟨Functor.isoWhiskerRight (completedCochainsIso H I) DerivedCategory.Q ≪≫ e⟩

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} [Smooth f]
  {F : (PrismaticOpen.IsBundleCrystal f N).FullSubcategory}
  (H : CoefficientSheaf F) (I : InjectiveResolution H.sheaf)
  (D : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} (A ⧸ G.I)) ℤ)

private theorem change_source {K K' : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℤ}
    (e : Nonempty (K ⋙ DerivedCategory.Q ≅ K' ⋙ DerivedCategory.Q)) :
    ChainComparison G K D ↔ ChainComparison G K' D := by
  obtain ⟨v⟩ := e
  let w := Functor.isoWhiskerRight v (derivedReduction G)
  rw [chainComparison_iff, chainComparison_iff]
  exact ⟨fun ⟨a⟩ => ⟨w.symm ≪≫ a⟩, fun ⟨a⟩ => ⟨w ≪≫ a⟩⟩

/-- Replace K in the cochain test by the derived limits of the actual
finite modules. The de Rham side and the reduction functor are unchanged. -/
theorem chainComparison_finite_iff (J : InjectiveResolution (finiteDiagram H)) :
    ChainComparison G (coefficientCochains H I) D ↔
      ChainComparison G (limitCochains (finiteProjection f) J) D :=
  change_source D (finite_derived_limits H I J)

/-- Replace K in the cochain test after taking both precision limits. -/
theorem chainComparison_completed_iff (J : InjectiveResolution (completedDiagram H)) :
    ChainComparison G (coefficientCochains H I) D ↔
      ChainComparison G (limitCochains (chartProjection f) J) D :=
  change_source D (completed_derived_limits H I J)

end

section
open scoped AlgebraicGeometry
attribute [local instance] CrystalSpace.smooth

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For any realization of the bundle and
any one global resolution of its precision limits, the original criterion
is equivalent to the cochain test on chart limits. The chosen connection,
monomial action, and resolving complex of forms remain the same. -/
theorem criterion_iff_completed (B : CrystalSpace.{u}) (hc : B.prism.IsICrystalline)
    (F : (PrismaticOpen.IsBundleCrystal B.toBase B.normalization).FullSubcategory)
    (H : CoefficientSheaf F) (J : InjectiveResolution (completedDiagram H)) :
    Criterion B hc F ↔
    let M := (specialFibre_connection B hc F).choose
    let conn := (specialFibre_connection B hc F).choose_spec.choose
    ∃ T : GlobalCris.TwistedDeRham conn,
    let f := B.toBase
    let U := baseModulePresheaf f
    letI := baseModulePresheaf_preservesZero f
    let V := SheafOfModules.toSheaf.{u} (deRhamBaseRing f)
    letI : V.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
    ∃ (Ω : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ)
      (ψ : (V.mapHomologicalComplex _).obj Ω ≅ T.complex),
      (∀ (C : DiagonalChart f) (k : ℕ) (m : (specialFibreChart B C).sections M)
        (t : Fin k → Γ(B.scheme, C.U)) (z : B.ring ⧸ B.prism.I),
        let c := specialFibreChart B C
        let readForm := fun m' => ((ψ.inv.f k).hom.app (op C.U)) ((T.sections c k).symm (c.monomial M m' t))
        readForm ((show c.base.R from openScalars f C.U z) • m) =
          z • (show (U.obj (Ω.X k)).obj (op C.U) from readForm m)) ∧
      ∃ (L : CochainComplex (_root_.SheafOfModules.{u} (deRhamBaseRing f)) ℕ) (q : Ω ⟶ L),
        QuasiIso q ∧ (∀ n, Injective (L.X n)) ∧
        let D := ((U.mapHomologicalComplex _).obj (L.extend ComplexShape.embeddingUpNat)).asFunctor
        ChainComparison B.prism (limitCochains (chartProjection f) J) D := by
  let H₀ := CoefficientSheaf.ofBundle F
  constructor
  · rintro ⟨T, I, Ω, ψ, hψ, L, q, hq, hL, h⟩
    obtain ⟨I', he⟩ := transportResolution (H.changeIso H₀) I
    refine ⟨T, Ω, ψ, hψ, L, q, hq, hL, ?_⟩
    intro D
    apply (chainComparison_completed_iff H I' D J).mp
    unfold coefficientCochains
    rw [he]
    exact h
  · rintro ⟨T, Ω, ψ, hψ, L, q, hq, hL, h⟩
    obtain ⟨I⟩ := H.resolution_exists
    obtain ⟨I', he⟩ := transportResolution (H₀.changeIso H) I
    refine ⟨T, I', Ω, ψ, hψ, L, q, hq, hL, ?_⟩
    intro K D
    dsimp only [K]
    rw [he]
    exact (chainComparison_completed_iff H I D J).mpr h

end
end Masullo.ADIV.CoefficientReduction
