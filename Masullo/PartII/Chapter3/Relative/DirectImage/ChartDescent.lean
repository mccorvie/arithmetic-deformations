module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Reduction
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedComparison
import Masullo.PartII.Chapter3.Relative.DirectImage.Small
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Zariski descent for the comparison.
The augmentation in this file uses only the smooth-test diagram of the
given injective resolution. Its target first takes sections over tests
mapping into each affine open of Y, then the limit over the affine basis.

* `restriction_iff_cover` and `comparison_iff_cover` identify the exact
  remaining condition under generator invariance.
* `comparison_of_basic` reduces this condition to checking the maps
  `matchingAugmentation` after derived reduction on finite distinguished
  covers of single affine tests. This uses no separation hypothesis on Y. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For the given resolution, the restriction
of the original limiting cones is invertible after reduction exactly when
the smooth-chart totals satisfy descent along the affine basis of Y.
Generator invariance is tested after reduction, on single charts. -/
public theorem restriction_iff_cover [Smooth g] (T : SmoothSite g N) :
    letI := T.category
    letI := small_charts T
    letI : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O)
      (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
      (_hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
      (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {X Z : SmoothChart g} (a : X ⟶ Z), IsIso (SmoothChart.Arrow.map a) →
      IsIso (F.map ((totals T I).asFunctor.map a))) →
    (IsIso (F.map (restrictionLimit H I K η hd)) ↔
      IsIso (F.map (coverMap (inside g) inside_le (totals T I)))) := by
  let := T.category
  let := small_charts T
  let : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro H hf hi z O I K η hη hd him
  let : EssentiallySmall.{u} (openCharts g).FullSubcategory :=
    essentiallySmall_of_fully_faithful (openCharts g).ι
  let : HasLimitsOfShape (openCharts g).FullSubcategory (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro F h
  have ht := totals_terms T I
  have hu {X Z : SmoothChart g} (a : X ⟶ Z) (ha : IsIso (SmoothChart.Arrow.map a)) :
      QuasiIso ((totals T I).asFunctor.map a) :=
    quasiIso_of_reduction N _ (totals_complete T I X) (totals_complete T I Z) (h a ha)
  refine (restriction_on_totals T H I K η hη hd him).1.trans
    (cover_iff (inside g) (openCharts g).ι inside_le (fun i {_ _} a => inside_map i a)
      (fun x => inside_span x) (fun x => smallest_inside x.obj x.property) (totals T I) ht
      (fun n => openCharts_injective _ (ht n)) (local_restriction N _ ht hu) F ?_)
  intro X Z a ha
  have : QuasiIso (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff a ComplexShape.embeddingUpNat).mpr ha
  exact (derivedReduction G).map_isIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat))

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The comparison of global sections with
the prescribed open-chart resolution, on the actual cone components of
the restriction map. Only descent of the smooth-test totals remains after
the generator check. -/
public theorem comparison_iff_cover [Smooth g]
    [HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A))]
    (J : InjectiveResolution (PrismaticOpen.structureModules g N))
    (T : SmoothSite g N) :
    letI := T.category
    letI := small_charts T
    letI : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
      hasLimitsOfShape_of_essentiallySmall.{u} _ _
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [H.IsContinuous (PrismaticOpen.topology g N) T.topology]
      [H.IsCocontinuous (PrismaticOpen.topology g N) T.topology]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O)
      (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
      (_hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
      (_hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
      (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)
      (_hrd : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
        r n ≫ (J.cocomplex.d n m).hom)
      (e : H.op ⋙ O.obj ≅ (PrismaticOpen.structureModules g N).obj),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
      Functor.whiskerLeft H.op
        ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0).hom ≫ r 0 =
        e.hom ≫ ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0).hom →
    let π := (PrismaticOpen.toOpens g N).op
    let V := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((V.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∀ q : K ⟶ L,
      (∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
        q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
          (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s)) →
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {X Z : SmoothChart g} (a : X ⟶ Z), IsIso (SmoothChart.Arrow.map a) →
      IsIso (F.map ((totals T I).asFunctor.map a))) →
    (QuasiIso q ↔ IsIso (F.map (coverMap (inside g) inside_le (totals T I)))) := by
  let := T.category
  let := small_charts T
  let : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  intro H hf hi hc hk z O I K η hη hd r hrd e him hr
  have hsmall := small T
  have hr' := restrictionCochainMap_homotopy T H I J r hrd e him hr
  have he := restriction_iff_reduced_limit H I J K η hd r hrd
    (smooth_complete T I K η hη hd) hr'
  exact fun q hq h => (he q hq).trans (restriction_iff_cover T H I K η hη hd him h)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For arbitrary smooth Y, the stated
restriction is a quasi-isomorphism given two calculations on affine tests
after reduction. They are invariance under changing the generators and
descent for finite covers of nonempty tests by nonempty proper principal opens. -/
public theorem comparison_of_basic [Smooth g]
    [HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A))]
    (J : InjectiveResolution (PrismaticOpen.structureModules g N))
    (T : SmoothSite g N) :
    letI := T.category
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [H.IsContinuous (PrismaticOpen.topology g N) T.topology]
      [H.IsCocontinuous (PrismaticOpen.topology g N) T.topology]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O)
      (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
      (_hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
      (_hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom)
      (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)
      (_hrd : ∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
        r n ≫ (J.cocomplex.d n m).hom)
      (e : H.op ⋙ O.obj ≅ (PrismaticOpen.structureModules g N).obj),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
      Functor.whiskerLeft H.op
        ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0).hom ≫ r 0 =
        e.hom ≫ ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0).hom →
    let π := (PrismaticOpen.toOpens g N).op
    let V := PrismaticOpen.sectionsOnOpens g N
    letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
    let L := ((V.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
    ∀ q : K ⟶ L,
      (∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
        q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
          (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s)) →
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {X Z : SmoothChart g} (a : X ⟶ Z), IsIso (SmoothChart.Arrow.map a) →
      IsIso (F.map ((totals T I).asFunctor.map a))) →
    BasicDescent (totals T I) (fun _ _ a => IsIso (F.map a)) → QuasiIso q := by
  let := T.category
  intro H hf hi hc hk z O I K η hη hd r hrd e him hr π V L q hq F h hb
  let := small_charts T
  let : HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  apply (comparison_iff_cover J T H I K η hη hd r hrd e him hr q hq h).mpr
  have hu {X Z : SmoothChart g} (a : X ⟶ Z) (ha : IsIso (SmoothChart.Arrow.map a)) :
      QuasiIso ((totals T I).asFunctor.map a) :=
    quasiIso_of_reduction N _ (totals_complete T I X) (totals_complete T I Z) (h a ha)
  let f := coverMap (inside g) inside_le (totals T I)
  have : QuasiIso f := cover_of_basic N (totals T I) (totals_terms T I) hu
    (basic_of_reduction T I hb)
  have : QuasiIso (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) :=
    (HomologicalComplex.quasiIso_extendMap_iff f ComplexShape.embeddingUpNat).mpr inferInstance
  exact (derivedReduction G).map_isIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat))

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
