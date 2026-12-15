module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris
import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent
import Masullo.PartII.Chapter3.Relative.DirectImage.CoverGeometry
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange
import Masullo.PartII.Chapter3.Relative.DirectImage.Restriction
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionMap
import Masullo.PartII.Chapter3.Relative.DirectImage.Small

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Restriction from smooth tests to
affine opens, assuming reduced excision on proper principal covers. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
open SmoothTests.ChartDiagram
attribute [local instance] HasDerivedCategory.standard charts
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (N : Normalization G)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The restriction map on the given limiting
cones is a quasi-isomorphism if, for each covering pair of proper principal
opens, the map between the restriction kernels of the same resolution's
chart totals becomes invertible after derived reduction. The intersection
may be empty. -/
public theorem restriction_comparison_of_proper_excision [Smooth g] (hc : G.IsICrystalline)
    (T : SmoothSite g N) :
    letI := T.category
    ∀ z : HasZeroObject (Sheaf T.topology (ModuleCat.{u} A)), letI := z
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, SmoothTests.modules T⟩
    ∀ (I : InjectiveResolution O) (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj),
      (∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n)))) →
      (∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) →
      (let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
          DerivedCategory.Q) ⋙ derivedReduction G
        ∀ {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z),
          IsBasicTest a → IsBasicTest b → CoversTest (testPair a b) →
          ¬ IsIso (SmoothChart.Arrow.map a) → ¬ IsIso (SmoothChart.Arrow.map b) →
          ∃ (w : SmoothChart g) (p : y ⟶ w) (q : z ⟶ w) (sq : IsPushout a b p q),
            IsIso (F.map (testKernelMap (totals T I) sq))) →
        ∃ H : PrismaticOpen N g ⥤ SmoothOpen g N, H.Full ∧ H.Faithful ∧
          (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) ∧
          (∀ s, ∃ e : (H.obj s).chart.test ≅ (s.index.1.1.U : Scheme),
            e.hom ≫ s.index.1.1.U.ι = (H.obj s).chart.point ∧
            (H.obj s).a = s.index.1.2 ∧ (H.obj s).m = s.index.2.1 ∧ (H.obj s).r = s.index.2.2) ∧
          ∃ e : H.op ⋙ O.obj ≅ (PrismaticOpen.structureModules g N).obj,
            letI : HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A)) :=
              hasZeroObject_of_hasTerminal_object
            let J := (PrismaticOpen.resolution_exists g N).some
            let ι := (HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ I.ι.f 0
            let ι' := (HomologicalComplex.singleObjXSelf (.up ℕ) 0 _).inv ≫ J.ι.f 0
            let π := (PrismaticOpen.toOpens g N).op
            let F := PrismaticOpen.sectionsOnOpens g N
            letI := PrismaticOpen.sectionsOnOpens_preservesZero g N
            let L := ((F.mapHomologicalComplex _).obj J.cocomplex).asFunctor.obj (op ⊤)
            ∃ (r : ∀ n, H.op ⋙ (I.cocomplex.X n).obj ⟶ (J.cocomplex.X n).obj)
              (q : K ⟶ L), QuasiIso q ∧
              Functor.whiskerLeft H.op ι.hom ≫ r 0 = e.hom ≫ ι'.hom ∧
              (∀ n m, Functor.whiskerLeft H.op (I.cocomplex.d n m).hom ≫ r m =
                r n ≫ (J.cocomplex.d n m).hom) ∧
              ∀ (n : ℕ) (s : PrismaticOpen N g), let M := (J.cocomplex.X n).obj
                q.f n ≫ (π.ran.obj M).map (homOfLE (le_top : s.index.1.1.U ≤ ⊤)).op ≫
                  (π.ranCounit.app M).app (op s) = (η n).app (op (H.obj s)) ≫ (r n).app (op s) := by
  let := T.category
  intro z O I K η hη hd hexc
  have := SmoothTests.small T
  obtain ⟨H, hfull, hfaith, him, hobj, ⟨e⟩, hcont, hcocont⟩ := SmoothTests.restriction T
  let : HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A)) :=
    hasZeroObject_of_hasTerminal_object
  let J := (PrismaticOpen.resolution_exists g N).some
  obtain ⟨r, hr, hrd⟩ := SmoothTests.restrict_resolution H I J e.hom
  obtain ⟨q, hq⟩ := SmoothTests.restrict_sections H I J K η r hd hrd
  refine ⟨H, hfull, hfaith, him, hobj, e, r, q, ?_, hr, hrd, hq⟩
  have hgen {x y : SmoothChart g} (a : x ⟶ y) := generator_change hc T I a
  exact comparison_of_basic J T H I K η hη hd r hrd e him hr q hq hgen
    ((reduced_basicDescent_iff_proper_excision (totals T I) (basicCoverGeometry g)
      (totals_terms T I) hgen).mpr hexc)

end Masullo.ADIV.RelativeDiagonal
