module

public import Masullo.PartII.Chapter3.Relative.MixedDiagonal
public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Masullo.PartII.Chapter3.Crystals.ResiduePDBase
public import Masullo.GeneralBases.Sec6
import Masullo.PartII.Chapter3.Relative.DirectImage_Imports
import Masullo.PartII.Chapter3.Relative.DirectImage.Restriction
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionMap
import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent
import Masullo.PartII.Chapter3.Relative.DirectImage.CoverGeometry
import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2. The relative diagonal direct image, (4.2.1) and (4.2.2). -/

public section
noncomputable section
namespace Masullo.ADIV.RelativeDiagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.DerivedExtensionScalars
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) (N : Normalization G)
variable (C : DiagonalChart g) (a : SimplexCategory)
local notation:max "Tests " C:arg => (ObjectProperty.FullSubcategory (above g f C)) × SimplexCategory
local notation:max "B₀ " C:arg a:arg => DiagonalChart.completedEnvelope C (SimplexCategory.len a) N

section

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The comparison on tests with open-immersion
structure morphism. The two resolutions and the large-site cones are fixed. -/
private theorem restriction_comparison [Smooth g] (_hc : G.IsICrystalline)
    (T : SmoothSite g N) :
    letI := T.category
    ∀ z : HasZeroObject (Sheaf T.topology (ModuleCat.{u} A)), letI := z
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, SmoothTests.modules T⟩
    ∀ (I : InjectiveResolution O) (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj),
      (∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n)))) →
      (∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) →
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
  intro z O I K η hη hd
  have := SmoothTests.small T
  obtain ⟨H, hfull, hfaith, him, hobj, ⟨e⟩, hcont, hcocont⟩ := SmoothTests.restriction T
  let : HasZeroObject (Sheaf (PrismaticOpen.topology g N) (ModuleCat.{u} A)) :=
    hasZeroObject_of_hasTerminal_object
  let J := (PrismaticOpen.resolution_exists g N).some
  obtain ⟨r, hr, hrd⟩ := SmoothTests.restrict_resolution H I J e.hom
  obtain ⟨q, hq⟩ := SmoothTests.restrict_sections H I J K η r hd hrd
  refine ⟨H, hfull, hfaith, him, hobj, e, r, q, ?_, hr, hrd, hq⟩
  open SmoothTests.ChartDiagram in
    exact comparison_of_basic J T H I K η hη hd r hrd e him hr q hq
      (fun a => generator_change _hc T I a)
      (reduced_basicDescent_of_excision (totals T I) (basicCoverGeometry g)
        (totals_terms T I) (Binary.reduced_binary_excision T _hc I))

end

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Sections of the smooth-chart structure sheaf
compute the small-site structure complex. The cochains on the large site
are genuine derived sections: in each degree they are the limiting cone
of sections of an injective resolution of the underlying A-module sheaf.
The comparison is induced on those cones by restriction to open immersions
and a map extending the comparison of coefficient sheaves. -/
theorem smooth_sections [Smooth g] (_hc : G.IsICrystalline) (T : SmoothSite g N) :
    letI := T.category
    ∃ z : HasZeroObject (Sheaf T.topology (ModuleCat.{u} A)), letI := z
    ∃ O : Sheaf T.topology (ModuleCat.{u} A),
      Nonempty (O.obj ≅ T.sheaf.obj ⋙ forget₂ _ (AlgCat A) ⋙ forget₂ _ (ModuleCat.{u} A)) ∧
      ∃ (I : InjectiveResolution O) (K : CochainComplex (ModuleCat.{u} A) ℕ)
        (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj),
        (∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n)))) ∧
        (∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) ∧
        Nonempty (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat) ≅
          PrismaticOpen.RGamma g N) ∧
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
  have := SmoothTests.small T
  let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, SmoothTests.modules T⟩
  obtain ⟨z, ⟨I⟩⟩ := SmoothTests.resolution T.topology O
  obtain ⟨K, η, hη, hd⟩ := SmoothTests.sections T.topology I
  obtain ⟨H, hfull, hfaith, him, hobj, e, r, q, hq, he⟩ :=
    restriction_comparison N _hc T z I K η hη hd
  exact ⟨z, O, ⟨Iso.refl _⟩, I, K, η, hη, hd, SmoothTests.comparison_iso g N K q hq,
    H, hfull, hfaith, him, hobj, e, r, q, hq, he⟩

section RawImage
attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {B : GlobalPrism ℚ} (R : Normalization B) (e : (ℚ ⧸ B.I) ≃+* ℚ)
local notation "baseQ" => Spec (CommRingCat.of ℚ)
local notation "gQ" => Spec.map (CommRingCat.ofHom (RingEquiv.toRingHom e))
local notation "pQ" => pullback.fst (terminal.from (baseQ))
  (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)))

/-- Paper: Complete Example II.3.5.1.3, p. 187. The cohomology calculation for the
rational projective line with fixed sites, postcomposition, adjunction,
empty test and resolution of the module structure sheaf. -/
private theorem line_cohomology (_hp : Smooth (pQ)) (_hI : B.I = ⊥) (_hc : B.IsICrystalline)
    (S : SmoothSite ((pQ) ≫ (gQ)) R) (T : SmoothSite (gQ) R) :
    letI := S.category
    letI := T.category
    ∀ H : SmoothOpen ((pQ) ≫ (gQ)) R ⥤ SmoothOpen (gQ) R,
      (∀ s, (H.obj s).chart = SmoothChart.postcompose (gQ) (pQ) s.chart ∧ (H.obj s).a = s.a ∧
        (H.obj s).m = s.m ∧ (H.obj s).r = s.r ∧ HEq (H.obj s).W s.W) →
      (∀ {s t} (k : s ⟶ t), HEq (T.charts (H.map k)).map (S.charts k).map ∧
        HEq (T.simplex (H.map k)) (S.simplex k)) →
      ∀ (F : Sheaf T.topology (ModuleCat.{0} ℚ) ⥤ Sheaf S.topology (ModuleCat.{0} ℚ))
        (D : Sheaf S.topology (ModuleCat.{0} ℚ) ⥤ Sheaf T.topology (ModuleCat.{0} ℚ)),
        Nonempty (F ⊣ D) → Nonempty (F ⋙ sheafToPresheaf _ _ ≅
          sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj H.op) →
        ∀ w : SmoothOpen (gQ) R, IsIso w.chart.point → w.chart.chart.V = ∅ →
          w.a.len = 0 → w.m = 1 → w.r = 1 → w.W = ⊤ →
          ∀ z : HasZeroObject (Sheaf S.topology (ModuleCat.{0} ℚ)), letI := z
          let O : Sheaf S.topology (ModuleCat.{0} ℚ) := ⟨_, SmoothTests.modules S⟩
          ∀ I : InjectiveResolution O,
            let E := D ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op w)
            ∀ hE : E.PreservesZeroMorphisms, letI := hE
            let L := (E.mapHomologicalComplex _).obj I.cocomplex
            Nonempty (L.homology 0 ≅ ModuleCat.of ℚ ℚ) ∧
              ∀ j : ℕ, 0 < j → IsZero (L.homology j) := by sorry

end

/-- Paper: Complete Example II.3.5.1.3, p. 187. At the empty list over the rational point,
degree zero and precision (1,1), the ordinary direct image for the projective
line has only its degree-zero copy of the rationals. The direct image here is
the right adjoint to restriction of sheaves along postcomposition, applied
to an injective resolution and then evaluated on the specified chart. -/
theorem ordinary_projectiveLine :
    ∃ (G : GlobalPrism ℚ) (N : Normalization G) (e : (ℚ ⧸ G.I) ≃+* ℚ),
      G.I = ⊥ ∧ G.IsICrystalline ∧
      let Y := Spec (CommRingCat.of ℚ)
      let g := Spec.map (CommRingCat.ofHom e.toRingHom)
      let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
      let p := pullback.fst (terminal.from Y) (terminal.from P)
      ∃ (S : SmoothSite (p ≫ g) N) (T : SmoothSite g N),
        letI := S.category
        letI := T.category
        ∃ H : SmoothOpen (p ≫ g) N ⥤ SmoothOpen g N,
          (∀ s, (H.obj s).chart = SmoothChart.postcompose g p s.chart ∧ (H.obj s).a = s.a ∧
            (H.obj s).m = s.m ∧ (H.obj s).r = s.r ∧ HEq (H.obj s).W s.W) ∧
          (∀ {s t} (k : s ⟶ t), HEq (T.charts (H.map k)).map (S.charts k).map ∧
            HEq (T.simplex (H.map k)) (S.simplex k)) ∧
          ∃ (F : Sheaf T.topology (ModuleCat.{0} ℚ) ⥤ Sheaf S.topology (ModuleCat.{0} ℚ))
            (D : Sheaf S.topology (ModuleCat.{0} ℚ) ⥤ Sheaf T.topology (ModuleCat.{0} ℚ)),
            Nonempty (F ⊣ D) ∧ Nonempty (F ⋙ sheafToPresheaf _ _ ≅
              sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj H.op) ∧
            ∃ w : SmoothOpen g N, IsIso w.chart.point ∧ w.chart.chart.V = ∅ ∧
              w.a.len = 0 ∧ w.m = 1 ∧ w.r = 1 ∧ w.W = ⊤ ∧
              ∃ z : HasZeroObject (Sheaf S.topology (ModuleCat.{0} ℚ)), letI := z
              ∃ O : Sheaf S.topology (ModuleCat.{0} ℚ),
                Nonempty (O.obj ≅ S.sheaf.obj ⋙ forget₂ _ (AlgCat ℚ) ⋙ forget₂ _ (ModuleCat.{0} ℚ)) ∧
                ∃ I : InjectiveResolution O,
                  let E := D ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op w)
                  ∃ hE : E.PreservesZeroMorphisms, letI := hE
                  let L := (E.mapHomologicalComplex _).obj I.cocomplex
                  Nonempty (L.homology 0 ≅ ModuleCat.of ℚ ℚ) ∧ ∀ j : ℕ, 0 < j → IsZero (L.homology j) := by
  obtain ⟨B, R, e, hI, hc, -⟩ := rational_torus_witness
  let Y := Spec (CommRingCat.of ℚ)
  let g := Spec.map (CommRingCat.ofHom e.toRingHom)
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ)
  let p := pullback.fst (terminal.from Y) (terminal.from P)
  have : IsIso g := inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  have hp : Smooth p := SmoothTests.line_smooth Y
  obtain ⟨S⟩ := smoothSite_exists (p ≫ g) R
  obtain ⟨T⟩ := smoothSite_exists g R
  let := S.category
  let := T.category
  have hsmall := SmoothTests.small S
  obtain ⟨H, hobj, hmap, F, D, ⟨adj⟩, hi⟩ :=
    smooth_module_functoriality g p R S T hsmall
  obtain ⟨w, hw, hv, ha, hm, hr, ht⟩ := SmoothTests.empty_test g R
  let O : Sheaf S.topology (ModuleCat.{0} ℚ) := ⟨_, SmoothTests.modules S⟩
  obtain ⟨z, ⟨I⟩⟩ := SmoothTests.resolution S.topology O
  have : D.IsRightAdjoint := adj.isRightAdjoint
  let E := D ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op w)
  have hE : E.PreservesZeroMorphisms := by
    dsimp only [E]
    infer_instance
  exact ⟨B, R, e, hI, hc, S, T, H, hobj, hmap, F, D, ⟨adj⟩, hi,
    w, hw, hv, ha, hm, hr, ht, z, O, ⟨Iso.refl _⟩, I, hE,
    line_cohomology R e hp hI hc S T H hobj hmap F D ⟨adj⟩ hi w hw hv ha hm hr ht z I hE⟩

end RawImage

/-- Paper: Complete Definition II.3.5.2.1, p. 187. A cochain representative of the iterated
derived limit over affine fibre charts, their generating sets and the entire
fibre simplex category, for a fixed completed base chart. -/
def chartCochains [Smooth g] [Smooth f] :
    LimitCochains (mixedDiagram_exists N C a (f := f)).choose :=
  (limitCochains_exists _).some

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The relative diagonal complex K_c in
D(B_c). Both limits in (4.2.1) are computed on their product index. -/
@[expose] def relativeComplex [Smooth g] [Smooth f] : DerivedCategory (ModuleCat.{u} (B₀ C a)) :=
  DerivedCategory.Q.obj (chartCochains f N C a).complex

section

private theorem chart_noetherian (N : Normalization G) : IsNoetherianRing Γ(Y, C.U) := by
  classical
  let := N.noetherian
  exact isNoetherianRing_of_surjective (MvPolynomial C.V (A ⧸ G.I)) Γ(Y, C.U)
    (MvPolynomial.eval₂Hom (openScalars g C.U) Subtype.val) C.generates

local notation "W" => DerivedCategory.Q.obj
  (LimitCochains.complex (Nonempty.some (limitCochains_exists
    (Sigma.fst (Fibre.model (f := f) C a)))))
local notation "Wₙ " n:arg => DerivedCategory.Q.obj
  (LimitCochains.complex (Nonempty.some (limitCochains_exists (Fibre.order (f := f) C a n))))

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. Reduction of the mixed totalization
to the particular two-order diagram constructed by PD substitution. -/
private theorem mixed_reduction [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} (C.completedReduction a.len N)).functor.obj
      (relativeComplex f N C a) ≅ (W)) := by sorry

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The projection formula for the tower of
crystalline complexes at one base order, retaining every fibre order. -/
private theorem crystalline_projection [Smooth g] [Smooth f] [IsProper f]
    (_hR : IsNoetherianRing Γ(Y, C.U)) (s : Γ(Y, C.U) →+* C.completedPD a.len)
    (_hs : ∀ n : ℕ+, (pdAugmentation_exists C a n).exists.choose.comp
      ((Fibre.projection C a n).comp s) = RingHom.id _) (n : ℕ+) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} (Fibre.projection C a n)).functor.obj
      (W) ≅ (Wₙ n)) := by sorry

private theorem order_reduction [Smooth g] [Smooth f] [IsProper f] (hc : G.IsICrystalline)
    (n : ℕ+) :
    let q := (Fibre.projection C a n).comp (C.completedReduction a.len N)
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj
      (relativeComplex f N C a) ≅ (Wₙ n)) := by
  obtain ⟨e⟩ := mixed_reduction f N C a hc
  obtain ⟨s, hs⟩ := Fibre.split C a
  obtain ⟨w⟩ := crystalline_projection f C a (chart_noetherian C N) s hs n
  exact ⟨(totalDerivedExtensionScalarsComp.{u,0} (C.completedReduction a.len N)
    (Fibre.projection C a n)).symm.app _ ≪≫
    (totalDerivedExtensionScalars.{u,u,0} (Fibre.projection C a n)).functor.mapIso e ≪≫ w⟩

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The crystalline Poincaré lemma
at the first order, where the base PD ideal is zero. -/
private theorem first_order_deRham [Smooth g] [Smooth f] [IsProper f]
    (_hR : IsNoetherianRing Γ(Y, C.U))
    (s : Γ(Y, C.U) →+* factorialPDBase C a 1)
    (_hs : (pdAugmentation_exists C a 1).exists.choose.comp s = RingHom.id _)
    (_hb : Function.Bijective (pdAugmentation_exists C a 1).exists.choose) :
    Nonempty ((Wₙ 1) ≅ (totalDerivedExtensionScalars.{u,u,0} s).functor.obj
      (affineDeRham (morphismRestrict f C.U ≫ C.affine.isoSpec.hom))) := by sorry

private theorem augmented_model [Smooth g] [Smooth f] [IsProper f] (hc : G.IsICrystalline) :
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} (Fibre.evaluation N C a)).functor.obj
      (relativeComplex f N C a) ≅ affineDeRham (morphismRestrict f C.U ≫ C.affine.isoSpec.hom)) := by
  obtain ⟨s, hs⟩ := Fibre.split C a
  let t := (Fibre.projection C a 1).comp s
  obtain ⟨e⟩ := order_reduction f N C a hc 1
  obtain ⟨w⟩ := first_order_deRham f C a (chart_noetherian C N) t (hs 1) (Fibre.first_bijective C a)
  exact Fibre.retract_iso ((Fibre.projection C a 1).comp (C.completedReduction a.len N))
    t (pdAugmentation_exists C a 1).exists.choose (hs 1) _ _ (e ≪≫ w)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The finiteness assertion for the completed
complex before imposing any lower Tor-amplitude bound. -/
private theorem relative_pseudoCoherent [Smooth g] [Smooth f] [IsProper f]
    (_hc : G.IsICrystalline) :
    StacksDraft.PseudoCoherence.IsPseudoCoherent (relativeComplex f N C a) := by sorry

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The relative diagonal complex of a smooth
proper map is perfect over each completed base chart. -/
theorem relative_perfect [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    StacksDraft.Perfect.IsPerfect (relativeComplex f N C a) := by
  obtain ⟨hs, hl⟩ := Fibre.evaluation_properties N C a _hc
  apply Fibre.perfect_of_reduction (Fibre.evaluation N C a) hs _
    (relative_pseudoCoherent f N C a _hc)
  obtain ⟨e⟩ := augmented_model f N C a _hc
  apply StacksDraft.Perfect.isPerfect_of_iso e
  exact Fibre.affineDeRham_perfect _ (chart_noetherian C N)

section Transition
variable {C a} {D : DiagonalChart g} {b : SimplexCategory}

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Every fibre test over the smaller base open
is also a test over the larger one. The fibre positions remain unchanged. -/
@[expose] def restrictTests (h : C.Refines D) : Tests D ⥤ Tests C :=
  (ObjectProperty.ιOfLE (show above g f D ≤ above g f C from
    fun _ hW => hW.trans (fun _ hx => h.subset hx))).prod (𝟭 SimplexCategory)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The base substitution prolongs to the
mixed completions by its maps on the finite precision quotients. -/
theorem mixedBaseMap_exists [Smooth g] [Smooth f] (h : C.Refines D) (θ : a ⟶ b) (i : Tests D) :
    let σ : Variables C a ((restrictTests f h).obj i) → Variables D b i := Sum.map (fun x => (θ.toOrderHom x.1,
      ⟨(Y.presheaf.map (homOfLE h.subset).op) x.2.val, h.members _ x.2.property⟩)) id
    let j := (restrictTests f h).obj i
    ∃! k : MixedRing N C a j →+* MixedRing N D b i,
      ExtendsSubstitution (MvPolynomial.rename σ).toRingHom
        (algebraMap (MvPolynomial (Variables C a j) A) (mixedEnvelope N C a j))
        (algebraMap (MvPolynomial (Variables D b i) A) (mixedEnvelope N D b i))
        (mixedSystem N C a j) (mixedSystem N D b i)
        (((mixedResidues N D b i).toRingHom.comp k).comp (mixedResidues N C a j).symm.toRingHom) := by
  intro σ j
  obtain ⟨φ, hφ, huniq⟩ := mixedRename_existsUnique N C a σ
    (mixedKernel_le_baseRename C a h θ i ((restrictTests f h).obj i).1.property)
  refine ⟨((mixedResidues N D b i).symm.toRingHom.comp φ).comp
    (mixedResidues N C a j).toRingHom, ?_, fun k hk => ?_⟩
  · have hc : ((mixedResidues N D b i).toRingHom.comp
        (((mixedResidues N D b i).symm.toRingHom.comp φ).comp
          (mixedResidues N C a j).toRingHom)).comp
        (mixedResidues N C a j).symm.toRingHom = φ := RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply]
    beta_reduce
    rw [hc]
    exact hφ
  · have hk' := huniq _ hk
    refine RingHom.ext fun x => ?_
    rw [← hk']
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]

section

private def baseParameters (h : C.Refines D) (θ : a ⟶ b) :
    Fin (a.len + 1) × C.V → Fin (b.len + 1) × D.V :=
  fun v => (θ.toOrderHom v.1,
    ⟨(Y.presheaf.map (homOfLE h.subset).op) v.2.val, h.members _ v.2.property⟩)

private theorem system_map_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (F : System R) (H : System S) (J : System T) (φ : R →+* S) (ψ : S →+* T)
    (hφ : ∀ n, F.level n ≤ (H.level n).comap φ)
    (hψ : ∀ n, H.level n ≤ (J.level n).comap ψ)
    (h : ∀ n, F.level n ≤ (J.level n).comap (ψ.comp φ)) :
    (H.map J ψ id monotone_id hψ).comp (F.map H φ id monotone_id hφ) =
      F.map J (ψ.comp φ) id monotone_id h := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  show Ideal.quotientMap (J.level n) ψ (hψ n)
      (Ideal.quotientMap (H.level n) φ (hφ n) (x.val n)) =
    Ideal.quotientMap (J.level n) (ψ.comp φ) (h n) (x.val n)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  rfl

private theorem extendsSubstitution_comp {P Q R S T U : Type u}
    [CommRing P] [CommRing Q] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    {s : P →+* Q} {t : Q →+* R} {p : P →+* S} {q : Q →+* T} {r : R →+* U}
    {F : System S} {H : System T} {J : System U}
    {φ : F.limit →+* H.limit} {ψ : H.limit →+* J.limit}
    (hφ : ExtendsSubstitution s p q F H φ) (hψ : ExtendsSubstitution t q r H J ψ) :
    ExtendsSubstitution (t.comp s) p r F J (ψ.comp φ) := by
  obtain ⟨α, hα, hF, rfl⟩ := hφ
  obtain ⟨β, hβ, hH, rfl⟩ := hψ
  refine ⟨β.comp α, ?_, fun n x hx => hH n (hF n hx), system_map_comp _ _ _ _ _ _ _ _⟩
  rw [RingHom.comp_assoc, hα, ← RingHom.comp_assoc, hβ, RingHom.comp_assoc]

private theorem extendsSubstitution_compAlg {P Q R S T U : Type u}
    [CommRing P] [CommRing Q] [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra A P] [Algebra A Q] [Algebra A R]
    {s : P →ₐ[A] Q} {t : Q →ₐ[A] R} {p : P →+* S} {q : Q →+* T} {r : R →+* U}
    {F : System S} {H : System T} {J : System U}
    {φ : F.limit →+* H.limit} {ψ : H.limit →+* J.limit}
    (hφ : ExtendsSubstitution s.toRingHom p q F H φ)
    (hψ : ExtendsSubstitution t.toRingHom q r H J ψ) :
    ExtendsSubstitution (t.comp s).toRingHom p r F J (ψ.comp φ) :=
  extendsSubstitution_comp hφ hψ

private theorem extendsSubstitution_congr {P Q S T : Type u}
    [CommRing P] [CommRing Q] [CommRing S] [CommRing T] [Algebra A P] [Algebra A Q]
    {s s' : P →ₐ[A] Q} {p : P →+* S} {q : Q →+* T} {F : System S} {H : System T}
    {φ : F.limit →+* H.limit} (h : s = s') (hφ : ExtendsSubstitution s.toRingHom p q F H φ) :
    ExtendsSubstitution s'.toRingHom p q F H φ :=
  h ▸ hφ

private theorem completedMap_extends [Smooth g] (h : C.Refines D) (θ : a ⟶ b) :
    ExtendsSubstitution (DiagonalChart.substitution h θ).toRingHom (C.polynomialMap a.len N)
      (D.polynomialMap b.len N) (C.precisionSystem a.len N) (D.precisionSystem b.len N)
      (DiagonalChart.completedMap N h θ) :=
  ⟨(DiagonalChart.envelopeMap N h θ).toRingHom,
    (DiagonalChart.envelopeMap_exists N h θ).exists.choose_spec,
    fun _ => DiagonalChart.precision_map N h θ le_rfl le_rfl, rfl⟩

private theorem mixedBaseMap_scalar [Smooth g] [Smooth f] (h : C.Refines D) (θ : a ⟶ b)
    (i : Tests D) :
    ((mixedBaseMap_exists f N h θ i).exists.choose).comp
        (baseInclusion N C a ((restrictTests f h).obj i)) =
      (baseInclusion N D b i).comp (DiagonalChart.completedMap N h θ) := by
  have hM := (mixedBaseMap_exists f N h θ i).exists.choose_spec
  have h₁ := extendsSubstitution_compAlg (baseInclusion_spec N C a ((restrictTests f h).obj i)) hM
  have h₂ := extendsSubstitution_compAlg (completedMap_extends N h θ) (baseInclusion_spec N D b i)
  have hs : (MvPolynomial.rename Sum.inl).comp (DiagonalChart.substitution h θ) =
      (MvPolynomial.rename (Sum.map (baseParameters h θ) id :
        Variables C a ((restrictTests f h).obj i) → Variables D b i)).comp
        (MvPolynomial.rename Sum.inl) := by
    rw [DiagonalChart.substitution, MvPolynomial.rename_comp_rename,
      MvPolynomial.rename_comp_rename]
    rfl
  have hu := baseSubstitution_unique N C a _ h₁ (extendsSubstitution_congr hs h₂)
  refine RingHom.ext fun x => (mixedResidues N D b i).injective ?_
  refine Eq.trans ?_ (RingHom.congr_fun hu x)
  exact congrArg (fun z => mixedResidues N D b i ((mixedBaseMap_exists f N h θ i).exists.choose z))
    ((mixedResidues N C a ((restrictTests f h).obj i)).symm_apply_apply _).symm

private theorem mixedBaseMap_natural [Smooth g] [Smooth f] (h : C.Refines D) (θ : a ⟶ b)
    {i₁ i₂ : Tests D} (t : i₁ ⟶ i₂) :
    let DC := (mixedDiagram_exists N C a (f := f)).choose
    let DD := (mixedDiagram_exists N D b (f := f)).choose
    let e := (mixedDiagram_exists N C a (f := f)).choose_spec.choose
    let e' := (mixedDiagram_exists N D b (f := f)).choose_spec.choose
    let M (i : Tests D) := (mixedBaseMap_exists f N h θ i).exists.choose
    (((e' i₂).symm.toRingHom.comp (M i₂)).comp (e _).toRingHom).comp
        (DC.map ((restrictTests f h).map t)).hom.toRingHom =
      (DD.map t).hom.toRingHom.comp (((e' i₁).symm.toRingHom.comp (M i₁)).comp (e _).toRingHom) := by
  dsimp only
  have hC := (mixedDiagram_exists N C a (f := f)).choose_spec.choose_spec.2
    ((restrictTests f h).map t)
  have hD := (mixedDiagram_exists N D b (f := f)).choose_spec.choose_spec.2 t
  have hM₁ := (mixedBaseMap_exists f N h θ i₁).exists.choose_spec
  have hM₂ := (mixedBaseMap_exists f N h θ i₂).exists.choose_spec
  have c₁ := extendsSubstitution_compAlg hC hM₂
  have c₂ := extendsSubstitution_compAlg hM₁ hD
  have r : i₁.1.obj.Refines i₂.1.obj := leOfHom t.1.hom
  have hs : (MvPolynomial.rename (R := A) (Sum.map id (fun z => (t.2.toOrderHom z.1,
          ⟨(X.presheaf.map (homOfLE r.subset).op) z.2.val, r.members _ z.2.property⟩)) :
          Variables D b i₁ → Variables D b i₂)).comp
        (MvPolynomial.rename (Sum.map (baseParameters h θ) id :
          Variables C a ((restrictTests f h).obj i₁) → Variables D b i₁)) =
      (MvPolynomial.rename (Sum.map (baseParameters h θ) id :
          Variables C a ((restrictTests f h).obj i₂) → Variables D b i₂)).comp
        (MvPolynomial.rename (R := A) (Sum.map id (fun z => (t.2.toOrderHom z.1,
          ⟨(X.presheaf.map (homOfLE r.subset).op) z.2.val, r.members _ z.2.property⟩)) :
          Variables C a ((restrictTests f h).obj i₁) →
            Variables C a ((restrictTests f h).obj i₂))) := by
    rw [MvPolynomial.rename_comp_rename, MvPolynomial.rename_comp_rename]
    congr 1
    funext v
    cases v <;> rfl
  have hu := mixedRename_unique N C a _ c₁ (extendsSubstitution_congr hs c₂)
  refine RingHom.ext fun y => (mixedDiagram_exists N D b (f := f)).choose_spec.choose i₂ |>.injective
    ((mixedResidues N D b i₂).injective ?_)
  have hy := RingHom.congr_fun hu
    ((mixedResidues N C a _) ((mixedDiagram_exists N C a (f := f)).choose_spec.choose _ y))
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply] at hy ⊢
  exact hy

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map on replacements first restricts
a string of fibre charts and then applies the prescribed base substitution to
its value. This formula specifies the map before passing to D(B_c'). -/
theorem chartTransition_exists [Smooth g] [Smooth f] (h : C.Refines D) (θ : a ⟶ b) :
    let φ := DiagonalChart.completedMap N h θ
    let F := ModuleCat.extendScalars.{u} φ
    letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
    let L := chartCochains f N C a
    let L' := chartCochains f N D b
    let e := (mixedDiagram_exists N C a (f := f)).choose_spec.choose
    let e' := (mixedDiagram_exists N D b (f := f)).choose_spec.choose
    ∃! k : (F.mapHomologicalComplex _).obj L.complex ⟶ L'.complex,
      ∀ (n : ℕ) (x : L.complex.X (n : ℤ)) (σ : Fin (n+1) ⥤ Tests D),
        let i := σ.obj (Fin.last n)
        e' i (L'.evaluate n (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _)
          (k.f (n : ℤ)) x) σ) =
          (mixedBaseMap_exists f N h θ i).exists.choose
            (e _ (L.evaluate n x (σ ⋙ restrictTests f h))) := by
  intro φ F L L' e e'
  let DC := (mixedDiagram_exists N C a (f := f)).choose
  let DD := (mixedDiagram_exists N D b (f := f)).choose
  let M (i : Tests D) := (mixedBaseMap_exists f N h θ i).exists.choose
  let T (i : Tests D) : DC.obj ((restrictTests f h).obj i) →+* DD.obj i :=
    ((e' i).symm.toRingHom.comp (M i)).comp (e _).toRingHom
  have hT (i : Tests D) (c : B₀ C a) (y : DC.obj ((restrictTests f h).obj i)) :
      T i (c • y) = φ c • T i y := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    have hb := RingHom.congr_fun
      ((mixedDiagram_exists N C a (f := f)).choose_spec.choose_spec.1 ((restrictTests f h).obj i)) c
    have hb' := RingHom.congr_fun
      ((mixedDiagram_exists N D b (f := f)).choose_spec.choose_spec.1 i) (φ c)
    have hsc := RingHom.congr_fun (mixedBaseMap_scalar f N h θ i) c
    apply (e' i).injective
    refine ((e' i).apply_symm_apply _).trans ?_
    refine (congrArg (M i) hb).trans ?_
    exact hsc.trans hb'.symm
  let Sn (n : ℕ) : L.complex.X (n : ℤ) →ₛₗ[φ] L'.complex.X (n : ℤ) :=
    { toFun := fun x => (L'.evaluate n).symm
        (fun σ => T (σ.obj (Fin.last n)) (L.evaluate n x (σ ⋙ restrictTests f h)))
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        funext σ
        rw [map_add, Pi.add_apply, map_add]
        rfl
      map_smul' := fun c x => by
        rw [← map_smul]
        congr 1
        funext σ
        rw [map_smul, Pi.smul_apply]
        exact hT _ c _ }
  have hSn (n : ℕ) (x : L.complex.X (n : ℤ)) (σ : Fin (n+1) ⥤ Tests D) :
      L'.evaluate n (Sn n x) σ = T _ (L.evaluate n x (σ ⋙ restrictTests f h)) :=
    congrFun ((L'.evaluate n).apply_symm_apply _) σ
  have hd (n : ℕ) (x : L.complex.X (n : ℤ)) :
      Sn (n+1) (L.complex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) x) =
        L'.complex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) (Sn n x) := by
    apply (L'.evaluate (n+1)).injective
    funext σ
    rw [L'.differential n (Sn n x) σ, hSn, L.differential n x (σ ⋙ restrictTests f h), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [map_zsmul, hSn]
    congr 1
    exact RingHom.congr_fun (mixedBaseMap_natural f N h θ (σ.map _)) _
  let gf (m : ℤ) : L.complex.X m ⟶ (ModuleCat.restrictScalars φ).obj (L'.complex.X m) :=
    match m with
    | .ofNat n => ModuleCat.semilinearMapAddEquiv φ _ _ (Sn n)
    | .negSucc _ => 0
  let g : L.complex ⟶ ((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj L'.complex :=
    { f := gf
      comm' := fun m m' hm => by
        rcases m with n | n
        · obtain rfl : m' = ((n + 1 : ℕ) : ℤ) := by
            simp only [ComplexShape.up_Rel, Int.ofNat_eq_natCast] at hm
            omega
          ext x
          exact (hd n x).symm
        · exact (L.negative _ (Int.negSucc_lt_zero n)).eq_of_src _ _ }
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  let k : (F.mapHomologicalComplex _).obj L.complex ⟶ L'.complex :=
    { f := fun m => (adj.homEquiv _ _).symm (g.f m)
      comm' := fun m m' _ => by
        simp only [Functor.mapHomologicalComplex_obj_d]
        rw [← Adjunction.homEquiv_naturality_left_symm,
          ← Adjunction.homEquiv_naturality_right_symm]
        exact congrArg _ (g.comm m m') }
  have hk : ∀ (n : ℕ) (x : L.complex.X (n : ℤ)) (σ : Fin (n+1) ⥤ Tests D),
      e' (σ.obj (Fin.last n)) (L'.evaluate n ((adj.homEquiv _ _) (k.f (n : ℤ)) x) σ) =
        M _ (e _ (L.evaluate n x (σ ⋙ restrictTests f h))) := by
    intro n x σ
    have h1 : (adj.homEquiv _ _) (k.f (n : ℤ)) = g.f (n : ℤ) := Equiv.apply_symm_apply _ _
    rw [h1]
    exact (congrArg (e' _) (hSn n x σ)).trans ((e' _).apply_symm_apply _)
  refine ⟨k, hk, fun k₁ hk₁ => ?_⟩
  ext m : 1
  rcases m with n | n
  · apply (adj.homEquiv _ _).injective
    ext x
    apply (L'.evaluate n).injective
    funext σ
    apply (e' (σ.obj (Fin.last n))).injective
    exact (hk₁ n x σ).trans (hk n x σ).symm
  · exact (L'.negative _ (Int.negSucc_lt_zero n)).eq_of_tgt _ _

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The canonical comparison first maps derived
to termwise scalar extension, then acts on cochains by substitution. -/
def baseChange [Smooth g] [Smooth f] (h : C.Refines D) (θ : a ⟶ b) :
    (totalDerivedExtensionScalars.{u,u,0} (DiagonalChart.completedMap N h θ)).functor.obj
        (relativeComplex f N C a) ⟶ relativeComplex f N D b :=
  let φ := DiagonalChart.completedMap N h θ
  (totalDerivedExtensionScalars.{u,u,0} φ).comparison.app (chartCochains f N C a).complex ≫
    DerivedCategory.Q.map (chartTransition_exists f N h θ).exists.choose

section

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Compatibility on the residue open.
Only the scalar extension of the actual substitution to Γ(D.U) is at issue. -/
private theorem baseChange_on_open [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (h : C.Refines D) (θ : a ⟶ b) :
    IsIso ((totalDerivedExtensionScalars.{u,u,0} (Fibre.evaluation N D b)).functor.map
      (baseChange f N h θ)) := by sorry

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The actual base-change morphism is invertible
for every refinement and every map of base positions. -/
theorem baseChange_isIso [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (h : C.Refines D) (θ : a ⟶ b) : IsIso (baseChange f N h θ) := by
  obtain ⟨hs, hl⟩ := Fibre.evaluation_properties N D b _hc
  exact Fibre.iso_of_reduction (Fibre.evaluation N D b) hs
    (StacksDraft.Perfect.isPerfect_derivedExtensionScalars (DiagonalChart.completedMap N h θ) _
      (relative_perfect f N C a _hc))
    (relative_perfect f N D b _hc) _ (baseChange_on_open f N _hc h θ)

section

private theorem substitution_refl (C : DiagonalChart g) (a : SimplexCategory) :
    DiagonalChart.substitution C.refines_refl (𝟙 a) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [DiagonalChart.substitution, MvPolynomial.rename_X, AlgHom.coe_id, id_eq]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  have hid : (homOfLE C.refines_refl.subset).op = 𝟙 (op C.U) := rfl
  dsimp only
  rw [hid, Y.presheaf.map_id]
  rfl

private theorem system_map_id {R : Type u} [CommRing R] (F : System R)
    (h : ∀ n, F.level n ≤ (F.level n).comap (RingHom.id R)) :
    F.map F (RingHom.id R) id monotone_id h = RingHom.id F.limit := by
  refine RingHom.ext fun x => Subtype.ext (funext fun n => ?_)
  have goal : Ideal.quotientMap (F.level n) (RingHom.id R) (h n) (x.val n) = x.val n := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
    rw [← hy, Ideal.quotientMap_mk, RingHom.id_apply]
  exact goal

private theorem completedMap_refl [Smooth g] (C : DiagonalChart g) (a : SimplexCategory) :
    DiagonalChart.completedMap N C.refines_refl (𝟙 a) = RingHom.id (B₀ C a) := by
  have henv : DiagonalChart.envelopeMap N C.refines_refl (𝟙 a) = AlgHom.id A _ := by
    apply (DiagonalChart.envelopeMap_exists N C.refines_refl (𝟙 a)).unique
      (DiagonalChart.envelopeMap_exists N C.refines_refl (𝟙 a)).exists.choose_spec
    rw [substitution_refl C a]
    rfl
  simp only [DiagonalChart.completedMap, henv]
  exact system_map_id _ _

private theorem mixedBaseMap_refl [Smooth g] [Smooth f] (C : DiagonalChart g)
    (a : SimplexCategory) (i : Tests C) :
    (mixedBaseMap_exists f N C.refines_refl (𝟙 a) i).exists.choose = RingHom.id _ := by
  apply (mixedBaseMap_exists f N C.refines_refl (𝟙 a) i).unique
    (mixedBaseMap_exists f N C.refines_refl (𝟙 a) i).exists.choose_spec
  let σ : Variables C a i → Variables C a i := Sum.map (fun v =>
    (SimplexCategory.Hom.toOrderHom (𝟙 a) v.1, ⟨(Y.presheaf.map (homOfLE C.refines_refl.subset).op) v.2.val,
      C.refines_refl.members _ v.2.property⟩)) id
  have hs : MvPolynomial.rename (R := A) σ = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [MvPolynomial.rename_X, AlgHom.coe_id, id_eq]
    cases v with
    | inl v =>
      apply congrArg (fun w => MvPolynomial.X (Sum.inl w : Variables C a i))
      refine Prod.ext rfl (Subtype.ext ?_)
      have hid : (homOfLE C.refines_refl.subset).op = 𝟙 (op C.U) := rfl
      dsimp only
      rw [hid, Y.presheaf.map_id]
      rfl
    | inr v => rfl
  have hmap : ExtendsSubstitution (MvPolynomial.rename (R := A) σ).toRingHom
      (algebraMap _ (mixedEnvelope N C a i)) (algebraMap _ (mixedEnvelope N C a i))
      (mixedSystem N C a i) (mixedSystem N C a i)
      (((mixedResidues N C a i).toRingHom.comp (RingHom.id _)).comp
        (mixedResidues N C a i).symm.toRingHom) := by
    rw [hs]
    refine ⟨RingHom.id _, rfl, fun n => ?_, ?_⟩
    · intro x hx
      exact hx
    · have h := system_map_id (mixedSystem N C a i) (fun _ _ hx => hx)
      rw [h]
      refine RingHom.ext fun x => ?_
      exact (mixedResidues N C a i).apply_symm_apply x
  exact hmap

private theorem derived_transition_refl {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (φ : R →+* R) (h : φ = RingHom.id R)
    (k : ((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex _).obj P ⟶ P)
    (hk : ∀ (n : ℤ) (x : P.X n),
      ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ (k.f n)) x = x) :
    (totalDerivedExtensionScalars.{u,u,0} φ).comparison.app P ≫ DerivedCategory.Q.map k =
      eqToHom (congrArg (fun t => (totalDerivedExtensionScalars.{u,u,0} t).functor.obj
        (DerivedCategory.Q.obj P)) h) ≫
        (totalDerivedExtensionScalarsId.{u,0} R).inv.app (DerivedCategory.Q.obj P) := by
  subst φ
  let e := NatIso.mapHomologicalComplex (ModuleCat.extendScalarsId.{u,u} R)
    (ComplexShape.up ℤ)
  have he : k = e.hom.app P := by
    ext n : 1
    apply ((ModuleCat.extendRestrictScalarsAdj (RingHom.id R)).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    ext x
    exact (hk n x).trans ((ModuleCat.extendScalarsId_hom_app_one_tmul (P.X n) x).symm)
  have hcomp := totalDerivedExtensionScalarsId_comparison.{u,0} R P
  have hright : (extensionOfScalarsComplexId.{u,0} R).inv.app P ≫
      DerivedCategory.Q.map (e.hom.app P) = 𝟙 _ :=
    (extensionOfScalarsComplexId.{u,0} R).inv_hom_id_app P
  rw [he]
  simp only [eqToHom_refl, Category.id_comp]
  apply (cancel_epi ((totalDerivedExtensionScalarsId.{u,0} R).hom.app
    (DerivedCategory.Q.obj P))).mp
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ DerivedCategory.Q.map (e.hom.app P)) hcomp).trans
      (hright.trans ((totalDerivedExtensionScalarsId.{u,0} R).hom_inv_id_app
        (DerivedCategory.Q.obj P)).symm))

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Substitution by the identity acts by the
unit identification for derived scalar extension. -/
theorem baseChange_id [Smooth g] [Smooth f] (C : DiagonalChart g) (a : SimplexCategory) :
    let B := C.completedEnvelope a.len N
    let K := relativeComplex f N C a
    let φ := DiagonalChart.completedMap N C.refines_refl (𝟙 a)
    ∃ h : φ = RingHom.id B,
      baseChange f N C.refines_refl (𝟙 a) =
        eqToHom (congrArg (fun t => (totalDerivedExtensionScalars.{u,u,0} t).functor.obj K) h) ≫
          (totalDerivedExtensionScalarsId.{u,0} B).inv.app K := by
  dsimp only
  let φ := DiagonalChart.completedMap N C.refines_refl (𝟙 a)
  let L := chartCochains f N C a
  let t := (chartTransition_exists f N C.refines_refl (𝟙 a)).exists.choose
  have hφ : φ = RingHom.id (B₀ C a) := completedMap_refl N C a
  refine ⟨hφ, derived_transition_refl L.complex φ hφ t ?_⟩
  intro n x
  cases n with
  | ofNat n =>
    apply (L.evaluate n).injective
    funext σ
    let e := (mixedDiagram_exists N C a (f := f)).choose_spec.choose
    apply (e (σ.obj (Fin.last n))).injective
    have hs := (chartTransition_exists f N C.refines_refl (𝟙 a)).exists.choose_spec n x σ
    have hm := mixedBaseMap_refl f N C a (σ.obj (Fin.last n))
    have hvalue := DFunLike.congr_fun hm
      (e _ (L.evaluate n x (σ ⋙ restrictTests f C.refines_refl)))
    exact hs.trans hvalue
  | negSucc n =>
    have hz : IsZero (L.complex.X (Int.negSucc n)) := L.negative _ (Int.negSucc_lt_zero n)
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _


section

variable {E : DiagonalChart g} {c : SimplexCategory}

private theorem baseParameters_comp (h : C.Refines D) (k : D.Refines E)
    (θ : a ⟶ b) (η : b ⟶ c) (v : Fin (a.len + 1) × C.V) :
    baseParameters (h.trans k) (θ ≫ η) v = baseParameters k η (baseParameters h θ v) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  have hcomp : (homOfLE (h.trans k).subset).op =
      (homOfLE h.subset).op ≫ (homOfLE k.subset).op := rfl
  dsimp only [baseParameters]
  rw [hcomp, Y.presheaf.map_comp]
  rfl

private theorem substitution_comp (h : C.Refines D) (k : D.Refines E)
    (θ : a ⟶ b) (η : b ⟶ c) :
    DiagonalChart.substitution (A := A) (h.trans k) (θ ≫ η) =
      (DiagonalChart.substitution k η).comp (DiagonalChart.substitution h θ) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [DiagonalChart.substitution, AlgHom.comp_apply, MvPolynomial.rename_X]
  exact congrArg MvPolynomial.X (baseParameters_comp h k θ η v)

private theorem completedMap_comp [Smooth g] (h : C.Refines D) (k : D.Refines E)
    (θ : a ⟶ b) (η : b ⟶ c) :
    (DiagonalChart.completedMap N k η).comp (DiagonalChart.completedMap N h θ) =
      DiagonalChart.completedMap N (h.trans k) (θ ≫ η) := by
  have he : DiagonalChart.envelopeMap N (h.trans k) (θ ≫ η) =
      (DiagonalChart.envelopeMap N k η).comp (DiagonalChart.envelopeMap N h θ) := by
    refine (DiagonalChart.envelopeMap_exists N (h.trans k) (θ ≫ η)).unique
      (DiagonalChart.envelopeMap_exists N (h.trans k) (θ ≫ η)).exists.choose_spec ?_
    rw [substitution_comp h k θ η]
    have h₁ : (DiagonalChart.envelopeMap N h θ).toRingHom.comp (C.polynomialMap a.len N) =
        (D.polynomialMap b.len N).comp (DiagonalChart.substitution h θ).toRingHom :=
      (DiagonalChart.envelopeMap_exists N h θ).exists.choose_spec
    have h₂ : (DiagonalChart.envelopeMap N k η).toRingHom.comp (D.polynomialMap b.len N) =
        (E.polynomialMap c.len N).comp (DiagonalChart.substitution k η).toRingHom :=
      (DiagonalChart.envelopeMap_exists N k η).exists.choose_spec
    change ((DiagonalChart.envelopeMap N k η).toRingHom.comp
        (DiagonalChart.envelopeMap N h θ).toRingHom).comp (C.polynomialMap a.len N) =
      (E.polynomialMap c.len N).comp
        ((DiagonalChart.substitution k η).toRingHom.comp
          (DiagonalChart.substitution h θ).toRingHom)
    rw [RingHom.comp_assoc, h₁, ← RingHom.comp_assoc, h₂, RingHom.comp_assoc]
  simp only [DiagonalChart.completedMap, he]
  exact system_map_comp _ _ _ _ _ _ _ _

private theorem mixedBaseMap_comp [Smooth g] [Smooth f] (h : C.Refines D) (k : D.Refines E)
    (θ : a ⟶ b) (η : b ⟶ c) (i : Tests E) :
    ((mixedBaseMap_exists f N k η i).exists.choose).comp
        (mixedBaseMap_exists f N h θ ((restrictTests f k).obj i)).exists.choose =
      (mixedBaseMap_exists f N (h.trans k) (θ ≫ η) i).exists.choose := by
  let j := (restrictTests f k).obj i
  let l := (restrictTests f h).obj j
  let s := MvPolynomial.rename (R := A) (Sum.map (baseParameters h θ) id :
    Variables C a l → Variables D b j)
  let t := MvPolynomial.rename (R := A) (Sum.map (baseParameters k η) id :
    Variables D b j → Variables E c i)
  let v := MvPolynomial.rename (R := A) (Sum.map (baseParameters (h.trans k) (θ ≫ η)) id :
    Variables C a l → Variables E c i)
  have hs : v = t.comp s := by
    apply MvPolynomial.algHom_ext
    intro z
    simp only [v, t, s, AlgHom.comp_apply, MvPolynomial.rename_X]
    cases z with
    | inl z =>
      exact congrArg (fun w => (MvPolynomial.X (Sum.inl w) : MvPolynomial (Variables E c i) A))
        (baseParameters_comp h k θ η z)
    | inr z => rfl
  let α := (mixedBaseMap_exists f N h θ j).exists.choose
  let β := (mixedBaseMap_exists f N k η i).exists.choose
  let e₀ := mixedResidues N C a l
  let e₁ := mixedResidues N D b j
  let e₂ := mixedResidues N E c i
  let α' := (e₁.toRingHom.comp α).comp e₀.symm.toRingHom
  let β' := (e₂.toRingHom.comp β).comp e₁.symm.toRingHom
  have hα : ExtendsSubstitution s.toRingHom
      (algebraMap (MvPolynomial (Variables C a l) A) (mixedEnvelope N C a l))
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j)) _ _ α' :=
    (mixedBaseMap_exists f N h θ j).exists.choose_spec
  have hβ : ExtendsSubstitution t.toRingHom
      (algebraMap (MvPolynomial (Variables D b j) A) (mixedEnvelope N D b j))
      (algebraMap (MvPolynomial (Variables E c i) A) (mixedEnvelope N E c i)) _ _ β' :=
    (mixedBaseMap_exists f N k η i).exists.choose_spec
  have hcomp : β'.comp α' = (e₂.toRingHom.comp (β.comp α)).comp e₀.symm.toRingHom := by
    refine RingHom.ext fun x => ?_
    simp only [β', α', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  have hsubst := extendsSubstitution_comp hα hβ
  rw [hcomp] at hsubst
  have hsubst' : ExtendsSubstitution v.toRingHom
      (algebraMap (MvPolynomial (Variables C a l) A) (mixedEnvelope N C a l))
      (algebraMap (MvPolynomial (Variables E c i) A) (mixedEnvelope N E c i)) _ _
      ((e₂.toRingHom.comp (β.comp α)).comp e₀.symm.toRingHom) := by
    rw [hs]
    exact hsubst
  exact (mixedBaseMap_exists f N (h.trans k) (θ ≫ η) i).unique hsubst'
    (mixedBaseMap_exists f N (h.trans k) (θ ≫ η) i).exists.choose_spec

end

section

open scoped TensorProduct

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable (φ : R →+* S) (ψ : S →+* T)
variable {P : CochainComplex (ModuleCat.{u} R) ℤ} {Q : CochainComplex (ModuleCat.{u} S) ℤ}
variable {W : CochainComplex (ModuleCat.{u} T) ℤ}

private theorem extendComplex_comp_homEquiv
    (k₁ : ((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ Q)
    (k₂ : ((ModuleCat.extendScalars.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ⟶ W)
    (n : ℤ) (x : P.X n) :
    ((ModuleCat.extendRestrictScalarsAdj (ψ.comp φ)).homEquiv _ _
      (((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp.{u,u} φ ψ) _).hom.app P ≫
        ((ModuleCat.extendScalars.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map k₁ ≫ k₂).f n)) x =
      ((ModuleCat.extendRestrictScalarsAdj ψ).homEquiv _ _ (k₂.f n))
        (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ (k₁.f n)) x) := by
  simp only [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply, HomologicalComplex.comp_f]
  change k₂.f n (((ModuleCat.extendScalars ψ).map (k₁.f n))
    ((ModuleCat.extendScalarsComp φ ψ).hom.app (P.X n) ((1 : T) ⊗ₜ x))) = _
  rw [ModuleCat.extendScalarsComp_hom_app_one_tmul]
  exact congrArg (fun y : (ModuleCat.extendScalars ψ).obj (Q.X n) => k₂.f n y)
    (ModuleCat.ExtendScalars.map_tmul ψ (k₁.f n) (1 : T) ((ModuleCat.extendRestrictScalarsAdj φ).unit.app (P.X n) x))

private theorem derived_transition_comp (χ : R →+* T) (w : ψ.comp φ = χ)
    (k₁ : ((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ Q)
    (k₂ : ((ModuleCat.extendScalars.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q ⟶ W)
    (k : ((ModuleCat.extendScalars.{u} χ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ W)
    (hk : ∀ (n : ℤ) (x : P.X n),
      ((ModuleCat.extendRestrictScalarsAdj χ).homEquiv _ _ (k.f n)) x =
        ((ModuleCat.extendRestrictScalarsAdj ψ).homEquiv _ _ (k₂.f n))
          (((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ (k₁.f n)) x)) :
    (totalDerivedExtensionScalars.{u,u,0} ψ).functor.map ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app P ≫
      DerivedCategory.Q.map k₁) ≫ (totalDerivedExtensionScalars.{u,u,0} ψ).comparison.app Q ≫
      DerivedCategory.Q.map k₂ =
      (totalDerivedExtensionScalarsComp.{u,0} φ ψ).hom.app (DerivedCategory.Q.obj P) ≫
        eqToHom (congrArg (fun t => (totalDerivedExtensionScalars.{u,u,0} t).functor.obj (DerivedCategory.Q.obj P)) w) ≫
        (totalDerivedExtensionScalars.{u,u,0} χ).comparison.app P ≫ DerivedCategory.Q.map k := by
  subst χ
  let e := NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp.{u,u} φ ψ) (ComplexShape.up ℤ)
  have hchain : k = e.hom.app P ≫ ((ModuleCat.extendScalars.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map k₁ ≫ k₂ := by
    ext n : 1
    apply ((ModuleCat.extendRestrictScalarsAdj (ψ.comp φ)).homEquiv _ _).injective
    apply ModuleCat.hom_ext
    ext x
    exact (hk n x).trans (extendComplex_comp_homEquiv φ ψ k₁ k₂ n x).symm
  have hnat : (totalDerivedExtensionScalars.{u,u,0} ψ).functor.map (DerivedCategory.Q.map k₁) ≫
        (totalDerivedExtensionScalars.{u,u,0} ψ).comparison.app Q =
      (totalDerivedExtensionScalars.{u,u,0} ψ).comparison.app (((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map (((ModuleCat.extendScalars.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map k₁) :=
    (totalDerivedExtensionScalars.{u,u,0} ψ).comparison.naturality k₁
  have hcomp := totalDerivedExtensionScalarsComp_comparison.{u,0} φ ψ P
  have he : (extensionOfScalarsComplexComp.{u,0} φ ψ).inv.app P ≫
      DerivedCategory.Q.map (e.hom.app P) = 𝟙 _ :=
    (extensionOfScalarsComplexComp.{u,0} φ ψ).inv_hom_id_app P
  -- Compare the two paths through termwise scalar extension.
  let F := (totalDerivedExtensionScalars.{u,u,0} ψ).functor
  let first := F.map ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app P)
  let next := (totalDerivedExtensionScalars.{u,u,0} ψ).comparison.app
    (((ModuleCat.extendScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
  let middle := DerivedCategory.Q.map
    (((ModuleCat.extendScalars.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map k₁)
  let last := DerivedCategory.Q.map k₂
  let forward := DerivedCategory.Q.map (e.hom.app P)
  let backward := (extensionOfScalarsComplexComp.{u,0} φ ψ).inv.app P
  let scalarComp := (totalDerivedExtensionScalarsComp.{u,0} φ ψ).hom.app (DerivedCategory.Q.obj P)
  let composite := (totalDerivedExtensionScalars.{u,u,0} (ψ.comp φ)).comparison.app P
  have hleft := (congrArg (first ≫ ·)
    (Category.assoc (F.map (DerivedCategory.Q.map k₁))
      ((totalDerivedExtensionScalars.{u,u,0} ψ).comparison.app Q) last)).symm.trans
      ((congrArg (fun z => first ≫ z ≫ last) hnat).trans
        (congrArg (first ≫ ·) (Category.assoc next middle last)))
  have hright := (Category.assoc scalarComp composite (forward ≫ middle ≫ last)).symm.trans
    ((congrArg (fun z => z ≫ forward ≫ middle ≫ last) hcomp.symm).trans
      ((Category.assoc first (next ≫ backward) (forward ≫ middle ≫ last)).trans
        (congrArg (first ≫ ·) (Category.assoc next backward (forward ≫ middle ≫ last)))))
  have hcancel := (congrArg (fun z => first ≫ next ≫ z)
    (Category.assoc backward forward (middle ≫ last))).symm.trans
      ((congrArg (fun z => first ≫ next ≫ z ≫ middle ≫ last) he).trans
        (congrArg (fun z => first ≫ next ≫ z) (Category.id_comp (middle ≫ last))))
  simp only [hchain, eqToHom_refl, Category.id_comp, Functor.map_comp]
  rw [F.map_comp ((totalDerivedExtensionScalars.{u,u,0} φ).comparison.app P)
    (DerivedCategory.Q.map k₁)]
  exact (Category.assoc first _ _).trans (hleft.trans (hright.trans hcancel).symm)

end

/-- Paper: Complete Definition II.3.5.2.1, p. 187. Base changes compose under the canonical
scalar-tower identification, including changes of the base simplex. -/
theorem baseChange_comp [Smooth g] [Smooth f] {E : DiagonalChart g} {c : SimplexCategory}
    (h : C.Refines D) (k : D.Refines E) (θ : a ⟶ b) (η : b ⟶ c) :
    let φ := DiagonalChart.completedMap N h θ
    let ψ := DiagonalChart.completedMap N k η
    let K := relativeComplex f N C a
    ∃ w : ψ.comp φ = DiagonalChart.completedMap N (h.trans k) (θ ≫ η),
      (totalDerivedExtensionScalars.{u,u,0} ψ).functor.map (baseChange f N h θ) ≫ baseChange f N k η =
        (totalDerivedExtensionScalarsComp.{u,0} φ ψ).hom.app K ≫
          eqToHom (congrArg (fun t => (totalDerivedExtensionScalars.{u,u,0} t).functor.obj K) w) ≫
          baseChange f N (h.trans k) (θ ≫ η) := by
  dsimp only
  let φ := DiagonalChart.completedMap N h θ
  let ψ := DiagonalChart.completedMap N k η
  let χ := DiagonalChart.completedMap N (h.trans k) (θ ≫ η)
  let L := chartCochains f N C a
  let L'' := chartCochains f N E c
  let t₁ := (chartTransition_exists f N h θ).exists.choose
  let t₂ := (chartTransition_exists f N k η).exists.choose
  let t := (chartTransition_exists f N (h.trans k) (θ ≫ η)).exists.choose
  have w : ψ.comp φ = χ := completedMap_comp N h k θ η
  refine ⟨w, ?_⟩
  simp only [baseChange]
  apply derived_transition_comp φ ψ χ w t₁ t₂ t
  intro n x
  cases n with
  | ofNat n =>
    apply (L''.evaluate n).injective
    funext σ
    let i := σ.obj (Fin.last n)
    let e := (mixedDiagram_exists N E c (f := f)).choose_spec.choose
    let e₀ := (mixedDiagram_exists N C a (f := f)).choose_spec.choose
    let y := ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ (t₁.f (n : ℤ))) x
    apply (e i).injective
    have ht := (chartTransition_exists f N (h.trans k) (θ ≫ η)).exists.choose_spec n x σ
    have ht₂ := (chartTransition_exists f N k η).exists.choose_spec n y σ
    have ht₁ := (chartTransition_exists f N h θ).exists.choose_spec
      n x (σ ⋙ restrictTests f k)
    have hvalue := DFunLike.congr_fun (mixedBaseMap_comp f N h k θ η i)
      (e₀ _ (L.evaluate n x ((σ ⋙ restrictTests f k) ⋙ restrictTests f h)))
    exact ht.trans (hvalue.symm.trans
      ((congrArg (mixedBaseMap_exists f N k η i).exists.choose ht₁).symm.trans ht₂.symm))
  | negSucc n =>
    have hz : IsZero (L''.complex.X (Int.negSucc n)) := L''.negative _ (Int.negSucc_lt_zero n)
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _


end Transition

section Fibre

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The canonical projection from the completed
PD chart to its positive factorial quotient. -/
def pdProjection (n : ℕ+) : C.completedPD a.len →+* factorialPDBase C a n :=
  let F := pdSystem (C.pdEnvelope a.len).object.dividedPowers
  (Pi.evalRingHom (fun k => (C.pdEnvelope a.len).object ⧸ F.level k) n.val).comp F.limit.subtype

/-- Characterizing lemma for `pdProjection` (interface, not a paper item): the projection
evaluates a compatible family of residues at the factorial level `n`. -/
theorem pdProjection_def (n : ℕ+) :
    pdProjection C a n =
      let F := pdSystem (C.pdEnvelope a.len).object.dividedPowers
      (Pi.evalRingHom (fun k => (C.pdEnvelope a.len).object ⧸ F.level k) n.val).comp
        F.limit.subtype := by
  rfl


/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Fixing base order n, take the fibre envelope
over its prescribed PD base and then truncate *its* PD ideal at order k. -/
@[expose] def crystallineTerm (i : Tests C) (n k : ℕ+) : DividedPowerRing.{u} :=
  let L := (finiteRelativeEnvelope C a i n).object
  Cris.pdQuotient L (.mk' (truncationIdeal_isSubDPIdeal L ⟨k.val.factorial, Nat.factorial_pos _⟩ k))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The polynomial map to the finite fibre
resolution retains the coefficient ring Dₙ and all named fibre variables. -/
def crystallineParameters (i : Tests C) (n k : ℕ+) :
    MvPolynomial (Fin (i.2.len+1) × i.1.obj.V) (factorialPDBase C a n) →+* crystallineTerm f C a i n k :=
  let L := finiteRelativeEnvelope C a i n
  (Ideal.Quotient.mk (truncationIdeal L.object ⟨k.val.factorial, Nat.factorial_pos _⟩ k)).comp L.map

local notation:max "PDTests " C:arg => ((ObjectProperty.FullSubcategory (above g f C)) × SimplexCategory) ×
  (ℕ+ × ℕ+)ᵒᵈ

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. The finite PD resolution varies over fibre
charts, fibre positions and two independent factorial orders. Its maps preserve
the actual powers on the joint ideal and substitute the prescribed variables. -/
def IsPDResolution (diagram : PDTests C ⥤ CommAlgCat.{u} (C.completedPD a.len)) : Prop :=
  ∃ e : ∀ i : PDTests C, diagram.obj i ≃+* crystallineTerm f C a i.1 i.2.1 i.2.2,
    (∀ (i : PDTests C) (x : C.completedPD a.len),
      e i (algebraMap _ _ x) = crystallineParameters f C a i.1 i.2.1 i.2.2
        (MvPolynomial.C (pdProjection C a i.2.1 x))) ∧
    ∀ {i j : PDTests C} (t : i ⟶ j),
      let h : i.1.1.obj.Refines j.1.1.obj := leOfHom t.1.1.hom
      let φ := (e j).toRingHom.comp ((diagram.map t).hom.toRingHom.comp (e i).symm.toRingHom)
      (crystallineTerm f C a i.1 i.2.1 i.2.2).dividedPowers.IsDPMorphism
        (crystallineTerm f C a j.1 j.2.1 j.2.2).dividedPowers φ ∧
      ∀ (p : Fin (i.1.2.len+1)) (z : i.1.1.obj.V),
        φ (crystallineParameters f C a i.1 i.2.1 i.2.2 (MvPolynomial.X (p,z))) =
          crystallineParameters f C a j.1 j.2.1 j.2.2
            (MvPolynomial.X (t.1.2.toOrderHom p,
              ⟨(X.presheaf.map (homOfLE h.subset).op) z.val, h.members _ z.property⟩))

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. The derived fibre at the completed PD
chart is the derived limit of the relative crystalline resolutions over D_n.
At each n, the second order and the source simplex still run independently. -/
theorem relative_crystalline_fibre [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    (∃ D, IsPDResolution f C a D) ∧ ∀ D, IsPDResolution f C a D → ∀ L : LimitCochains D,
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} (C.completedReduction a.len N)).functor.obj
      (relativeComplex f N C a) ≅ DerivedCategory.Q.obj L.complex) := by
  exact Fibre.transport (f := f) C a _ (mixed_reduction f N C a _hc)

section

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. Comparison of the explicit factorial
PD resolution at fixed base order with the GB structure crystal. Both
complexes here have additive coefficients and use the same finite base. -/
private theorem order_crystalline [Smooth g] [Smooth f] [IsProper f]
    (_hR : IsNoetherianRing Γ(Y, C.U)) (n : ℕ+)
    (_hb : (pdSystem (factorialPDBase C a n).dividedPowers).level n.val = ⊥) :
    let D := factorialPDBase C a n
    let aug := (pdAugmentation_exists C a n).exists.choose
    let h := (pdAugmentation_exists C a n).exists.choose_spec.1.ge
    let H := residuePDSituation (morphismRestrict f C.U ≫ C.affine.isoSpec.hom) aug h
    let V := forget₂ (ModuleCat.{u} D) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}
    let L := Fibre.positive (limitCochains_exists (Fibre.order (f := f) C a n)).some
    Nonempty ((GlobalCris.toDerivedPlus _).obj ((V.mapHomologicalComplex _).obj L) ≅
      (GlobalCris.crystallineSections H).obj (GlobalCris.structureCrystal H)) := by sorry

end

/-- Paper: Complete Equation (II.3.5.2.7), p. 189. Over the finite base chart, the relative
complex computes the GB crystalline cohomology of the inverse image of U.
The scalar ring is Dₙ with its induced powers on Jₙ. The second comparison
forgets scalars to match the universe of GB crystalline sections. -/
theorem finite_crystalline_sections [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (n : ℕ+) :
    let D := factorialPDBase C a n
    let aug := (pdAugmentation_exists C a n).exists.choose
    let h := (pdAugmentation_exists C a n).exists.choose_spec.1.ge
    let H := residuePDSituation (morphismRestrict f C.U ≫ C.affine.isoSpec.hom) aug h
    let q := (pdProjection C a n).comp (C.completedReduction a.len N)
    ∃ L : CochainComplex (ModuleCat.{u} D) ℕ,
      Nonempty (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat) ≅
        (totalDerivedExtensionScalars.{u,u,0} q).functor.obj (relativeComplex f N C a)) ∧
      let V := forget₂ (ModuleCat.{u} D) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u+1,u}
      Nonempty ((GlobalCris.toDerivedPlus _).obj ((V.mapHomologicalComplex _).obj L) ≅
        (GlobalCris.crystallineSections H).obj (GlobalCris.structureCrystal H)) := by
  let M := (limitCochains_exists (Fibre.order (f := f) C a n)).some
  obtain ⟨e⟩ := Fibre.positive_iso M
  obtain ⟨w⟩ := order_reduction f N C a _hc n
  exact ⟨Fibre.positive M, ⟨e ≪≫ w.symm⟩,
    order_crystalline f C a (chart_noetherian C N) n (Fibre.bound (C.pdEnvelope a.len).object n)⟩

end Fibre

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. At the augmentation to U, the relative
diagonal crystal computes the de Rham hypercohomology of X_U over U. -/
theorem at_augmentation [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline) :
    let ε := (pdAugmentation_exists C a 1).exists.choose
    let q := ε.comp ((pdProjection C a 1).comp (C.completedReduction a.len N))
    let p := morphismRestrict f C.U ≫ C.affine.isoSpec.hom
    Nonempty ((totalDerivedExtensionScalars.{u,u,0} q).functor.obj (relativeComplex f N C a) ≅
      affineDeRham p) := by
  exact augmented_model f N C a _hc

section

private def precisionProjection (C : DiagonalChart g) (a : SimplexCategory) (m r : ℕ+) :
    B₀ C a →+* C.coefficient a.len N m r :=
  let F := C.precisionSystem a.len N
  let n := max m.natPred r.natPred
  let hm : m ≤ n.succPNat := (PNat.succPNat_natPred m) ▸ Nat.succPNat_mono (le_max_left _ _)
  let hr : r ≤ n.succPNat := (PNat.succPNat_natPred r) ▸ Nat.succPNat_mono (le_max_right _ _)
  (Ideal.Quotient.factor (C.precisionIdeal_le a.len N hm hr)).comp
    ((Pi.evalRingHom (fun j => C.envelope a.len N ⧸ F.level j) n).comp F.limit.subtype)

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Each finite-precision value of the relative
crystal is the perfect derived pullback of its completed value. -/
theorem finite_precision_perfect [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    (m r : ℕ+) (π : B₀ C a →+* C.coefficient a.len N m r)
    (hπ : ∀ x, π x = C.project a.len N m r x) :
    StacksDraft.Perfect.IsPerfect ((totalDerivedExtensionScalars.{u,u,0} π).functor.obj
      (relativeComplex f N C a)) := by
  obtain rfl : π = precisionProjection N C a m r := RingHom.ext hπ
  exact StacksDraft.Perfect.isPerfect_derivedExtensionScalars (precisionProjection N C a m r) _
    (relative_perfect f N C a _hc)

section

private theorem project_at_level (C : DiagonalChart g) (a : SimplexCategory)
    (m r : ℕ+) {n : ℕ} (hm : m ≤ n.succPNat) (hr : r ≤ n.succPNat) (x : B₀ C a) :
    C.project a.len N m r x =
      Ideal.Quotient.factor (C.precisionIdeal_le a.len N hm hr) (x.val n) := by
  have hmn : m.natPred ≤ n := by
    simpa only [Nat.natPred_succPNat] using PNat.natPred_monotone hm
  have hrn : r.natPred ≤ n := by
    simpa only [Nat.natPred_succPNat] using PNat.natPred_monotone hr
  have h := (C.precisionSystem a.len N).compat x (max_le hmn hrn)
  dsimp only [DiagonalChart.project]
  rw [← h]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  rfl

private theorem coefficientMap_project [Smooth g] {D : DiagonalChart g} {b : SimplexCategory}
    (h : C.Refines D) (θ : a ⟶ b) {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r)
    (x : B₀ C a) :
    DiagonalChart.coefficientMap N h θ hm hr (C.project a.len N m r x) =
      D.project b.len N m' r' (DiagonalChart.completedMap N h θ x) := by
  let n := max m.natPred r.natPred
  have hm₀ : m ≤ n.succPNat := (PNat.succPNat_natPred m) ▸ Nat.succPNat_mono (le_max_left _ _)
  have hr₀ : r ≤ n.succPNat := (PNat.succPNat_natPred r) ▸ Nat.succPNat_mono (le_max_right _ _)
  rw [project_at_level N C a m r hm₀ hr₀,
    project_at_level N D b m' r' (hm.trans hm₀) (hr.trans hr₀)]
  show Ideal.quotientMap _ (DiagonalChart.envelopeMap N h θ).toRingHom
      (DiagonalChart.precision_map N h θ hm hr)
      (Ideal.Quotient.factor (C.precisionIdeal_le a.len N hm₀ hr₀) (x.val n)) =
    Ideal.Quotient.factor (D.precisionIdeal_le b.len N (hm.trans hm₀) (hr.trans hr₀))
      (Ideal.quotientMap _ (DiagonalChart.envelopeMap N h θ).toRingHom
        (DiagonalChart.precision_map N h θ le_rfl le_rfl) (x.val n))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  rfl

end

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. At arbitrary finite chart precisions,
the two routes to the target quotient agree. The induced map of derived
module values is an isomorphism, with the transition induced by substitution. -/
theorem finite_baseChange [Smooth g] [Smooth f] [IsProper f] (_hc : G.IsICrystalline)
    {D : DiagonalChart g} {b : SimplexCategory} (h : C.Refines D) (θ : a ⟶ b)
    {m r m' r' : ℕ+} (hm : m' ≤ m) (hr : r' ≤ r) :
    let φ := DiagonalChart.completedMap N h θ
    let ψ := DiagonalChart.coefficientMap N h θ hm hr
    let K := relativeComplex f N C a
    ∃ (π : B₀ C a →+* C.coefficient a.len N m r) (π' : B₀ D b →+* D.coefficient b.len N m' r'),
      (∀ x, π x = C.project a.len N m r x) ∧ (∀ x, π' x = D.project b.len N m' r' x) ∧
      ∃ w : ψ.comp π = π'.comp φ,
        IsIso ((totalDerivedExtensionScalarsComp.{u,0} π ψ).hom.app K ≫
          eqToHom (congrArg (fun t => (totalDerivedExtensionScalars.{u,u,0} t).functor.obj K) w) ≫
          (totalDerivedExtensionScalarsComp.{u,0} φ π').inv.app K ≫
          (totalDerivedExtensionScalars.{u,u,0} π').functor.map (baseChange f N h θ)) := by
  dsimp only
  let π := precisionProjection N C a m r
  let π' := precisionProjection N D b m' r'
  refine ⟨π, π', fun _ => rfl, fun _ => rfl,
    RingHom.ext (coefficientMap_project N C a h θ hm hr), ?_⟩
  let hIso := baseChange_isIso f N _hc h θ
  infer_instance

end Masullo.ADIV.RelativeDiagonal
