module

public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Support
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Cover
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Linear
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Transport
public import Masullo.PartII.Chapter3.Relative.DirectImage.BinaryDescent.Inverse
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The binary input to the comparison
of sections. The open charts here are those of ADIV, as distinct from
the étale basis of Complete II.3.5.1.2, p. 187. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard charts simplex_add
universe u
local notation "Δ" => SimplexCategory
open ComplexShape (embeddingUpNat)

variable {A : Type u} [CommRing A]
variable {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. For the actual covering pair and
its marked intersection, the PD square receives a comparison from a
short exact Mayer–Vietoris sequence of cosimplicial modules. The first
component is the identity. All localizations use one presentation and
the two polynomials are independent of simplex degree and precision. -/
public theorem localization_comparison {x y z : SmoothChart g}
    (a : x ⟶ y) (b : x ⟶ z) (ha : IsBasicTest a) (hb : IsBasicTest b)
    (h : CoversTest (testPair a b)) :
    let p := Intersection.inl a b ha.1
    let q := Intersection.inr a b ha.1
    let c := a ≫ p
    ∃ u v : MvPolynomial x.chart.V (A ⧸ G.I),
      Set.range a.map = (x.test.basicOpen (evaluate x u) : Set x.test) ∧
      Set.range b.map = (x.test.basicOpen (evaluate x v) : Set x.test) ∧
      Set.range (SmoothChart.Arrow.map c) = (x.test.basicOpen (evaluate x (u*v)) : Set x.test) ∧
      IsCoprime (evaluate x u) (evaluate x v) ∧
      (localSquare u v).shortComplex'.ShortExact ∧
      ∃ (r : IsUnit (a.map.appLE _ _ a.lands (evaluate x u)))
        (s : IsUnit (b.map.appLE _ _ b.lands (evaluate x v)))
        (t : IsUnit (c.map.appLE _ _ c.lands (evaluate x (u*v)))),
        openMap x u ≫ compareOpen a r = (special g).map a ∧
        openMap x v ≫ compareOpen b s = (special g).map b ∧
        compareOpen a r ≫ (special g).map p =
          refineOpen (dvd_mul_right u v) ≫ compareOpen c t ∧
        compareOpen b s ≫ (special g).map q =
          refineOpen (dvd_mul_left v u) ≫ compareOpen c t := by
  intro p q c
  obtain ⟨u, v, hc, hu, hv, hw⟩ := cover_polynomials a b ha hb h
  have r := unit_of_range a hu.le
  have s := unit_of_range b hv.le
  have t := unit_of_range c hw.le
  exact ⟨u, v, hu, hv, hw, hc, localSquare_shortExact hc, r, s, t,
    compareOpen_fac a r, compareOpen_fac b s,
    compareOpen_overlap _ a p c rfl r t,
    compareOpen_overlap _ b q c (Intersection.isPushout a b ha.1).w.symm s t⟩

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Excision for the resolved PD diagrams
on the actual charts of a covering pair of basic opens, with the union
of the pulled-back markings on the intersection. -/
public theorem pd_excision (J : InjectiveResolution (special g))
    {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z)
    (ha : IsBasicTest a) (hb : IsBasicTest b) (cov : CoversTest (testPair a b)) :
    QuasiIso (testKernelMap (pdTotals J) (Intersection.isPushout a b ha.1)) := by
  have := epi_of_openImmersion a ha.1
  let p := Intersection.inl a b ha.1
  have hi : IsOpenImmersion (SmoothChart.Arrow.map (a ≫ p)) := by
    have : IsOpenImmersion a.map := ha.1
    have : IsOpenImmersion p.map := Intersection.inl_open a b ha.1 hb.1
    exact inferInstanceAs (IsOpenImmersion (p.map ≫ a.map))
  obtain ⟨u, v, eu, ev, ew, -, hex, r, s, t, h₁, h₂, h₃, h₄⟩ :=
    localization_comparison a b ha hb cov
  exact pd_excision_of_square J _ (localSquare u v) hex _ _ _ h₁ h₂ h₃ h₄
    (compareOpen_inverse a ha.1 u eu r) (compareOpen_inverse b hb.1 v ev s)
    (compareOpen_inverse (a ≫ p) hi (u*v) ew t)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On a covering pair, the actual
matching augmentation is invertible after reduction. -/
public theorem reduced_binary (T : SmoothSite g N) (hc : G.IsICrystalline) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙
      derivedReduction G
    BinaryDescent (totals T I) (fun _ _ f => IsIso (F.map f)) := by
  let := T.category
  intro Z O I F x y z a b ha hb cov
  obtain ⟨J⟩ := special_resolution T
  have := epi_of_openImmersion a ha.1
  have := epi_of_openImmersion b hb.1
  exact (reduced_matching_iff_pd T hc J I (testPair a b)).mpr
    ((quasiIso_testPair_iff (pdTotals J) (Intersection.isPushout a b ha.1)
      (pdTotals_terms J)).mpr (pd_excision J a b ha hb cov))

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Reduced excision for the actual totals
and any choice of intersection square. This includes a possibly empty
intersection and does not require properness. -/
public theorem reduced_excision (T : SmoothSite g N) (hc : G.IsICrystalline) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) {x y z w : SmoothChart g}
      {a : x ⟶ y} {b : x ⟶ z} {p : y ⟶ w} {q : z ⟶ w} (sq : IsPushout a b p q),
    IsBasicTest a → IsBasicTest b → CoversTest (testPair a b) →
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙
      derivedReduction G
    IsIso (F.map (testKernelMap (totals T I) sq)) := by
  let := T.category
  intro Z O I x y z w a b p q sq ha hb cov F
  have := epi_of_openImmersion a ha.1
  have := epi_of_openImmersion b hb.1
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  exact (isIso_testPair_iff (totals T I) sq (totals_terms T I) D.functor).mp
    (reduced_binary T hc I a b ha hb cov)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The binary input of
`reduced_basicDescent_iff_proper_excision`, also for nonproper pairs. -/
public theorem reduced_binary_excision (T : SmoothSite g N) (hc : G.IsICrystalline) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    let F := (embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q) ⋙
      derivedReduction G
    BinaryExcision (totals T I) (fun _ _ f => IsIso (F.map f)) := by
  let := T.category
  intro Z O I F x y z a b ha hb cov
  exact ⟨_, _, _, Intersection.isPushout a b ha.1, reduced_excision T hc I _ ha hb cov⟩

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Unreduced excision by derived
Nakayama for the augmentation and its matching complex. -/
public theorem excision (T : SmoothSite g N) (hc : G.IsICrystalline) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O) {x y z w : SmoothChart g}
      {a : x ⟶ y} {b : x ⟶ z} {p : y ⟶ w} {q : z ⟶ w} (sq : IsPushout a b p q),
    IsBasicTest a → IsBasicTest b → CoversTest (testPair a b) →
    QuasiIso (testKernelMap (totals T I) sq) := by
  let := T.category
  intro Z O I x y z w a b p q sq ha hb cov
  have := epi_of_openImmersion a ha.1
  have := epi_of_openImmersion b hb.1
  exact (quasiIso_testPair_iff (totals T I) sq (totals_terms T I)).mp
    (quasiIso_of_reduction N _ (totals_complete T I x) (matching_complete T I (testPair a b))
      (reduced_binary T hc I a b ha hb cov))

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The basic descent hypothesis for
`comparison_of_basic`, using the finite-cover geometry of smooth tests. -/
public theorem basic_descent (h : BasicCoverGeometry g) (T : SmoothSite g N)
    (hc : G.IsICrystalline) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O), BasicDescent (totals T I) := by
  let := T.category
  intro Z O I
  exact basicDescent_totals_of_excision h T I (reduced_binary_excision T hc I)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram.Binary
