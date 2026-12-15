module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris
public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartIntersections
import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Local

/-! Complete, Part II, Chapter 3.

ADIV v1, Definition 4.2.1 and Theorem 4.2.2, p. 23.
Geometry of principal open covers on a single smooth affine test. The
chart arrows follow the ring maps, so restricting a test gives an arrow
out of its chart. The target need not be smooth or separated.

The marking rule also occurs in Complete, Definition II.3.5.1.1, p. 186.
Here we refine the Zariski cover argument by supplementing the last
principal open with a single principal open inside the union of the
others. The final corollaries specialize the binary criteria to the
marked fibre product constructed in `Sec4c_ChartIntersections`. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
attribute [local instance] charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {x y z w : SmoothChart g}

open SmoothChart.Arrow renaming map → π

section Intersections

/-- The marked fibre product of two principal tests represents the principal
open cut out by the product, including when that open is empty. -/
public theorem closedUnderIntersections_isBasicTest (x : SmoothChart g) :
    ClosedUnderIntersections x IsBasicTest := by
  intro y z a b _ _ ha hb
  obtain ⟨r, hr⟩ := ha.2
  obtain ⟨s, hs⟩ := hb.2
  have sq := Intersection.isPushout a b ha.1
  refine ⟨_, _, _, sq, ?_⟩
  rw [← sq.w]
  exact ⟨Intersection.open_comp _ _ ha.1 (Intersection.inl_open a b ha.1 hb.1),
    r * s, Intersection.basicOpen_comp a b ha.1 hr hs⟩

/-- In any pushout along a principal test, the opposite edge is principal
and its range is precisely the inverse image, even along an arbitrary chart map. -/
public theorem IsBasicTest.baseChange {a : x ⟶ y} {b : x ⟶ z} {p : y ⟶ w} {q : z ⟶ w}
    (ha : IsBasicTest a) (sq : IsPushout a b p q) :
    IsBasicTest q ∧ Set.range (π q) = (π b) ⁻¹' Set.range (π a) := by
  obtain ⟨ho, _, he⟩ := Intersection.restriction_of_isPushout sq ha.1
  obtain ⟨r, hr⟩ := ha.2
  refine ⟨⟨ho, (π b).appTop r, ?_⟩, he⟩
  rw [he, hr, ← Scheme.preimage_basicOpen_top]
  rfl

/-- A principal cover remains a principal cover on any test over its base,
for any choice of the pushouts. -/
public theorem CoversTest.baseChange {ι : Type u} {y w : ι → SmoothChart g}
    {a : ∀ i, x ⟶ y i} {b : x ⟶ z} {p : ∀ i, y i ⟶ w i} {q : ∀ i, z ⟶ w i}
    (hc : CoversTest a) (ha : ∀ i, IsBasicTest (a i)) (sq : ∀ i, IsPushout (a i) b (p i) (q i)) :
    (∀ i, IsBasicTest (q i)) ∧ CoversTest q := by
  have h i := (ha i).baseChange (sq i)
  refine ⟨fun i => (h i).1, fun t => ?_⟩
  obtain ⟨i, hi⟩ := hc (π b t)
  exact ⟨i, (h i).2.ge hi⟩

/-- Principal tests themselves give the intersection class used in the
comparison of matching complexes. -/
public theorem hasBasicIntersections (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    HasBasicIntersections g := by
  intro x _
  exact ⟨IsBasicTest, closedUnderIntersections_isBasicTest x, fun _ ho hr => ⟨ho, hr⟩⟩

end Intersections

section Realization

-- Finite type gives generators. Retain a prescribed finite set by enlarging
-- them before passing from algebra generation to polynomial evaluation.
private theorem exists_markings {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.FiniteType) (P : Finset S) :
    ∃ V : Finset S, P ⊆ V ∧
      Function.Surjective (MvPolynomial.eval₂Hom f (Subtype.val : V → S)) := by
  classical
  let := f.toAlgebra
  let : Algebra.FiniteType R S := hf
  obtain ⟨W, hW⟩ := Algebra.FiniteType.out (R := R) (A := S)
  let V := P ∪ W
  refine ⟨V, Finset.subset_union_left, ?_⟩
  have ht : (MvPolynomial.aeval (R := R) (Subtype.val : V → S)).range = ⊤ := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Subtype.range_coe_subtype, Finset.setOfPred_mem]
    exact top_unique (hW.ge.trans (Algebra.adjoin_mono (Finset.coe_subset.mpr
      Finset.subset_union_right)))
  exact (AlgHom.range_eq_top _).mp ht

/-- Realize an affine open of a test over the same target. Its generators
include the images of the original markings, giving the arrow out of `x`. -/
public theorem exists_affineOpen_test (x : SmoothChart g) (U : x.test.Opens) (hU : IsAffineOpen U) :
    ∃ (v : SmoothChart g) (c : x ⟶ v), IsOpenImmersion (π c) ∧
      Set.range (π c) = (U : Set x.test) := by
  classical
  have : IsAffine U.toScheme := hU
  have := x.smooth
  let f := (U.ι ≫ x.point) ≫ g
  have hsm : Smooth f := by
    dsimp only [f]
    rw [Category.assoc]
    infer_instance
  have hf : (openScalars f ⊤).FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top).comp
      (.of_surjective _ (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective)
  have l : ⊤ ≤ U.ι ⁻¹ᵁ x.chart.U := by rw [x.whole]; exact le_top
  let P := x.chart.V.image (fun r => U.ι.appLE _ _ l r)
  obtain ⟨V, hV, hg⟩ := exists_markings _ hf P
  let v : SmoothChart g := ⟨U, U.ι ≫ x.point, hsm, ⟨⊤, isAffineOpen_top _, V, hg⟩, rfl⟩
  let c : SmoothChart.Arrow g x v :=
    ⟨U.ι, rfl, l, fun _ hr => hV (Finset.mem_image_of_mem _ hr)⟩
  exact ⟨v, c, inferInstanceAs (IsOpenImmersion U.ι),
    congrArg (fun W : x.test.Opens => (W : Set x.test)) U.opensRange_ι⟩

/-- Every global section of a smooth affine test gives a principal test
restriction, with no normalization data required. -/
public theorem exists_basicTest (x : SmoothChart g) (r : Γ(x.test, ⊤)) :
    ∃ (v : SmoothChart g) (c : x ⟶ v), IsBasicTest c ∧
      Set.range (π c) = (x.test.basicOpen r : Set x.test) := by
  have := test_affine x
  obtain ⟨v, c, ho, he⟩ := exists_affineOpen_test x _ ((isAffineOpen_top x.test).basicOpen r)
  exact ⟨v, c, ⟨ho, r, he⟩, he⟩

end Realization

section Supplement

-- Split off the last summand in a linear combination giving 1. The rest
-- belongs to the ideal of the earlier sections, so it vanishes wherever
-- all of them vanish.
private theorem principal_supplement {X : Scheme.{u}} [IsAffine X] {ι : Type*}
    (r : ι → Γ(X, ⊤)) (s : Γ(X, ⊤))
    (hc : ∀ t : X, t ∈ X.basicOpen s ∨ ∃ i, t ∈ X.basicOpen (r i)) :
    ∃ f : Γ(X, ⊤), (∀ t : X, t ∈ X.basicOpen s ∨ t ∈ X.basicOpen f) ∧
      ∀ t : X, t ∈ X.basicOpen f → ∃ i, t ∈ X.basicOpen (r i) := by
  have hspan : Ideal.span (insert s (Set.range r)) = ⊤ := by
    apply (isAffineOpen_top X).self_le_iSup_basicOpen_iff.mp
    intro t _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    rcases hc t with hs | ⟨i, hi⟩
    · exact ⟨⟨s, Set.mem_insert _ _⟩, hs⟩
    · exact ⟨⟨r i, Set.mem_insert_of_mem _ (Set.mem_range_self i)⟩, hi⟩
  obtain ⟨k, f, hf, e⟩ := Ideal.mem_span_insert.mp ((Ideal.eq_top_iff_one _).mp hspan)
  refine ⟨f, ?_, ?_⟩
  · intro t
    have ht : t ∈ X.basicOpen (k * s + f) := by
      rw [← e, Scheme.basicOpen_one]
      exact trivial
    have h := X.basicOpen_add_le _ _ ht
    rw [Scheme.basicOpen_mul, TopologicalSpace.Opens.mem_sup] at h
    exact h.imp_left fun hm => hm.2
  · intro t ht
    by_contra hn
    have h : t ∈ X.zeroLocus (Set.range r) := by
      rw [Scheme.mem_zeroLocus_iff]
      rintro _ ⟨i, rfl⟩ hi
      exact hn ⟨i, hi⟩
    rw [← Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff] at h
    exact h f hf ht

/-- Supplement the last principal test by a single principal test covered
by the earlier members. The argument also works for an empty or infinite
family of earlier members. -/
public theorem exists_basicTest_supplement {ι : Type u} {y : ι → SmoothChart g}
    (a : ∀ i, x ⟶ y i) (b : x ⟶ z) (ha : ∀ i, IsBasicTest (a i)) (hb : IsBasicTest b)
    (hc : CoversTest (addPiece a b)) :
    ∃ (v : SmoothChart g) (c : x ⟶ v), IsBasicTest c ∧ CoversTest (testPair b c) ∧
      ∀ t : v.test, ∃ i, π c t ∈ Set.range (π (a i)) := by
  have := test_affine x
  choose r hr using fun i => (ha i).2
  obtain ⟨s, hs⟩ := hb.2
  have h : ∀ t : x.test, t ∈ x.test.basicOpen s ∨ ∃ i, t ∈ x.test.basicOpen (r i) := by
    intro t
    obtain ⟨i, hi⟩ := hc t
    cases i with
    | none => exact Or.inl (hs.le hi)
    | some j => exact Or.inr ⟨j, (hr j).le hi⟩
  obtain ⟨f, hpair, hsub⟩ := principal_supplement r s h
  obtain ⟨v, c, pc, he⟩ := exists_basicTest x f
  refine ⟨v, c, pc, ?_, ?_⟩
  · intro t
    rcases hpair t with ht | ht
    · exact ⟨some PUnit.unit, hs.ge ht⟩
    · exact ⟨none, he.ge ht⟩
  · intro t
    obtain ⟨i, hi⟩ := hsub _ (he.le (Set.mem_range_self t))
    exact ⟨i, (hr i).ge hi⟩

end Supplement

/-- The geometry required by the binary Mayer–Vietoris criterion for
ADIV v1, Theorem 4.2.2, p. 23, holds for every smooth-test diagram. -/
public theorem basicCoverGeometry (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    BasicCoverGeometry g := by
  refine ⟨closedUnderIntersections_isBasicTest, ?_, ?_⟩
  · intro x y z w a c p q ha _ sq
    obtain ⟨hq, he⟩ := ha.baseChange sq
    exact ⟨hq, fun _ ht => he.ge ht⟩
  · intro x z ι _ _ y a b
    exact exists_basicTest_supplement a b

section Criteria

attribute [local instance] HasDerivedCategory.standard

variable (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)

/-- For a termwise injective diagram it suffices to check excision on the
marked fibre product for each covering pair of principal tests. -/
public theorem basicDescent_of_intersections (hK : ∀ n, Injective (K.X n))
    (he : ∀ {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z) (ha : IsBasicTest a),
      IsBasicTest b → CoversTest (testPair a b) →
      QuasiIso (testKernelMap K (Intersection.isPushout a b ha.1))) :
    BasicDescent K := by
  apply basicDescent_of_binary K (basicCoverGeometry g) hK
  intro x y z a b ha hb hc
  have := epi_of_openImmersion a ha.1
  have := epi_of_openImmersion b hb.1
  exact (quasiIso_testPair_iff K (Intersection.isPushout a b ha.1) hK).mpr (he a b ha hb hc)

/-- Under generator invariance, reduced basic descent is equivalent to
excision on the marked fibre products for proper covering pairs. An empty
intersection still enters the kernel map. -/
public theorem reduced_basicDescent_iff_proper_intersections (hK : ∀ n, Injective (K.X n)) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {y z : SmoothChart g} (f : y ⟶ z), IsIso (π f) → IsIso (F.map (K.asFunctor.map f))) →
    (BasicDescent K (fun _ _ f => IsIso (F.map f)) ↔
      ∀ {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z) (ha : IsBasicTest a),
        IsBasicTest b → CoversTest (testPair a b) → ¬ IsIso (π a) → ¬ IsIso (π b) →
        IsIso (F.map (testKernelMap K (Intersection.isPushout a b ha.1)))) := by
  intro F hi
  refine (reduced_basicDescent_iff_proper_excision K (basicCoverGeometry g) hK hi).trans ?_
  constructor
  · intro he x y z a b ha hb hc na nb
    obtain ⟨w, p, q, sq, hs⟩ := he a b ha hb hc na nb
    have := epi_of_openImmersion a ha.1
    have := epi_of_openImmersion b hb.1
    let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
      (Ideal.Quotient.mk G.I)
    exact (isIso_testPair_iff K (Intersection.isPushout a b ha.1) hK D.functor).mp
      ((isIso_testPair_iff K sq hK D.functor).mpr hs)
  · intro he x y z a b ha hb hc na nb
    exact ⟨_, _, _, Intersection.isPushout a b ha.1, he a b ha hb hc na nb⟩

end Criteria

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
