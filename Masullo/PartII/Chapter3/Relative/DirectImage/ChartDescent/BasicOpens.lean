module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Vanishing
public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Matching
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Reduction to ordinary finite
distinguished open covers of individual smooth affine tests. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped AlgebraicGeometry
universe u
attribute [local instance] charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Descent for finite covers by nonempty basic opens of a nonempty affine test,
using the given injective diagram. Covers containing a whole-test
isomorphism are handled separately by generator invariance. -/
@[expose] public def BasicDescent (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (W : MorphismProperty (CochainComplex (ModuleCat.{u} A) ℕ) :=
      HomologicalComplex.quasiIso _ _) : Prop :=
  ∀ (x : SmoothChart g) (ι : Type u) [Finite ι] (y : ι → SmoothChart g) (a : ∀ i, x ⟶ y i),
    (∀ i, IsOpenImmersion (SmoothChart.Arrow.map (a i))) →
    Nonempty x.test →
    (∀ i, Nonempty (y i).test) →
    (∀ i, ¬ IsIso (SmoothChart.Arrow.map (a i))) →
    (∀ i, ∃ r : Γ(x.test, ⊤), Set.range (SmoothChart.Arrow.map (a i)) =
      (x.test.basicOpen r : Set x.test)) →
    (∀ t : x.test, ∃ i, t ∈ Set.range (SmoothChart.Arrow.map (a i))) →
    W (matchingAugmentation a K)

private theorem exists_basic_arrow (N : Normalization G) (x : SmoothChart g)
    (r : Γ(x.test, ⊤)) :
    ∃ (y : SmoothChart g) (a : x ⟶ y), IsOpenImmersion (SmoothChart.Arrow.map a) ∧
      Set.range (SmoothChart.Arrow.map a) = (x.test.basicOpen r : Set x.test) := by
  have := test_affine x
  have := x.smooth
  let U := x.test.basicOpen r
  have : Smooth ((U.ι ≫ x.point) ≫ g) := by rw [Category.assoc]; infer_instance
  obtain ⟨C, hC⟩ := diagonalChart_exists (f := (U.ι ≫ x.point) ≫ g) N ⊤ (isAffineOpen_top _)
  let p : SmoothChart g := ⟨U, U.ι ≫ x.point, inferInstance, C, hC⟩
  obtain ⟨y, b, a, hb, ha, _⟩ := adjoin x p U.ι rfl
  refine ⟨y, a, ?_, ?_⟩
  · rw [ha]
    infer_instance
  · rw [ha]
    exact congrArg (fun V : x.test.Opens => (V : Set x.test))
      ((Scheme.Hom.opensRange_comp_of_isIso (SmoothChart.Arrow.map b) U.ι).trans U.opensRange_ι)

private theorem local_piece (N : Normalization G) (M : SmoothChart g ⥤ ModuleCat.{u} A)
    (x : SmoothChart g) (z : M.obj x) (hz : z ∈ locallyZero M x) (t : x.test) :
    ∃ (y : SmoothChart g) (a : x ⟶ y), IsOpenImmersion (SmoothChart.Arrow.map a) ∧
      (∃ r : Γ(x.test, ⊤), Set.range (SmoothChart.Arrow.map a) =
        (x.test.basicOpen r : Set x.test)) ∧
      t ∈ Set.range (SmoothChart.Arrow.map a) ∧ M.map a z = 0 := by
  have := test_affine x
  obtain ⟨U, hu, hU⟩ := hz {t} Set.subsingleton_singleton
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, ht, hr⟩ := (isBasis_basicOpen x.test).exists_subset_of_mem_open
    (a := t) (hu (Set.mem_singleton t)) U.isOpen
  obtain ⟨v, a, ha, ea⟩ := exists_basic_arrow N x r
  obtain ⟨y, b, hb, he⟩ := hU v a (ea.le.trans hr)
  have e : Set.range (SmoothChart.Arrow.map (a ≫ b)) = (x.test.basicOpen r : Set x.test) :=
    (congrArg (fun V : x.test.Opens => (V : Set x.test))
      (Scheme.Hom.opensRange_comp_of_isIso (SmoothChart.Arrow.map b)
        (SmoothChart.Arrow.map a))).trans ea
  exact ⟨y, a ≫ b, inferInstanceAs (IsOpenImmersion
    (SmoothChart.Arrow.map b ≫ SmoothChart.Arrow.map a)), ⟨r, e⟩, e.symm ▸ ht, he⟩

private theorem vanishes_on_piece (M : SmoothChart g ⥤ ModuleCat.{u} A)
    {x y : SmoothChart g} (a : x ⟶ y) (ha : IsOpenImmersion (SmoothChart.Arrow.map a))
    (w : M.obj x) (hw : M.map a w = 0) (t : Set x.test)
    (ht : t ⊆ Set.range (SmoothChart.Arrow.map a)) :
    ∃ U : x.test.Opens, t ⊆ (U : Set x.test) ∧
      ∀ (v : SmoothChart g) (c : x ⟶ v), Set.range (SmoothChart.Arrow.map c) ⊆ (U : Set x.test) →
        ∃ (q : SmoothChart g) (d : v ⟶ q), IsIso (SmoothChart.Arrow.map d) ∧
          M.map (c ≫ d) w = 0 := by
  let f := SmoothChart.Arrow.map a
  refine ⟨f.opensRange, ht, fun v c hc => ?_⟩
  let k := SmoothChart.Arrow.map c
  let l := IsOpenImmersion.lift f k hc
  have hl : l ≫ f = k := IsOpenImmersion.lift_fac _ _ _
  have h : l ≫ y.point = v.point := by
    rw [← SmoothChart.Arrow.over a, ← Category.assoc, hl, SmoothChart.Arrow.over c]
  obtain ⟨q, d, b, hd, hb, _⟩ := adjoin y v l h
  have e : c ≫ d = a ≫ b := by
    apply arrow_ext
    change SmoothChart.Arrow.map d ≫ k = SmoothChart.Arrow.map b ≫ f
    rw [hb, Category.assoc, hl]
  exact ⟨q, d, hd, by rw [e, M.map_comp, ModuleCat.comp_apply, hw, map_zero]⟩

/-- For an injective diagram, finite distinguished covers and invariance
under changing generators imply acyclicity of the locally zero cochains. -/
public theorem locallyZero_acyclic (N : Normalization G)
    (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n))
    (hi : ∀ {x y : SmoothChart g} (a : x ⟶ y), IsIso (SmoothChart.Arrow.map a) →
      QuasiIso (K.asFunctor.map a)) (h : BasicDescent K) (x : SmoothChart g) :
    ((locallyZeroComplex K).asFunctor.obj x).Acyclic := by
  classical
  have := test_affine x
  intro n
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  let v : (K.X n).obj x := z.val
  have hv : (K.dFrom n).app x v = 0 := congrArg Subtype.val hz
  by_cases hiso : ∃ (y : SmoothChart g) (a : x ⟶ y), IsIso (SmoothChart.Arrow.map a) ∧
      (K.X n).map a v = 0
  · obtain ⟨y, a, h₁, e⟩ := hiso
    have hep : Epi a := by
      constructor
      intro q b c eq
      exact arrow_ext ((cancel_mono (SmoothChart.Arrow.map a)).mp
        (congrArg (fun u : x ⟶ q => SmoothChart.Arrow.map u) eq))
    obtain ⟨w, hw, hw'⟩ := primitive_on_epi a K hK (hi _ h₁) n v hv e
    have htop : Set.range (SmoothChart.Arrow.map a) = Set.univ :=
      Set.range_eq_univ.mpr (SmoothChart.Arrow.map a).homeomorph.surjective
    have hw₀ : w ∈ locallyZero (K.xPrev n) x :=
      fun s _ => vanishes_on_piece _ a inferInstance w hw' s ((Set.subset_univ _).trans htop.ge)
    exact ⟨⟨w, hw₀⟩, Subtype.ext hw⟩
  have hx : Nonempty x.test := by
    by_contra! h
    obtain ⟨U, _, hU⟩ := z.property ∅ Set.subsingleton_empty
    obtain ⟨y, b, hb, he⟩ := hU x (𝟙 x) (by rintro _ ⟨p, _⟩; exact isEmptyElim p)
    rw [Category.id_comp] at he
    exact hiso ⟨y, b, hb, he⟩
  choose y a ha hr ht he using local_piece N (K.X n) x v z.property
  let V (t : x.test) := (SmoothChart.Arrow.map (a t)).opensRange
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun t : x.test => (V t : Set x.test))
    (fun t => (V t).isOpen) (fun t _ => Set.mem_iUnion.mpr ⟨t, ht t⟩)
  have hcov (t : x.test) : ∃ i : s, t ∈ Set.range (SmoothChart.Arrow.map (a i.val)) := by
    obtain ⟨i, hi, ht'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
    exact ⟨⟨i, hi⟩, ht'⟩
  have hq : QuasiIso (matchingAugmentation (fun i : s => a i.val) K) :=
    h x s (fun i => y i.val) (fun i => a i.val) (fun i => ha i.val)
      hx (fun i => ⟨(ht i.val).choose⟩)
      (fun i he' => hiso ⟨_, a i.val, he', he i.val⟩) (fun i => hr i.val) hcov
  obtain ⟨w, hw, hw'⟩ := primitive_on_cover (fun i : s => a i.val) K hK hq n v hv
    (fun i => he i.val)
  have hw₀ : w ∈ locallyZero (K.xPrev n) x := by
    intro t hsub
    obtain ⟨p, hp⟩ : ∃ p : x.test, t ⊆ {p} := by
      rcases hsub.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
      · exact ⟨hx.some, Set.empty_subset _⟩
      · exact ⟨p, Set.Subset.rfl⟩
    obtain ⟨i, ht'⟩ := hcov p
    exact vanishes_on_piece _ (a i.val) (ha i.val) w (hw' i) t
      (hp.trans (Set.singleton_subset_iff.mpr ht'))
  exact ⟨⟨w, hw₀⟩, Subtype.ext hw⟩

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The Zariski augmentation on the target
follows from the distinguished-open calculation on the affine sources. -/
public theorem cover_of_basic (N : Normalization G)
    [EssentiallySmall.{u} (SmoothChart g)]
    [HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A)]
    (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n))
    (hi : ∀ {x y : SmoothChart g} (a : x ⟶ y), IsIso (SmoothChart.Arrow.map a) →
      QuasiIso (K.asFunctor.map a)) (h : BasicDescent K) :
    QuasiIso (coverMap (inside g) inside_le K) :=
  cover_quasi_of_locallyZero K hK (locallyZero_acyclic N K hK hi h)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
