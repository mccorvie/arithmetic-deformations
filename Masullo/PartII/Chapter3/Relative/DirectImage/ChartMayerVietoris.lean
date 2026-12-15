module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris.Pair
public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Reduction
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Mayer–Vietoris comparison for
descent on affine tests. The sequence, comparison and finite induction
work in any category of the size of the smooth chart category.

* `matchingMayerVietoris_shortExact` and `matchingMayerVietorisFunctor`
  give the natural short exact sequence for adjoining one piece.
* `isIso_matchingComplexMap_finite` uses binary intersections.
  `isIso_matchingComplexMap_of_intersections` instead takes one
  representative for each intersection of at least two pieces.
* `basicDescent_iff_of_reduced_comparison` transfers reduced descent
  from a comparison of diagrams. `basicDescent_totals_of_excision`
  gives a second route via kernels for binary covers.
* `reduced_basicDescent_iff_proper_excision` reduces the finite-cover
  condition to proper pairs under generator invariance and the geometric
  hypotheses in `BasicCoverGeometry`. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
universe u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

section Reduction

variable {C : Type (u+1)} [Category.{u} C] {x : C} {ι : Type u} {y : ι → C}
    (a : ∀ i, x ⟶ y i) {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}

/-- Objectwise equivalences after derived reduction on the pieces
and their iterated intersections give a reduced equivalence on the
finite matching complex itself. -/
public theorem reduced_matchingComplexMap [Finite ι] (ha : ∀ i, Epi (a i))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (hp : ∀ i, P (a i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n)) (G : GlobalPrism A) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {v : C} (c : x ⟶ v) [Epi c], P c → IsIso (F.map (testMap φ v))) →
    IsIso (F.map (matchingComplexMap a φ)) := by
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  exact isIso_matchingComplexMap_finite a ha P hP hp φ hK hL D.functor

/-- The extra comparison on the base transfers the finite descent
condition after derived reduction. -/
public theorem reduced_matchingAugmentation_iff [Finite ι] (ha : ∀ i, Epi (a i))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (hp : ∀ i, P (a i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n)) (G : GlobalPrism A) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    IsIso (F.map (testMap φ x)) →
    (∀ {v : C} (c : x ⟶ v) [Epi c], P c → IsIso (F.map (testMap φ v))) →
    (IsIso (F.map (matchingAugmentation a K)) ↔ IsIso (F.map (matchingAugmentation a L))) := by
  intro F hx hφ
  exact matchingAugmentation_iff_of_comparison a φ F hx
    (reduced_matchingComplexMap a ha P hP hp φ hK hL G hφ)

end Reduction

section Tests

attribute [local instance] charts
variable {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- A binary intersection hypothesis for the affine tests. The collection
containing the principal opens may be enlarged to accommodate the chosen
intersections, including empty ones. -/
@[expose] public def HasBasicIntersections (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) : Prop :=
  ∀ x : SmoothChart g, Nonempty x.test →
    ∃ P : ∀ {v : SmoothChart g}, (x ⟶ v) → Prop, ClosedUnderIntersections x P ∧
      ∀ {v : SmoothChart g} (c : x ⟶ v), IsOpenImmersion (SmoothChart.Arrow.map c) →
        (∃ r : Γ(x.test, ⊤), Set.range (SmoothChart.Arrow.map c) =
          (x.test.basicOpen r : Set x.test)) → P c

private theorem epi_of_open {x v : SmoothChart g} (c : x ⟶ v)
    (hc : IsOpenImmersion (SmoothChart.Arrow.map c)) : Epi c := by
  constructor
  intro q b d eq
  exact arrow_ext ((cancel_mono (SmoothChart.Arrow.map c)).mp
    (congrArg (fun u : x ⟶ q => SmoothChart.Arrow.map u) eq))

/-- Transfer the actual reduced `BasicDescent` condition along a map
of termwise injective diagrams which is an equivalence after reduction
at each test. -/
public theorem basicDescent_iff_of_reduced_comparison
    (h : HasBasicIntersections g)
    {K L : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ} (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n)) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ x, IsIso (F.map (testMap φ x))) →
    (BasicDescent K (fun _ _ f => IsIso (F.map f)) ↔
      BasicDescent L (fun _ _ f => IsIso (F.map f))) := by
  intro F hφ
  constructor
  · intro hk x ι hι y a ho hx hy hi hr hc
    obtain ⟨P, hP, hp⟩ := h x hx
    exact (reduced_matchingAugmentation_iff a (fun i => epi_of_open (a i) (ho i))
      P hP (fun i => hp _ (ho i) (hr i)) φ hK hL G (hφ x) (fun _ _ _ => hφ _)).mp
      (hk x ι y a ho hx hy hi hr hc)
  · intro hl x ι hι y a ho hx hy hi hr hc
    obtain ⟨P, hP, hp⟩ := h x hx
    exact (reduced_matchingAugmentation_iff a (fun i => epi_of_open (a i) (ho i))
      P hP (fun i => hp _ (ho i) (hr i)) φ hK hL G (hφ x) (fun _ _ _ => hφ _)).mpr
      (hl x ι y a ho hx hy hi hr hc)

/-- For the actual chart totals, a reduced comparison with a second
diagram satisfying reduced descent suffices for unreduced basic descent.
The comparison here is a map of complexes of diagrams. -/
public theorem basicDescent_totals_of_reduced_comparison
    (h : HasBasicIntersections g) (T : SmoothSite g N) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O)
      (L : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
      (φ : totals T I ⟶ L), (∀ n, Injective (L.X n)) →
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ x, IsIso (F.map (testMap φ x))) →
    BasicDescent L (fun _ _ f => IsIso (F.map f)) → BasicDescent (totals T I) := by
  let := T.category
  intro z O I L φ hL F hφ hd
  exact basic_of_reduction T I ((basicDescent_iff_of_reduced_comparison h φ
    (totals_terms T I) hL hφ).mpr hd)
section Binary

variable {x : SmoothChart g} {ι : Type u} {y : ι → SmoothChart g}

/-- The arrows relevant to distinguished covers. This includes the
empty and whole principal opens, since intersections may give either. -/
@[expose] public def IsBasicTest {v : SmoothChart g} (a : x ⟶ v) : Prop :=
  IsOpenImmersion (SmoothChart.Arrow.map a) ∧
    ∃ r : Γ(x.test, ⊤), Set.range (SmoothChart.Arrow.map a) = (x.test.basicOpen r : Set x.test)

/-- The images of the test maps cover the base test. -/
@[expose] public def CoversTest (a : ∀ i, x ⟶ y i) : Prop :=
  ∀ t : x.test, ∃ i, t ∈ Set.range (SmoothChart.Arrow.map (a i))

/-- Geometric inputs for reducing a finite principal cover to binary covers.
Intersections exist, restrict principal opens to their inverse images, and
one can supplement the last member by a principal open contained in the
union of the remaining members. -/
@[expose] public def BasicCoverGeometry (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) : Prop :=
  (∀ x : SmoothChart g, ClosedUnderIntersections x IsBasicTest) ∧
  (∀ {x y z w : SmoothChart g} (a : x ⟶ y) (c : x ⟶ z) (p : y ⟶ w) (q : z ⟶ w),
    IsBasicTest a → IsBasicTest c → IsPushout a c p q →
    IsBasicTest q ∧ ∀ t : z.test, SmoothChart.Arrow.map c t ∈
      Set.range (SmoothChart.Arrow.map a) → t ∈ Set.range (SmoothChart.Arrow.map q)) ∧
  (∀ {x z : SmoothChart g} {ι : Type u} [Finite ι] [Nonempty ι] {y : ι → SmoothChart g}
    (a : ∀ i, x ⟶ y i) (b : x ⟶ z), (∀ i, IsBasicTest (a i)) → IsBasicTest b →
    CoversTest (addPiece a b) →
    ∃ (v : SmoothChart g) (c : x ⟶ v), IsBasicTest c ∧ CoversTest (testPair b c) ∧
      ∀ t : v.test, ∃ i, SmoothChart.Arrow.map c t ∈ Set.range (SmoothChart.Arrow.map (a i)))

/-- Descent only on pairs of principal opens. The members may coincide. -/
@[expose] public def BinaryDescent (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (W : MorphismProperty (CochainComplex (ModuleCat.{u} A) ℕ) :=
      HomologicalComplex.quasiIso _ _) : Prop :=
  ∀ {x y z : SmoothChart g} (b : x ⟶ y) (c : x ⟶ z),
    IsBasicTest b → IsBasicTest c → CoversTest (testPair b c) →
    W (matchingAugmentation (testPair b c) K)

variable (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    {D : Type*} [Category* D] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ D)

private theorem binary_descent_on {v z : SmoothChart g}
    (h : BasicCoverGeometry g) (hb : BinaryDescent K (fun _ _ f => IsIso (F.map f)))
    (b : x ⟶ v) (c : x ⟶ z) (pb : IsBasicTest b) (pc : IsBasicTest c)
    (hbc : CoversTest (testPair b c)) {u : SmoothChart g} (f : x ⟶ u) (hf : IsBasicTest f) :
    MatchingDescentOn (testPair b c) IsBasicTest K F f := by
  intro w p q sq _
  have ht (i : Option PUnit.{u+1}) : IsBasicTest (testPair b c i) := by
    cases i with
    | none => exact pc
    | some _ => exact pb
  have hq := fun i => h.2.1 _ _ _ _ (ht i) hf (sq i)
  have hc : CoversTest q := by
    intro t
    obtain ⟨i, hi⟩ := hbc (SmoothChart.Arrow.map f t)
    exact ⟨i, (hq i).2 t hi⟩
  apply (testPair_iff q (fun {w} d => IsIso (F.map (matchingAugmentation d K)))).mpr
  exact hb _ _ (hq _).1 (hq _).1 ((testPair_iff q (fun {w} d => CoversTest d)).mp hc)

private theorem singleton_descent [Nonempty ι] [Subsingleton ι]
    (hb : BinaryDescent K (fun _ _ f => IsIso (F.map f)))
    (a : ∀ i, x ⟶ y i) (ha : ∀ i, IsBasicTest (a i)) (hc : CoversTest a) :
    IsIso (F.map (matchingAugmentation a K)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let e : Option PUnit.{u+1} → ι := fun _ => i
  have : IsIso (matchingReindex a e K) :=
    isIso_matchingReindex a e (fun j => ⟨none, Subsingleton.elim _ j⟩) K
  have h : matchingAugmentation a K ≫ matchingReindex a e K =
      matchingAugmentation (fun j => a (e j)) K := rfl
  rw [← isIso_comp_right_iff _ (F.map (matchingReindex a e K)), ← F.map_comp, h]
  apply (testPair_iff (fun j => a (e j))
    (fun {w} d => IsIso (F.map (matchingAugmentation d K)))).mpr
  apply hb _ _ (ha i) (ha i)
  intro t
  obtain ⟨j, hj⟩ := hc t
  rw [Subsingleton.elim j i] at hj
  exact ⟨none, hj⟩

variable {B : Type u} [CommRing B]
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated]

local notation "Φ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat A) ⋙
  DerivedCategory.Q) ⋙ R

/-- Given the geometric refinements, binary descent implies descent for
every nonempty finite family of principal opens which covers its test.
The base and individual opens are allowed to be empty. -/
public theorem isIso_matchingAugmentation_of_binary
    (h : BasicCoverGeometry g) (hK : ∀ n, Injective (K.X n))
    (hb : BinaryDescent K (fun _ _ f => IsIso ((Φ).map f))) :
    ∀ (ι : Type u) [Finite ι] [Nonempty ι] {x : SmoothChart g} {y : ι → SmoothChart g}
      (a : ∀ i, x ⟶ y i), (∀ i, IsBasicTest (a i)) → CoversTest a →
      IsIso ((Φ).map (matchingAugmentation a K)) := by
  intro ι hι
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro ne x y a ha hc
    have := ne.map e.symm
    have := isIso_matchingReindex a e e.surjective K
    have hr : matchingAugmentation a K ≫ matchingReindex a e K =
        matchingAugmentation (fun j => a (e j)) K := rfl
    rw [← isIso_comp_right_iff _ ((Φ).map (matchingReindex a e K)), ← Functor.map_comp, hr]
    apply ih _ (fun j => ha (e j))
    intro t
    obtain ⟨i, hi⟩ := hc t
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, hi⟩
  | h_empty =>
    rintro ⟨i⟩
    exact isEmptyElim i
  | @h_option ι _ ih =>
    intro ne x y d
    apply addPiece_induction d
    intro y a z b hd hcov
    rcases isEmpty_or_nonempty ι with hempty | hne
    · exact singleton_descent K (Φ) hb (addPiece a b) hd hcov
    have pa (i : ι) : IsBasicTest (a i) := hd (some i)
    have pb : IsBasicTest b := hd none
    obtain ⟨v, c, pc, hbc, hrest⟩ := h.2.2 a b pa pb hcov
    have := epi_of_open b pb.1
    have := epi_of_open c pc.1
    refine (isIso_matchingAugmentation_iff_binary a b c K R
      (fun i => epi_of_open (a i) (pa i).1) hK IsBasicTest (h.1 x) pa pb pc
      (fun f _ hf _ => binary_descent_on K (Φ) h hb b c pb pc hbc f hf) ?_).mpr
        (hb b c pb pc hbc)
    intro u k ek hk w p q sq _
    have hq := fun i => h.2.1 _ _ _ _ (pa i) hk (sq i)
    apply ih q (fun i => (hq i).1)
    intro t
    obtain ⟨i, hi⟩ := hrest (SmoothChart.Arrow.map k t)
    exact ⟨i, (hq i).2 t hi⟩

/-- In particular it suffices to verify reduced descent for pairs,
with the separate geometric inputs recorded in `BasicCoverGeometry`. -/
public theorem reduced_basicDescent_of_binary
    (h : BasicCoverGeometry g) (hK : ∀ n, Injective (K.X n)) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    BinaryDescent K (fun _ _ f => IsIso (F.map f)) →
    BasicDescent K (fun _ _ f => IsIso (F.map f)) := by
  intro F hb x ι hι y a ho hx _ _ hr hc
  obtain ⟨t⟩ := hx
  have : Nonempty ι := ⟨(hc t).choose⟩
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  exact isIso_matchingAugmentation_of_binary K D.functor h hK hb ι a (fun i => ⟨ho i, hr i⟩) hc

/-- The analogous implication for ordinary quasi-isomorphisms. -/
public theorem basicDescent_of_binary
    (h : BasicCoverGeometry g) (hK : ∀ n, Injective (K.X n))
    (hb : BinaryDescent K) : BasicDescent K := by
  intro x ι hι y a ho hx _ _ hr hc
  obtain ⟨t⟩ := hx
  have : Nonempty ι := ⟨(hc t).choose⟩
  apply (isIso_chartQ_map_iff _).mp
  exact isIso_matchingAugmentation_of_binary K (𝟭 _) h hK
    (fun b c pb pc hbc => (isIso_chartQ_map_iff _).mpr (hb b c pb pc hbc))
    ι a (fun i => ⟨ho i, hr i⟩) hc

/-- Excision on one chosen intersection for each covering pair. This
condition only refers to kernels of restrictions on single tests. -/
@[expose] public def BinaryExcision
    (W : MorphismProperty (CochainComplex (ModuleCat.{u} A) ℕ) :=
      HomologicalComplex.quasiIso _ _) : Prop :=
  ∀ {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z),
    IsBasicTest a → IsBasicTest b → CoversTest (testPair a b) →
    ∃ (w : SmoothChart g) (p : y ⟶ w) (q : z ⟶ w) (sq : IsPushout a b p q),
      W (testKernelMap K sq)

/-- Binary excision after reduction suffices for the full reduced
finite-cover hypothesis. In particular the kernel maps are reduced
as complexes, with no termwise flatness assumption. -/
public theorem reduced_basicDescent_of_excision
    (h : BasicCoverGeometry g) (hK : ∀ n, Injective (K.X n)) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    BinaryExcision K (fun _ _ f => IsIso (F.map f)) →
    BasicDescent K (fun _ _ f => IsIso (F.map f)) := by
  intro F he
  apply reduced_basicDescent_of_binary K h hK
  intro x y z a b pa pb hc
  have := epi_of_open a pa.1
  have := epi_of_open b pb.1
  obtain ⟨w, p, q, sq, hs⟩ := he a b pa pb hc
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  exact (isIso_testPair_iff K sq hK D.functor).mpr hs

/-- For the given smooth-site resolution, the reduced excision test
for two principal opens gives ordinary basic descent on every test. -/
public theorem basicDescent_totals_of_excision (h : BasicCoverGeometry g) (T : SmoothSite g N) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    BinaryExcision (totals T I) (fun _ _ f => IsIso (F.map f)) →
    BasicDescent (totals T I) := by
  let := T.category
  intro z O I F he
  exact basic_of_reduction T I
    (reduced_basicDescent_of_excision (totals T I) h (totals_terms T I) he)

section Proper

private theorem singleton_whole {v : PUnit.{u+1} → SmoothChart g} (d : ∀ i, x ⟶ v i)
    (hi : ∀ {y z : SmoothChart g} (f : y ⟶ z), IsIso (SmoothChart.Arrow.map f) →
      IsIso (F.map (K.asFunctor.map f))) (hd : IsIso (SmoothChart.Arrow.map (d PUnit.unit))) :
    IsIso (F.map (matchingAugmentation d K)) := by
  obtain ⟨v, rfl⟩ : ∃ z, v = fun _ => z :=
    ⟨v PUnit.unit, funext fun j => by cases j; rfl⟩
  let a := d PUnit.unit
  have : Epi a := epi_of_open a (inferInstanceAs (IsOpenImmersion
    (SmoothChart.Arrow.map (d PUnit.unit))))
  have e : d = fun _ => a := funext fun j => by cases j; rfl
  have := isIso_matchingComponent_singleton K a
  have h : matchingAugmentation (fun _ : PUnit.{u+1} => a) K ≫
      matchingComponent (fun _ => a) PUnit.unit K = K.asFunctor.map a := rfl
  rw [e, ← isIso_comp_right_iff _ (F.map (matchingComponent (fun _ => a) PUnit.unit K)),
    ← F.map_comp, h]
  exact hi a hd

-- A whole-test member is also whole after every relevant restriction.
private theorem descent_with_whole [Finite ι]
    (h : BasicCoverGeometry g) (hK : ∀ n, Injective (K.X n))
    (hi : ∀ {y z : SmoothChart g} (f : y ⟶ z), IsIso (SmoothChart.Arrow.map f) →
      IsIso ((Φ).map (K.asFunctor.map f)))
    (a : ∀ i, x ⟶ y i) (ha : ∀ i, IsBasicTest (a i))
    (i : ι) (hi' : IsIso (SmoothChart.Arrow.map (a i))) :
    IsIso ((Φ).map (matchingAugmentation a K)) := by
  classical
  let := Fintype.ofFinite ι
  refine (isIso_matchingAugmentation_iff_subfamily a K R
    (fun j => epi_of_open _ (ha j).1) hK IsBasicTest (h.1 x) ha Finset.univ
    (fun _ : PUnit.{u+1} => i) (fun j => Or.inl (Finset.mem_univ j)) ?_).mp
      (singleton_whole K (Φ) _ hi hi')
  intro v c ec hc _ w p q sq _
  have hr := h.2.1 (a i) c (p PUnit.unit) (q PUnit.unit) (ha i) hc (sq PUnit.unit)
  apply singleton_whole K (Φ) q hi
  rw [isIso_iff_isOpenImmersion_and_surjective, surjective_iff]
  exact ⟨hr.1.1, fun t => hr.2 t ((SmoothChart.Arrow.map (a i)).homeomorph.surjective _)⟩

private theorem nonempty_pair {y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z)
    (ha : IsBasicTest a) (hb : IsBasicTest b) (h : CoversTest (testPair a b))
    (na : ¬ IsIso (SmoothChart.Arrow.map a)) (nb : ¬ IsIso (SmoothChart.Arrow.map b)) :
    Nonempty x.test ∧ Nonempty y.test ∧ Nonempty z.test := by
  rw [isIso_iff_isOpenImmersion_and_surjective, surjective_iff] at na nb
  have ny : Nonempty y.test := by
    by_contra hny
    refine nb ⟨hb.1, fun t => ?_⟩
    obtain ⟨i, hi⟩ := h t
    cases i with
    | none => exact hi
    | some _ => exact (hny ⟨hi.choose⟩).elim
  have nz : Nonempty z.test := by
    by_contra hnz
    refine na ⟨ha.1, fun t => ?_⟩
    obtain ⟨i, hi⟩ := h t
    cases i with
    | none => exact (hnz ⟨hi.choose⟩).elim
    | some _ => exact hi
  exact ⟨ny.map (SmoothChart.Arrow.map a), ny, nz⟩

/-- Under generator invariance the actual reduced basic-descent condition
is equivalent to excision for covering pairs of proper principal opens.
There are no checks on pairs with an empty or whole member. A proper pair
can still have empty intersection, which is retained in the kernel map. -/
public theorem reduced_basicDescent_iff_proper_excision
    (h : BasicCoverGeometry g) (hK : ∀ n, Injective (K.X n)) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ derivedReduction G
    (∀ {y z : SmoothChart g} (f : y ⟶ z), IsIso (SmoothChart.Arrow.map f) →
      IsIso (F.map (K.asFunctor.map f))) →
    (BasicDescent K (fun _ _ f => IsIso (F.map f)) ↔
      ∀ {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z),
        IsBasicTest a → IsBasicTest b → CoversTest (testPair a b) →
        ¬ IsIso (SmoothChart.Arrow.map a) → ¬ IsIso (SmoothChart.Arrow.map b) →
        ∃ (w : SmoothChart g) (p : y ⟶ w) (q : z ⟶ w) (sq : IsPushout a b p q),
          IsIso (F.map (testKernelMap K sq))) := by
  intro F hi
  let D := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u,u,0}
    (Ideal.Quotient.mk G.I)
  have pair {x y z : SmoothChart g} (a : x ⟶ y) (b : x ⟶ z)
      (pa : IsBasicTest a) (pb : IsBasicTest b) (i : Option PUnit.{u+1}) :
      IsBasicTest (testPair a b i) := by
    cases i with
    | none => exact pb
    | some _ => exact pa
  constructor
  · intro hd x y z a b pa pb hc na nb
    have := epi_of_open a pa.1
    have := epi_of_open b pb.1
    obtain ⟨w, p, q, sq, _⟩ := h.1 x a b pa pb
    obtain ⟨hx, hy, hz⟩ := nonempty_pair a b pa pb hc na nb
    refine ⟨w, p, q, sq, (isIso_testPair_iff K sq hK D.functor).mp ?_⟩
    refine hd x _ _ (testPair a b) (fun i => (pair a b pa pb i).1) hx ?_ ?_
      (fun i => (pair a b pa pb i).2) hc
    · rintro (_ | i)
      · exact hz
      · exact hy
    · rintro (_ | i)
      · exact nb
      · exact na
  · intro he
    apply reduced_basicDescent_of_binary K h hK
    intro x y z a b pa pb hc
    by_cases na : IsIso (SmoothChart.Arrow.map a)
    · exact descent_with_whole K D.functor h hK hi (testPair a b)
        (pair a b pa pb) (some PUnit.unit) na
    by_cases nb : IsIso (SmoothChart.Arrow.map b)
    · exact descent_with_whole K D.functor h hK hi (testPair a b)
        (pair a b pa pb) none nb
    have := epi_of_open a pa.1
    have := epi_of_open b pb.1
    obtain ⟨w, p, q, sq, hs⟩ := he a b pa pb hc na nb
    exact (isIso_testPair_iff K sq hK D.functor).mpr hs

end Proper

end Binary

end Tests

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
