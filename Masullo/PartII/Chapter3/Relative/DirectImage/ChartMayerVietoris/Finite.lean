module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartMayerVietoris.Comparison
public import Mathlib.Data.Set.Subsingleton
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Fintype.Option

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Induction on finite families of
epimorphisms. Comparing two complexes only requires equivalences on
pieces and their iterated intersections. For a single complex, descent
can be tested on a subfamily or reduced to a binary family and shorter
families on restrictions. Intermediate families need not cover. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
attribute [local instance] HasDerivedCategory.standard

variable {A B : Type u} [CommRing A] [CommRing B] {C : Type (u+1)} [Category.{u} C]
    {x : C} {ι : Type u} {y : ι → C} (a : (i : ι) → x ⟶ y i)
    {K L : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ}

section Indices

/-- Repeating members or changing the indices by any surjection
preserves matching complexes, even without injectivity. -/
public theorem isIso_matchingReindex {κ : Type u} (e : κ → ι) (he : Function.Surjective e)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    IsIso (matchingReindex a e K) := by
  have (n : ℕ) : IsIso ((matchingReindex a e K).f n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro s t h
      refine Subtype.ext (funext fun i => ?_)
      obtain ⟨j, rfl⟩ := he i
      exact congrFun (congrArg Subtype.val h) j
    · intro s
      let M := K.X n
      have data (i : ι) : ∃ v : M.obj (y i), ∀ (j : κ) (f : y (e j) ⟶ y i),
          a (e j) ≫ f = a i → M.map f (s.val j) = v := by
        obtain ⟨k, rfl⟩ := he i
        refine ⟨s.val k, fun j f hf => ?_⟩
        have h := s.property j k _ f (𝟙 _) (hf.trans (Category.comp_id _).symm)
        rw [(K.X n).map_id] at h
        exact h
      choose t ht using data
      have h (j : κ) : t (e j) = s.val j := by
        have h' := ht (e j) j (𝟙 _) (Category.comp_id _)
        rw [M.map_id] at h'
        exact h'.symm
      refine ⟨⟨t, ?_⟩, Subtype.ext (funext h)⟩
      intro i j w f g d
      obtain ⟨i, rfl⟩ := he i
      obtain ⟨j, rfl⟩ := he j
      rw [h, h]
      exact s.property i j w f g d
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem empty_comparison [IsEmpty ι] (φ : K ⟶ L) :
    IsIso (matchingComplexMap a φ) := by
  refine ⟨⟨0, ?_, ?_⟩⟩
  all_goals
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun s => Subtype.ext (funext fun i => isEmptyElim i)

private theorem reindex_comparison {κ : Type u} (e : κ ≃ ι) (φ : K ⟶ L)
    {D : Type*} [Category* D] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ D)
    (h : IsIso (F.map (matchingComplexMap (fun j => a (e j)) φ))) :
    IsIso (F.map (matchingComplexMap a φ)) := by
  have := isIso_matchingReindex a e e.surjective K
  have := isIso_matchingReindex a e e.surjective L
  rw [← isIso_comp_right_iff _ (F.map (matchingReindex a e L)), ← F.map_comp,
    ← matchingReindex_naturality, F.map_comp]
  infer_instance

/-- To prove a property of any family indexed by `Option ι`, one
may work with the explicit constructor `addPiece`. -/
public theorem addPiece_induction {v : Option ι → C} (d : ∀ i, x ⟶ v i) :
    ∀ (P : ∀ {w : Option ι → C}, (∀ i, x ⟶ w i) → Prop),
      (∀ (y : ι → C) (a : (i : ι) → x ⟶ y i) (z : C) (b : x ⟶ z), P (addPiece a b)) → P d := by
  intro P h
  obtain ⟨y, z, rfl⟩ : ∃ (y : ι → C) (z : C), v = fun i => i.elim z y :=
    ⟨fun i => v (some i), v none, funext fun i => by cases i <;> rfl⟩
  have e : d = addPiece (y := y) (z := z) (fun i => d (some i)) (d none) := by
    funext i
    cases i <;> rfl
  rw [e]
  apply h

end Indices

/-- A collection of test arrows with specified base `x` admits binary
intersections within the collection. No choice of all pushouts in `C` is needed. -/
@[expose] public def ClosedUnderIntersections (x : C) (P : ∀ {v : C}, (x ⟶ v) → Prop) : Prop :=
  ∀ {v z : C} (a : x ⟶ v) (b : x ⟶ z) [Epi a] [Epi b], P a → P b →
    ∃ (w : C) (p : v ⟶ w) (q : z ⟶ w), IsPushout a b p q ∧ P (b ≫ q)

section Induction

-- Intersections over an epi out of x can still be computed over x.
private theorem cancel_base {v y z w : C} (c : x ⟶ v) [Epi c] (a : v ⟶ y) (b : v ⟶ z)
    {p : y ⟶ w} {q : z ⟶ w} (h : IsPushout (c ≫ a) (c ≫ b) p q) :
    IsPushout a b p q := by
  have e : a ≫ p = b ≫ q := (cancel_epi c).mp (by
    rw [← Category.assoc, ← Category.assoc, h.w])
  have eq (s : PushoutCocone a b) : (c ≫ a) ≫ s.inl = (c ≫ b) ≫ s.inr := by
    rw [Category.assoc, Category.assoc, s.condition]
  refine IsPushout.of_isColimit' ⟨e⟩ (PushoutCocone.IsColimit.mk e
    (fun s => h.desc s.inl s.inr (eq s)) (fun _ => h.inl_desc _ _ _)
    (fun _ => h.inr_desc _ _ _) ?_)
  intro s m h₁ h₂
  exact h.hom_ext (h₁.trans (h.inl_desc _ _ _).symm) (h₂.trans (h.inr_desc _ _ _).symm)

private theorem finite_comparison (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated]
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P) :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    (∀ {v : C} (c : x ⟶ v) [Epi c], P c → IsIso (F.map (testMap φ v))) →
    ∀ (κ : Type u) [Finite κ] {v : C} (c : x ⟶ v) [Epi c] {t : κ → C}
      (d : ∀ i, v ⟶ t i), (∀ i, Epi (d i)) → (∀ i, P (c ≫ d i)) →
      IsIso (F.map (matchingComplexMap d φ)) := by
  intro F hφ κ hκ
  induction κ using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro v c hc t d hd ht
    exact reindex_comparison d e φ F
      (ih c (fun i => d (e i)) (fun i => hd (e i)) (fun i => ht (e i)))
  | h_empty =>
    intro v c hc t d hd ht
    have := empty_comparison d φ
    exact F.map_isIso _
  | @h_option κ _ ih =>
    intro v c hc t d
    refine addPiece_induction d (fun {w} d => (∀ i, Epi (d i)) → (∀ i, P (c ≫ d i)) →
      IsIso (F.map (matchingComplexMap d φ))) ?_
    intro y a z b hd ht
    have ha (i : κ) : Epi (a i) := hd (some i)
    have hb : Epi b := hd none
    have pa (i : κ) : P (c ≫ a i) := ht (some i)
    have pb : P (c ≫ b) := ht none
    choose w p q hs hq using fun i => hP (c ≫ a i) (c ≫ b) (pa i) pb
    have sq (i : κ) : IsPushout (a i) b (p i) (q i) := cancel_base c (a i) b (hs i)
    exact isIso_matchingComplexMap_addPiece a b p q sq φ hK hL R
      (ih c a ha pa) (hφ (c ≫ b) pb)
      (ih (c ≫ b) q (fun i => (sq i).epi_inr_of_epi) hq)

end Induction

/-- For a finite family of epis, comparison after a triangulated functor
on any collection of pieces closed under binary intersections gives
comparison on the entire matching complex. The collection need not
contain the base. The result includes the empty family. -/
public theorem isIso_matchingComplexMap_finite [Finite ι] (ha : ∀ i, Epi (a i))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (hp : ∀ i, P (a i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated] :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    (∀ {v : C} (c : x ⟶ v) [Epi c], P c → IsIso (F.map (testMap φ v))) →
    IsIso (F.map (matchingComplexMap a φ)) := by
  intro F hφ
  exact finite_comparison φ hK hL R P hP hφ ι (𝟙 x) a ha
    (fun i => by rw [Category.id_comp]; exact hp i)

/-- Finite matching complexes of injective diagrams preserve a comparison
which is a quasi-isomorphism on the pieces and their iterated intersections. -/
public theorem quasiIso_matchingComplexMap_finite [Finite ι] (ha : ∀ i, Epi (a i))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (hp : ∀ i, P (a i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (hφ : ∀ {v : C} (c : x ⟶ v) [Epi c], P c → QuasiIso (testMap φ v)) :
    QuasiIso (matchingComplexMap a φ) := by
  apply (isIso_chartQ_map_iff _).mp
  exact isIso_matchingComplexMap_finite a ha P hP hp φ hK hL (𝟭 _)
    (fun c _ hc => (isIso_chartQ_map_iff _).mpr (hφ c hc))

/-- Quasi-isomorphic comparisons on the base, pieces and intersections
transfer the descent criterion in either direction. -/
public theorem quasiIso_matchingAugmentation_iff_finite [Finite ι] (ha : ∀ i, Epi (a i))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (hp : ∀ i, P (a i)) (φ : K ⟶ L)
    (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (hx : QuasiIso (testMap φ x))
    (hφ : ∀ {v : C} (c : x ⟶ v) [Epi c], P c → QuasiIso (testMap φ v)) :
    QuasiIso (matchingAugmentation a K) ↔ QuasiIso (matchingAugmentation a L) := by
  let F := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙ DerivedCategory.Q
  have hm := quasiIso_matchingComplexMap_finite a ha P hP hp φ hK hL hφ
  exact (isIso_chartQ_map_iff _).symm.trans ((matchingAugmentation_iff_of_comparison a φ F
    ((isIso_chartQ_map_iff _).mpr hx) ((isIso_chartQ_map_iff _).mpr hm)).trans
    (isIso_chartQ_map_iff _))

section Intersections

/-- In the direction of ring maps, factoring through an intersection
is equivalent to factoring through every member. For epis all these
factorizations are unique. -/
@[expose] public def IsTestIntersection (s : Set ι) {v : C} (c : x ⟶ v) : Prop :=
  ∀ {t : C} (f : x ⟶ t), (∃ k, c ≫ k = f) ↔ ∀ i ∈ s, ∃ k, a i ≫ k = f

private theorem singleton_test (i : ι) : IsTestIntersection a {i} (a i) := by
  intro t f
  exact ⟨fun h j hj => Set.mem_singleton_iff.mp hj ▸ h, fun h => h i rfl⟩

/-- Representatives of two intersections and of their common overlap
yield a pushout without making coherent choices of the representatives. -/
public theorem pushout_of_test_intersections {s r : Set ι} {v z w : C}
    {c : x ⟶ v} {d : x ⟶ z} {e : x ⟶ w} [Epi c] [Epi d] [Epi e]
    (hc : IsTestIntersection a s c) (hd : IsTestIntersection a r d)
    (he : IsTestIntersection a (s ∪ r) e) :
    ∃ (p : v ⟶ w) (q : z ⟶ w), IsPushout c d p q ∧ d ≫ q = e := by
  have hu := (he e).mp ⟨𝟙 w, Category.comp_id e⟩
  obtain ⟨p, hp⟩ := (hc e).mpr (fun i hi => hu i (Or.inl hi))
  obtain ⟨q, hq⟩ := (hd e).mpr (fun i hi => hu i (Or.inr hi))
  have h (t : PushoutCocone c d) : ∃ k, e ≫ k = c ≫ t.inl := by
    apply (he _).mpr
    rintro i (hi | hi)
    · exact (hc _).mp ⟨t.inl, rfl⟩ i hi
    · exact (hd _).mp ⟨t.inr, t.condition.symm⟩ i hi
  choose k hk using h
  have eq := hp.trans hq.symm
  refine ⟨p, q, IsPushout.of_isColimit' ⟨eq⟩
    (PushoutCocone.IsColimit.mk eq k ?_ ?_ ?_), hq⟩
  · intro t
    rw [← cancel_epi c, ← Category.assoc, hp, hk]
  · intro t
    rw [← cancel_epi d, ← Category.assoc, hq, hk, t.condition]
  · intro t m hm _
    rw [← cancel_epi e, hk, ← hp, Category.assoc, hm]

private theorem intersections_closed (ha : ∀ i, Epi (a i)) (Q : C → Prop)
    (h₁ : ∀ i, Q (y i))
    (h₂ : ∀ s : Set ι, s.Nontrivial →
      ∃ (v : C) (c : x ⟶ v), Epi c ∧ IsTestIntersection a s c ∧ Q v) :
    ClosedUnderIntersections x (fun {v} c =>
      (∃ s : Set ι, s.Nonempty ∧ IsTestIntersection a s c) ∧ Q v) := by
  rintro v z c d ec ed ⟨⟨s, hs, hc⟩, _⟩ ⟨⟨r, _, hd⟩, _⟩
  have hu : (s ∪ r).Nonempty := hs.mono Set.subset_union_left
  obtain ⟨w, e, ie, he, hQ⟩ :
      ∃ (w : C) (e : x ⟶ w), Epi e ∧ IsTestIntersection a (s ∪ r) e ∧ Q w := by
    rcases hu.exists_eq_singleton_or_nontrivial with ⟨i, hi⟩ | h
    · rw [hi]
      exact ⟨y i, a i, ha i, singleton_test a i, h₁ i⟩
    · exact h₂ _ h
  obtain ⟨p, q, sq, hq⟩ := pushout_of_test_intersections a hc hd he
  exact ⟨w, p, q, sq, ⟨s ∪ r, hu, hq.symm ▸ he⟩, hQ⟩

/-- It suffices to compare on the given members and one representative
for each intersection of two or more members. A nonempty index set may
represent an empty open, which is included in the comparison. -/
public theorem isIso_matchingComplexMap_of_intersections [Finite ι] (ha : ∀ i, Epi (a i))
    (φ : K ⟶ L) (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated] :
    let F := (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} A) ⋙
      DerivedCategory.Q) ⋙ R
    (∀ i, IsIso (F.map (testMap φ (y i)))) →
    (∀ s : Set ι, s.Nontrivial → ∃ (v : C) (c : x ⟶ v),
      Epi c ∧ IsTestIntersection a s c ∧ IsIso (F.map (testMap φ v))) →
    IsIso (F.map (matchingComplexMap a φ)) := by
  intro F h₁ h₂
  have hc : ClosedUnderIntersections x _ :=
    intersections_closed a ha (fun v => IsIso (F.map (testMap φ v))) h₁ h₂
  exact isIso_matchingComplexMap_finite a ha _ hc
    (fun i => ⟨⟨{i}, Set.singleton_nonempty i, singleton_test a i⟩, h₁ i⟩)
    φ hK hL R (fun _ _ h => h.2)

/-- Quasi-isomorphism version of comparison on chosen intersections. -/
public theorem quasiIso_matchingComplexMap_of_intersections [Finite ι] (ha : ∀ i, Epi (a i))
    (φ : K ⟶ L) (hK : ∀ n, Injective (K.X n)) (hL : ∀ n, Injective (L.X n))
    (h₁ : ∀ i, QuasiIso (testMap φ (y i)))
    (h₂ : ∀ s : Set ι, s.Nontrivial → ∃ (v : C) (c : x ⟶ v),
      Epi c ∧ IsTestIntersection a s c ∧ QuasiIso (testMap φ v)) :
    QuasiIso (matchingComplexMap a φ) := by
  have hc : ClosedUnderIntersections x _ :=
    intersections_closed a ha (fun v => QuasiIso (testMap φ v)) h₁ h₂
  exact quasiIso_matchingComplexMap_finite a ha _ hc
    (fun i => ⟨⟨{i}, Set.singleton_nonempty i, singleton_test a i⟩, h₁ i⟩)
    φ hK hL (fun _ _ h => h.2)

end Intersections

section Local

/-- Descent for `a` restricted to the test `c`. The pushouts may be chosen
separately for each restriction, subject to staying in the specified
collection `P` of tests over `x`. -/
@[expose] public def MatchingDescentOn (P : ∀ {v : C}, (x ⟶ v) → Prop)
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    {D : Type*} [Category* D] (F : CochainComplex (ModuleCat.{u} A) ℕ ⥤ D)
    {v : C} (c : x ⟶ v) : Prop :=
  ∀ {w : ι → C} (p : ∀ i, y i ⟶ w i) (q : ∀ i, v ⟶ w i),
    (∀ i, IsPushout (a i) c (p i) (q i)) → (∀ i, P (c ≫ q i)) →
    IsIso (F.map (matchingAugmentation q K))

variable (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated]

local notation "Φ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat A) ⋙
  DerivedCategory.Q) ⋙ R

private theorem option_descent {t : Option ι → C} (d : ∀ i, x ⟶ t i)
    (hK : ∀ n, Injective (K.X n)) :
    ∀ [Epi (d none)] {w : ι → C} (p : ∀ i, t (some i) ⟶ w i)
      (q : ∀ i, t none ⟶ w i), (∀ i, IsPushout (d (some i)) (d none) (p i) (q i)) →
      IsIso ((Φ).map (matchingAugmentation q K)) →
      (IsIso ((Φ).map (matchingAugmentation d K)) ↔
        IsIso ((Φ).map (matchingAugmentation (fun i => d (some i)) K))) := by
  apply addPiece_induction d
  intro y a z b hb w p q hs
  change Epi b at hb
  exact isIso_matchingAugmentation_addPiece_iff a b p q hs K hK R

-- To keep descent on a restriction when adding a member, use the
-- previous descent on that restriction and on one further intersection.
private theorem option_on {t : Option ι → C} (d : ∀ i, x ⟶ t i)
    (hd : ∀ i, Epi (d i)) (hK : ∀ n, Injective (K.X n))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    {v : C} (c : x ⟶ v) [Epi c] (hc : P c)
    (h : ∀ {u : C} (f : v ⟶ u) [Epi f], P (c ≫ f) →
      MatchingDescentOn (fun i => d (some i)) P K (Φ) (c ≫ f)) :
    MatchingDescentOn d P K (Φ) c := by
  intro w p q sq hq
  have ep (i : Option ι) : Epi (q i) := (sq i).epi_inr_of_epi
  choose u l r hs hr using fun i => hP (c ≫ q (some i)) (c ≫ q none)
    (hq (some i)) (hq none)
  have hs' (i : ι) : IsPushout (q (some i)) (q none) (l i) (r i) :=
    cancel_base c _ _ (hs i)
  have hn := h (q none) (hq none) (fun i => p (some i) ≫ l i) r
    (fun i => (sq (some i)).paste_vert (hs' i)) hr
  apply (option_descent K R q hK l r hs' hn).mpr
  have h₀ : MatchingDescentOn (fun i => d (some i)) P K (Φ) (c ≫ 𝟙 v) :=
    h (𝟙 v) (by rw [Category.comp_id]; exact hc)
  rw [Category.comp_id] at h₀
  exact h₀ (fun i => p (some i)) (fun i => q (some i))
    (fun i => sq (some i)) (fun i => hq (some i))

/-- Add finitely many pieces to a subfamily. If the subfamily gives
descent on the added tests and on further restrictions of those tests,
this preserves and reflects descent at the base. Repetitions are allowed. -/
public theorem isIso_matchingAugmentation_iff_subfamily
    (ha : ∀ i, Epi (a i)) (hK : ∀ n, Injective (K.X n))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (hp : ∀ i, P (a i)) (s : Finset ι) :
    ∀ {κ : Type u} (e : κ → ι), (∀ i, i ∈ s ∨ ∃ j, e j = i) →
    (∀ {v : C} (c : x ⟶ v) [Epi c], P c → (∃ i ∈ s, ∃ k, a i ≫ k = c) →
      MatchingDescentOn (fun j => a (e j)) P K (Φ) c) →
    (IsIso ((Φ).map (matchingAugmentation (fun j => a (e j)) K)) ↔
      IsIso ((Φ).map (matchingAugmentation a K))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro κ e he _
    have := isIso_matchingReindex a e
      (fun i => (he i).resolve_left (Finset.notMem_empty _)) K
    have h : matchingAugmentation a K ≫ matchingReindex a e K =
        matchingAugmentation (fun j => a (e j)) K := rfl
    rw [← h, Functor.map_comp, isIso_comp_right_iff]
  | @insert i s _ ih =>
    intro κ e he h
    let f (j : Option κ) := j.elim i e
    have hf (j : ι) : j ∈ s ∨ ∃ k, f k = j := by
      rcases he j with hj | ⟨k, rfl⟩
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr ⟨none, rfl⟩
        · exact Or.inl hj
      · exact Or.inr ⟨some k, rfl⟩
    have hn : MatchingDescentOn (fun j => a (e j)) P K (Φ) (a i) :=
      h (a i) (hp i) ⟨i, Finset.mem_insert_self _ _, 𝟙 _, Category.comp_id _⟩
    choose w p q sq hq using fun j => hP (a (e j)) (a i) (hp _) (hp i)
    have hi : Epi (a (f none)) := ha _
    have eq := option_descent K R (fun j => a (f j)) hK p q sq (hn p q sq hq)
    refine eq.symm.trans (ih f hf ?_)
    rintro v c ec hc ⟨j, hj, k, hk⟩
    refine option_on K R (fun j => a (f j)) (fun _ => ha _) hK P hP c hc ?_
    intro u d ed hd
    exact h (c ≫ d) hd ⟨j, Finset.mem_insert_of_mem hj, k ≫ d, by
      rw [← Category.assoc, hk]⟩

variable {κ : Type u} {z : κ → C} (b : (j : κ) → x ⟶ z j)

/-- Two finite families give equivalent descent tests when each gives
descent on the members of the other and their further restrictions.
In particular one may use a binary cover for the second family. -/
public theorem isIso_matchingAugmentation_iff_local [Finite ι] [Finite κ]
    (ha : ∀ i, Epi (a i)) (hb : ∀ j, Epi (b j)) (hK : ∀ n, Injective (K.X n))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (pa : ∀ i, P (a i)) (pb : ∀ j, P (b j))
    (hab : ∀ {v : C} (c : x ⟶ v) [Epi c], P c → (∃ j k, b j ≫ k = c) →
      MatchingDescentOn a P K (Φ) c)
    (hba : ∀ {v : C} (c : x ⟶ v) [Epi c], P c → (∃ i k, a i ≫ k = c) →
      MatchingDescentOn b P K (Φ) c) :
    IsIso ((Φ).map (matchingAugmentation a K)) ↔ IsIso ((Φ).map (matchingAugmentation b K)) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let d (i : ι ⊕ κ) : x ⟶ Sum.elim y z i := Sum.rec (motive := fun i =>
    x ⟶ Sum.elim y z i) a b i
  have hd (i : ι ⊕ κ) : Epi (d i) := by
    cases i with
    | inl i => exact ha i
    | inr j => exact hb j
  have pd (i : ι ⊕ κ) : P (d i) := by
    cases i with
    | inl i => exact pa i
    | inr j => exact pb j
  have h₁ : IsIso ((Φ).map (matchingAugmentation a K)) ↔
      IsIso ((Φ).map (matchingAugmentation d K)) := by
    refine isIso_matchingAugmentation_iff_subfamily d K R hd hK P hP pd
      (Finset.univ.image Sum.inr) Sum.inl ?_ ?_
    · rintro (i | j)
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · rintro v c ec hc ⟨i, hi, k, hk⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact hab c hc ⟨j, k, hk⟩
  refine h₁.trans (Iff.symm ?_)
  refine isIso_matchingAugmentation_iff_subfamily d K R hd hK P hP pd
    (Finset.univ.image Sum.inl) Sum.inr ?_ ?_
  · rintro (i | j)
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  · rintro v c ec hc ⟨j, hj, k, hk⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact hba c hc ⟨i, k, hk⟩

end Local

section Binary

variable {z t : C} (b : x ⟶ z) (c : x ⟶ t)

/-- The binary family with members `b` and `c`, in that order. -/
@[expose] public def testPair : ∀ i : Option PUnit.{u+1}, x ⟶ i.elim t (fun _ => z) :=
  addPiece (fun _ : PUnit.{u+1} => b) c

/-- Pass between an arbitrary binary family and the same family
specified by its two arrows. -/
public theorem testPair_iff {w : Option PUnit.{u+1} → C} (d : ∀ i, x ⟶ w i)
    (U : ∀ {v : Option PUnit.{u+1} → C}, (∀ i, x ⟶ v i) → Prop) :
    U d ↔ U (testPair (d (some PUnit.unit)) (d none)) := by
  apply addPiece_induction d
  intro v f t c
  obtain ⟨v, rfl⟩ : ∃ z, v = fun _ => z :=
    ⟨v PUnit.unit, funext fun j => by cases j; rfl⟩
  have e : f = fun _ => f PUnit.unit := funext fun j => by cases j; rfl
  exact iff_of_eq (congrArg (fun k => U (addPiece k c)) e)

variable (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ)
    (R : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [R.Additive] [R.CommShift ℤ] [R.IsTriangulated]

local notation "Φ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat A) ⋙
  DerivedCategory.Q) ⋙ R

private theorem pair_enlarge [Finite ι] [Epi b] [Epi c]
    (ha : ∀ i, Epi (a i)) (hK : ∀ n, Injective (K.X n))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (pa : ∀ i, P (a i)) (pb : P b) (pc : P c)
    (h : ∀ {v : C} (f : x ⟶ v) [Epi f], P f → (∃ i k, a i ≫ k = f) →
      MatchingDescentOn (testPair b c) P K (Φ) f) :
    IsIso ((Φ).map (matchingAugmentation (testPair b c) K)) ↔
      IsIso ((Φ).map (matchingAugmentation (addPiece (addPiece a b) c) K)) := by
  classical
  let := Fintype.ofFinite ι
  let d := addPiece (addPiece a b) c
  have hd (i : Option (Option ι)) : Epi (d i) := by
    rcases i with _ | (_ | i)
    · exact inferInstanceAs (Epi c)
    · exact inferInstanceAs (Epi b)
    · exact ha i
  have pd (i : Option (Option ι)) : P (d i) := by
    rcases i with _ | (_ | i)
    · exact pc
    · exact pb
    · exact pa i
  let e : Option PUnit.{u+1} → Option (Option ι) := Option.map (fun _ => none)
  let s := Finset.univ.image (fun i : ι => some (some i))
  have he (i : Option (Option ι)) : i ∈ s ∨ ∃ j, e j = i := by
    rcases i with _ | (_ | i)
    · exact Or.inr ⟨none, rfl⟩
    · exact Or.inr ⟨some PUnit.unit, rfl⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine (testPair_iff (fun j => d (e j))
    (fun {v} f => IsIso ((Φ).map (matchingAugmentation f K)))).symm.trans
    (isIso_matchingAugmentation_iff_subfamily d K R hd hK P hP pd s e he ?_)
  rintro v f ef hf ⟨i, hi, k, hk⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
  exact (testPair_iff (fun j => d (e j))
    (fun {w} u => MatchingDescentOn u P K (Φ) f)).mpr (h f hf ⟨i, k, hk⟩)

/-- Reduce descent for `a` with one last piece `b` to descent for a
binary family `b, c`. The binary test must also work over restrictions
of the old pieces. Over `c` and further restrictions the remaining tests
use only the shorter family `a`. No test representing the union of the
old pieces is required. -/
public theorem isIso_matchingAugmentation_iff_binary [Finite ι] [Epi b] [Epi c]
    (ha : ∀ i, Epi (a i)) (hK : ∀ n, Injective (K.X n))
    (P : ∀ {v : C}, (x ⟶ v) → Prop) (hP : ClosedUnderIntersections x P)
    (pa : ∀ i, P (a i)) (pb : P b) (pc : P c)
    (hpair : ∀ {v : C} (f : x ⟶ v) [Epi f], P f → (∃ i k, a i ≫ k = f) →
      MatchingDescentOn (testPair b c) P K (Φ) f)
    (hrest : ∀ {v : C} (k : t ⟶ v) [Epi k], P (c ≫ k) →
      MatchingDescentOn a P K (Φ) (c ≫ k)) :
    IsIso ((Φ).map (matchingAugmentation (addPiece a b) K)) ↔
      IsIso ((Φ).map (matchingAugmentation (testPair b c) K)) := by
  have hd (i : Option ι) : Epi (addPiece a b i) := by
    cases i with
    | none => exact inferInstanceAs (Epi b)
    | some i => exact ha i
  have pd (i : Option ι) : P (addPiece a b i) := by
    cases i with
    | none => exact pb
    | some i => exact pa i
  choose w p q sq hq using fun i => hP (addPiece a b i) c (pd i) pc
  have hn := option_on K R (addPiece a b) hd hK P hP c pc hrest p q sq hq
  exact (isIso_matchingAugmentation_addPiece_iff (addPiece a b) c p q sq K hK R hn).symm.trans
    (pair_enlarge a b c K R ha hK P hP pa pb pc hpair).symm

end Binary

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
