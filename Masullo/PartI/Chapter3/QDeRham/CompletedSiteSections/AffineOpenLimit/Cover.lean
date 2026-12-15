module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.Labels
import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.ChartTests

/-!
# The hypercover by affine refinements of faces

ADII v1, Theorems 7.3.1 and 8.2.1, pp. 16 and 18. The existence theorem
in Sec7h_Core hides the cover. Here we adapt its matching proof to retain
the actual diagram of opens and the coefficient maps. A simplex assigns
an affine open to each of its faces, refining all proper face labels at
the top. This works without assuming intersections of affines are affine.
-/

noncomputable section
namespace Masullo.ADII.Site.OpenLimit

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Descent
open scoped Simplicial
local notation "SmSch" => smoothSchemes.FullSubcategory

variable (Y : SmSch)

/-- An `a`-simplex labels every simplex of `Δ[a]` by an affine open.
Precomposition can only enlarge the open. -/
@[expose] public def CoverLabels (a : SimplexCategory) : Type :=
  {W : ∀ b : SimplexCategory, (b ⟶ a) → Y.obj.affineOpens //
    ∀ (b c : SimplexCategory) (u : b ⟶ a) (v : c ⟶ b),
      (W b u : Y.obj.Opens) ≤ W c (v ≫ u)}

variable {Y}

/-- The component of the disjoint union indexed by a labelling. -/
@[expose] public def CoverLabels.top {a : SimplexCategory} (W : CoverLabels Y a) : Y.obj.affineOpens := W.1 a (𝟙 a)

/-- Pull a labelling back by precomposition. -/
@[expose] public def CoverLabels.pull {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') : CoverLabels Y a :=
  ⟨fun b u => W.1 b (u ≫ θ), fun b c u v => by
    simpa only [Category.assoc] using W.2 b c (u ≫ θ) v⟩

/-- The component includes into the component of any face. -/
public theorem CoverLabels.pull_top_le {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') :
    (W.top : Y.obj.Opens) ≤ (W.pull θ).top := by
  have := W.2 a' a (𝟙 a') (𝟙 a ≫ θ)
  simpa only [CoverLabels.top, CoverLabels.pull, Category.comp_id] using this

/-- Identity pullback keeps all labels. -/
public theorem CoverLabels.pull_id {a : SimplexCategory} (W : CoverLabels Y a) : W.pull (𝟙 a) = W := by
  apply Subtype.ext
  funext b u
  exact congrArg (W.1 b) (Category.comp_id u)

/-- Pullback composes on every subface. -/
public theorem CoverLabels.pull_comp {a a' a'' : SimplexCategory} (θ : a ⟶ a') (θ' : a' ⟶ a'')
    (W : CoverLabels Y a'') : W.pull (θ ≫ θ') = (W.pull θ').pull θ := by
  apply Subtype.ext
  funext b u
  exact congrArg (W.1 b) (Category.assoc u θ θ').symm

variable (Y)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The open diagram underlying the affine
hypercover. Each component map is an inclusion of affine opens. -/
@[expose] public def faces : SimplicialObject (FormalCoproduct.{0} Y.obj.affineOpens) where
  obj a := ⟨CoverLabels Y a.unop, CoverLabels.top⟩
  map θ := ⟨CoverLabels.pull θ.unop, fun W => homOfLE (CoverLabels.pull_top_le θ.unop W)⟩
  map_id _ := FormalCoproduct.hom_ext (funext fun W => CoverLabels.pull_id W)
    (fun _ => Subsingleton.elim _ _)
  map_comp _ _ := FormalCoproduct.hom_ext (funext fun W => CoverLabels.pull_comp _ _ W)
    (fun _ => Subsingleton.elim _ _)

section Matching

private def coverRing (V : Y.obj.affineOpens) : smoothRings.FullSubcategory :=
  (LabelledOpen.affineRings Y).obj (op V)

private def coverRes {V W : Y.obj.affineOpens} (h : (W : Y.obj.Opens) ≤ V) :
    coverRing Y V ⟶ coverRing Y W :=
  (LabelledOpen.affineRings Y).map (homOfLE (show W ≤ V from h)).op

private def faceCover : SimplicialObject (FormalCoproduct.{0} smoothRings.FullSubcategoryᵒᵖ) :=
  faces Y ⋙ EtaleNerve.mapChartFamilies (LabelledOpen.affineRings Y).rightOp

local notation "SpecF" => (smoothRings.ι.op ⋙ Scheme.Spec)

private def coverFrom (V : Y.obj.affineOpens) : (SpecF).obj (op (coverRing Y V)) ⟶ Y.obj := V.2.fromSpec

private instance instIsOpenImmersionCoverFromOpenLimit (V : Y.obj.affineOpens) :
    IsOpenImmersion (coverFrom Y V) :=
  IsAffineOpen.isOpenImmersion_fromSpec V.2

private theorem coverRes_coverFrom {U V : Y.obj.affineOpens} (h : (U : Y.obj.Opens) ≤ V) :
    (SpecF).map (coverRes Y h).op ≫ coverFrom Y V = coverFrom Y U :=
  IsAffineOpen.map_fromSpec V.2 U.2 (homOfLE h).op

private theorem range_coverFrom (V : Y.obj.affineOpens) : Set.range (coverFrom Y V) = (V : Set Y.obj) :=
  IsAffineOpen.range_fromSpec V.2

private theorem ι_realize_map {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') :
    Sigma.ι (fun W : CoverLabels Y a' => (SpecF).obj (op (coverRing Y W.top))) W ≫
      realizeFamily.map ((faceCover Y).map θ.op) =
    (SpecF).map (coverRes Y (CoverLabels.pull_top_le θ W)).op ≫
      Sigma.ι (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top))) (W.pull θ) :=
  Sigma.ι_comp_desc _ _

private def faceAug : faceCover Y ⋙ realizeFamily ⟶ (SimplicialObject.const Scheme).obj Y.obj where
  app a := Sigma.desc fun W : CoverLabels Y a.unop => coverFrom Y W.top
  naturality a a' θ := by
    apply Sigma.hom_ext
    intro (W : CoverLabels Y a.unop)
    change (Sigma.ι (fun W : CoverLabels Y a.unop => (SpecF).obj (op (coverRing Y W.top))) W ≫
      realizeFamily.map ((faceCover Y).map θ.unop.op)) ≫
        (Sigma.desc fun W : CoverLabels Y a'.unop => coverFrom Y W.top) =
      Sigma.ι (fun W : CoverLabels Y a.unop => (SpecF).obj (op (coverRing Y W.top))) W ≫
        (Sigma.desc fun W : CoverLabels Y a.unop => coverFrom Y W.top)
    refine (ι_realize_map Y θ.unop W =≫ _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun k => _ ≫ k) (Sigma.ι_comp_desc
      (fun W : CoverLabels Y a'.unop => coverFrom Y W.top) (W.pull θ.unop))).trans ?_
    exact (coverRes_coverFrom Y _).trans (Sigma.ι_comp_desc (fun W : CoverLabels Y a.unop => coverFrom Y W.top) W).symm

private theorem faceAug_etale (n : ℕ) : Etale ((faceAug Y).app (op ⦋n⦌)) := by
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0}) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
    (fun W : CoverLabels Y ⦋n⦌ => (inferInstance : Etale (coverFrom Y W.top)))

private def incl {a : SimplexCategory} (W : CoverLabels Y a) :
    (SpecF).obj (op (coverRing Y W.top)) ⟶ realizeFamily.obj ((faceCover Y).obj (op a)) :=
  Sigma.ι (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top))) W

private instance instIsOpenImmersionCoverInclOpenLimit {a : SimplexCategory}
    (W : CoverLabels Y a) : IsOpenImmersion (incl Y W) :=
  inferInstanceAs (IsOpenImmersion
    (Sigma.ι (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top))) W))

private theorem incl_aug {a : SimplexCategory} (W : CoverLabels Y a) :
    incl Y W ≫ (faceAug Y).app (op a) = coverFrom Y W.top :=
  Sigma.ι_comp_desc (fun W : CoverLabels Y a => coverFrom Y W.top) W

private theorem incl_realize {a a' : SimplexCategory} (θ : a ⟶ a') (W : CoverLabels Y a') :
    incl Y W ≫ realizeFamily.map ((faceCover Y).map θ.op) =
      (SpecF).map (coverRes Y (CoverLabels.pull_top_le θ W)).op ≫ incl Y (W.pull θ) :=
  ι_realize_map Y θ W

private theorem realize_aug {a a' : SimplexCategory} (θ : a ⟶ a') :
    realizeFamily.map ((faceCover Y).map θ.op) ≫ (faceAug Y).app (op a) =
      (faceAug Y).app (op a') :=
  ((faceAug Y).naturality θ.op).trans (Category.comp_id _)

private theorem exists_label {T : Scheme.{0}} {a : SimplexCategory}
    (f : T ⟶ realizeFamily.obj ((faceCover Y).obj (op a))) (t : T) :
    ∃ W : CoverLabels Y a, f t ∈ Set.range (incl Y W) := by
  obtain ⟨⟨W, z⟩, hz⟩ :=
    (sigmaMk (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top)))).surjective (f t)
  exact ⟨W, z, (sigmaMk_mk _ _ _).symm.trans hz⟩

private theorem label_eq {T : Scheme.{0}} (t : T) {a : SimplexCategory} {W W' : CoverLabels Y a}
    (g : T ⟶ (SpecF).obj (op (coverRing Y W.top))) (g' : T ⟶ (SpecF).obj (op (coverRing Y W'.top)))
    (e : g ≫ incl Y W = g' ≫ incl Y W') : W = W' := by
  have h := congrArg (fun f : T ⟶ _ => f t) e
  have hs := (sigmaι_eq_iff (fun W : CoverLabels Y a => (SpecF).obj (op (coverRing Y W.top)))
    W W' _ _).mp h
  exact congrArg Sigma.fst hs

private theorem incl_ext {T : Scheme.{0}} {a : SimplexCategory} {W W' : CoverLabels Y a} (e : W = W')
    (g : T ⟶ (SpecF).obj (op (coverRing Y W.top))) (g' : T ⟶ (SpecF).obj (op (coverRing Y W'.top)))
    (h : g ≫ coverFrom Y W.top = g' ≫ coverFrom Y W'.top) : g ≫ incl Y W = g' ≫ incl Y W' := by
  subst e
  rw [cancel_mono] at h
  rw [h]

private theorem faceOver {O : Scheme.{0}} {n : ℕ}
    (z : O ⟶ realizeFamily.obj ((faceCover Y).obj (op ⦋n⦌))) (y : O ⟶ Y.obj)
    (hz : z ≫ (faceAug Y).app (op ⦋n⦌) = y) :
    (SSet.yonedaEquiv.symm z : Δ[n] ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op O))) ≫
      Functor.whiskerRight (faceAug Y) (coyoneda.obj (op O)) = SSet.const y := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro α
  change (z ≫ realizeFamily.map ((faceCover Y).map (SSet.stdSimplex.objEquiv α).op)) ≫
    (faceAug Y).app (op a.unop) = y ≫ 𝟙 _
  rw [Category.assoc, realize_aug, hz, Category.comp_id]

private theorem faceMatching_zero (T : Scheme.{0})
    (b : (SSet.boundary 0 : SSet) ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (x : T ⟶ Y.obj) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[0] ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op V)),
        (SSet.boundary 0).ι ≫ s =
          b ≫ Functor.whiskerLeft (faceCover Y ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight (faceAug Y) (coyoneda.obj (op V)) = SSet.const (p ≫ x) := by
  obtain ⟨A, hA, hxA, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.obj.isBasis_affineOpens
    (show x t ∈ (⊤ : Y.obj.Opens) from trivial)
  let A' : Y.obj.affineOpens := ⟨A, hA⟩
  let W : CoverLabels Y ⦋0⦌ := ⟨fun _ _ => A', fun _ _ _ _ => le_rfl⟩
  let O : T.Opens := x ⁻¹ᵁ A
  have ht : t ∈ O := hxA
  have hsub : Set.range (O.ι ≫ x) ⊆ Set.range (coverFrom Y W.top) := by
    rw [range_coverFrom]
    rintro _ ⟨o, rfl⟩
    exact o.2
  let l := IsOpenImmersion.lift (coverFrom Y W.top) (O.ι ≫ x) hsub
  let z := l ≫ incl Y W
  have hz : z ≫ (faceAug Y).app (op ⦋0⦌) = O.ι ≫ x := by
    rw [Category.assoc, incl_aug]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨O, O.ι, inferInstance, ?_, SSet.yonedaEquiv.symm z, ?_, faceOver Y z _ hz⟩
  · rw [Scheme.Opens.range_ι]; exact ht
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have h : (SSet.boundary 0).obj a = ∅ := by rw [SSet.boundary_zero, Subfunctor.bot_obj]
    exact (Set.notMem_empty y.val (h ▸ y.property)).elim

private theorem notSurj_comp_δ {c : SimplexCategory} {n : ℕ} (u' : c ⟶ ⦋n⦌) (i : Fin (n + 2)) :
    ¬ Function.Surjective (u' ≫ SimplexCategory.δ i).toOrderHom := by
  intro hs
  obtain ⟨k, hk⟩ := hs i
  exact Fin.succAbove_ne i _ hk

open Classical in
-- A nonsurjective simplex factors through a face and receives its label.
-- The remaining simplices receive one common affine refinement A.
private def glueFun {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (c : SimplexCategory) (u : c ⟶ ⦋n + 1⦌) : Y.obj.affineOpens :=
  if hs : Function.Surjective u.toOrderHom then A else
    (L (SimplexCategory.eq_comp_δ_of_not_surjective u hs).choose).1 c
      (SimplexCategory.eq_comp_δ_of_not_surjective u hs).choose_spec.choose

private theorem glueFun_surj {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    {c : SimplexCategory} {u : c ⟶ ⦋n + 1⦌} (hs : Function.Surjective u.toOrderHom) :
    glueFun Y L A c u = A := dite_eq_left hs

private theorem glueFun_of_eq {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    {c : SimplexCategory} {u : c ⟶ ⦋n + 1⦌} {u' : c ⟶ ⦋n⦌} {i : Fin (n + 2)}
    (h : u = u' ≫ SimplexCategory.δ i) : glueFun Y L A c u = (L i).1 c u' := by
  have hs : ¬ Function.Surjective u.toOrderHom := h ▸ notSurj_comp_δ u' i
  have spec := (SimplexCategory.eq_comp_δ_of_not_surjective u hs).choose_spec.choose_spec
  rw [glueFun, dite_eq_right hs]
  exact hcons _ _ _ _ _ (spec.symm.trans h)

private def glue {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    (hA : ∀ i, (A : Y.obj.Opens) ≤ (L i).top) : CoverLabels Y ⦋n + 1⦌ :=
  ⟨glueFun Y L A, fun c d u v => by
    by_cases hs : Function.Surjective u.toOrderHom
    · rw [glueFun_surj Y L A hs]
      by_cases hvs : Function.Surjective (v ≫ u).toOrderHom
      · rw [glueFun_surj Y L A hvs]
      · obtain ⟨i, w', hw⟩ := SimplexCategory.eq_comp_δ_of_not_surjective (v ≫ u) hvs
        rw [glueFun_of_eq Y L A hcons hw]
        have := (L i).2 _ _ (𝟙 _) w'
        rw [Category.comp_id] at this
        exact (hA i).trans this
    · obtain ⟨i, u', hu⟩ := SimplexCategory.eq_comp_δ_of_not_surjective u hs
      have hvu : v ≫ u = (v ≫ u') ≫ SimplexCategory.δ i := by rw [hu, Category.assoc]
      rw [glueFun_of_eq Y L A hcons hu, glueFun_of_eq Y L A hcons hvu]
      exact (L i).2 _ _ u' v⟩

private theorem glue_pull {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    (hA : ∀ i, (A : Y.obj.Opens) ≤ (L i).top) (i : Fin (n + 2)) :
    (glue Y L A hcons hA).pull (SimplexCategory.δ i) = L i := by
  apply Subtype.ext
  funext c u'
  exact glueFun_of_eq Y L A hcons rfl

private theorem glue_top {n : ℕ} (L : Fin (n + 2) → CoverLabels Y ⦋n⦌) (A : Y.obj.affineOpens)
    (hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'')
    (hA : ∀ i, (A : Y.obj.Opens) ≤ (L i).top) : (glue Y L A hcons hA).top = A :=
  glueFun_surj Y L A (fun k => ⟨k, rfl⟩)

private theorem notSurj_δ {n : ℕ} (i : Fin (n + 2)) :
    ¬ Function.Surjective (SimplexCategory.δ i).toOrderHom := by
  intro hs
  obtain ⟨k, hk⟩ := hs i
  exact Fin.succAbove_ne i _ hk

private def bdElt {n : ℕ} {c : SimplexCategory} (v : c ⟶ ⦋n + 1⦌)
    (hv : ¬ Function.Surjective v.toOrderHom) : (SSet.boundary (n + 1) : SSet).obj (op c) :=
  ⟨SSet.stdSimplex.objEquiv.symm v, hv⟩

private theorem b_face {T : Scheme.{0}} {n : ℕ}
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    {c : SimplexCategory} (u' : c ⟶ ⦋n⦌) (i : Fin (n + 2)) :
    b.app (op c) (bdElt (u' ≫ SimplexCategory.δ i) (notSurj_comp_δ u' i)) =
      b.app (op ⦋n⦌) (bdElt (SimplexCategory.δ i) (notSurj_δ i)) ≫
        realizeFamily.map ((faceCover Y).map u'.op) :=
  NatTrans.naturality_apply b u'.op (bdElt (SimplexCategory.δ i) (notSurj_δ i))

-- Locally on the test scheme the finitely many faces land in fixed summands.
-- Refine their intersection by a single affine neighbourhood of the image point.
private theorem faceMatching_succ (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (x : T ⟶ Y.obj)
    (hb : ∀ a y, b.app a y ≫ (faceAug Y).app a = x) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n + 1] ⟶ (faceCover Y ⋙ realizeFamily ⋙ coyoneda.obj (op V)),
        (SSet.boundary (n + 1)).ι ≫ s =
          b ≫ Functor.whiskerLeft (faceCover Y ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight (faceAug Y) (coyoneda.obj (op V)) = SSet.const (p ≫ x) := by
  let f : Fin (n + 2) → (T ⟶ realizeFamily.obj ((faceCover Y).obj (op ⦋n⦌))) :=
    fun i => b.app (op ⦋n⦌) (bdElt (SimplexCategory.δ i) (notSurj_δ i))
  choose L hL using fun i => exists_label Y (f i) t
  let O1 : T.Opens := ⨅ i, (f i) ⁻¹ᵁ (incl Y (L i)).opensRange
  have ht1 : t ∈ O1 := by
    change t ∈ (O1 : Set T)
    simp only [O1, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hL
  have hsub1 (i : Fin (n + 2)) : Set.range (O1.ι ≫ f i) ⊆ Set.range (incl Y (L i)) := by
    rintro _ ⟨o, rfl⟩
    have ho : O1.ι o ∈ (O1 : Set T) := Scheme.Opens.range_ι O1 ▸ ⟨o, rfl⟩
    exact (iInf_le (fun i => (f i) ⁻¹ᵁ (incl Y (L i)).opensRange) i) ho
  let g (i : Fin (n + 2)) := IsOpenImmersion.lift (incl Y (L i)) (O1.ι ≫ f i) (hsub1 i)
  have hg (i : Fin (n + 2)) : g i ≫ incl Y (L i) = O1.ι ≫ f i := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t1, rfl⟩ : t ∈ Set.range O1.ι := by rwa [Scheme.Opens.range_ι]
  have hgx (i : Fin (n + 2)) : g i ≫ coverFrom Y (L i).top = O1.ι ≫ x := by
    rw [← incl_aug, ← Category.assoc, hg, Category.assoc, hb]
  have hcons : ∀ (c : SimplexCategory) (i j : Fin (n + 2)) (u' u'' : c ⟶ ⦋n⦌),
      u' ≫ SimplexCategory.δ i = u'' ≫ SimplexCategory.δ j → (L i).1 c u' = (L j).1 c u'' := by
    intro c i j u' u'' e
    have key (k : Fin (n + 2)) (w : c ⟶ ⦋n⦌) :
        O1.ι ≫ b.app (op c) (bdElt (w ≫ SimplexCategory.δ k) (notSurj_comp_δ w k)) =
          (g k ≫ (SpecF).map (coverRes Y (CoverLabels.pull_top_le w (L k))).op) ≫
            incl Y ((L k).pull w) := by
      rw [b_face, ← Category.assoc, ← hg, Category.assoc, incl_realize, Category.assoc]
    have hbe : bdElt (u' ≫ SimplexCategory.δ i) (notSurj_comp_δ u' i) =
        bdElt (u'' ≫ SimplexCategory.δ j) (notSurj_comp_δ u'' j) :=
      Subtype.ext (by
        change SSet.stdSimplex.objEquiv.symm _ = SSet.stdSimplex.objEquiv.symm _
        rw [e])
    have h3 := (key i u').symm.trans
      ((congrArg (fun y => O1.ι ≫ b.app (op c) y) hbe).trans (key j u''))
    have hl := label_eq Y t1 _ _ h3
    have := congrArg (fun W : CoverLabels Y c => W.1 c (𝟙 c)) hl
    simpa only [CoverLabels.pull, Category.id_comp] using this
  have hxL (i : Fin (n + 2)) : x (O1.ι t1) ∈ ((L i).top : Y.obj.Opens) := by
    change x (O1.ι t1) ∈ ((L i).top : Set Y.obj)
    rw [← range_coverFrom]
    exact ⟨g i t1, by rw [← Scheme.Hom.comp_apply, hgx]; rfl⟩
  obtain ⟨A, hA, hxA, hAL⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    Y.obj.isBasis_affineOpens (U := ⨅ i, ((L i).top : Y.obj.Opens)) (x := x (O1.ι t1)) (by
      simp only [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
      exact hxL)
  let A' : Y.obj.affineOpens := ⟨A, hA⟩
  have hAL' (i : Fin (n + 2)) : (A' : Y.obj.Opens) ≤ (L i).top := hAL.trans (iInf_le _ i)
  let W := glue Y L A' hcons hAL'
  let O : T.Opens := O1 ⊓ x ⁻¹ᵁ A
  have ht : O1.ι t1 ∈ O := ⟨Scheme.Opens.range_ι O1 ▸ ⟨t1, rfl⟩, hxA⟩
  have hsub : Set.range (O.ι ≫ x) ⊆ Set.range (coverFrom Y W.top) := by
    rw [range_coverFrom, glue_top]
    rintro _ ⟨o, rfl⟩
    exact o.2.2
  let l := IsOpenImmersion.lift (coverFrom Y W.top) (O.ι ≫ x) hsub
  have hl : l ≫ coverFrom Y W.top = O.ι ≫ x := IsOpenImmersion.lift_fac _ _ _
  let z := l ≫ incl Y W
  have hz : z ≫ (faceAug Y).app (op ⦋n + 1⦌) = O.ι ≫ x := by
    rw [Category.assoc, incl_aug]; exact hl
  have hle : O ≤ O1 := inf_le_left
  have hface (i : Fin (n + 2)) :
      z ≫ realizeFamily.map ((faceCover Y).map (SimplexCategory.δ i).op) = O.ι ≫ f i := by
    have e1 : O.ι ≫ f i = (T.homOfLE hle ≫ g i) ≫ incl Y (L i) := by
      rw [Category.assoc, hg, ← Category.assoc, T.homOfLE_ι]
    rw [e1]
    change (l ≫ incl Y W) ≫ _ = _
    rw [Category.assoc, incl_realize, ← Category.assoc]
    apply incl_ext Y (glue_pull Y L A' hcons hAL' i)
    rw [Category.assoc, coverRes_coverFrom, hl, Category.assoc, hgx, ← Category.assoc, T.homOfLE_ι]
  refine ⟨O, O.ι, inferInstance, ?_, SSet.yonedaEquiv.symm z, ?_, faceOver Y z _ hz⟩
  · rw [Scheme.Opens.range_ι]; exact ht
  · apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    obtain ⟨c⟩ := a
    rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective v
    have hv' : ¬ Function.Surjective u.toOrderHom := hv
    obtain ⟨i, u', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective u hv'
    change z ≫ realizeFamily.map ((faceCover Y).map (u' ≫ SimplexCategory.δ i).op) =
      O.ι ≫ b.app (op c) (bdElt (u' ≫ SimplexCategory.δ i) (notSurj_comp_δ u' i))
    rw [b_face, op_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc, hface,
      Category.assoc]

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The displayed diagram on opens realizes
an étale hypercover whose cosimplicial coefficient algebra uses precisely
the restriction maps on the rings of those opens. -/
public theorem faces_hypercover :
    ∃ V : AffineHypercover Y.obj, V.U.rightOp ⋙ onFamilies commonFunctor =
      (faces Y).rightOp ⋙ (FormalCoproduct.evalOp _ _).obj
        (LabelledOpen.affineRings Y ⋙ commonFunctor) :=
  ⟨{ U := faceCover Y
     augmentation := faceAug Y
     etale := faceAug_etale Y
     matching := fun T n b x hb t => by
       cases n with
       | zero => exact faceMatching_zero Y T b x t
       | succ n =>
         refine faceMatching_succ Y T n b x (fun a y => ?_) t
         have := congrArg (fun φ => φ.app a y) hb
         exact this.trans (Category.comp_id x) }, rfl⟩

end Matching
end Masullo.ADII.Site.OpenLimit
