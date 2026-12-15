module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Basis
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedTotal
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedContract
import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedIntersection
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. The same complex of injectives works
over every affine open of the target. We use the contraction of
Complete II.3.5.1.2, p. 187, inside each such open. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u
attribute [local instance] sliceLimits

section
variable {C : Type (u+1)} [Category.{u} C] {A : Type u} [CommRing A]
    [EssentiallySmall.{u} C] {B : Type u} [SmallCategory B]
    (P : B → ObjectProperty C) (Q : ObjectProperty C) (i : B)
    [EssentiallySmall.{u} Q.FullSubcategory] [EssentiallySmall.{u} (P i).FullSubcategory]

private def swapSlices :
    ObjectProperty.FullSubcategory (fun x : Q.FullSubcategory => P i x.obj) ⥤
      ObjectProperty.FullSubcategory (fun x : (P i).FullSubcategory => Q x.obj) where
  obj x := ⟨⟨x.obj.obj, x.property⟩, x.obj.property⟩
  map f := ⟨⟨f.hom.hom⟩⟩

private theorem pre_swap (K : CochainComplex ((P i).FullSubcategory ⥤ ModuleCat.{u} A) ℕ)
    (h : QuasiIso (pre (ObjectProperty.ι (fun x : (P i).FullSubcategory => Q x.obj)) K)) :
    QuasiIso (pre (sliceInclusion P Q.ι i) K) := by
  let R : ObjectProperty (P i).FullSubcategory := fun x => Q x.obj
  let e : ObjectProperty.FullSubcategory (fun x : Q.FullSubcategory => P i x.obj) ≌
      R.FullSubcategory :=
    { functor := swapSlices P Q i
      inverse := swapSlices (fun _ : B => Q) (P i) i
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := fun x => Category.id_comp (𝟙 _) }
  let V := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj R.ι
  let L := (V.mapHomologicalComplex _).obj K
  have : e.functor.Initial := Functor.initial_of_adjunction e.toAdjunction
  have hi (n : ℕ) : IsIso ((pre e.functor L).f n) :=
    inferInstanceAs (IsIso (limit.pre (L.X n) e.functor))
  have : IsIso (pre e.functor L) := HomologicalComplex.Hom.isIso_of_components _
  have eq : pre R.ι K ≫ pre e.functor L = pre (sliceInclusion P Q.ι i) K :=
    HomologicalComplex.hom_ext _ _ (fun n => limit.pre_pre (K.X n) R.ι e.functor)
  rw [← eq]
  have hq : QuasiIso (pre e.functor L) := (quasiIso_of_isIso _)
  exact (quasiIso_iff_comp_right _ (pre e.functor L)).mpr h

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

attribute [local instance] charts

/-- All smooth affine tests whose structure map lands in an affine open
of the target. No generators on the target have to be marked. -/
@[expose] public def inside (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (i : Y.affineOpensᵒᵖ) : ObjectProperty (SmoothChart g) :=
  fun x => Set.range x.point ⊆ (i.unop.val : Set Y)

/-- The incidence condition is contravariant in the basis index. -/
public theorem inside_le {i j : Y.affineOpensᵒᵖ} (a : i ⟶ j) : inside g j ≤ inside g i :=
  fun _ hx => Set.Subset.trans hx (show (j.unop.val : Set Y) ⊆ i.unop.val from leOfHom a.unop)

/-- An arrow of tests preserves the condition of landing in an open. -/
public theorem inside_map (i : Y.affineOpensᵒᵖ) {x y : SmoothChart g}
    (a : SmoothChart.Arrow g x y) (h : inside g i x) : inside g i y := by
  rintro _ ⟨z, rfl⟩
  exact h ⟨a.map z, congrArg (fun f : y.test ⟶ Y => f z) a.over⟩

/-- The relevant intersections are taken in the common affine open
at the vertex of a span. -/
public theorem inside_span (x : SmoothChart g) {i j k : Y.affineOpensᵒᵖ}
    (a : i ⟶ j) (b : i ⟶ k) (hj : inside g j x) (hk : inside g k x) :
    ∃ t : Y.affineOpensᵒᵖ, inside g t x ∧ Nonempty (j ⟶ t) ∧ Nonempty (k ⟶ t) := by
  have ha : IsAffineOpen (j.unop.val ⊓ k.unop.val) :=
    (isAffineHom_diagonal_iff (f := 𝟙 Y)).mp inferInstance i.unop.val i.unop.property
      j.unop.val (leOfHom a.unop) k.unop.val (leOfHom b.unop) j.unop.property k.unop.property
  refine ⟨op ⟨_, ha⟩, fun _ h => ⟨hj h, hk h⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact Quiver.Hom.op (homOfLE (show (⟨_, ha⟩ : Y.affineOpens) ≤ j.unop from
      (inf_le_left : j.unop.val ⊓ k.unop.val ≤ j.unop.val)))
  · exact Quiver.Hom.op (homOfLE (show (⟨_, ha⟩ : Y.affineOpens) ≤ k.unop from
      (inf_le_right : j.unop.val ⊓ k.unop.val ≤ k.unop.val)))

/-- A whole affine chart presents the entire test scheme. -/
public theorem test_affine (x : SmoothChart g) : IsAffine x.test := by
  have : IsIso x.chart.U.ι := by
    rw [x.whole]
    exact inferInstanceAs (IsIso x.test.topIso.hom)
  have : IsAffine x.chart.U.toScheme := x.chart.affine
  exact IsAffine.of_isIso (inv x.chart.U.ι)

/-- The image of an open chart is its smallest affine neighborhood. -/
public theorem smallest_inside (x : SmoothChart g) (h : openCharts g x) :
    ∃ i, inside g i x ∧ ∀ j, inside g j x → Nonempty (j ⟶ i) := by
  have : IsOpenImmersion x.point := h
  have := test_affine x
  let i : Y.affineOpens := ⟨x.point.opensRange, isAffineOpen_opensRange _⟩
  exact ⟨op i, Set.Subset.rfl, fun j hj => ⟨(homOfLE (show i ≤ j.unop from hj)).op⟩⟩

private theorem open_unique {x y : SmoothChart g} (hx : openCharts g x)
    (a b : SmoothChart.Arrow g x y) : a = b := by
  have : IsOpenImmersion x.point := hx
  exact arrow_ext ((cancel_mono x.point).mp (a.over.trans b.over.symm))

/-- Passing to open charts preserves injectivity before taking any
limits. A test factoring through two such charts in a common affine chart
still factors through the intersection marked by both sets of generators. -/
public theorem openCharts_injective :
    letI := charts g
    ∀ [EssentiallySmall.{u} (SmoothChart g)] (M : SmoothChart g ⥤ ModuleCat.{u} A),
      Injective M → Injective ((openCharts g).ι ⋙ M) := by
  let := charts g
  intro _ M hM
  apply slice_injective
  · intro x y z w hx hy hz a b i j _
    have : IsOpenImmersion x.point := hx
    have : IsOpenImmersion y.point := hy
    have : IsOpenImmersion z.point := hz
    obtain ⟨t, ht, ⟨c⟩, ⟨d⟩, ⟨e⟩⟩ := ChartFibre.joint_chart a b i j
    exact ⟨t, ht, c, d, e, open_unique hx _ _, open_unique hy _ _, open_unique hz _ _⟩
  · intro x y w hx hy a b i _
    exact ⟨y, hy, 𝟙 _, i, open_unique hx _ _, Category.id_comp _⟩


-- Generalize the fixed-base enlargement of RestrictionDerivedGenerators
-- to a monomorphism through which the tests of this slice factor.
section
variable {P X Z : SmoothChart g}

private theorem member_over_open (p : X.test ⟶ P.test) (l : X.chart.U ≤ p ⁻¹ᵁ P.chart.U)
    (k : SmoothChart.Arrow g P Z) (f : SmoothChart.Arrow g X Z) (h : f.map ≫ p = k.map)
    (y : Γ(P.test, P.chart.U)) (hy : y ∈ P.chart.V) :
    f.map.appLE X.chart.U Z.chart.U f.lands (p.appLE _ _ l y) ∈ Z.chart.V := by
  obtain ⟨t, _, _, hm⟩ := k
  change f.map ≫ p = t at h
  subst t
  erw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact hm y hy

/-- Universal extension of X by the pulled-back generators of P.
The test scheme of X is unchanged up to isomorphism. -/
public theorem adjoin (P X : SmoothChart g) (p : X.test ⟶ P.test)
    (h : p ≫ P.point = X.point) :
    ∃ (J : SmoothChart g) (a : X ⟶ J) (b : P ⟶ J),
      IsIso (SmoothChart.Arrow.map a) ∧
      SmoothChart.Arrow.map b = SmoothChart.Arrow.map a ≫ p ∧
      ∀ (W : SmoothChart g) (f : X ⟶ W) (k : P ⟶ W),
        SmoothChart.Arrow.map f ≫ p = SmoothChart.Arrow.map k → ∃ u : J ⟶ W, a ≫ u = f := by
  classical
  have l : X.chart.U ≤ p ⁻¹ᵁ P.chart.U := by rw [P.whole]; exact le_top
  let R := p.appLE P.chart.U X.chart.U l
  let S := X.chart.V ∪ P.chart.V.image (fun z => R z)
  have hg : Function.Surjective
      (MvPolynomial.eval₂Hom (openScalars (X.point ≫ g) X.chart.U)
        (Subtype.val : S → Γ(X.test, X.chart.U))) := by
    let i : X.chart.V → S := fun x => ⟨x.val, Finset.mem_union_left _ x.property⟩
    intro z
    obtain ⟨f, hf⟩ := X.chart.generates z
    refine ⟨MvPolynomial.rename i f, ?_⟩
    rw [MvPolynomial.eval₂Hom_rename]
    exact hf
  let J : SmoothChart g :=
    ⟨X.test, X.point, X.smooth, ⟨X.chart.U, X.chart.affine, S, hg⟩, X.whole⟩
  let a : SmoothChart.Arrow g X J :=
    { map := 𝟙 _
      over := Category.id_comp _
      lands := le_rfl
      members := fun x hx => Finset.mem_union_left _
        ((show SmoothChart.Arrow g X X from 𝟙 X).members x hx) }
  let b : SmoothChart.Arrow g P J :=
    { map := p
      over := h
      lands := l
      members := fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx) }
  refine ⟨J, a, b, inferInstanceAs (IsIso (𝟙 X.test)), (Category.id_comp p).symm, ?_⟩
  intro W f k e
  let f' : SmoothChart.Arrow g X W := f
  let k' : SmoothChart.Arrow g P W := k
  have hm (z) (hz : z ∈ S) : f'.map.appLE X.chart.U W.chart.U f'.lands z ∈ W.chart.V := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact f'.members z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    change f'.map.appLE _ _ _ (p.appLE _ _ l y) ∈ _
    exact member_over_open p l k' f' e y hy
  let c : SmoothChart.Arrow g J W := ⟨f'.map, f'.over, f'.lands, hm⟩
  exact ⟨c, arrow_ext (Category.comp_id f'.map)⟩

end

section
variable {B : Type*} [Category* B] {p : B}

/-- The extension under p is functorial since the structure maps are epi. -/
private theorem slice_contraction (R : ObjectProperty B) (hp : R p)
    (hu : ∀ {X : B} (f g : p ⟶ X), f = g)
    (J : B → B) (a : ∀ X, X ⟶ J X) (b : ∀ X, p ⟶ J X)
    (ha : ∀ X, Epi (a X)) (hs : ∀ X, R X → R (J X))
    (hj : ∀ X W (f : X ⟶ W) (_ : p ⟶ W), ∃ h : J X ⟶ W, a X ≫ h = f)
    [HasLimitsOfShape B (ModuleCat.{u} A)] [HasLimitsOfShape R.FullSubcategory (ModuleCat.{u} A)]
    (K : CochainComplex (B ⥤ ModuleCat.{u} A) ℕ) (hK : ∀ n, Injective (K.X n))
    (h : ∀ X, QuasiIso (K.asFunctor.map (a X))) : QuasiIso (pre R.ι K) := by
  let k {X Y : B} (f : X ⟶ Y) := (hj X (J Y) (f ≫ a Y) (b Y)).choose
  have hk {X Y : B} (f : X ⟶ Y) : a X ≫ k f = f ≫ a Y :=
    (hj X (J Y) (f ≫ a Y) (b Y)).choose_spec
  let F : B ⥤ B :=
    { obj := J
      map := k
      map_id := fun X => by rw [← cancel_epi (a X), hk, Category.id_comp, Category.comp_id]
      map_comp := fun {X Y Z} f g => by
        rw [← cancel_epi (a X), hk, ← Category.assoc, hk, Category.assoc, Category.assoc, hk] }
  let α : 𝟭 B ⟶ F := ⟨a, fun {_ _} f => (hk f).symm⟩
  let β : (Functor.const B).obj p ⟶ F := ⟨b, fun {_ _} _ => hu _ _⟩
  have hi (X : B) (m : p ⟶ X) : IsIso (a X) := by
    obtain ⟨r, hr⟩ := hj X X (𝟙 X) m
    exact ⟨r, hr, (cancel_epi (a X)).mp (by
      rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])⟩
  refine pre_quasi_of_enlargement R ⟨p, hp⟩ F α β hs ?_
    (fun X => hi _ (b X)) (hi p (𝟙 p)) K hK h
  exact fun X => (cancel_epi (a X)).mp (hk (a X))

end


private theorem open_point [Smooth g] (N : Normalization G) (i : Y.affineOpensᵒᵖ) :
    ∃ p : (inside g i).FullSubcategory, openCharts g p.obj ∧
      ∀ x : (inside g i).FullSubcategory, Set.range x.obj.point ⊆ Set.range p.obj.point := by
  let U := i.unop.val
  have : IsAffine U.toScheme := i.unop.property
  obtain ⟨C, hC⟩ := diagonalChart_exists (f := U.ι ≫ g) N ⊤ (isAffineOpen_top _)
  let p : SmoothChart g := ⟨U, U.ι, inferInstance, C, hC⟩
  have he : Set.range p.point = (U : Set Y) := congrArg (fun W : Y.Opens => (W : Set Y))
    U.opensRange_ι
  refine ⟨⟨p, he.le⟩, inferInstanceAs (IsOpenImmersion U.ι), fun x => ?_⟩
  exact Set.Subset.trans x.property he.ge

private theorem enlarged_slice (i : Y.affineOpensᵒᵖ) (p : (inside g i).FullSubcategory)
    (hp : openCharts g p.obj) (x : (inside g i).FullSubcategory)
    (hx : Set.range x.obj.point ⊆ Set.range p.obj.point) :
    ∃ (t : (inside g i).FullSubcategory) (a : x ⟶ t) (_ : p ⟶ t),
      IsIso (SmoothChart.Arrow.map a.hom) ∧ Epi a ∧
      (openCharts g x.obj → openCharts g t.obj) ∧
      ∀ (w : (inside g i).FullSubcategory) (f : x ⟶ w) (_ : p ⟶ w),
        ∃ b : t ⟶ w, a ≫ b = f := by
  have : IsOpenImmersion p.obj.point := hp
  let u := IsOpenImmersion.lift p.obj.point x.obj.point hx
  have hu : u ≫ p.obj.point = x.obj.point := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨t, a, d, ha, _, ht⟩ := adjoin p.obj x.obj u hu
  refine ⟨⟨t, inside_map i a x.property⟩, ⟨a⟩, ⟨d⟩, ha, ?_, ?_, ?_⟩
  · constructor
    intro w f k h
    have e := congrArg (fun z : x ⟶ w => SmoothChart.Arrow.map z.hom) h
    exact ObjectProperty.hom_ext _ (arrow_ext ((cancel_mono (SmoothChart.Arrow.map a)).mp e))
  · intro h
    have : IsOpenImmersion x.obj.point := h
    change IsOpenImmersion t.point
    rw [← SmoothChart.Arrow.over a]
    infer_instance
  · intro w f k
    have hfk : SmoothChart.Arrow.map f.hom ≫ u = SmoothChart.Arrow.map k.hom := by
      rw [← cancel_mono p.obj.point, Category.assoc, hu, SmoothChart.Arrow.over,
        SmoothChart.Arrow.over]
    obtain ⟨b, hb⟩ := ht w.obj f.hom k.hom hfk
    exact ⟨⟨b⟩, ObjectProperty.hom_ext _ hb⟩

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Over each affine open of any smooth
target, restriction to open charts is a quasi-isomorphism. The input is
the single diagram on the original target, with no change of resolution. -/
public theorem local_restriction [Smooth g] (N : Normalization G)
    [EssentiallySmall.{u} (SmoothChart g)]
    [EssentiallySmall.{u} (openCharts g).FullSubcategory]
    (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n))
    (h : ∀ {X Z : SmoothChart g} (a : X ⟶ Z), IsIso (SmoothChart.Arrow.map a) →
      QuasiIso (K.asFunctor.map a)) (i : Y.affineOpensᵒᵖ) :
    let U := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (inside g i).ι
    QuasiIso (pre (sliceInclusion (inside g) (openCharts g).ι i)
      ((U.mapHomologicalComplex _).obj K)) := by
  intro U
  have : EssentiallySmall.{u} (inside g i).FullSubcategory :=
    essentiallySmall_of_fully_faithful (inside g i).ι
  apply pre_swap
  obtain ⟨p, hp, hpx⟩ := open_point (g := g) N i
  choose J a b hi he hs hj using fun x => enlarged_slice i p hp x (hpx x)
  refine slice_contraction (p := p) _ hp ?_ J a b he hs hj _ ?_ (fun x => h (a x).hom (hi x))
  · intro x f k
    exact ObjectProperty.hom_ext _ (open_unique hp f.hom k.hom)
  · intro n
    exact cosieve_injective (inside g i) (fun {_ _} a => inside_map i a) (K.X n)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
