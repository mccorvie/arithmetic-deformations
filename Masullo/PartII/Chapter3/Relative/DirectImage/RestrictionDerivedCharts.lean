module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctor
public import Mathlib.CategoryTheory.Limits.Final
import Masullo.PartII.Chapter3.Relative.DirectImage.Small

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2, p. 23. The diagram of whole finite smooth charts. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

namespace ChartDiagram
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

local notation "Orders" => SimplexCategory × (ℕ+ × ℕ+)ᵒᵈ
section
variable {C D : SmoothChart g}

/-- The map of test schemes determines the arrow of charts. -/
public theorem arrow_ext {h k : SmoothChart.Arrow g C D} (e : h.map = k.map) : h = k := by
  cases h
  cases k
  cases e
  rfl

/-- The category of smooth affine charts with their generating sets,
in the direction of the ring maps. -/
@[expose, instance_reducible] public def charts (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    Category.{u} (SmoothChart g) where
  Hom C D := SmoothChart.Arrow g C D
  id C :=
    { map := 𝟙 _
      over := Category.id_comp _
      lands := le_rfl
      members x hx := by
        have e : (𝟙 C.test : C.test ⟶ C.test).appLE C.chart.U C.chart.U le_rfl = 𝟙 _ := by
          simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
          exact C.test.presheaf.map_id _
        rw [e]
        exact hx }
  comp {C D E} h k :=
    { map := k.map ≫ h.map
      over := by rw [Category.assoc, h.over, k.over]
      lands := k.lands.trans (k.map.preimage_mono h.lands)
      members x hx := by
        rw [← Scheme.Hom.appLE_comp_appLE k.map h.map _ D.chart.U _ h.lands k.lands]
        exact k.members _ (h.members _ hx) }
  id_comp _ := arrow_ext (Category.comp_id _)
  comp_id _ := arrow_ext (Category.id_comp _)
  assoc _ _ _ := arrow_ext (Category.assoc _ _ _).symm

end

section
variable (T : SmoothSite g N)

/-- The forgetful functor remembers the chart, the simplex and both precisions. -/
@[expose] public def indices :
    letI := T.category
    letI := charts g
    (SmoothOpen g N)ᵒᵖ ⥤ SmoothChart g × Orders := by
  let := T.category
  let := charts g
  refine { obj := fun s => (s.unop.chart, s.unop.a, s.unop.m, s.unop.r)
           map := fun f => (T.charts f.unop, T.simplex f.unop, homOfLE (T.precision f.unop))
           map_id := ?_
           map_comp := ?_ }
  · intro s
    exact CategoryTheory.Prod.hom_ext (arrow_ext (T.identity s.unop).1)
      (CategoryTheory.Prod.hom_ext (T.identity s.unop).2 (Subsingleton.elim _ _))
  · intro s t v f k
    exact CategoryTheory.Prod.hom_ext (arrow_ext (T.compose k.unop f.unop).1)
      (CategoryTheory.Prod.hom_ext (T.compose k.unop f.unop).2 (Subsingleton.elim _ _))

/-- Arrows out of a whole affine scheme in the diagram are specified by
the index maps alone. -/
public theorem whole_lift :
    letI := T.category
    letI := charts g
    ∀ (s t : (SmoothOpen g N)ᵒᵖ), s.unop.W = ⊤ →
      ∀ (f : (indices T).obj s ⟶ (indices T).obj t), ∃! h : s ⟶ t, (indices T).map h = f := by
  let := T.category
  let := charts g
  intro s t hs f
  have hm : t.unop.m ≤ s.unop.m := (leOfHom f.2.2).1
  have hr : t.unop.r ≤ s.unop.r := (leOfHom f.2.2).2
  have ha := T.arrows (s := t.unop) (t := s.unop) f.1 f.2.1 hm hr
    (by rw [hs]; exact le_top)
  obtain ⟨h, h₁, h₂⟩ := ha.exists
  refine ⟨h.op, CategoryTheory.Prod.hom_ext h₁
    (CategoryTheory.Prod.hom_ext h₂ (Subsingleton.elim _ _)), ?_⟩
  intro k hk
  exact Quiver.Hom.unop_inj (ha.unique ⟨congrArg (fun a => a.1) hk,
    congrArg (fun a => a.2.1) hk⟩ ⟨h₁, h₂⟩)

/-- The finite chart at the full open, with the prescribed substitutions. -/
@[expose] public def whole :
    letI := T.category
    letI := charts g
    SmoothChart g × Orders ⥤ (SmoothOpen g N)ᵒᵖ := by
  let := T.category
  let := charts g
  let b (x : SmoothChart g × Orders) : (SmoothOpen g N)ᵒᵖ :=
    op ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, ⊤⟩
  refine { obj := b
           map := fun {x y} f => (whole_lift T (b x) (b y) rfl f).exists.choose
           map_id := ?_
           map_comp := ?_ }
  · intro x
    exact (whole_lift T (b x) (b x) rfl (𝟙 x)).unique
      (whole_lift T (b x) (b x) rfl (𝟙 x)).exists.choose_spec ((indices T).map_id _)
  · intro x y z a b'
    refine (whole_lift T (b x) (b z) rfl (a ≫ b')).unique
      (whole_lift T (b x) (b z) rfl (a ≫ b')).exists.choose_spec ?_
    rw [(indices T).map_comp, (whole_lift T (b x) (b y) rfl a).exists.choose_spec,
      (whole_lift T (b y) (b z) rfl b').exists.choose_spec]
    rfl

/-- Projection after inclusion is the identity on index maps. -/
public theorem whole_map :
    letI := T.category
    letI := charts g
    ∀ {x y : SmoothChart g × Orders} (a : x ⟶ y), (indices T).map ((whole T).map a) = a := by
  let := T.category
  let := charts g
  intro x y a
  exact (whole_lift T ((whole T).obj x) ((whole T).obj y) rfl a).exists.choose_spec


/-- Inclusion of the whole charts is left adjoint to forgetting the open. -/
public theorem whole_adjunction :
    letI := T.category
    letI := charts g
    Nonempty (whole T ⊣ indices T) := by
  let := T.category
  let := charts g
  let e (x : SmoothChart g × Orders) (s : (SmoothOpen g N)ᵒᵖ) :
      ((whole T).obj x ⟶ s) ≃ (x ⟶ (indices T).obj s) :=
    Equiv.ofBijective (fun f => (indices T).map f)
      ⟨fun {a b} h => (whole_lift T ((whole T).obj x) s rfl ((indices T).map b)).unique h rfl,
        fun k => (whole_lift T ((whole T).obj x) s rfl k).exists⟩
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := fun _ _ => (indices T).map_comp _ _ }⟩
  intro x y s f k
  apply (e x s).injective
  rw [Equiv.apply_symm_apply]
  change f ≫ k = (indices T).map ((whole T).map f ≫ (e y s).symm k)
  erw [(indices T).map_comp, whole_map]
  exact congrArg (f ≫ ·) ((e y s).apply_symm_apply k).symm

/-- The index category of smooth charts with simplex and precision orders
is essentially small. -/
public theorem small_indices (T : SmoothSite g N) :
    letI := charts g
    EssentiallySmall.{u} (SmoothChart g × Orders) := by
  let := T.category
  let := charts g
  have := small T
  have : (whole T).Faithful := by
    constructor
    intro x y a b h
    exact (whole_map T a).symm.trans ((congrArg (indices T).map h).trans (whole_map T b))
  have : (whole T).Full := by
    constructor
    intro x y h
    refine ⟨(indices T).map h, ?_⟩
    exact (whole_lift T ((whole T).obj x) ((whole T).obj y) rfl ((indices T).map h)).unique
      (whole_map T (x := x) (y := y) ((indices T).map h)) rfl
  exact essentiallySmall_of_fully_faithful (whole T)

end
end ChartDiagram
end Masullo.ADIV.RelativeDiagonal.SmoothTests
