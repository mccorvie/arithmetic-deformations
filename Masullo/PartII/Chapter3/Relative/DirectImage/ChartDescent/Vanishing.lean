module

public import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Local
import Masullo.PartII.Chapter3.Relative.DirectImage.ChartDescent.Glue
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. It suffices to check acyclicity of
the locally zero subcomplex separately on each affine test. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped AlgebraicGeometry
universe u

private theorem kill_subcomplex {B : Type*} [Category* B] [Abelian B]
    {K L : CochainComplex B ℕ} (a : L ⟶ K) [∀ n, Mono (a.f n)]
    [∀ n, Injective (K.X n)] (hL : L.Acyclic) :
    ∃ p : K ⟶ K, Nonempty (Homotopy p (𝟙 K)) ∧ a ≫ p = 0 := by
  let e := ComplexShape.embeddingUpNat
  have he : (L.extend e).Acyclic := by
    intro j
    by_cases hj : ∃ i, e.f i = j
    · obtain ⟨i, hi⟩ := hj
      exact (L.extend_exactAt_iff e hi).mpr (hL i)
    · exact L.extend_exactAt e j (not_exists.mp hj)
  let h : Homotopy a 0 := Homotopy.ofExtend (e := e)
    ((CochainComplex.IsKInjective.homotopyZero (extendMap a e) he).trans
      (Homotopy.ofEq ((e.extendFunctor B).map_zero _ _).symm))
  classical
  let b (i j : ℕ) := if (ComplexShape.up ℕ).Rel j i then
    Injective.factorThru (h.hom i j) (a.f i) else 0
  have hb (i j : ℕ) : a.f i ≫ b i j = h.hom i j := by
    dsimp only [b]
    split
    · exact Injective.comp_factorThru _ _
    · next hij => rw [comp_zero, h.zero i j hij]
  have hz (i j : ℕ) (hij : ¬ (ComplexShape.up ℕ).Rel j i) : b i j = 0 := ite_eq_right hij
  refine ⟨𝟙 K - Homotopy.nullHomotopicMap b, ⟨Homotopy.symm ?_⟩, ?_⟩
  · refine Homotopy.equivSubZero.symm ?_
    rw [sub_sub_cancel]
    exact Homotopy.nullHomotopy b hz
  · rw [Preadditive.comp_sub, Category.comp_id, Homotopy.comp_nullHomotopicMap,
      funext (fun i => funext (hb i)), ← h.sub_eq_nullHomotopicMap, sub_zero, sub_self]

private theorem acyclic_of_evaluation {C D : Type*} [Category* C] [Category* D] [Abelian D]
    (K : CochainComplex (C ⥤ D) ℕ) (h : ∀ x, (K.asFunctor.obj x).Acyclic) : K.Acyclic := by
  intro n
  rw [exactAt_iff_isZero_homology, Functor.isZero_iff]
  intro x
  exact ((K.sc n).mapHomologyIso ((evaluation C D).obj x)).isZero_iff.mp
    ((h x n).isZero_homology)

attribute [local instance] charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Locally zero cochains. On sufficiently small Zariski neighborhoods
of every point, the restriction to each test vanishes after allowing
further generators on that test. Including the empty subset ensures
that on an empty test vanishing still has to hold after a generator change. -/
@[expose] public def locallyZero (M : SmoothChart g ⥤ ModuleCat.{u} A) (x : SmoothChart g) :
    Submodule A (M.obj x) where
  carrier := {z | ∀ t : Set x.test, t.Subsingleton → ∃ U : x.test.Opens, t ⊆ (U : Set x.test) ∧
    ∀ (y : SmoothChart g) (a : x ⟶ y), Set.range (SmoothChart.Arrow.map a) ⊆ (U : Set x.test) →
      ∃ (w : SmoothChart g) (b : y ⟶ w), IsIso (SmoothChart.Arrow.map b) ∧
        M.map (a ≫ b) z = 0}
  zero_mem' := fun _ _ => ⟨⊤, fun _ _ => trivial, fun y a _ => ⟨y, 𝟙 y, inferInstanceAs (IsIso (𝟙 y.test)),
    map_zero (M.map (a ≫ 𝟙 y)).hom⟩⟩
  add_mem' := by
    intro z w hz hw t ht
    obtain ⟨U, hu, hU⟩ := hz t ht
    obtain ⟨V, hv, hV⟩ := hw t ht
    refine ⟨U ⊓ V, fun _ h => ⟨hu h, hv h⟩, fun y a h => ?_⟩
    obtain ⟨v, b, hb, eb⟩ := hU y a (fun _ h' => (h h').1)
    obtain ⟨p, c, hc, ec⟩ := hV v (a ≫ b) (by
      rintro _ ⟨s, rfl⟩
      exact (h ⟨SmoothChart.Arrow.map b s, rfl⟩).2)
    refine ⟨p, b ≫ c, inferInstanceAs (IsIso (SmoothChart.Arrow.map c ≫
      SmoothChart.Arrow.map b)), ?_⟩
    rw [map_add, ← Category.assoc, ec, add_zero, M.map_comp, ModuleCat.comp_apply, eb, map_zero]
  smul_mem' := by
    intro r z hz t ht
    obtain ⟨U, hu, hU⟩ := hz t ht
    refine ⟨U, hu, fun y a h => ?_⟩
    obtain ⟨v, b, hb, eb⟩ := hU y a h
    exact ⟨v, b, hb, by rw [map_smul, eb, smul_zero]⟩

/-- Restricting along a test arrow preserves local vanishing. -/
public theorem locallyZero_map (M : SmoothChart g ⥤ ModuleCat.{u} A) {x y : SmoothChart g}
    (a : x ⟶ y) (z : M.obj x) (hz : z ∈ locallyZero M x) :
    M.map a z ∈ locallyZero M y := by
  intro t ht
  have him : (SmoothChart.Arrow.map a '' t).Subsingleton := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [ht hp hq]
  obtain ⟨U, hu, hU⟩ := hz _ him
  refine ⟨(SmoothChart.Arrow.map a) ⁻¹ᵁ U, fun p hp => hu ⟨p, hp, rfl⟩, ?_⟩
  intro w b hb
  obtain ⟨v, c, hc, h⟩ := hU w (a ≫ b) (by rintro _ ⟨v, rfl⟩; exact hb ⟨v, rfl⟩)
  rw [Category.assoc, M.map_comp] at h
  exact ⟨v, c, hc, h⟩

/-- A morphism of diagrams preserves local vanishing. -/
public theorem locallyZero_app {M L : SmoothChart g ⥤ ModuleCat.{u} A}
    (a : M ⟶ L) (x : SmoothChart g) (z : M.obj x) (hz : z ∈ locallyZero M x) :
    a.app x z ∈ locallyZero L x := by
  intro t ht
  obtain ⟨U, hu, hU⟩ := hz t ht
  refine ⟨U, hu, fun y f hf => ?_⟩
  obtain ⟨v, b, hb, eb⟩ := hU y f hf
  refine ⟨v, b, hb, ?_⟩
  change (a.app x ≫ L.map (f ≫ b)) z = 0
  rw [← a.naturality, ModuleCat.comp_apply, eb, map_zero]

/-- The subdiagram of locally zero sections. -/
@[expose] public def zeroDiagram (M : SmoothChart g ⥤ ModuleCat.{u} A) :
    SmoothChart g ⥤ ModuleCat.{u} A where
  obj x := ModuleCat.of A (locallyZero M x)
  map a := ModuleCat.ofHom ((M.map a).hom.restrict (locallyZero_map M a))
  map_id x := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => Subtype.ext (ConcreteCategory.congr_hom (M.map_id x) z.val)
  map_comp a b := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => Subtype.ext (ConcreteCategory.congr_hom (M.map_comp a b) z.val)

private def zeroInclusion (M : SmoothChart g ⥤ ModuleCat.{u} A) : zeroDiagram M ⟶ M where
  app x := ModuleCat.ofHom (locallyZero M x).subtype
  naturality _ _ _ := rfl

private theorem zeroInclusion_mono (M : SmoothChart g ⥤ ModuleCat.{u} A) :
    Mono (zeroInclusion M) := by
  have h (x : SmoothChart g) : Mono ((zeroInclusion M).app x) :=
    (ModuleCat.mono_iff_injective _).mpr (locallyZero M x).injective_subtype
  exact NatTrans.mono_of_mono_app _

/-- A natural transformation sends locally zero sections to locally zero sections. -/
@[expose] public def zeroAction {M L : SmoothChart g ⥤ ModuleCat.{u} A} (a : M ⟶ L) :
    zeroDiagram M ⟶ zeroDiagram L where
  app x := ModuleCat.ofHom ((a.app x).hom.restrict (locallyZero_app a x))
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun z => Subtype.ext (ConcreteCategory.congr_hom (a.naturality f) z.val)

private theorem zeroAction_inclusion {M L : SmoothChart g ⥤ ModuleCat.{u} A} (a : M ⟶ L) :
    zeroAction a ≫ zeroInclusion L = zeroInclusion M ≫ a := rfl

/-- The subcomplex of locally zero cochains with the original differentials. -/
@[expose] public def locallyZeroComplex (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ) :
    CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ where
  X n := zeroDiagram (K.X n)
  d i j := zeroAction (K.d i j)
  shape i j hij := by
    have := zeroInclusion_mono (K.X j)
    apply (cancel_mono (zeroInclusion (K.X j))).mp
    rw [zeroAction_inclusion, K.shape i j hij, comp_zero, zero_comp]
  d_comp_d' i j k _ _ := by
    have := zeroInclusion_mono (K.X k)
    apply (cancel_mono (zeroInclusion (K.X k))).mp
    rw [Category.assoc, zeroAction_inclusion, ← Category.assoc, zeroAction_inclusion,
      Category.assoc, K.d_comp_d, comp_zero, zero_comp]

private theorem kill_locallyZero (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n))
    (h : ∀ x, ((locallyZeroComplex K).asFunctor.obj x).Acyclic) :
    ∃ p : K ⟶ K, Nonempty (Homotopy p (𝟙 K)) ∧ ∀ n x (z : (K.X n).obj x),
      z ∈ locallyZero (K.X n) x → (p.f n).app x z = 0 := by
  let a : locallyZeroComplex K ⟶ K :=
    { f n := zeroInclusion _
      comm' _ _ _ := rfl }
  have hm (n : ℕ) : Mono (a.f n) := zeroInclusion_mono (K.X n)
  obtain ⟨p, hp, ha⟩ := kill_subcomplex a (acyclic_of_evaluation _ h)
  refine ⟨p, hp, fun n x z hz => ?_⟩
  have e := NatTrans.congr_app (congrArg (fun f => f.f n) ha) x
  exact ConcreteCategory.congr_hom e (show (zeroDiagram (K.X n)).obj x from ⟨z, hz⟩)

private theorem equal_on_cover (M : SmoothChart g ⥤ ModuleCat.{u} A) (p : M ⟶ M)
    (hp : ∀ x (z : M.obj x), z ∈ locallyZero M x → p.app x z = 0)
    (x : SmoothChart g) (W : Y.Opens) (hx : Set.range x.point ⊆ (W : Set Y))
    (Z : ModuleCat.{u} A) (l k : Z ⟶ M.obj x)
    (he : ∀ y (a : x ⟶ y) (i : Y.affineOpensᵒᵖ), i.unop.val ≤ W → inside g i y →
      l ≫ M.map a = k ≫ M.map a) :
    l ≫ p.app x = k ≫ p.app x := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change p.app x (l z) = p.app x (k z)
  rw [← sub_eq_zero, ← map_sub]
  apply hp
  intro t hs
  have h : ∃ U : Y.Opens, IsAffineOpen U ∧ t ⊆ (x.point ⁻¹ᵁ U : Set x.test) ∧ U ≤ W := by
    rcases hs.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
    · exact ⟨⊥, isAffineOpen_bot Y, Set.empty_subset _, bot_le⟩
    obtain ⟨_, ⟨U, hu, rfl⟩, ht, hU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (a := x.point p) (hx ⟨p, rfl⟩) W.isOpen
    exact ⟨U, hu, Set.singleton_subset_iff.mpr ht, hU⟩
  obtain ⟨U, hu, ht, hU⟩ := h
  refine ⟨x.point ⁻¹ᵁ U, ht, ?_⟩
  intro y a hy
  have hiy : inside g (op ⟨U, hu⟩) y := by
    rintro _ ⟨w, rfl⟩
    have hw : ((SmoothChart.Arrow.map a) ≫ x.point) w ∈ U := hy ⟨w, rfl⟩
    rwa [SmoothChart.Arrow.over a] at hw
  refine ⟨y, 𝟙 y, inferInstanceAs (IsIso (𝟙 y.test)), ?_⟩
  rw [Category.comp_id, map_sub, sub_eq_zero]
  exact ConcreteCategory.congr_hom (he y a _ hU hiy) z

/-- Local-to-global for smooth tests. The acyclicity check takes place on
the individual affine sources. The chosen affine neighborhoods lie in the
target, which may have non-affine intersections of affine opens. -/
public theorem cover_quasi_of_locallyZero [EssentiallySmall.{u} (SmoothChart g)]
    [HasLimitsOfShape (SmoothChart g) (ModuleCat.{u} A)]
    (K : CochainComplex (SmoothChart g ⥤ ModuleCat.{u} A) ℕ)
    (hK : ∀ n, Injective (K.X n))
    (h : ∀ x, ((locallyZeroComplex K).asFunctor.obj x).Acyclic) :
    QuasiIso (coverMap (inside g) inside_le K) := by
  obtain ⟨p, ⟨hp⟩, hz⟩ := kill_locallyZero K hK h
  refine cover_quasi_of_homotopy (inside g) inside_le (fun i {_ _} a => inside_map i a)
    K hK p hp ?_ ?_
  · intro n x Z l k he
    exact equal_on_cover _ _ (hz n) x ⊤ (fun _ _ => trivial) Z l k (fun y a i _ => he y a i)
  · intro n x i j hi hj Z l k he
    apply equal_on_cover _ _ (hz n) x (i.unop.val ⊓ j.unop.val)
      (fun _ h' => ⟨hi h', hj h'⟩) Z l k
    intro y a t ht
    exact he y a t (homOfLE (show t.unop ≤ i.unop from ht.trans inf_le_left)).op
      (homOfLE (show t.unop ≤ j.unop from ht.trans inf_le_right)).op

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
