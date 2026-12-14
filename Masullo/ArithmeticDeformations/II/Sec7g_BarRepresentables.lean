module

public import Masullo.ArithmeticDeformations.II.Sec7g_AffineBar
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.RestrictedYoneda
import Masullo.ArithmeticDeformations.II.Sec7g_BarRepresentables_Imports

/-!
# Resolving a restricted representable by chains of charts

ADII v1, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–956).
For the functorial pullbacks in the last paragraph of the proof, we construct
the presheaf side of the bar comparison. A simplex at a test chart `T` consists of
a chain over `Y` and a map from `T` to its first vertex. The augmentation composes
these data. Changing `Y` only postcomposes the structure map of the last vertex.

Prepending `T` contracts the augmentation at each test chart separately. This
uses neither a topology on the charts nor any hypotheses on their realization.
After applying any functor from types to an abelian category, `quasiIso_ε`
gives exactness of the resulting augmented chains. For free abelian groups
`freeAbelianResolution` packages them as a projective resolution.
-/

public section
noncomputable section

namespace Masullo.ADII.Descent.AffineBar.Representables

open CategoryTheory Limits Opposite
open scoped Simplicial

variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  (U : C ⥤ D) {Y Z W : D} {a b c : SimplexCategory} {T : C}

/-- A simplex of the bar presheaf evaluated at `T`. -/
structure Cell (Y : D) (a : SimplexCategory) (T : C) : Type where
  index : Index U Y a
  edge : T ⟶ index.chain.obj 0

namespace Cell

variable {U}

/-- Change simplex by following the edge to the new first vertex. -/
@[expose] def restrict (x : Cell U Y b T) (θ : a ⟶ b) : Cell U Y a T :=
  ⟨x.index.restrict θ, x.edge ≫ x.index.first θ⟩

/-- Change the base of a simplex. -/
@[expose] def post (x : Cell U Y a T) (f : Y ⟶ Z) : Cell U Z a T :=
  ⟨x.index.post f, x.edge⟩

/-- The composite map from the realized test chart to the base. -/
@[expose] def toBase (x : Cell U Y a T) : U.obj T ⟶ Y :=
  U.map x.edge ≫ x.index.base

section

private theorem eq_of_index {x y : Cell U Y a T} (h : x.index = y.index)
    (he : x.edge ≫ eqToHom (congrArg (fun s ↦ s.chain.obj 0) h) = y.edge) :
    x = y := by
  obtain ⟨s, g⟩ := x
  obtain ⟨r, k⟩ := y
  change s = r at h
  subst r
  exact congrArg (Cell.mk s) ((Category.comp_id g).symm.trans he)

end

theorem restrict_id (x : Cell U Y a T) : x.restrict (𝟙 a) = x := by
  refine eq_of_index x.index.restrict_id ?_
  dsimp only [restrict]
  erw [eqToHom_refl, Category.comp_id, Index.first_id, Category.comp_id]

theorem restrict_comp (x : Cell U Y c T) (θ : a ⟶ b) (φ : b ⟶ c) :
    x.restrict (θ ≫ φ) = (x.restrict φ).restrict θ := by
  refine eq_of_index (x.index.restrict_comp θ φ) ?_
  dsimp only [restrict]
  erw [eqToHom_refl, Category.comp_id, Index.first_comp, Category.assoc]
  rfl

theorem restrict_post (x : Cell U Y b T) (θ : a ⟶ b) (f : Y ⟶ Z) :
    (x.post f).restrict θ = (x.restrict θ).post f := by
  refine eq_of_index (x.index.restrict_post θ f) ?_
  erw [eqToHom_refl, Category.comp_id]
  rfl

theorem post_id (x : Cell U Y a T) : x.post (𝟙 Y) = x := by
  refine eq_of_index x.index.post_id ?_
  erw [eqToHom_refl, Category.comp_id]
  rfl

theorem post_comp (x : Cell U Y a T) (f : Y ⟶ Z) (g : Z ⟶ W) :
    x.post (f ≫ g) = (x.post f).post g := by
  refine eq_of_index (x.index.post_comp f g) ?_
  erw [eqToHom_refl, Category.comp_id]
  rfl

theorem toBase_restrict (x : Cell U Y b T) (θ : a ⟶ b) :
    (x.restrict θ).toBase = x.toBase := by
  simp only [toBase, restrict, U.map_comp, Category.assoc, Index.first_base]

theorem toBase_post (x : Cell U Y a T) (f : Y ⟶ Z) :
    (x.post f).toBase = x.toBase ≫ f := by
  simp only [toBase, post, Index.base_post, Category.assoc]
  rfl

end Cell

/-- The presheaf of chains in a single simplicial degree. -/
@[expose] def level (Y : D) (a : SimplexCategory) : Cᵒᵖ ⥤ Type where
  obj V := Cell U Y a V.unop
  map g := ↾fun x ↦ ⟨x.index, g.unop ≫ x.edge⟩
  map_id V := by
    ext x
    change Cell.mk x.index (𝟙 _ ≫ x.edge) = x
    rw [Category.id_comp]
  map_comp g h := by
    ext x
    change Cell.mk x.index ((h.unop ≫ g.unop) ≫ x.edge) = _
    rw [Category.assoc]
    rfl

/-- Inclusion of the representable at the first vertex of one chain. -/
@[expose] def ι {U : C ⥤ D} (s : Index U Y a) :
    yoneda.obj (s.chain.obj 0) ⟶ level U Y a where
  app _ := ↾fun g ↦ ⟨s, g⟩
  naturality _ _ _ := rfl

/-- The inclusions give the coproduct of all the first-vertex representables. -/
def isColimit (Y : D) (a : SimplexCategory) :
    IsColimit (Cofan.mk (level U Y a) (fun s : Index U Y a ↦ ι s)) := by
  refine Cofan.IsColimit.mk _ (fun d ↦ ?_) (fun d s ↦ ?_) (fun d m hm ↦ ?_)
  · exact
      { app := fun V ↦ ↾fun x ↦ (d.inj x.index).app V x.edge
        naturality := fun V V' g ↦ by
          ext x
          exact (d.inj x.index).naturality_apply g x.edge }
  · rfl
  · refine NatTrans.ext (funext fun V ↦ ?_)
    ext x
    exact ConcreteCategory.congr_hom (congr_app (hm x.index) V) x.edge

/-- The simplicial presheaf of chart chains over a fixed base. -/
@[expose] def simplicial (Y : D) : SimplicialObject (Cᵒᵖ ⥤ Type) where
  obj a := level U Y a.unop
  map θ :=
    { app := fun _ ↦ ↾fun x ↦ x.restrict θ.unop
      naturality := fun V V' g ↦ by
        ext x
        change Cell.mk _ ((g.unop ≫ x.edge) ≫ x.index.first θ.unop) = _
        rw [Category.assoc]
        rfl }
  map_id a := by
    ext V x
    exact x.restrict_id
  map_comp θ φ := by
    ext V x
    exact x.restrict_comp φ.unop θ.unop

/-- The simplicial map for a morphism of bases. -/
@[expose] def map (f : Y ⟶ Z) : simplicial U Y ⟶ simplicial U Z where
  app a :=
    { app := fun _ ↦ ↾fun x ↦ x.post f
      naturality := fun _ _ _ ↦ rfl }
  naturality a b θ := by
    ext V x
    exact (x.restrict_post θ.unop f).symm

/-- The augmentation to the Yoneda presheaf of the base restricted along `U`. -/
@[expose] def augmentation (Y : D) :
    simplicial U Y ⟶ (SimplicialObject.const _).obj ((Presheaf.restrictedYoneda U).obj Y) where
  app a :=
    { app := fun _ ↦ ↾fun x ↦ x.toBase
      naturality := fun V V' g ↦ by
        ext x
        change U.map (g.unop ≫ x.edge) ≫ x.index.base = U.map g.unop ≫ U.map x.edge ≫ x.index.base
        rw [U.map_comp, Category.assoc] }
  naturality a b θ := by
    ext V x
    exact x.toBase_restrict θ.unop

/-- Paper: Theorem 7.3.1, p. 16. The chart-chain model for functorial
pullbacks is covariant in the base before applying coefficients. -/
@[expose] def augmented : D ⥤ SimplicialObject.Augmented (Cᵒᵖ ⥤ Type) where
  obj Y :=
    { left := simplicial U Y
      right := (Presheaf.restrictedYoneda U).obj Y
      hom := augmentation U Y }
  map f :=
    { left := map U f
      right := (Presheaf.restrictedYoneda U).map f
      w := by
        ext a V x
        exact x.toBase_post f }
  map_id Y := by
    apply SimplicialObject.Augmented.hom_ext
    · ext a V x
      exact x.post_id
    · exact (Presheaf.restrictedYoneda U).map_id Y
  map_comp f g := by
    apply SimplicialObject.Augmented.hom_ext
    · ext a V x
      exact x.post_comp f g
    · exact (Presheaf.restrictedYoneda U).map_comp f g

theorem map_id (Y : D) : map U (𝟙 Y) = 𝟙 (simplicial U Y) :=
  congrArg CommaMorphism.left ((augmented U).map_id Y)

theorem map_comp (f : Y ⟶ Z) (g : Z ⟶ W) :
    map U (f ≫ g) = map U f ≫ map U g :=
  congrArg CommaMorphism.left ((augmented U).map_comp f g)

@[reassoc] theorem map_augmentation (f : Y ⟶ Z) :
    map U f ≫ augmentation U Z = augmentation U Y ≫
      (SimplicialObject.const _).map ((Presheaf.restrictedYoneda U).map f) :=
  ((augmented U).map f).w

section Formulas

variable {U}

theorem ι_app (s : Index U Y a) (g : T ⟶ s.chain.obj 0) :
    (ι s).app (op T) g = Cell.mk s g := rfl

theorem level_map_apply {T' : C} (s : Index U Y a) (g : T ⟶ s.chain.obj 0) (h : T' ⟶ T) :
    (level U Y a).map h.op (Cell.mk s g) = Cell.mk s (h ≫ g) := rfl

/-- Restriction reindexes the summand and uses the edge to the new first chart. -/
@[reassoc] theorem ι_simplicial_map (s : Index U Y b) (θ : a ⟶ b) :
    ι s ≫ (simplicial U Y).map θ.op = yoneda.map (s.first θ) ≫ ι (s.restrict θ) := rfl

/-- A change of base leaves the representing chart of each summand unchanged. -/
@[reassoc] theorem ι_map (s : Index U Y a) (f : Y ⟶ Z) :
    ι s ≫ (map U f).app (op a) = ι (s.post f) := rfl

/-- The map out of a summand is represented by the structure map of its first chart. -/
@[reassoc] theorem ι_augmentation (s : Index U Y a) :
    ι s ≫ (augmentation U Y).app (op a) = yonedaEquiv.symm s.base := rfl

theorem simplicial_map_apply (s : Index U Y b) (g : T ⟶ s.chain.obj 0) (θ : a ⟶ b) :
    ((simplicial U Y).map θ.op).app (op T) (Cell.mk s g) =
      Cell.mk (s.restrict θ) (g ≫ s.first θ) := rfl

theorem map_apply (s : Index U Y a) (g : T ⟶ s.chain.obj 0) (f : Y ⟶ Z) :
    ((map U f).app (op a)).app (op T) (Cell.mk s g) = Cell.mk (s.post f) g := rfl

theorem augmentation_apply (s : Index U Y a) (g : T ⟶ s.chain.obj 0) :
    ((augmentation U Y).app (op a)).app (op T) (Cell.mk s g) = U.map g ≫ s.base := rfl

end Formulas

open SimplexCategory

namespace Cell

variable {U} {n m : ℕ}

/-- The section in degree zero uses the test chart itself. -/
@[expose] def vertex (f : U.obj T ⟶ Y) : Cell U Y ⦋0⦌ T :=
  ⟨⟨(Functor.const _).obj T, f⟩, 𝟙 T⟩

/-- Insert the test chart at the start of the string, keeping the final map. -/
@[expose] def prepend (x : Cell U Y ⦋n⦌ T) : Cell U Y ⦋n + 1⦌ T :=
  ⟨⟨ComposableArrows.precomp x.index.chain x.edge, x.index.t⟩, 𝟙 T⟩

theorem toBase_vertex (f : U.obj T ⟶ Y) : (vertex f).toBase = f := by
  change U.map (𝟙 T) ≫ U.map (𝟙 T) ≫ f = f
  rw [U.map_id, Category.id_comp, Category.id_comp]

theorem prepend_post (x : Cell U Y ⦋n⦌ T) (f : Y ⟶ Z) :
    (x.post f).prepend = x.prepend.post f := rfl

theorem prepend_restrict_zero (x : Cell U Y ⦋n⦌ T) :
    x.prepend.restrict (δ 0) = x := by
  have h : δ (0 : Fin (n + 2)) = mkHom (Fin.succOrderEmb _).toOrderHom := by
    ext k : 3
    exact Fin.succAbove_zero_apply k
  rw [h]
  change Cell.mk (Index.mk x.index.chain (U.map (x.index.chain.map (𝟙 _)) ≫ x.index.t))
    (𝟙 T ≫ x.edge) = x
  rw [x.index.chain.map_id, U.map_id, Category.id_comp, Category.id_comp]

section

/-- A simplex starts at the test chart with the identity as its incoming edge. -/
private def StartsAtId (x : Cell U Y a T) : Prop :=
  ∃ e : T = x.index.chain.obj 0, x.edge = eqToHom e

private theorem startsAtId_restrict (x : Cell U Y ⦋n⦌ T) (φ : a ⟶ ⦋n + 1⦌)
    (h : φ.toOrderHom 0 = 0) : (x.prepend.restrict φ).StartsAtId := by
  refine ⟨congrArg x.prepend.index.chain.obj h.symm, ?_⟩
  change 𝟙 T ≫ x.prepend.index.chain.map (homOfLE (Fin.zero_le (φ.toOrderHom 0))) = _
  erw [Category.id_comp, Subsingleton.elim (homOfLE (Fin.zero_le (φ.toOrderHom 0)))
    (eqToHom h.symm), eqToHom_map]
  rfl

/-- For a simplex starting at the identity, the first face recovers all data
needed to reconstruct the original simplex. -/
private theorem StartsAtId.reconstruct {x : Cell U Y ⦋n + 1⦌ T} (hx : x.StartsAtId) :
    (x.restrict (δ 0)).prepend = x := by
  obtain ⟨⟨A, t⟩, g⟩ := x
  obtain ⟨B, X, f, rfl⟩ := ComposableArrows.precomp_surjective (n := n) A
  obtain ⟨e, hg⟩ := hx
  change T = X at e
  subst T
  change g = 𝟙 X at hg
  subst g
  let y : Cell U Y ⦋n⦌ X := ⟨⟨B, t⟩, f⟩
  exact congrArg prepend y.prepend_restrict_zero

private theorem StartsAtId.vertex {x : Cell U Y ⦋0⦌ T} (hx : x.StartsAtId) :
    x = Cell.vertex x.toBase := by
  obtain ⟨⟨A, t⟩, g⟩ := x
  obtain ⟨X, rfl⟩ : ∃ X, A = (Functor.const _).obj X :=
    ⟨A.obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨e, hg⟩ := hx
  change T = X at e
  subst T
  change g = 𝟙 X at hg
  subst g
  exact congrArg Cell.vertex (toBase_vertex t).symm

end

/-- Applying a simplex map which fixes the new initial vertex commutes with
prepending, provided it induces the given map on the other vertices. -/
theorem prepend_restrict (x : Cell U Y ⦋n⦌ T) (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h : δ 0 ≫ φ = θ ≫ δ 0) (e : φ.toOrderHom 0 = 0) :
    x.prepend.restrict φ = (x.restrict θ).prepend := by
  have he := (x.startsAtId_restrict φ e).reconstruct
  rw [← restrict_comp, h, restrict_comp, prepend_restrict_zero] at he
  exact he.symm

theorem prepend_restrict_one (x : Cell U Y ⦋0⦌ T) :
    x.prepend.restrict (δ 1) = vertex x.toBase := by
  have he := (x.startsAtId_restrict (δ 1) rfl).vertex
  have h : x.prepend.toBase = x.toBase :=
    (x.prepend.toBase_restrict (δ 0)).symm.trans (congrArg toBase x.prepend_restrict_zero)
  rw [he, toBase_restrict, h]

end Cell

open SimplicialObject.Augmented

/-- Evaluate the augmented simplicial presheaf at one chart. -/
@[expose] def evaluated (Y : D) (T : C) : SimplicialObject.Augmented (Type) :=
  ((whiskering _ _).obj ((evaluation _ _).obj (op T))).obj ((augmented U).obj Y)

/-- At each chart the augmented simplicial set has an extra degeneracy. The
section takes the identity chart and the higher maps prepend the test chart. -/
def extraDegeneracy (Y : D) (T : C) : ExtraDegeneracy (evaluated U Y T) where
  s' := ↾Cell.vertex
  s _ := ↾Cell.prepend
  s'_comp_ε := by
    ext f
    exact Cell.toBase_vertex f
  s₀_comp_δ₁ := by
    ext x
    exact Cell.prepend_restrict_one x
  s_comp_δ₀ n := by
    ext x
    exact Cell.prepend_restrict_zero x
  s_comp_δ n i := by
    ext x
    exact Cell.prepend_restrict x (δ i) (δ i.succ)
      (δ_comp_δ (Fin.zero_le i)) (Fin.succ_succAbove_zero i)
  s_comp_σ n i := by
    ext x
    exact Cell.prepend_restrict x (σ i) (σ i.succ)
      (δ_comp_σ_of_le (Fin.zero_le i.castSucc)) (by simp [σ])

theorem extraDegeneracy_s' (f : U.obj T ⟶ Y) :
    (extraDegeneracy U Y T).s' f = Cell.vertex f := by rfl

theorem extraDegeneracy_s {n : ℕ} (x : Cell U Y ⦋n⦌ T) :
    (extraDegeneracy U Y T).s n x = x.prepend := by rfl

/-- The pointwise sections commute with maps of bases. -/
@[reassoc] theorem extraDegeneracy_s'_natural (f : Y ⟶ Z) (T : C) :
    (extraDegeneracy U Y T).s' ≫ ((map U f).app (op ⦋0⦌)).app (op T) =
      ((Presheaf.restrictedYoneda U).map f).app (op T) ≫ (extraDegeneracy U Z T).s' := by rfl

/-- The higher contractions also commute with maps of bases. -/
@[reassoc] theorem extraDegeneracy_s_natural (f : Y ⟶ Z) (T : C) (n : ℕ) :
    (extraDegeneracy U Y T).s n ≫ ((map U f).app (op ⦋n + 1⦌)).app (op T) =
      ((map U f).app (op ⦋n⦌)).app (op T) ≫ (extraDegeneracy U Z T).s n := by rfl

/-! ## Linearized chains -/

open AlgebraicTopology

section Linearization

variable {A : Type*} [Category* A] (L : Type ⥤ A)

/-- Apply a functor such as the free abelian group functor to the values of
the presheaves, retaining the maps of bases and the augmentation. -/
@[expose] def linearized : D ⥤ SimplicialObject.Augmented (Cᵒᵖ ⥤ A) :=
  augmented U ⋙ (whiskering _ _).obj ((Functor.whiskeringRight _ _ _).obj L)

/-- After applying `L`, the augmentation still contracts at each test chart. -/
def linearizedExtraDegeneracy (Y : D) (T : C) :
    ExtraDegeneracy (((whiskering _ _).obj ((evaluation _ _).obj (op T))).obj
      ((linearized U L).obj Y)) := by
  refine ExtraDegeneracy.ofIso ?_ ((extraDegeneracy U Y T).map L)
  refine Comma.isoMk (Iso.refl _) (Iso.refl _) ?_
  apply NatTrans.ext
  funext a
  change 𝟙 _ ≫ (L.map (((augmentation U Y).app a).app (op T)) ≫ 𝟙 _) ≫ 𝟙 _ =
    (L.map (((augmentation U Y).app a).app (op T)) ≫ 𝟙 _) ≫ 𝟙 _
  rw [Category.id_comp]

/-- Each linearized degree is the coproduct of free representables when
`L` is a left adjoint. The injections come from the original summands. -/
def isColimitLinearized [L.IsLeftAdjoint] (Y : D) (a : SimplexCategory) :
    IsColimit (Cofan.mk (level U Y a ⋙ L)
      (fun s : Index U Y a ↦ Functor.whiskerRight (ι s) L)) := by
  let F := (Functor.whiskeringRight Cᵒᵖ (Type) A).obj L
  have : F.IsLeftAdjoint := ((Adjunction.ofIsLeftAdjoint L).whiskerRight Cᵒᵖ).isLeftAdjoint
  exact isColimitCofanMkObjOfIsColimit F _ _ (isColimit U Y a)

variable [Abelian A]

/-- The alternating face complexes, functorial in the base. -/
@[expose] def chains : D ⥤ ChainComplex (Cᵒᵖ ⥤ A) ℕ :=
  linearized U L ⋙ drop ⋙ alternatingFaceMapComplex _

/-- The natural chain augmentation to the linearized restricted representable
in degree zero. -/
@[expose] def ε : chains U L ⟶ Presheaf.restrictedYoneda U ⋙
    (Functor.whiskeringRight _ _ _).obj L ⋙ ChainComplex.single₀ _ :=
  Functor.whiskerLeft (linearized U L) AlternatingFaceMapComplex.ε

theorem chains_X (Y : D) (n : ℕ) :
    ((chains U L).obj Y).X n = level U Y ⦋n⦌ ⋙ L := rfl

theorem chains_d (Y : D) (n : ℕ) :
    ((chains U L).obj Y).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        Functor.whiskerRight ((simplicial U Y).map (δ i).op) L :=
  AlternatingFaceMapComplex.obj_d_eq ((linearized U L).obj Y).left n

theorem chains_map_f (f : Y ⟶ Z) (n : ℕ) :
    ((chains U L).map f).f n = Functor.whiskerRight ((map U f).app (op ⦋n⦌)) L := rfl

theorem ε_f_zero (Y : D) :
    ((ε U L).app Y).f 0 = Functor.whiskerRight ((augmentation U Y).app (op ⦋0⦌)) L := by
  have h := AlternatingFaceMapComplex.ε_app_f_zero ((linearized U L).obj Y)
  refine h.trans ?_
  exact Category.comp_id _

section

open HomologicalComplex

/-- For any additive functor, compare the image of the chain augmentation
with the augmentation of the image simplicial object. -/
private theorem quasiIso_map_augmentation {B E : Type*} [Category* B] [Category* E]
    [Abelian B] [Abelian E] (F : B ⥤ E) [F.Additive] (X : SimplicialObject.Augmented B)
    (ed : ExtraDegeneracy (((whiskering _ _).obj F).obj X)) :
    QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X)) := by
  refine (quasiIso_iff_of_arrow_mk_iso _ ed.homotopyEquiv.hom ?_).mpr
    ed.homotopyEquiv.quasiIso_hom
  refine Arrow.isoMk ((alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left)
    ((singleMapHomologicalComplex F (.down ℕ) 0).app X.right) ?_
  apply to_single_hom_ext
  let X' := ((whiskering _ _).obj F).obj X
  change 𝟙 _ ≫ (AlternatingFaceMapComplex.ε.app X').f 0 =
    F.map ((AlternatingFaceMapComplex.ε.app X).f 0) ≫ 𝟙 _
  rw [AlternatingFaceMapComplex.ε_app_f_zero, AlternatingFaceMapComplex.ε_app_f_zero,
    Category.id_comp]
  rfl

end

/-- The chain augmentation is a quasi-isomorphism of presheaves. It suffices
to contract after evaluation, so no exactness hypothesis on `L` is needed. -/
theorem quasiIso_ε (Y : D) : QuasiIso ((ε U L).app Y) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro V
  exact quasiIso_map_augmentation ((evaluation _ _).obj V) ((linearized U L).obj Y)
    (linearizedExtraDegeneracy U L Y V.unop)

end Linearization

section Projectivity

/-- A map out of a bar level lifts through an epimorphism by choosing lifts
of the generators at the first vertices. -/
theorem projective_level (Y : D) (a : SimplexCategory) : Projective (level U Y a) where
  factors {E X} f e _ := by
    have h (s : Index U Y a) : ∃ g : yoneda.obj (s.chain.obj 0) ⟶ E, g ≫ e = ι s ≫ f := by
      obtain ⟨x, hx⟩ := (epi_iff_surjective (e.app (op (s.chain.obj 0)))).mp inferInstance
        (yonedaEquiv (ι s ≫ f))
      refine ⟨yonedaEquiv.symm x, yonedaEquiv.injective ?_⟩
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
    choose g hg using h
    let hc := isColimit U Y a
    refine ⟨Cofan.IsColimit.desc hc g, Cofan.IsColimit.hom_ext hc _ _ ?_⟩
    intro s
    rw [← Category.assoc, Cofan.IsColimit.fac]
    exact hg s

variable {A : Type*} [Category* A] [Abelian A] {L : Type ⥤ A} {G : A ⥤ Type}
  [G.PreservesEpimorphisms]

/-- A free functor whose right adjoint preserves epimorphisms sends each
level to a projective presheaf. -/
theorem projective_linearized (adj : L ⊣ G) (Y : D) (a : SimplexCategory) :
    Projective (level U Y a ⋙ L) := by
  have : ((Functor.whiskeringRight Cᵒᵖ A (Type)).obj G).PreservesEpimorphisms :=
    { preserves := fun {P Q} f _ ↦ by
        rw [NatTrans.epi_iff_epi_app]
        intro V
        exact G.map_epi (f.app V) }
  exact (adj.whiskerRight Cᵒᵖ).map_projective _ (projective_level U Y a)

/-- The chart chains resolve the free presheaf on the restricted representable. -/
@[expose] def resolution (adj : L ⊣ G) (Y : D) :
    ProjectiveResolution ((Presheaf.restrictedYoneda U).obj Y ⋙ L) where
  complex := (chains U L).obj Y
  projective n := projective_linearized U adj Y ⦋n⦌
  π := (ε U L).app Y
  quasiIso := quasiIso_ε U L Y

/-- The functorial map of resolutions associated to a map of bases. -/
@[expose] def resolutionMap (adj : L ⊣ G) (f : Y ⟶ Z) :
    (resolution U adj Y).Hom (resolution U adj Z)
      (Functor.whiskerRight ((Presheaf.restrictedYoneda U).map f) L) where
  hom := (chains U L).map f
  hom_f_zero_comp_π_f_zero := HomologicalComplex.congr_hom ((ε U L).naturality f) 0

end Projectivity

/-- The projective resolution by sums of free abelian representables. -/
@[expose] def freeAbelianResolution (Y : D) :
    ProjectiveResolution ((Presheaf.restrictedYoneda U).obj Y ⋙ AddCommGrpCat.free) :=
  resolution U AddCommGrpCat.adj Y

/-- On a degree-zero generator the free augmentation takes the composite
of the test arrow with the structure map to the base. -/
theorem freeAbelianResolution_π_apply (x : Cell U Y ⦋0⦌ T) :
    ((freeAbelianResolution U Y).π.f 0).app (op T) (FreeAddCommGroup.of x) =
      FreeAddCommGroup.of (U.map x.edge ≫ x.index.base) := by
  change (((ε U AddCommGrpCat.free).app Y).f 0).app (op T) (FreeAddCommGroup.of x) = _
  rw [ε_f_zero]
  exact FreeAddCommGroup.map_of_apply (f := (((augmentation U Y).app (op ⦋0⦌)).app (op T))) x

end Masullo.ADII.Descent.AffineBar.Representables
