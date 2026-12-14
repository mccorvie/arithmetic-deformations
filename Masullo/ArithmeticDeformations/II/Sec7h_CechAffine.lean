module

public import Masullo.ArithmeticDeformations.II.Sec7g
import Masullo.ArithmeticDeformations.II.Sec7h_Core

/-! ADII v1, §7.3, Theorem 7.3.1, p. 16 (`thm:descent`, lines 926–956, especially 947).
The Čech hypercover of a prescribed étale family of smooth affines. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine
open scoped Simplicial
local notation "Sm" => smoothRings.FullSubcategory
local notation "SpecF" => (smoothRings.ι.op ⋙ Scheme.Spec)

/-- Paper: Theorem 7.3.1, p. 16. A specified small family of smooth affines
jointly covering a smooth affine by étale morphisms. -/
structure AffineEtaleCover (A : Sm) (I : Type) where
  B : I → Sm
  f : ∀ i, Spec (B i).obj ⟶ Spec A.obj
  etale : ∀ i, Etale (f i)
  cover : ∀ x : Spec A.obj, ∃ i, x ∈ Set.range (f i)

namespace AffineEtaleCover

variable {A : Sm} {I : Type} (C : AffineEtaleCover A I)

/-- Supply the family by its étale ring maps and joint surjectivity on spectra. -/
@[expose] def ofRingMaps (B : I → Sm) (g : ∀ i, A ⟶ B i)
    (he : ∀ i, RingHom.Etale (g i).hom.hom)
    (hc : ∀ x : Spec A.obj, ∃ i, x ∈ Set.range (Spec.map (g i).hom)) :
    AffineEtaleCover A I where
  B := B
  f i := Spec.map (g i).hom
  etale i := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (he i)
  cover := hc

section Intersections

/-- Each nonempty tuple represents a fibre product in schemes, with an
actual smooth coordinate ring. The lifting property tests arbitrary schemes. -/
private structure Intersection {n : ℕ} (s : Fin (n + 1) → I) where
  ring : Sm
  base : Spec ring.obj ⟶ Spec A.obj
  etale : Etale base
  π : ∀ j, Spec ring.obj ⟶ Spec (C.B (s j)).obj
  fac : ∀ j, π j ≫ C.f (s j) = base
  lift : ∀ {T : Scheme.{0}} (x : T ⟶ Spec A.obj) (g : ∀ j, T ⟶ Spec (C.B (s j)).obj),
    (∀ j, g j ≫ C.f (s j) = x) → ∃ l : T ⟶ Spec ring.obj, ∀ j, l ≫ π j = g j
  ext : ∀ {T : Scheme.{0}} (l r : T ⟶ Spec ring.obj), (∀ j, l ≫ π j = r ≫ π j) → l = r

private def single (s : Fin 1 → I) : C.Intersection s where
  ring := C.B (s 0)
  base := C.f (s 0)
  etale := C.etale _
  π := Fin.cases (𝟙 _) (fun i => Fin.elim0 i)
  fac j := by rw [Fin.eq_zero j, Fin.cases_zero, Category.id_comp]
  lift _ g _ := ⟨g 0, fun j => by rw [Fin.eq_zero j, Fin.cases_zero, Category.comp_id]⟩
  ext _ _ h := by simpa only [Fin.cases_zero, Category.comp_id] using h 0

private theorem spec_smooth (A : Sm) : smoothSchemes (Spec A.obj) := by
  change Smooth (specZIsTerminal.from _)
  rw [show specZIsTerminal.from (Spec A.obj) =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ A.obj)) from specZIsTerminal.hom_ext _ _,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr A.property

private def affineRing {X : Scheme.{0}} [IsAffine X] (p : X ⟶ Spec A.obj) (hp : Etale p) : Sm :=
  have : Etale (X.isoSpec.inv ≫ p) := inferInstance
  ⟨Γ(X, ⊤), smooth_chart ⟨_, spec_smooth A⟩ (Scheme.AffineEtale.mk (X.isoSpec.inv ≫ p))⟩

variable {C} {n : ℕ}

/-- Adjoin the first factor by a binary pullback. -/
private def cons (s : Fin (n + 2) → I) (P : C.Intersection (fun j => s j.succ)) :
    C.Intersection s := by
  let X := pullback (C.f (s 0)) P.base
  let a := pullback.fst (C.f (s 0)) P.base
  let b := pullback.snd (C.f (s 0)) P.base
  have hP := P.etale
  have ha : Etale a := inferInstance
  have hf := C.etale (s 0)
  have hp : Etale (a ≫ C.f (s 0)) := inferInstance
  let R := affineRing (a ≫ C.f (s 0)) hp
  let e : Spec R.obj ≅ X := X.isoSpec.symm
  have hab : a ≫ C.f (s 0) = b ≫ P.base := pullback.condition
  refine
    { ring := R
      base := e.hom ≫ a ≫ C.f (s 0)
      etale := inferInstance
      π := Fin.cases (e.hom ≫ a) (fun j => e.hom ≫ b ≫ P.π j)
      fac := ?_
      lift := ?_
      ext := ?_ }
  · intro j
    cases j using Fin.cases with
    | zero => rw [Fin.cases_zero, Category.assoc]
    | succ j => rw [Fin.cases_succ, Category.assoc, Category.assoc, P.fac, hab]
  · intro T x g h
    obtain ⟨l, hl⟩ := P.lift x (fun j => g j.succ) (fun j => h j.succ)
    have hl' : l ≫ P.base = x := by
      rw [← P.fac 0, ← Category.assoc, hl, h]
    have w : g 0 ≫ C.f (s 0) = l ≫ P.base := (h 0).trans hl'.symm
    refine ⟨pullback.lift (g 0) l w ≫ e.inv, fun j => ?_⟩
    cases j using Fin.cases with
    | zero => rw [Fin.cases_zero, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    | succ j =>
      rw [Fin.cases_succ, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
        pullback.lift_snd, hl]
  · intro T l r h
    apply (cancel_mono e.hom).mp
    apply pullback.hom_ext
    · simpa only [Fin.cases_zero, Category.assoc] using h 0
    · apply P.ext
      intro j
      simpa only [Fin.cases_succ, Category.assoc] using h j.succ

variable (C)

private def inter : ∀ (n : ℕ) (s : Fin (n + 1) → I), C.Intersection s
  | 0, s => C.single s
  | n + 1, s => cons s (inter n (fun j => s j.succ))

end Intersections

section Simplicial

variable {m n k : ℕ}

/-- Reindexing a tuple projects to, permutes or repeats its factors. -/
private def reindex (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I) :
    op (C.inter n s).ring ⟶ op (C.inter m (s ∘ u)).ring :=
  (SpecF).preimage ((C.inter m (s ∘ u)).lift (C.inter n s).base
    (fun j => (C.inter n s).π (u j)) (fun j => (C.inter n s).fac (u j))).choose

private theorem reindex_π (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I)
    (j : Fin (m + 1)) :
    (SpecF).map (C.reindex u s) ≫ (C.inter m (s ∘ u)).π j = (C.inter n s).π (u j) := by
  rw [reindex, Functor.map_preimage]
  exact ((C.inter m (s ∘ u)).lift (C.inter n s).base
    (fun i => (C.inter n s).π (u i)) (fun i => (C.inter n s).fac (u i))).choose_spec j

private theorem reindex_base (u : Fin (m + 1) → Fin (n + 1)) (s : Fin (n + 1) → I) :
    (SpecF).map (C.reindex u s) ≫ (C.inter m (s ∘ u)).base = (C.inter n s).base := by
  rw [← (C.inter m (s ∘ u)).fac 0, ← Category.assoc, reindex_π]
  exact (C.inter n s).fac (u 0)

private theorem reindex_id (s : Fin (n + 1) → I) : C.reindex id s = 𝟙 _ := by
  apply (SpecF).map_injective
  rw [CategoryTheory.Functor.map_id]
  apply (C.inter n s).ext
  intro j
  rw [Category.id_comp]
  exact C.reindex_π id s j

private theorem reindex_comp (u : Fin (m + 1) → Fin (n + 1)) (v : Fin (k + 1) → Fin (m + 1))
    (s : Fin (n + 1) → I) :
    C.reindex (u ∘ v) s = C.reindex u s ≫ C.reindex v (s ∘ u) := by
  apply (SpecF).map_injective
  rw [Functor.map_comp]
  apply (C.inter k (s ∘ (u ∘ v))).ext
  intro j
  rw [Category.assoc, reindex_π]
  exact ((congrArg ((SpecF).map (C.reindex u s) ≫ ·) (C.reindex_π v (s ∘ u) j)).trans
    (C.reindex_π u s (v j))).symm

private def level (n : ℕ) : FormalCoproduct.{0} Smᵒᵖ :=
  ⟨Fin (n + 1) → I, fun s => op (C.inter n s).ring⟩

private def nerve : SimplicialObject (FormalCoproduct.{0} Smᵒᵖ) where
  obj a := C.level a.unop.len
  map θ := ⟨fun s => s ∘ θ.unop.toOrderHom, C.reindex θ.unop.toOrderHom⟩
  map_id a := by
    refine FormalCoproduct.hom_ext rfl ?_
    intro s
    exact (Category.comp_id (C.reindex id s)).trans (C.reindex_id s)
  map_comp θ ψ := by
    refine FormalCoproduct.hom_ext rfl ?_
    intro s
    exact (Category.comp_id _).trans (C.reindex_comp θ.unop.toOrderHom ψ.unop.toOrderHom s)

private def incl (s : Fin (n + 1) → I) :
    Spec (C.inter n s).ring.obj ⟶ realizeFamily.obj (C.level n) :=
  Sigma.ι (fun t : Fin (n + 1) → I => Spec (C.inter n t).ring.obj) s

private def transition {a b : SimplexCategory} (θ : a ⟶ b) :
    realizeFamily.obj (C.level b.len) ⟶ realizeFamily.obj (C.level a.len) :=
  realizeFamily.map (C.nerve.map θ.op)

private theorem incl_map {a b : SimplexCategory} (θ : a ⟶ b) (s : Fin (b.len + 1) → I) :
    C.incl s ≫ C.transition θ =
      (SpecF).map (C.reindex θ.toOrderHom s) ≫ C.incl (s ∘ θ.toOrderHom) :=
  Sigma.ι_comp_desc _ _

private def augLevel (n : ℕ) : realizeFamily.obj (C.level n) ⟶ Spec A.obj :=
  Sigma.desc fun s : Fin (n + 1) → I => (C.inter n s).base

private theorem incl_aug (s : Fin (n + 1) → I) : C.incl s ≫ C.augLevel n = (C.inter n s).base :=
  Sigma.ι_comp_desc _ _

private theorem map_aug {a b : SimplexCategory} (θ : a ⟶ b) :
    C.transition θ ≫ C.augLevel a.len = C.augLevel b.len := by
  apply Sigma.hom_ext
  intro (s : Fin (b.len + 1) → I)
  change C.incl s ≫ _ ≫ _ = C.incl s ≫ _
  rw [← Category.assoc, incl_map, Category.assoc, incl_aug, incl_aug, reindex_base]

private def aug : C.nerve ⋙ realizeFamily ⟶ (SimplicialObject.const Scheme).obj (Spec A.obj) where
  app a := C.augLevel a.unop.len
  naturality _ _ θ := (C.map_aug θ.unop).trans (Category.comp_id _).symm

private theorem aug_etale (n : ℕ) : Etale (C.augLevel n) := by
  let : IsZariskiLocalAtSource (@Etale.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{0}) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale)
    (fun s : Fin (n + 1) → I => (C.inter n s).etale)

end Simplicial

section Vertices

variable {n : ℕ} {T : Scheme.{0}}

private def start (i : I) : Spec (C.B i).obj ⟶ realizeFamily.obj (C.level 0) :=
  C.incl (fun _ : Fin 1 => i)

private theorem start_aug (i : I) : C.start i ≫ C.augLevel 0 = C.f i :=
  C.incl_aug (fun _ : Fin 1 => i)

private def vertex (j : Fin (n + 1)) :
    realizeFamily.obj (C.level n) ⟶ realizeFamily.obj (C.level 0) :=
  C.transition (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)

private theorem incl_vertex (s : Fin (n + 1) → I) (j : Fin (n + 1)) :
    C.incl s ≫ C.vertex j = (C.inter n s).π j ≫ C.start (s j) := by
  let u : Fin 1 → Fin (n + 1) := fun _ => j
  have h := C.reindex_π u s 0
  change (SpecF).map (C.reindex u s) ≫ 𝟙 _ = (C.inter n s).π j at h
  rw [Category.comp_id] at h
  exact (C.incl_map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) s).trans (h =≫ C.start (s j))

private theorem map_vertex {a b : SimplexCategory} (θ : a ⟶ b) (j : Fin (a.len + 1)) :
    C.transition θ ≫ C.vertex j = C.vertex (θ.toOrderHom j) := by
  let v := SimplexCategory.const ⦋0⦌ a j
  change realizeFamily.map (C.nerve.map θ.op) ≫ realizeFamily.map (C.nerve.map v.op) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
  rfl

private instance incl_isOpenImmersion (s : Fin (n + 1) → I) : IsOpenImmersion (C.incl s) :=
  inferInstanceAs (IsOpenImmersion
    (Sigma.ι (fun t : Fin (n + 1) → I => Spec (C.inter n t).ring.obj) s))

private theorem mem_component (f : T ⟶ realizeFamily.obj (C.level n)) (t : T) :
    ∃ s : Fin (n + 1) → I, f t ∈ Set.range (C.incl s) := by
  obtain ⟨⟨s, z⟩, hz⟩ := (sigmaMk (fun s : Fin (n + 1) → I =>
    Spec (C.inter n s).ring.obj)).surjective (f t)
  exact ⟨s, z, (sigmaMk_mk _ _ _).symm.trans hz⟩

/-- Near any point, finitely many maps into a disjoint union each land
in one summand. They may land in different summands. -/
private theorem local_components {J : Type} [Finite J]
    (f : J → (T ⟶ realizeFamily.obj (C.level n))) (t : T) :
    ∃ O : T.Opens, t ∈ O ∧ ∀ j, ∃ (s : Fin (n + 1) → I)
      (g : O.toScheme ⟶ Spec (C.inter n s).ring.obj), g ≫ C.incl s = O.ι ≫ f j := by
  choose s hs using fun j => C.mem_component (f j) t
  let U := fun j => f j ⁻¹ᵁ (C.incl (s j)).opensRange
  let O : T.Opens := ⨅ j, U j
  refine ⟨O, ?_, fun j => ?_⟩
  · change t ∈ (O : Set T)
    rw [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    exact hs
  · have hsub : Set.range (O.ι ≫ f j) ⊆ Set.range (C.incl (s j)) := by
      rintro _ ⟨o, rfl⟩
      have ho : O.ι o ∈ (O : Set T) := Scheme.Opens.range_ι O ▸ ⟨o, rfl⟩
      exact (iInf_le U j) ho
    exact ⟨s j, IsOpenImmersion.lift _ _ hsub, IsOpenImmersion.lift_fac _ _ _⟩

private theorem start_index (t : T) {i i' : I} (g : T ⟶ Spec (C.B i).obj)
    (g' : T ⟶ Spec (C.B i').obj) (h : g ≫ C.start i = g' ≫ C.start i') : i = i' := by
  have he := congrArg (fun f : T ⟶ _ => f t) h
  have hs := (sigmaι_eq_iff (fun s : Fin 1 → I => Spec (C.inter 0 s).ring.obj)
    (fun _ => i) (fun _ => i') (g t) (g' t)).mp he
  exact congrArg (fun y => y.fst 0) hs

private theorem component_ext (t : T) {s s' : Fin (n + 1) → I}
    (g : T ⟶ Spec (C.inter n s).ring.obj) (g' : T ⟶ Spec (C.inter n s').ring.obj)
    (h : ∀ j, (g ≫ C.incl s) ≫ C.vertex j = (g' ≫ C.incl s') ≫ C.vertex j) :
    g ≫ C.incl s = g' ≫ C.incl s' := by
  have hj (j : Fin (n + 1)) :
      (g ≫ (C.inter n s).π j) ≫ C.start (s j) =
        (g' ≫ (C.inter n s').π j) ≫ C.start (s' j) := by
    simpa only [Category.assoc, incl_vertex] using h j
  have he : s = s' := funext fun j => C.start_index t _ _ (hj j)
  subst s'
  have eq : g = g' := by
    apply (C.inter n s).ext
    intro j
    have : IsOpenImmersion (C.start (s j)) := C.incl_isOpenImmersion (fun _ : Fin 1 => s j)
    exact (cancel_mono (C.start (s j))).mp (hj j)
  rw [eq]

/-- The vertices jointly determine a map into a Čech level, even when
the source does not lie in a single summand. -/
private theorem vertex_ext (g g' : T ⟶ realizeFamily.obj (C.level n))
    (h : ∀ j, g ≫ C.vertex j = g' ≫ C.vertex j) : g = g' := by
  let f : Bool → (T ⟶ realizeFamily.obj (C.level n)) := fun b => if b then g else g'
  choose O ht H using fun t => C.local_components f t
  have hO : ⨆ t, O t = ⊤ := by
    apply top_unique
    intro t _
    exact (le_iSup O t) (ht t)
  apply (T.openCoverOfIsOpenCover O hO).hom_ext
  intro (t : T)
  obtain ⟨s, l, hl⟩ := H t true
  obtain ⟨s', l', hl'⟩ := H t false
  change l ≫ C.incl s = (O t).ι ≫ g at hl
  change l' ≫ C.incl s' = (O t).ι ≫ g' at hl'
  change (O t).ι ≫ g = (O t).ι ≫ g'
  rw [← hl, ← hl']
  obtain ⟨u, -⟩ : t ∈ Set.range (O t).ι := by rw [Scheme.Opens.range_ι]; exact ht t
  apply C.component_ext u
  intro j
  rw [hl, hl', Category.assoc, Category.assoc, h]

end Vertices

section Lifts

variable {n : ℕ} {T : Scheme.{0}}

private theorem local_starts (f : Fin (n + 1) → (T ⟶ realizeFamily.obj (C.level 0))) (t : T) :
    ∃ O : T.Opens, t ∈ O ∧ ∀ j, ∃ (i : I) (g : O.toScheme ⟶ Spec (C.B i).obj),
      g ≫ C.start i = O.ι ≫ f j := by
  obtain ⟨O, ht, h⟩ := C.local_components f t
  refine ⟨O, ht, fun j => ?_⟩
  obtain ⟨s, g, hg⟩ := h j
  obtain ⟨i, rfl⟩ : ∃ i, s = fun _ => i :=
    ⟨s 0, funext fun k => congrArg s (Fin.eq_zero k)⟩
  exact ⟨i, g, hg⟩

/-- Over one open neighbourhood, lift all the prescribed vertices using
the fibre product of the selected components. -/
private theorem lift_vertices (x : T ⟶ Spec A.obj)
    (f : Fin (n + 1) → (T ⟶ realizeFamily.obj (C.level 0)))
    (hf : ∀ j, f j ≫ C.augLevel 0 = x) (t : T) :
    ∃ O : T.Opens, t ∈ O ∧ ∃ z : O.toScheme ⟶ realizeFamily.obj (C.level n),
      z ≫ C.augLevel n = O.ι ≫ x ∧ ∀ j, z ≫ C.vertex j = O.ι ≫ f j := by
  obtain ⟨O, ht, h⟩ := C.local_starts f t
  choose s g hg using h
  have hbase (j) : g j ≫ C.f (s j) = O.ι ≫ x := by
    rw [← C.start_aug, ← Category.assoc, hg, Category.assoc, hf]
  obtain ⟨l, hl⟩ := (C.inter n s).lift _ g hbase
  refine ⟨O, ht, l ≫ C.incl s, ?_, fun j => ?_⟩
  · rw [Category.assoc, incl_aug, ← (C.inter n s).fac 0, ← Category.assoc, hl, hbase]
  · rw [Category.assoc, incl_vertex, ← Category.assoc, hl, hg]

/-- At degree zero the local lift uses the pullback of a covering member. -/
private theorem lift_point (x : T ⟶ Spec A.obj) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ z : V ⟶ realizeFamily.obj (C.level 0), z ≫ C.augLevel 0 = p ≫ x := by
  obtain ⟨i, hi⟩ := C.cover (x t)
  have := C.etale i
  refine ⟨pullback x (C.f i), pullback.fst _ _, inferInstance, ?_,
    pullback.snd _ _ ≫ C.start i, ?_⟩
  · rw [Scheme.Pullback.range_fst]
    exact hi
  · rw [Category.assoc, start_aug, pullback.condition]

end Lifts

section Matching

variable {n : ℕ} {T V : Scheme.{0}}

/-- In positive dimension every vertex lies in the boundary. -/
private def bdVertex (i : Fin (n + 2)) : (SSet.boundary (n + 1) : SSet).obj (op ⦋0⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i), by
    change ¬ Function.Surjective (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).toOrderHom
    obtain ⟨j, hj⟩ := exists_ne i
    intro hs
    obtain ⟨k, hk⟩ := hs j
    exact hj hk.symm⟩

private theorem bd_vertex_map {a : SimplexCategory}
    (y : (SSet.boundary (n + 1) : SSet).obj (op a)) (j : Fin (a.len + 1)) :
    (SSet.boundary (n + 1) : SSet).map (SimplexCategory.const ⦋0⦌ a j).op y =
      bdVertex ((SSet.stdSimplex.objEquiv y.val).toOrderHom j) := by
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  exact SimplexCategory.const_comp ⦋0⦌ (SSet.stdSimplex.objEquiv y.val) j

private theorem boundary_vertex
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (C.nerve ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    {a : SimplexCategory} (y : (SSet.boundary (n + 1) : SSet).obj (op a))
    (j : Fin (a.len + 1)) :
    b.app (op a) y ≫ C.vertex j =
      b.app (op ⦋0⦌) (bdVertex ((SSet.stdSimplex.objEquiv y.val).toOrderHom j)) := by
  rw [← bd_vertex_map]
  exact (NatTrans.naturality_apply b (SimplexCategory.const ⦋0⦌ a j).op y).symm

private theorem extends_boundary
    (b : (SSet.boundary (n + 1) : SSet) ⟶ (C.nerve ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (p : V ⟶ T) (z : V ⟶ realizeFamily.obj (C.level (n + 1)))
    (hz : ∀ j, z ≫ C.vertex j = p ≫ b.app (op ⦋0⦌) (bdVertex j)) :
    (SSet.boundary (n + 1)).ι ≫
      (SSet.yonedaEquiv.symm z : Δ[n + 1] ⟶ (C.nerve ⋙ realizeFamily ⋙ coyoneda.obj (op V))) =
        b ≫ Functor.whiskerLeft (C.nerve ⋙ realizeFamily) (coyoneda.map p.op) := by
  apply SSet.hom_ext
  rintro ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro y
  change z ≫ C.transition (SSet.stdSimplex.objEquiv y.val) = p ≫ b.app (op a) y
  apply C.vertex_ext
  intro j
  rw [Category.assoc, map_vertex, hz]
  exact ((Category.assoc p _ _).trans (p ≫= C.boundary_vertex b y j)).symm

private theorem simplex_over (z : V ⟶ realizeFamily.obj (C.level n)) (x : V ⟶ Spec A.obj)
    (hz : z ≫ C.augLevel n = x) :
    (SSet.yonedaEquiv.symm z : Δ[n] ⟶ (C.nerve ⋙ realizeFamily ⋙ coyoneda.obj (op V))) ≫
      Functor.whiskerRight C.aug (coyoneda.obj (op V)) = SSet.const x := by
  apply SSet.hom_ext
  intro a
  apply ConcreteCategory.hom_ext
  intro y
  change (z ≫ C.transition (SSet.stdSimplex.objEquiv y)) ≫ C.augLevel a.unop.len = x ≫ 𝟙 _
  rw [Category.assoc, map_aug, hz, Category.comp_id]

private theorem matching (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary n : SSet) ⟶ (C.nerve ⋙ realizeFamily ⋙ coyoneda.obj (op T)))
    (x : T ⟶ Spec A.obj)
    (hb : b ≫ Functor.whiskerRight C.aug (coyoneda.obj (op T)) = SSet.const x) (t : T) :
    ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n] ⟶ (C.nerve ⋙ realizeFamily ⋙ coyoneda.obj (op V)),
        (SSet.boundary n).ι ≫ s =
          b ≫ Functor.whiskerLeft (C.nerve ⋙ realizeFamily) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight C.aug (coyoneda.obj (op V)) = SSet.const (p ≫ x) := by
  cases n with
  | zero =>
    obtain ⟨V, p, hp, ht, z, hz⟩ := C.lift_point x t
    refine ⟨V, p, hp, ht, SSet.yonedaEquiv.symm z, ?_, C.simplex_over z _ hz⟩
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro y
    have he : (SSet.boundary 0).obj a = ∅ := by rw [SSet.boundary_zero, Subfunctor.bot_obj]
    exact (Set.notMem_empty y.val (he ▸ y.property)).elim
  | succ n =>
    let f : Fin (n + 2) → (T ⟶ realizeFamily.obj (C.level 0)) :=
      fun j => b.app (op ⦋0⦌) (bdVertex j)
    have hf (j) : f j ≫ C.augLevel 0 = x :=
      (congrArg (fun φ => φ.app (op ⦋0⦌) (bdVertex j)) hb).trans (Category.comp_id x)
    obtain ⟨O, ht, z, hz, hv⟩ := C.lift_vertices x f hf t
    refine ⟨O, O.ι, inferInstance, ?_, SSet.yonedaEquiv.symm z,
      C.extends_boundary b O.ι z hv, C.simplex_over z _ hz⟩
    rw [Scheme.Opens.range_ι]
    exact ht

end Matching

/-- Paper: Theorem 7.3.1, p. 16. The Čech hypercover of the given affine
étale family. A tuple of length `n + 1` indexes the fibre product of its
entries over `Spec A`. In degree zero the input affines are used directly. -/
def hypercover : AffineHypercover (Spec A.obj) where
  U := C.nerve
  augmentation := C.aug
  etale := C.aug_etale
  matching := C.matching

section Description

/-- The component indices in each degree are precisely the tuples of indices
of the prescribed cover. -/
def indexEquiv (a : SimplexCategory) :
    (C.hypercover.U.obj (op a)).I ≃ (Fin (a.len + 1) → I) :=
  Equiv.refl _

/-- A simplicial operator reindexes the factors by its map on vertices. -/
theorem indexEquiv_map {a b : SimplexCategory} (θ : a ⟶ b)
    (s : (C.hypercover.U.obj (op b)).I) :
    C.indexEquiv a ((C.hypercover.U.map θ.op).f s) = C.indexEquiv b s ∘ θ.toOrderHom :=
  funext fun _ => rfl

/-- The projection of a Čech component to one of its original affines. -/
def projection {a : SimplexCategory} (s : (C.hypercover.U.obj (op a)).I)
    (j : Fin (a.len + 1)) :
    (SpecF).obj ((C.hypercover.U.obj (op a)).obj s) ⟶ Spec (C.B (C.indexEquiv a s j)).obj :=
  (C.inter a.len (C.indexEquiv a s)).π j

/-- Every projection realizes the component's augmentation over the base. -/
theorem projection_f {a : SimplexCategory} (s : (C.hypercover.U.obj (op a)).I)
    (j : Fin (a.len + 1)) :
    C.projection s j ≫ C.f (C.indexEquiv a s j) =
      Sigma.ι (fun t => (SpecF).obj ((C.hypercover.U.obj (op a)).obj t)) s ≫
        C.hypercover.augmentation.app (op a) :=
  ((C.inter a.len (C.indexEquiv a s)).fac j).trans (C.incl_aug (C.indexEquiv a s)).symm

/-- On each component, a simplicial map acts by the indicated projections.
The transport identifies the two names of the same vertex label. -/
theorem map_projection {a b : SimplexCategory} (θ : a ⟶ b)
    (s : (C.hypercover.U.obj (op b)).I) (j : Fin (a.len + 1)) :
    ((SpecF).map ((C.hypercover.U.map θ.op).φ s) ≫
      C.projection ((C.hypercover.U.map θ.op).f s) j) ≫
        eqToHom (by rw [indexEquiv_map]; rfl) = C.projection s (θ.toOrderHom j) :=
  (Category.comp_id _).trans (C.reindex_π θ.toOrderHom (C.indexEquiv b s) j)

/-- Each component has the universal property of the fibre product of
its factors, with no affineness hypothesis on the test scheme. -/
theorem existsUnique_lift {a : SimplexCategory} (s : (C.hypercover.U.obj (op a)).I)
    {T : Scheme.{0}} (x : T ⟶ Spec A.obj)
    (g : ∀ j, T ⟶ Spec (C.B (C.indexEquiv a s j)).obj)
    (h : ∀ j, g j ≫ C.f (C.indexEquiv a s j) = x) :
    ∃! l : T ⟶ (SpecF).obj ((C.hypercover.U.obj (op a)).obj s),
      ∀ j, l ≫ C.projection s j = g j := by
  let P := C.inter a.len (C.indexEquiv a s)
  obtain ⟨l, hl⟩ := P.lift x g h
  exact ⟨l, hl, fun r hr => P.ext r l (fun j => (hr j).trans (hl j).symm)⟩

/-- In degree zero evaluate the singleton tuple at its only vertex. -/
def zeroEquiv : (C.hypercover.U.obj (op ⦋0⦌)).I ≃ I :=
  (C.indexEquiv ⦋0⦌).trans
    { toFun := fun s => s 0
      invFun := fun i _ => i
      left_inv := fun s => funext fun j => congrArg s (Fin.eq_zero j).symm
      right_inv := fun _ => rfl }

/-- Identify each degree-zero coordinate ring with its prescribed ring. -/
def zeroIso (s : (C.hypercover.U.obj (op ⦋0⦌)).I) :
    ((C.hypercover.U.obj (op ⦋0⦌)).obj s).unop ≅ C.B (C.zeroEquiv s) :=
  Iso.refl _

/-- The degree-zero augmentation restricts to the original map on every
summand, under the indicated identification. -/
theorem zero_augmentation (s : (C.hypercover.U.obj (op ⦋0⦌)).I) :
    Spec.map (C.zeroIso s).hom.hom ≫
      Sigma.ι (fun t => (SpecF).obj ((C.hypercover.U.obj (op ⦋0⦌)).obj t)) s ≫
        C.hypercover.augmentation.app (op ⦋0⦌) = C.f (C.zeroEquiv s) := by
  have he : Spec.map (C.zeroIso s).hom.hom = 𝟙 (Spec (C.B (C.zeroEquiv s)).obj) :=
    Scheme.Spec.map_id (op (C.B (C.zeroEquiv s)).obj)
  exact (congrArg (· ≫ _) he).trans ((Category.id_comp _).trans (C.incl_aug (C.indexEquiv ⦋0⦌ s)))

/-- The actual component map used for affine pullback induces the given
covering morphism. -/
theorem componentMap_zero (s : (C.hypercover.U.obj (op ⦋0⦌)).I) :
    Spec.map (componentMap A (C.hypercover.augmentation.app (op ⦋0⦌)) s ≫
      (C.zeroIso s).hom).hom = C.f (C.zeroEquiv s) := by
  change (SpecF).map (componentMap A (C.hypercover.augmentation.app (op ⦋0⦌)) s ≫
    (C.zeroIso s).hom).op = _
  rw [op_comp, Functor.map_comp]
  exact (congrArg ((SpecF).map (C.zeroIso s).hom.op ≫ ·)
    (componentMap_spec (C.hypercover.augmentation.app (op ⦋0⦌)) s)).trans (C.zero_augmentation s)

/-- With a prescribed ring homomorphism, the comparison in degree zero
is an equality of maps in the category of smooth rings. -/
theorem componentMap_zero_eq (s : (C.hypercover.U.obj (op ⦋0⦌)).I)
    (g : A ⟶ C.B (C.zeroEquiv s)) (hg : Spec.map g.hom = C.f (C.zeroEquiv s)) :
    componentMap A (C.hypercover.augmentation.app (op ⦋0⦌)) s ≫ (C.zeroIso s).hom = g := by
  apply Quiver.Hom.op_inj
  apply (SpecF).map_injective
  exact (C.componentMap_zero s).trans hg.symm

end Description

end AffineEtaleCover
end Masullo.ADII.Descent

