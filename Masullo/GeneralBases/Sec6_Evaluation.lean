module

public import Masullo.GeneralBases.Sec6c
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-! # Evaluation of crystalline sheaves on the diagonal envelopes -/

public section
noncomputable section
namespace Masullo.GlobalCris
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite TopologicalSpace
open scoped Simplicial
universe u
variable {H : Situation.{u}} {E : Embedding H}
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "JX" => Opens.grothendieckTopology H.X.carrier
attribute [local instance] ModuleCat.hasLimitsOfShape

namespace DiagonalEvaluation

private structure Patch (E : Embedding H) where
  c : EmbeddedChart E
  top : c.V.1 = ⊤

private instance patchOrder (E : Embedding H) : Preorder (Patch E) where
  le a b := a.c.U.1 ≤ b.c.U.1
  le_refl _ := le_rfl
  le_trans _ _ _ h k := le_trans h k

private theorem patchLE {a b : Patch E} (f : a ⟶ b) : a.c.U.1 ≤ b.c.U.1 := by
  have h := leOfHom f
  exact h

private def base (E : Embedding H) : Patch E ⥤ H.X.Opens where
  obj a := a.c.U.1
  map f := homOfLE (patchLE f)

private instance baseFull (E : Embedding H) : (base E).Full where
  map_surjective f := by
    have h := leOfHom f
    exact ⟨homOfLE h, Subsingleton.elim _ _⟩

private theorem within [IsAffine H.S.scheme] (E : Embedding H)
    {U : H.X.Opens} {x : H.X} (hx : x ∈ U) :
    ∃ a : Patch E, x ∈ a.c.U.1 ∧ a.c.U.1 ≤ U := by
  obtain ⟨c, hc, hu, ht, _⟩ := framed_chart_within E ⟨⊤, isAffineOpen_top _⟩ U x hx trivial
  exact ⟨⟨c, ht⟩, hc, hu⟩

private instance baseDense [IsAffine H.S.scheme] (E : Embedding H) :
    (base E).IsCoverDense JX where
  is_cover U x hx := by
    obtain ⟨a, ha, hu⟩ := within E hx
    exact ⟨_, homOfLE hu, ⟨⟨a, 𝟙 _, homOfLE hu, Category.id_comp _⟩⟩, ha⟩

variable [IsSeparated E.g]

private theorem baseLE (a b : Patch E) : a.c.V.1 ≤ b.c.V.1 := by rw [b.top]; exact le_top

private def step {a b : Patch E} (f : a ⟶ b) (i : Idx) : a.c.diagonal i ⟶ b.c.diagonal i :=
  (diagonal_substitution a.c b.c (baseLE a b) (patchLE f) (𝟙 i)).choose

private theorem step_over {a b : Patch E} (f : a ⟶ b) (i : Idx) (t) :
    Spec.map (CommRingCat.ofHom (step f i).ring) ≫ b.c.slot i t = a.c.slot i t :=
  (diagonal_substitution a.c b.c (baseLE a b) (patchLE f) (𝟙 i)).choose_spec.1 t

private def level (E : Embedding H) [IsSeparated E.g] (i : Idx) : Patch E ⥤ Object H where
  obj a := a.c.diagonal i
  map f := step f i
  map_id a := by
    apply (diagonal_substitution a.c a.c (baseLE a a) le_rfl (𝟙 i)).unique
      (step_over (𝟙 a) i)
    intro t
    exact (congrArg (· ≫ a.c.slot i t) (Spec.map_id _)).trans (Category.id_comp _)
  map_comp {a b c} f g := by
    apply (diagonal_substitution a.c c.c (baseLE a c) (patchLE (f ≫ g)) (𝟙 i)).unique
      (step_over (f ≫ g) i)
    intro t
    exact (congrArg (· ≫ c.c.slot i t) (Spec.map_comp (CommRingCat.ofHom (step g i).ring)
      (CommRingCat.ofHom (step f i).ring))).trans ((Category.assoc _ _ _).trans
        ((congrArg (Spec.map _ ≫ ·) (step_over g i t)).trans (step_over f i t)))

private theorem level_comm {a b : Patch E} (f : a ⟶ b) {i j : Idx} (g : i ⟶ j) :
    ((level E i).map f).op ≫ (chartNerve a.c).map g =
      (chartNerve b.c).map g ≫ ((level E j).map f).op := by
  let s := diagonal_substitution a.c b.c (baseLE a b) (patchLE f) g
  apply Quiver.Hom.unop_inj
  apply s.unique
  · intro t
    exact (congrArg (· ≫ b.c.slot i t) (Spec.map_comp (CommRingCat.ofHom (step f i).ring)
      (CommRingCat.ofHom ((chartNerve a.c).map g).unop.ring))).trans ((Category.assoc _ _ _).trans
        ((congrArg (Spec.map _ ≫ ·) (step_over f i t)).trans
          ((diagonal_substitution a.c a.c le_rfl le_rfl g).choose_spec.1 t)))
  · intro t
    exact (congrArg (· ≫ b.c.slot i t) (Spec.map_comp
      (CommRingCat.ofHom ((chartNerve b.c).map g).unop.ring)
      (CommRingCat.ofHom (step f j).ring))).trans ((Category.assoc _ _ _).trans
        ((congrArg (Spec.map _ ≫ ·)
          ((diagonal_substitution b.c b.c le_rfl le_rfl g).choose_spec.1 t)).trans (step_over f j _)))

private theorem step_lift {a b : Patch E} (f : a ⟶ b) (i : Idx)
    {X : Object H} (g : X ⟶ (level E i).obj b) (hg : IsRestriction g) (hu : X.chart.U.1 ≤ a.c.U.1) :
    ∃ l, l ≫ (level E i).map f = g :=
  (diagonal_chart_open (step f i) (step_over f i)).2 g hg (a.top.symm ▸ le_top) hu

private theorem covers [IsAffine H.S.scheme] (i : Idx) :
    CoverPreserving ((base E).inducedTopology JX) (zariski H) (level E i) where
  cover_preserve {a S} hs := by
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hs
    apply (GrothendieckTopology.mem_sInf _ _).2
    intro J hJ
    apply hJ
    intro p
    obtain ⟨x, hx, h⟩ := Object.restrict_around (𝟙 ((level E i).obj a)) p
    obtain ⟨_, _, ⟨b, f, u, hf, _⟩, hb⟩ := hs x hx
    obtain ⟨V, g, hg, hu, hp, _⟩ := h b.c.U.1 (leOfHom u hb)
    obtain ⟨l, hl⟩ := step_lift f i g hg hu
    exact ⟨V, g, ⟨b, f, l, hf, hl.symm⟩, hg, hp⟩

private theorem compatible [IsAffine H.S.scheme] (i : Idx) :
    CompatiblePreserving (zariski H) (level E i) where
  compatible Y {a T x} hx {b c X} f g {d e} hd he eq := by
    let S : Sieve X := {
      arrows := fun {W} l ↦ ∃ (p : Patch E) (r : p ⟶ b) (s : p ⟶ c) (k : W ⟶ (level E i).obj p),
        k ≫ (level E i).map r = l ≫ f ∧ k ≫ (level E i).map s = l ≫ g
      downward_closed := by
        rintro W Z l ⟨p, r, s, k, h, h'⟩ m
        exact ⟨p, r, s, m ≫ k, by rw [Category.assoc, h, Category.assoc],
          by rw [Category.assoc, h', Category.assoc]⟩ }
    have hs : S ∈ zariski H X := by
      apply (GrothendieckTopology.mem_sInf _ _).2
      intro J hJ
      apply hJ
      intro y
      obtain ⟨z, hz, hl⟩ := Object.restrict_around f y
      obtain ⟨p, hp, hp'⟩ := within E (show z ∈ b.c.U.1 ⊓ c.c.U.1 from ⟨f.openLE hz, g.openLE hz⟩)
      let r : p ⟶ b := homOfLE (hp'.trans inf_le_left)
      let s : p ⟶ c := homOfLE (hp'.trans inf_le_right)
      obtain ⟨V, v, hv, hu, _, Z, l, k, h, hy, hk⟩ := hl p.c.U.1 hp
      obtain ⟨m, hm⟩ := step_lift r i v hv hu
      have h₁ : (k ≫ m) ≫ (level E i).map r = l ≫ f := by rw [Category.assoc, hm, hk]
      have : Mono ((level E i).map e) := (diagonal_chart_open (step e i) (step_over e i)).1
      refine ⟨Z, l, ⟨p, r, s, k ≫ m, h₁, (cancel_mono ((level E i).map e)).mp ?_⟩, h, hy⟩
      rw [Category.assoc, ← Functor.map_comp, Subsingleton.elim (s ≫ e) (r ≫ d), Functor.map_comp,
        ← Category.assoc, h₁, Category.assoc, eq, Category.assoc]
    apply ((isSheaf_iff_isSheaf_of_type _ _).1 Y.property S hs).isSeparatedFor.ext
    rintro W l ⟨p, r, s, k, h, h'⟩
    have hco := hx r s hd he (Subsingleton.elim _ _)
    change Y.obj.map ((level E i).map r).op _ = Y.obj.map ((level E i).map s).op _ at hco
    have heq {Z : Object H} (d : X ⟶ Z) (u : (level E i).obj p ⟶ Z) (hd : k ≫ u = l ≫ d)
        (v : Y.obj.obj (op Z)) : Y.obj.map l.op (Y.obj.map d.op v) = Y.obj.map k.op (Y.obj.map u.op v) :=
      ConcreteCategory.congr_hom ((Y.obj.map_comp d.op l.op).symm.trans
        ((congrArg Y.obj.map (congrArg Quiver.Hom.op hd.symm)).trans (Y.obj.map_comp u.op k.op))) v
    exact (heq f _ h _).trans ((congrArg (Y.obj.map k.op) hco).trans (heq g _ h' _).symm)

private instance cont [IsAffine H.S.scheme] (i : Idx) :
    (level E i).IsContinuous ((base E).inducedTopology JX) (zariski H) :=
  Functor.isContinuous_of_coverPreserving (compatible i) (covers i)

variable [IsAffine H.S.scheme]



private def rawObj (E : Embedding H) [IsSeparated E.g] (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) : Idx ⥤ Sheaf ((base E).inducedTopology JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) where
  obj i := ((level E i).sheafPushforwardContinuous (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ((base E).inducedTopology JX) (zariski H)).obj Y
  map {i j} g := ⟨{
    app a := Y.obj.map ((chartNerve a.unop.c).map g)
    naturality := by
      intro a b f
      exact (Y.obj.map_comp _ _).symm.trans
        ((congrArg Y.obj.map (level_comm f.unop g)).trans (Y.obj.map_comp _ _)) }⟩
  map_id i := by
    ext a : 3
    exact (congrArg Y.obj.map ((chartNerve a.unop.c).map_id i)).trans (Y.obj.map_id _)
  map_comp g h := by
    ext a : 3
    exact (congrArg Y.obj.map ((chartNerve a.unop.c).map_comp g h)).trans (Y.obj.map_comp _ _)

private def raw (E : Embedding H) [IsSeparated E.g] : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ Idx ⥤ Sheaf ((base E).inducedTopology JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) where
  obj Y := rawObj E Y
  map f := {
    app i := ((level E i).sheafPushforwardContinuous (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ((base E).inducedTopology JX) (zariski H)).map f
    naturality := by
      intro i j g
      ext a : 3
      exact f.hom.naturality ((chartNerve a.unop.c).map g) }
  map_id Y := by
    ext i : 2
    exact ((level E i).sheafPushforwardContinuous (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ((base E).inducedTopology JX) (zariski H)).map_id _
  map_comp f g := by
    ext i : 2
    exact ((level E i).sheafPushforwardContinuous (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ((base E).inducedTopology JX) (zariski H)).map_comp _ _

private def restrict (E : Embedding H) : (Idx ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) ⥤ Idx ⥤ Sheaf ((base E).inducedTopology JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) :=
  (Functor.whiskeringRight _ _ _).obj ((base E).sheafPushforwardContinuous (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ((base E).inducedTopology JX) JX)

private instance restrictEquiv (E : Embedding H) : (restrict E).IsEquivalence := by
  unfold restrict
  infer_instance

private theorem extend (E : Embedding H) [IsSeparated E.g] :
    ∃ P : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ Idx ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))), Nonempty (P ⋙ restrict E ≅ raw E) := by
  let e := (restrict E).asEquivalence
  exact ⟨raw E ⋙ e.inverse, ⟨Functor.isoWhiskerLeft (raw E) e.counitIso ≪≫
    (raw E).rightUnitor⟩⟩

private theorem coefficient (F : Crystal H) (C : DiagonalTower E F) (S : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (hs : ∀ T (a : Γ(H.S.scheme, ⊤)) m, e T (a • m) = (show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • e T m) :
    Nonempty ((restrict E).obj C.diagram ≅ (raw E).obj S) := by
  obtain ⟨v, hv, h⟩ := C.laws
  let t (a : Patch E) (i : Idx) :
      (C.diagram.obj i).obj.obj (op a.c.U.1) ≃ₗ[Γ(H.S.scheme, ⊤)] S.obj.obj (op (a.c.diagonal i)) :=
    { toAddEquiv := (v a.c i).trans (e _).symm
      map_smul' := fun r x ↦ by
        let T := a.c.diagonal i
        apply (e T).injective
        change e T ((e T).symm (v a.c i (r • x))) = e T (r • (e T).symm (v a.c i x))
        rw [AddEquiv.apply_symm_apply, hs, hv, AddEquiv.apply_symm_apply] }
  have ht (a b : Patch E) {i j : Idx} (g : i ⟶ j) (f : a.c.diagonal j ⟶ b.c.diagonal i)
      (hf : ∀ z, Spec.map (CommRingCat.ofHom f.ring) ≫ b.c.slot i z = a.c.slot j (g.1.toOrderHom z)) (x) :
      t a j ((C.diagram.obj j).obj.map (homOfLE f.openLE).op ((C.diagram.map g).hom.app _ x)) =
        S.obj.map f.op (t b i x) := by
    apply (e _).injective
    rw [he]
    exact ((e _).apply_symm_apply _).trans ((h _ _ _ _ g f hf x).trans
      (congrArg (((coefficients H).obj F).map f.op) ((e _).apply_symm_apply _)).symm)
  have hr (i : Idx) : ∃ m : ((restrict E).obj C.diagram).obj i ≅ ((raw E).obj S).obj i,
      ∀ a : Patch E, m.hom.hom.app (op a) = (t a i).toModuleIso.hom := by
    refine ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun a ↦ (t a.unop i).toModuleIso) ?_), fun _ ↦ rfl⟩
    intro a b f
    apply ModuleCat.hom_ext
    ext x
    have l := ht b.unop a.unop (𝟙 i) (step f.unop i) (step_over _ _) x
    rw [C.diagram.map_id] at l
    exact l
  choose m hm using hr
  refine ⟨NatIso.ofComponents m ?_⟩
  intro i j g
  ext a : 3
  change (C.diagram.map g).hom.app _ ≫ (m j).hom.hom.app (op a.unop) =
    (m i).hom.hom.app (op a.unop) ≫ S.obj.map ((chartNerve a.unop.c).map g)
  rw [hm, hm]
  apply ModuleCat.hom_ext
  ext x
  let c := a.unop.c
  let d := diagonal_substitution c c le_rfl le_rfl g
  have l := ht a.unop a.unop g d.choose d.choose_spec.1 x
  have id : (homOfLE d.choose.openLE).op = 𝟙 (op c.U.1) := Subsingleton.elim _ _
  erw [id, (C.diagram.obj j).obj.map_id] at l
  exact l

private theorem rawCone (E : Embedding H) [IsSeparated E.g] (R : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))))
    (t : ∀ (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) (X : Object H), (R.obj Y).obj.obj (op X.chart.U.1) ⟶ Y.obj.obj (op X))
    (hx : ∀ (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) {X X' : Object H} (f : X ⟶ X'),
      (R.obj Y).obj.map (homOfLE f.openLE).op ≫ t Y X = t Y X' ≫ Y.obj.map f.op)
    (hy : ∀ {Y Y' : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))} (v : Y ⟶ Y') (X : Object H),
      (R.map v).hom.app _ ≫ t Y' X = t Y X ≫ v.hom.app _) :
    ∃ r : (R ⋙ Functor.const Idx) ⋙ restrict E ⟶ raw E,
      ∀ Y i (a : Patch E), ((r.app Y).app i).hom.app (op a) = t Y (a.c.diagonal i) := by
  let u (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) (i : Idx) :
      (((R ⋙ Functor.const Idx) ⋙ restrict E).obj Y).obj i ⟶ ((raw E).obj Y).obj i := ⟨{
    app a := t Y (a.unop.c.diagonal i)
    naturality := fun _ _ f ↦ hx Y (step f.unop i) }⟩
  have hn (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) {i j : Idx} (g : i ⟶ j) :
      (((R ⋙ Functor.const Idx) ⋙ restrict E).obj Y).map g ≫ u Y j =
        u Y i ≫ ((raw E).obj Y).map g := by
    apply (sheafToPresheaf _ _).map_injective
    apply NatTrans.ext
    funext a
    let f := ((chartNerve a.unop.c).map g).unop
    have h := hx Y f
    have id : (homOfLE f.openLE).op = 𝟙 (op a.unop.c.U.1) := Subsingleton.elim _ _
    erw [id, (R.obj Y).obj.map_id] at h
    exact h
  refine ⟨{ app Y := { app := u Y, naturality := fun _ _ g ↦ hn Y g }
            naturality := ?_ }, fun _ _ _ ↦ rfl⟩
  intro Y Y' v
  apply NatTrans.ext
  funext i
  apply (sheafToPresheaf _ _).map_injective
  apply NatTrans.ext
  funext a
  exact hy v (a.unop.c.diagonal i)

private def chartSections (a : Patch E) : (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) :=
  sheafToPresheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙ (evaluation _ _).obj (op a.c.U.1)

private def read (P : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ Idx ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) (m : P ⋙ restrict E ≅ raw E)
    (a : Patch E) :
    P ⋙ (Functor.whiskeringRight _ _ _).obj (chartSections a) ≅
      sheafToPresheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙ (Functor.whiskeringLeft _ _ _).obj (chartNerve a.c) :=
  Functor.isoWhiskerRight m ((Functor.whiskeringRight _ _ _).obj
    (sheafToPresheaf ((base E).inducedTopology JX) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙ (evaluation _ _).obj (op a)))

private theorem preservesZero (P : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ Idx ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) (m : P ⋙ restrict E ≅ raw E) :
    P.PreservesZeroMorphisms := by
  constructor
  intro X Y
  apply (restrict E).map_injective
  apply (cancel_mono (m.hom.app Y)).mp
  have hr : (raw E).map (0 : X ⟶ Y) = 0 := by
    apply NatTrans.ext
    funext i
    apply (sheafToPresheaf _ _).map_injective
    apply NatTrans.ext
    funext a
    rfl
  have hs : (restrict E).map (0 : P.obj X ⟶ P.obj Y) = 0 := by
    apply NatTrans.ext
    funext i
    apply (sheafToPresheaf _ _).map_injective
    apply NatTrans.ext
    funext a
    rfl
  refine (m.hom.naturality (0 : X ⟶ Y)).trans ?_
  erw [hr, hs, comp_zero, zero_comp]

/-- Paper: GB Lemma 6.3.2, p. 39. Restrict an arbitrary sheaf to the
diagonal envelopes. This takes the given coefficient realization to the
prescribed diagonal tower. The cone from direct image evaluates to the
specified maps on all affine charts over the whole base. -/
theorem descend (F : Crystal H) (C : DiagonalTower E F) (S : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))))
    (e : ∀ T, S.obj.obj (op T) ≃+ ((coefficients H).obj F).obj (op T))
    (he : ∀ T T' (f : T ⟶ T') m, e T (S.obj.map f.op m) = ((coefficients H).obj F).map f.op (e T' m))
    (hs : ∀ T (a : Γ(H.S.scheme, ⊤)) m, e T (a • m) = (show (rings H).obj (op T) from
      algebraMap T.chart.A T.D.B (H.S.scheme.presheaf.map (homOfLE le_top).op a)) • e T m)
    (R : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))))
    (t : ∀ (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) (X : Object H), (R.obj Y).obj.obj (op X.chart.U.1) ⟶ Y.obj.obj (op X))
    (hx : ∀ (Y : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) {X X' : Object H} (f : X ⟶ X'),
      (R.obj Y).obj.map (homOfLE f.openLE).op ≫ t Y X = t Y X' ≫ Y.obj.map f.op)
    (hy : ∀ {Y Y' : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))} (v : Y ⟶ Y') (X : Object H),
      (R.map v).hom.app _ ≫ t Y' X = t Y X ≫ v.hom.app _) :
    ∃ (P : (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) ⥤ Idx ⥤ (Sheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)))) (_ : P.PreservesZeroMorphisms)
      (ρ : R ⋙ Functor.const Idx ⟶ P), Nonempty (C.diagram ≅ P.obj S) ∧
    ∀ (c : EmbeddedChart E), c.V.1 = ⊤ →
      let Z := sheafToPresheaf JX (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙ (evaluation _ _).obj (op c.U.1)
      ∃ b : P ⋙ (Functor.whiskeringRight _ _ _).obj Z ≅
          sheafToPresheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤)) ⋙ (Functor.whiskeringLeft _ _ _).obj (chartNerve c),
        ∀ Y i, Z.map ((ρ.app Y).app i) ≫ (b.hom.app Y).app i = t Y (c.diagonal i) := by
  obtain ⟨P, ⟨m⟩⟩ := extend E
  obtain ⟨r, hr⟩ := rawCone E R t hx hy
  let T := (Functor.whiskeringRight (Sheaf (zariski H) (ModuleCat.{u+1} Γ(H.S.scheme, ⊤))) _ _).obj (restrict E)
  let ρ : R ⋙ Functor.const Idx ⟶ P := T.preimage (r ≫ m.inv)
  refine ⟨P, preservesZero P m, ρ, ?_, fun c hc ↦ ⟨read P m ⟨c, hc⟩, ?_⟩⟩
  · obtain ⟨i⟩ := coefficient F C S e he hs
    exact ⟨(restrict E).preimageIso (i ≪≫ (m.app S).symm)⟩
  · intro Y i
    have h : T.map ρ ≫ m.hom = r := by
      erw [Functor.map_preimage, Category.assoc, m.inv_hom_id, Category.comp_id]
    have d := NatTrans.congr_app (NatTrans.congr_app h Y) i
    exact (NatTrans.congr_app (congrArg (fun f ↦ f.hom) d) (op ⟨c, hc⟩)).trans (hr Y i ⟨c, hc⟩)

end DiagonalEvaluation
end Masullo.GlobalCris
