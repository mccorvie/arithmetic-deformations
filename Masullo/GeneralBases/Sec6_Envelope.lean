module

public import Masullo.GeneralBases.Sec6c
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! # Restriction of crystalline sheaves to the finite envelopes

The basis allows both the closed and the base open to shrink. Its order
does not involve the ambient open, as the support of a finite envelope
is the closed open. -/

public section
noncomputable section
namespace Masullo.GlobalCris.Envelope
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline Opposite TopologicalSpace
universe u
variable {H : Situation.{u}} {E : Embedding H}
local notation "JX" => Opens.grothendieckTopology H.X.carrier
local notation "upN" => ComplexShape.up ℕ

private local instance chartOrder (E : Embedding H) : Preorder (EmbeddedChart E) :=
  Preorder.lift fun a ↦ (a.U.1, a.V.1)

private def base (E : Embedding H) : EmbeddedChart E ⥤ H.X.Opens where
  obj a := a.U.1
  map f := homOfLE (leOfHom f).1

private theorem within (E : Embedding H) {U : H.X.Opens} {V : H.S.scheme.Opens}
    {x : H.X} (hx : x ∈ U) (hy : H.f x ∈ V) :
    ∃ c : EmbeddedChart E, x ∈ c.U.1 ∧ c.U.1 ≤ U ∧ c.V.1 ≤ V := by
  obtain ⟨W, hw, hz, h⟩ := exists_isAffineOpen_mem_and_subset hy
  obtain ⟨c, hc, hu, hv, _⟩ := framed_chart_within E ⟨W, hw⟩ U x hx hz
  exact ⟨c, hc, hu, hv.le.trans h⟩

private instance baseDense (E : Embedding H) : (base E).IsCoverDense JX where
  is_cover U x hx := by
    obtain ⟨a, ha, hu, _⟩ := within E hx (V := ⊤) trivial
    exact ⟨_, homOfLE hu, ⟨⟨a, 𝟙 _, homOfLE hu, Category.id_comp _⟩⟩, ha⟩

private instance baseFull (E : Embedding H) : (base E).IsLocallyFull JX where
  functorPushforward_imageSieve_mem {a b} f x hx := by
    have hy : x ∈ b.U.1 := leOfHom f hx
    obtain ⟨c, hc, hu, hv⟩ := within E (U := a.U.1) hx (V := a.V.1 ⊓ b.V.1) ⟨a.over hx, b.over hy⟩
    let r : c ⟶ a := homOfLE ⟨hu, hv.trans inf_le_left⟩
    let s : c ⟶ b := homOfLE ⟨hu.trans (leOfHom f), hv.trans inf_le_right⟩
    exact ⟨_, (base E).map r, ⟨c, r, 𝟙 _, ⟨s, rfl⟩, (Category.id_comp _).symm⟩, hc⟩

private def step {a b : EmbeddedChart E} (f : a ⟶ b) {r s : ℕ} (h : r ≤ s) :
    a.level r ⟶ b.level s :=
  (envelope_restriction a b (leOfHom f).2 (leOfHom f).1 h).choose

private theorem step_over {a b : EmbeddedChart E} (f : a ⟶ b) {r s : ℕ} (h : r ≤ s) :
    Spec.map (CommRingCat.ofHom (step f h).ring) ≫ b.toAmbient s = a.toAmbient r :=
  (envelope_restriction a b (leOfHom f).2 (leOfHom f).1 h).choose_spec.1

private theorem step_id (a : EmbeddedChart E) (r : ℕ) :
    step (𝟙 a) (le_refl r) = 𝟙 (a.level r) := by
  apply (envelope_restriction a a le_rfl le_rfl le_rfl).unique (step_over _ _)
  exact (congrArg (· ≫ a.toAmbient r) (Spec.map_id _)).trans (Category.id_comp _)

private theorem step_comp {a b c : EmbeddedChart E} (f : a ⟶ b) (g : b ⟶ c)
    {r s t : ℕ} (h : r ≤ s) (k : s ≤ t) :
    step (f ≫ g) (h.trans k) = step f h ≫ step g k := by
  apply (envelope_restriction a c (leOfHom (f ≫ g)).2 (leOfHom (f ≫ g)).1 (h.trans k)).unique
    (step_over _ _)
  exact (congrArg (· ≫ c.toAmbient t) (Spec.map_comp (CommRingCat.ofHom (step g k).ring)
    (CommRingCat.ofHom (step f h).ring))).trans ((Category.assoc _ _ _).trans
      ((congrArg (Spec.map _ ≫ ·) (step_over g k)).trans (step_over f h)))

private def level (E : Embedding H) (n : ℕ) : EmbeddedChart E ⥤ Object H where
  obj a := a.level n
  map f := step f le_rfl
  map_id a := step_id a n
  map_comp f g := step_comp f g le_rfl le_rfl

/-- The precision tower at one embedded chart, in the opposite crystalline site. -/
@[expose] def tower (c : EmbeddedChart E) : ℕᵒᵖ ⥤ (Object H)ᵒᵖ where
  obj n := op (c.level n.unop)
  map f := (envelope_restriction c c le_rfl le_rfl (leOfHom f.unop)).choose.op
  map_id n := by exact congrArg Quiver.Hom.op (step_id c n.unop)
  map_comp f g := by exact congrArg Quiver.Hom.op (step_comp (𝟙 c) (𝟙 c) (leOfHom g.unop) (leOfHom f.unop))

private theorem comm {a b : EmbeddedChart E} (f : a ⟶ b) {i j : ℕᵒᵖ} (g : i ⟶ j) :
    ((level E i.unop).map f).op ≫ (tower a).map g =
      (tower b).map g ≫ ((level E j.unop).map f).op := by
  apply congrArg Quiver.Hom.op
  exact (step_comp (𝟙 a) f (leOfHom g.unop) le_rfl).symm.trans
    (step_comp f (𝟙 b) le_rfl (leOfHom g.unop))

private theorem covers (n : ℕ) :
    CoverPreserving ((base E).inducedTopology JX) (zariski H) (level E n) where
  cover_preserve {a S} hs := by
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense] at hs
    apply (GrothendieckTopology.mem_sInf _ _).2
    intro J hJ
    apply hJ
    intro p
    obtain ⟨x, hx, h⟩ := Object.restrict_pair (𝟙 ((level E n).obj a)) p
    obtain ⟨_, _, ⟨b, f, u, hf, _⟩, hb⟩ := hs x hx
    have hxb : x ∈ b.U.1 := leOfHom u hb
    obtain ⟨V, g, hg, hu, hv, hp, _⟩ := h b.U.1 b.V.1 hxb (b.over hxb)
    obtain ⟨l, hl⟩ := (envelope_open (step f (le_refl n)) (step_over _ _)).2 g hg hv hu
    exact ⟨V, g, ⟨b, f, l, hf, hl.symm⟩, hg, hp⟩

private theorem compatible (n : ℕ) :
    CompatiblePreserving (zariski H) (level E n) where
  compatible Y {a T x} hx {b c X} f g {d e} hd he eq := by
    let S : Sieve X := {
      arrows := fun {W} l ↦ ∃ (p : EmbeddedChart E) (r : p ⟶ b) (s : p ⟶ c) (k : W ⟶ (level E n).obj p),
        k ≫ (level E n).map r = l ≫ f ∧ k ≫ (level E n).map s = l ≫ g
      downward_closed := by
        rintro W Z l ⟨p, r, s, k, h, h'⟩ m
        exact ⟨p, r, s, m ≫ k, by rw [Category.assoc, h, Category.assoc],
          by rw [Category.assoc, h', Category.assoc]⟩ }
    have hs : S ∈ zariski H X := by
      apply (GrothendieckTopology.mem_sInf _ _).2
      intro J hJ
      apply hJ
      intro y
      obtain ⟨z, hz, hl⟩ := Object.restrict_pair f y
      obtain ⟨p, hp, hu, hv⟩ := within E (U := b.U.1 ⊓ c.U.1) ⟨f.openLE hz, g.openLE hz⟩
        (V := b.V.1 ⊓ c.V.1) ⟨b.over (f.openLE hz), c.over (g.openLE hz)⟩
      let r : p ⟶ b := homOfLE ⟨hu.trans inf_le_left, hv.trans inf_le_left⟩
      let s : p ⟶ c := homOfLE ⟨hu.trans inf_le_right, hv.trans inf_le_right⟩
      obtain ⟨V, v, h, hu', hv', _, Z, l, k, hZ, hy, hk⟩ := hl p.U.1 p.V.1 hp (p.over hp)
      obtain ⟨m, hm⟩ := (envelope_open (step r (le_refl n)) (step_over _ _)).2 v h hv' hu'
      have h₁ : (k ≫ m) ≫ (level E n).map r = l ≫ f :=
        (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hm).trans hk)
      have : Mono ((level E n).map e) := (envelope_open (step e (le_refl n)) (step_over _ _)).1
      refine ⟨Z, l, ⟨p, r, s, k ≫ m, h₁, (cancel_mono ((level E n).map e)).mp ?_⟩, hZ, hy⟩
      erw [Category.assoc, ← Functor.map_comp, Subsingleton.elim (s ≫ e) (r ≫ d), Functor.map_comp,
        ← Category.assoc, h₁, Category.assoc, eq, Category.assoc]
    apply ((isSheaf_iff_isSheaf_of_type _ _).1 Y.property S hs).isSeparatedFor.ext
    rintro W l ⟨p, r, s, k, h, h'⟩
    have hco := hx r s hd he (Subsingleton.elim _ _)
    change Y.obj.map ((level E n).map r).op _ = Y.obj.map ((level E n).map s).op _ at hco
    have heq {Z : Object H} (d : X ⟶ Z) (u : (level E n).obj p ⟶ Z) (hd : k ≫ u = l ≫ d)
        (v : Y.obj.obj (op Z)) : Y.obj.map l.op (Y.obj.map d.op v) = Y.obj.map k.op (Y.obj.map u.op v) :=
      ConcreteCategory.congr_hom ((Y.obj.map_comp d.op l.op).symm.trans
        ((congrArg Y.obj.map (congrArg Quiver.Hom.op hd.symm)).trans (Y.obj.map_comp u.op k.op))) v
    exact (heq f _ h _).trans ((congrArg (Y.obj.map k.op) hco).trans (heq g _ h' _).symm)

private instance cont (n : ℕ) :
    (level E n).IsContinuous ((base E).inducedTopology JX) (zariski H) :=
  Functor.isContinuous_of_coverPreserving (compatible n) (covers n)

section
variable (V : Type*) [Category* V] [Abelian V] [HasLimitsOfSize.{u+1,u+1} V]
private def rawObj (E : Embedding H) (Y : (Sheaf (zariski H) V)) : ℕᵒᵖ ⥤ Sheaf ((base E).inducedTopology JX) V where
  obj i := ((level E i.unop).sheafPushforwardContinuous V ((base E).inducedTopology JX) (zariski H)).obj Y
  map {i j} g := ⟨{
    app a := Y.obj.map ((tower a.unop).map g)
    naturality := by
      intro a b f
      exact (Y.obj.map_comp _ _).symm.trans
        ((congrArg Y.obj.map (comm f.unop g)).trans (Y.obj.map_comp _ _)) }⟩
  map_id i := by
    ext a : 3
    exact (congrArg Y.obj.map ((tower a.unop).map_id i)).trans (Y.obj.map_id _)
  map_comp g h := by
    ext a : 3
    exact (congrArg Y.obj.map ((tower a.unop).map_comp g h)).trans (Y.obj.map_comp _ _)

private def raw (E : Embedding H) : (Sheaf (zariski H) V) ⥤ ℕᵒᵖ ⥤ Sheaf ((base E).inducedTopology JX) V where
  obj Y := rawObj V E Y
  map f := {
    app i := ((level E i.unop).sheafPushforwardContinuous V ((base E).inducedTopology JX) (zariski H)).map f
    naturality := by
      intro i j g
      ext a : 3
      exact f.hom.naturality ((tower a.unop).map g) }
  map_id Y := by
    ext i : 2
    exact ((level E i.unop).sheafPushforwardContinuous V ((base E).inducedTopology JX) (zariski H)).map_id _
  map_comp f g := by
    ext i : 2
    exact ((level E i.unop).sheafPushforwardContinuous V ((base E).inducedTopology JX) (zariski H)).map_comp _ _

private def restrict (E : Embedding H) : (ℕᵒᵖ ⥤ (Sheaf JX V)) ⥤ ℕᵒᵖ ⥤ Sheaf ((base E).inducedTopology JX) V :=
  (Functor.whiskeringRight _ _ _).obj ((base E).sheafPushforwardContinuous V ((base E).inducedTopology JX) JX)

private instance restrictEquiv (E : Embedding H) : (restrict V E).IsEquivalence := by
  unfold restrict
  infer_instance

private theorem extend (E : Embedding H) :
    ∃ P : (Sheaf (zariski H) V) ⥤ ℕᵒᵖ ⥤ (Sheaf JX V), Nonempty (P ⋙ restrict V E ≅ raw V E) := by
  let e := (restrict V E).asEquivalence
  exact ⟨raw V E ⋙ e.inverse, ⟨Functor.isoWhiskerLeft (raw V E) e.counitIso ≪≫
    (raw V E).rightUnitor⟩⟩

private theorem rawCone (E : Embedding H) (R : (Sheaf (zariski H) V) ⥤ (Sheaf JX V))
    (t : ∀ (Y : (Sheaf (zariski H) V)) (X : Object H), (R.obj Y).obj.obj (op X.chart.U.1) ⟶ Y.obj.obj (op X))
    (hx : ∀ (Y : (Sheaf (zariski H) V)) {X X' : Object H} (f : X ⟶ X'),
      (R.obj Y).obj.map (homOfLE f.openLE).op ≫ t Y X = t Y X' ≫ Y.obj.map f.op)
    (hy : ∀ {Y Y' : (Sheaf (zariski H) V)} (v : Y ⟶ Y') (X : Object H),
      (R.map v).hom.app _ ≫ t Y' X = t Y X ≫ v.hom.app _) :
    ∃ r : (R ⋙ Functor.const ℕᵒᵖ) ⋙ restrict V E ⟶ raw V E,
      ∀ Y i (a : EmbeddedChart E), ((r.app Y).app i).hom.app (op a) = t Y (a.level i.unop) := by
  let u (Y : (Sheaf (zariski H) V)) (i : ℕᵒᵖ) :
      (((R ⋙ Functor.const ℕᵒᵖ) ⋙ restrict V E).obj Y).obj i ⟶ ((raw V E).obj Y).obj i := ⟨{
    app a := t Y (a.unop.level i.unop)
    naturality := fun _ _ f ↦ hx Y (step f.unop (le_refl i.unop)) }⟩
  have hn (Y : (Sheaf (zariski H) V)) {i j : ℕᵒᵖ} (g : i ⟶ j) :
      (((R ⋙ Functor.const ℕᵒᵖ) ⋙ restrict V E).obj Y).map g ≫ u Y j =
        u Y i ≫ ((raw V E).obj Y).map g := by
    apply (sheafToPresheaf _ _).map_injective
    apply NatTrans.ext
    funext a
    let f := ((tower a.unop).map g).unop
    have h := hx Y f
    have id : (homOfLE f.openLE).op = 𝟙 (op a.unop.U.1) := Subsingleton.elim _ _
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
  exact hy v (a.unop.level i.unop)

private def chartSections (a : EmbeddedChart E) : (Sheaf JX V) ⥤ V :=
  sheafToPresheaf JX V ⋙ (evaluation _ _).obj (op a.U.1)

private def read (P : (Sheaf (zariski H) V) ⥤ ℕᵒᵖ ⥤ (Sheaf JX V)) (m : P ⋙ restrict V E ≅ raw V E)
    (a : EmbeddedChart E) :
    P ⋙ (Functor.whiskeringRight _ _ _).obj (chartSections V a) ≅
      sheafToPresheaf (zariski H) V ⋙ (Functor.whiskeringLeft _ _ _).obj (tower a) :=
  Functor.isoWhiskerRight m ((Functor.whiskeringRight _ _ _).obj
    (sheafToPresheaf ((base E).inducedTopology JX) V ⋙ (evaluation _ _).obj (op a)))


private theorem additive (P : Sheaf (zariski H) V ⥤ ℕᵒᵖ ⥤ Sheaf JX V)
    (m : P ⋙ restrict V E ≅ raw V E) : P.Additive := by
  constructor
  intro X Y f g
  apply (restrict V E).map_injective
  apply (cancel_mono (m.hom.app Y)).mp
  have hr : (raw V E).map (f + g) = (raw V E).map f + (raw V E).map g := by
    ext i : 4
    rfl
  have hs : (restrict V E).map (P.map f + P.map g) =
      (restrict V E).map (P.map f) + (restrict V E).map (P.map g) := by
    ext i : 4
    rfl
  refine (m.hom.naturality (f + g)).trans ?_
  erw [hr, hs, Preadditive.comp_add, Preadditive.add_comp, m.hom.naturality f, m.hom.naturality g]

/-- Paper: GB §6.2, p. 35. The restriction of sheaves to all finite
envelopes, with the maps of the direct image cone and compatible chart
identifications. The latter are natural in sheaves and in precision. -/
theorem evaluate (E : Embedding H) (R : Sheaf (zariski H) V ⥤ Sheaf JX V)
    (t : ∀ (Y : Sheaf (zariski H) V) (X : Object H), (R.obj Y).obj.obj (op X.chart.U.1) ⟶ Y.obj.obj (op X))
    (hx : ∀ (Y : Sheaf (zariski H) V) {X X' : Object H} (f : X ⟶ X'),
      (R.obj Y).obj.map (homOfLE f.openLE).op ≫ t Y X = t Y X' ≫ Y.obj.map f.op)
    (hy : ∀ {Y Y' : Sheaf (zariski H) V} (v : Y ⟶ Y') (X : Object H),
      (R.map v).hom.app _ ≫ t Y' X = t Y X ≫ v.hom.app _) :
    ∃ (P : Sheaf (zariski H) V ⥤ ℕᵒᵖ ⥤ Sheaf JX V) (_ : P.Additive)
      (ρ : R ⋙ Functor.const ℕᵒᵖ ⟶ P)
      (b : ∀ a : EmbeddedChart E, P ⋙ (Functor.whiskeringRight _ _ _).obj
        (sheafToPresheaf JX V ⋙ (evaluation _ _).obj (op a.U.1)) ≅
        sheafToPresheaf (zariski H) V ⋙ (Functor.whiskeringLeft _ _ _).obj (tower a)),
      (∀ Y i a, ((ρ.app Y).app i).hom.app (op a.U.1) ≫ ((b a).hom.app Y).app i =
        t Y (a.level i.unop)) ∧
      ∀ (Y : Sheaf (zariski H) V) (a d : EmbeddedChart E) (hv : a.V.1 ≤ d.V.1)
        (hu : a.U.1 ≤ d.U.1) (n : ℕ),
        ((P.obj Y).obj (op n)).obj.map (homOfLE hu).op ≫ ((b a).hom.app Y).app (op n) =
          ((b d).hom.app Y).app (op n) ≫ Y.obj.map
            (envelope_restriction a d hv hu (le_refl n)).choose.op := by
  obtain ⟨P, ⟨m⟩⟩ := extend V E
  obtain ⟨r, hr⟩ := rawCone V E R t hx hy
  let T := (Functor.whiskeringRight (Sheaf (zariski H) V) _ _).obj (restrict V E)
  let ρ : R ⋙ Functor.const ℕᵒᵖ ⟶ P := T.preimage (r ≫ m.inv)
  refine ⟨P, additive V P m, ρ, read V P m, ?_, ?_⟩
  · intro Y i a
    have h : T.map ρ ≫ m.hom = r := by
      erw [Functor.map_preimage, Category.assoc, m.inv_hom_id, Category.comp_id]
    have d := NatTrans.congr_app (NatTrans.congr_app h Y) i
    exact (NatTrans.congr_app (congrArg (fun f ↦ f.hom) d) (op a)).trans (hr Y i a)
  · intro Y a d hv hu n
    exact ((m.hom.app Y).app (op n)).hom.naturality (homOfLE (show a ≤ d from ⟨hu, hv⟩)).op

end

section

variable {V : Type*} [Category* V] [Abelian V]

/-- A map of Zariski sheaves is determined on embedded charts. -/
theorem ext (E : Embedding H) {P Q : Sheaf JX V} {f g : P ⟶ Q}
    (h : ∀ a : EmbeddedChart E, f.hom.app (op a.U.1) = g.hom.app (op a.U.1)) : f = g := by
  apply Sheaf.hom_ext
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := base E) (ℱ' := Q)).symm.injective
  exact NatTrans.ext (funext fun a ↦ h a.unop)

/-- Glue an isomorphism of complexes of towers from the simultaneous
chart, precision and differential squares. -/
theorem glue (E : Embedding H) (C D : CochainComplex (ℕᵒᵖ ⥤ Sheaf JX V) ℕ)
    (e : ∀ (a : EmbeddedChart E) n k,
      ((C.X k).obj n).obj.obj (op a.U.1) ≅ ((D.X k).obj n).obj.obj (op a.U.1))
    (hr : ∀ (a b : EmbeddedChart E) (_ : a.V.1 ≤ b.V.1) (h : a.U.1 ≤ b.U.1) n k,
      ((C.X k).obj n).obj.map (homOfLE h).op ≫ (e a n k).hom =
        (e b n k).hom ≫ ((D.X k).obj n).obj.map (homOfLE h).op)
    (hn : ∀ (a : EmbeddedChart E) {n m} (g : n ⟶ m) k,
      ((C.X k).map g).hom.app (op a.U.1) ≫ (e a m k).hom =
        (e a n k).hom ≫ ((D.X k).map g).hom.app (op a.U.1))
    (hd : ∀ (a : EmbeddedChart E) n k,
      (e a n k).hom ≫ ((D.d k (k+1)).app n).hom.app (op a.U.1) =
        ((C.d k (k+1)).app n).hom.app (op a.U.1) ≫ (e a n (k+1)).hom) :
    ∃ u : C ≅ D, ∀ (a : EmbeddedChart E) n k,
      ((u.hom.f k).app n).hom.app (op a.U.1) = (e a n k).hom := by
  let i (n : ℕᵒᵖ) (k : ℕ) : (base E).op ⋙ ((C.X k).obj n).obj ≅ (base E).op ⋙ ((D.X k).obj n).obj :=
    NatIso.ofComponents (fun a ↦ e a.unop n k)
      (fun f ↦ hr _ _ (leOfHom f.unop).2 (leOfHom f.unop).1 n k)
  let v (n : ℕᵒᵖ) (k : ℕ) : (C.X k).obj n ≅ (D.X k).obj n :=
    Functor.IsCoverDense.sheafIso (G := base E) (i n k)
  have h (a : EmbeddedChart E) n k : (v n k).hom.hom.app (op a.U.1) = (e a n k).hom :=
    NatTrans.congr_app (Functor.IsCoverDense.sheafHom_restrict_eq (G := base E)
      (ℱ' := (D.X k).obj n) (i n k).hom) (op a)
  have hv (k : ℕ) {n m} (g : n ⟶ m) :
      (C.X k).map g ≫ (v m k).hom = (v n k).hom ≫ (D.X k).map g := by
    apply ext E
    intro a
    change _ ≫ (v m k).hom.hom.app _ = (v n k).hom.hom.app _ ≫ _
    rw [h, h]
    exact hn a g k
  let w (k : ℕ) := NatIso.ofComponents (fun n ↦ v n k) (fun g ↦ hv k g)
  refine ⟨HomologicalComplex.Hom.isoOfComponents w ?_, h⟩
  rintro k _ (rfl : k + 1 = _)
  apply NatTrans.ext
  funext n
  apply ext E
  intro a
  change (v n k).hom.hom.app _ ≫ _ = _ ≫ (v n (k+1)).hom.hom.app _
  rw [h, h]
  exact hd a n k

end
end Masullo.GlobalCris.Envelope
