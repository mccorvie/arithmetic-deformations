module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.Hyperdescent
public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
import Masullo.PartI.Chapter3.EtaleDescent.Global.Fubini
import Masullo.PartI.Chapter3.EtaleDescent.Global.Restriction
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! Theorem I.3.2.1.4, p. 84.

The normalized comparison is an input. To prove that the *given* augmentation
represents coherent cones, we track postcomposition by the same arrow throughout.

* `single_post` applies the walking arrow comparison to the diagonal, where
  the normalized comparison detects a weak equivalence.
* `post_of_diagonal` lifts this bijection to double diagrams. Restriction is
  bijective on the source by evaluation at the terminal simplex. On the target
  only injectivity is needed. We prove it by the ordinal sum argument of
  `Sec7i_Restriction`, using `Higher.ordinalSum` and a common extra vertex.
* `family_post` uses the walking arrow again, with the other simplex degree
  as a parameter. This identifies the map on coherent cones induced by the
  levelwise totalized augmentation. Full faithfulness on constants gives
  the specified homotopy limit cone. -/

noncomputable section
namespace Masullo.ADII.Descent
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Higher Higher.IAlgebra

section ConeComparison
open Coherent
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Weak" => weakEquivalences
local notation:max "V[" P "," J "]" => diagramEquivalences P J

private def zeroSimplex : Δ ⥤ Δ := (Functor.const Δ).obj (⦋0⦌ : Δ)

private def terminate : 𝟭 Δ ⟶ zeroSimplex where
  app j := SimplexCategory.isTerminalZero.from j
  naturality _ _ _ := SimplexCategory.isTerminalZero.hom_ext _ _

section Localization
open Localization.Construction

variable {C D J : Type*} [Category* C] [Category* D] [Category* J]
  {P : MorphismProperty C} {R : MorphismProperty D}

private def constant (P : MorphismProperty C) (J : Type*) [Category* J]
    {X Y : C} (f : P.Q.obj X ⟶ P.Q.obj Y) :
    V[P,J].Q.obj ((Functor.const J).obj X) ⟶ V[P,J].Q.obj ((Functor.const J).obj Y) :=
  push (Functor.const J) (W := P) (V := V[P,J]) (fun _ _ _ h _ ↦ h) f

private def constIso (P : MorphismProperty C) (J : Type*) [Category* J] :
    P.Q ⋙ derivedConst P J ≅ Functor.const J ⋙ V[P,J].Q :=
  eqToIso (fac _ (const_inverts P J))

-- Relate the strict endpoints used by push to those in IsHomotopyLimit.
private lemma constant_fac {X Y : C} (f : P.Q.obj X ⟶ P.Q.obj Y) :
    (constIso P J).hom.app X ≫ constant P J f =
      (derivedConst P J).map f ≫ (constIso P J).hom.app Y := by
  unfold constant
  have step {A B : C} (g : A ⟶ B) :
      (constIso P J).hom.app A ≫ V[P,J].Q.map ((Functor.const J).map g) =
        (derivedConst P J).map (P.Q.map g) ≫ (constIso P J).hom.app B :=
    ((constIso P J).hom.naturality g).symm
  induction f using hom_induction_fixed_source with
  | id =>
    erw [← P.Q.map_id X, push_map, step]
  | comp_map g f h =>
    erw [push_comp, push_map, ← Category.assoc, h, Category.assoc, step, Functor.map_comp,
      Category.assoc]
  | comp_wInv g hg f h =>
    have : IsIso (V[P,J].Q.map ((Functor.const J).map g)) := V[P,J].Q_inverts _ (fun _ ↦ hg)
    apply (cancel_mono (V[P,J].Q.map ((Functor.const J).map g))).mp
    erw [Category.assoc, Category.assoc, step, ← Category.assoc _ _ ((constIso P J).hom.app _),
      ← Functor.map_comp]
    erw [← push_map (Functor.const J) (W := P) (V := V[P,J]) (fun _ _ _ h _ ↦ h),
      ← push_comp, Category.assoc, ← wIso_hom g hg, wInv, Iso.inv_hom_id, Category.comp_id]
    exact h

private lemma limit_iff {X : J ⥤ C} {A : C} :
    IsHomotopyLimit P X A ↔
    ∃ c : V[P,J].Q.obj ((Functor.const J).obj A) ⟶ V[P,J].Q.obj X,
      ∀ B : C, Function.Bijective (fun f : P.Q.obj B ⟶ P.Q.obj A ↦ constant P J f ≫ c) := by
  let e := constIso P J
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.inv.app A ≫ c, fun B ↦ ?_⟩
    erw [← Function.Bijective.of_comp_iff'
      ((e.app B).symm.homFromEquiv (Z := V[P,J].Q.obj X)).bijective]
    simpa only [Function.comp_def, Iso.homFromEquiv_apply, Iso.symm_inv, Iso.app_hom,
      e, reassoc_of% constant_fac, Iso.hom_inv_id_app_assoc] using hc B
  · rintro ⟨c, hc⟩
    refine ⟨e.hom.app A ≫ c, fun B ↦ ?_⟩
    simpa only [Function.comp_def, Iso.homFromEquiv_apply, Iso.symm_inv, Iso.app_hom,
      e, reassoc_of% constant_fac] using
      ((e.app B).symm.homFromEquiv (Z := V[P,J].Q.obj X)).bijective.comp (hc B)

private lemma constant_natural (F : C ⥤ D) (h : P ≤ R.inverseImage F)
    {A B : C} (f : P.Q.obj A ⟶ P.Q.obj B) :
    push ((Functor.whiskeringRight J C D).obj F) (W := V[P,J]) (V := V[R,J])
      (fun _ _ _ hf j ↦ h _ (hf j)) (constant P J f) ≫
      V[R,J].Q.map (Functor.constComp J B F).hom =
    V[R,J].Q.map (Functor.constComp J A F).hom ≫ constant R J (push F h f) := by
  let u : Functor.const J ⋙ (Functor.whiskeringRight J C D).obj F ⟶ F ⋙ Functor.const J :=
    { app X := (Functor.constComp J X F).hom
      naturality := fun _ _ g ↦ NatTrans.ext (funext fun _ ↦
        (Category.comp_id (F.map g)).trans (Category.id_comp _).symm) }
  unfold constant
  erw [push_push, push_push]
  exact push_nat _ _ u f

-- Transport the representing cone along a relative equivalence. Below this
-- trades a single product parameter for a family indexed by the walking arrow.
private lemma transport (e : D ≌ C) (l : R ≤ P.inverseImage e.functor)
    (r : P ≤ R.inverseImage e.inverse) {X : J ⥤ C} {Y : J ⥤ D} {A : C} {B : D}
    (a : e.inverse.obj A ≅ B) (x : X ⋙ e.inverse ≅ Y)
    (h : IsHomotopyLimit R Y B) : IsHomotopyLimit P X A := by
  obtain ⟨c, hc⟩ := limit_iff.mp h
  let F := e.inverse
  let G := (Functor.whiskeringRight J C D).obj F
  have s : V[P,J] ≤ V[R,J].inverseImage G := fun _ _ _ hf j ↦ r _ (hf j)
  have b (Z : C) : Function.Bijective (fun g :
      V[P,J].Q.obj ((Functor.const J).obj Z) ⟶ V[P,J].Q.obj X ↦ push G s g) :=
    push_equivalence (W := V[R,J]) (V := V[P,J]) e.congrRight
      (fun _ _ _ hf j ↦ l _ (hf j)) s _ _
  let k (Z : C) := V[R,J].Q.mapIso (Functor.constComp J Z F)
  let t := R.Q.mapIso a
  let m := V[R,J].Q.mapIso x
  obtain ⟨d, hd⟩ := (b A).surjective ((k A).hom ≫ constant R J t.hom ≫ c ≫ m.inv)
  refine limit_iff.mpr ⟨d, fun Z ↦ ?_⟩
  apply (Function.Bijective.of_comp_iff' (b Z) _).mp
  have q := (Iso.homCongr (k Z).symm m.symm).bijective.comp
    ((hc (F.obj Z)).comp (t.homToEquiv.bijective.comp (push_equivalence e l r Z A)))
  refine Eq.mp (congrArg Function.Bijective (show _ = _ from ?_)) q
  funext f
  dsimp only at hd
  simp only [Function.comp_def, Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom, Iso.homToEquiv_apply]
  erw [push_comp, hd, ← Category.assoc (push G s _), constant_natural F r]
  unfold constant
  erw [push_comp]
  simp only [Category.assoc]
  rfl

-- The unit at a constant diagram is the identity, even after localization.
private lemma constant_bijective (P : MorphismProperty C) (X Y : C) :
    Function.Bijective (fun f : P.Q.obj X ⟶ P.Q.obj Y ↦ constant P Δ f) := by
  let ev := (evaluation Δ C).obj ⦋0⦌
  have he : V[P,Δ] ≤ P.inverseImage ev := fun _ _ _ hf ↦ hf ⦋0⦌
  let u : 𝟭 (Δ ⥤ C) ⟶ ev ⋙ Functor.const Δ :=
    { app F := Functor.whiskerRight terminate F ≫ (Functor.constComp Δ ⦋0⦌ F).hom
      naturality := by
        intro F G f
        ext j : 2
        erw [NatTrans.comp_app, NatTrans.comp_app, Functor.constComp_hom_app, Category.comp_id,
          NatTrans.comp_app, NatTrans.comp_app, Functor.constComp_hom_app, Category.comp_id]
        exact (f.naturality _).symm }
  have hu (Z : C) : u.app ((Functor.const Δ).obj Z) = 𝟙 _ :=
    NatTrans.ext (funext fun _ ↦ Category.id_comp (𝟙 Z))
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨push ev he, fun f ↦ ?_, fun f ↦ ?_⟩
  · unfold constant
    erw [push_push]
    exact push_identity P f
  · have h := push_nat (F := 𝟭 (Δ ⥤ C)) (G := ev ⋙ Functor.const Δ)
      (W := V[P,Δ]) (V := V[P,Δ]) (fun _ _ _ hf ↦ hf) (fun _ _ _ hf _ ↦ hf ⦋0⦌) u f
    erw [hu, hu, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp, push_identity] at h
    dsimp only [constant]
    erw [push_push]
    exact h.symm

private lemma limit_of_post {A : C} {X : Δ ⥤ C} (c : (Functor.const Δ).obj A ⟶ X)
    (h : ConeEquivalence P c) : IsHomotopyLimitCone P c := by
  intro B
  let b := ((constIso P Δ).app B).symm.homFromEquiv (Z := V[P,Δ].Q.obj X)
  have k := b.bijective.comp ((h B).comp (constant_bijective P B A))
  refine Eq.mp (congrArg Function.Bijective (show _ = _ from ?_)) k
  funext f
  simp only [b, Function.comp_def, Iso.homFromEquiv_apply, Iso.symm_inv, Iso.app_hom]
  erw [← Category.assoc, constant_fac, Category.assoc]
  exact congrArg (fun g ↦ (derivedConst P Δ).map f ≫ g ≫ V[P,Δ].Q.map c)
    (eqToHom_app (fac _ (const_inverts P Δ)) A)

end Localization

section Arrow
local notation "I" => Fin 2
local notation "VΔ" => diagramEquivalences weakEquivalences Δ

variable {M : DiscreteModel}

private lemma weak_id (A : IAlgebra) : weakEquivalences (𝟙 A) := by
  change QuasiIso (underlying.map (𝟙 A))
  rw [underlying.map_id]
  infer_instance

private lemma single_post (T : Totalization M) {X Y : Δ ⥤ CommAlgCat.{0} Sh} (g : X ⟶ Y)
    (hg : QuasiIso (normalizeMap g)) :
    ConeEquivalence weakEquivalences (Functor.whiskerRight g M.embed) := by
  let := hasInitial_algebra M
  have hi := weakEquivalences.Q_inverts _ ((total_weak_iff T g).mpr hg)
  intro B
  exact (arrow_limit_iff weakEquivalences initialIsInitial (weak_id _)
    (totalization_limit_small T I (ComposableArrows.mk₁ g)) B).mp
    (asIso (weakEquivalences.Q.map (T.total.map g))).homToEquiv.bijective

-- After embedding and flipping, the inner simplex degree indexes the limit,
-- and the outer simplex degree indexes the family.
private def family (M : DiscreteModel) :
    (Δ ⥤ Δ ⥤ CommAlgCat.{0} Sh) ⥤ Δ ⥤ Δ ⥤ IAlgebra :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj M.embed) ⋙
    flipFunctor _ _ _

-- Apply the family property to both ends and their comparison simultaneously.
private lemma arrow_limit (T : Totalization M) (F : I ⥤ Δ ⥤ Δ ⥤ CommAlgCat.{0} Sh) :
    IsHomotopyLimit V[VΔ,I] (F ⋙ family M).flip
      (F ⋙ (Functor.whiskeringRight _ _ _).obj T.total) := by
  let e : (I × Δ ⥤ IAlgebra) ≌ (I ⥤ Δ ⥤ IAlgebra) := Functor.currying.symm
  refine transport (P := V[VΔ,I]) (R := V[Weak,I × Δ]) e
    (fun _ _ _ hf i j ↦ hf (i, j)) (fun _ _ _ hf j ↦ hf j.1 j.2) ?_ ?_
    (totalization_limit_small T _ (Functor.uncurry.obj F))
  · refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
    intro a b f
    exact (Category.comp_id _).trans ((T.total.map_comp _ _).symm.trans (Category.id_comp _).symm)
  · refine NatIso.ofComponents (fun d ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_) ?_
    · intro a b f
      exact (Category.comp_id _).trans ((M.embed.map_comp _ _).symm.trans (Category.id_comp _).symm)
    · intro a b f
      exact NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

private lemma family_post (T : Totalization M) {X Y : Δ ⥤ Δ ⥤ CommAlgCat.{0} Sh} (g : X ⟶ Y)
    (h : ∀ B : IAlgebra, Function.Bijective (fun f :
      V[VΔ,Δ].Q.obj ((Functor.const Δ).obj ((Functor.const Δ).obj B)) ⟶
      V[VΔ,Δ].Q.obj ((family M).obj X) ↦ f ≫ V[VΔ,Δ].Q.map ((family M).map g))) :
    ConeEquivalence weakEquivalences (Functor.whiskerRight g T.total) := by
  let := hasInitial_algebra M
  intro B
  exact (arrow_limit_iff (VΔ) initialIsInitial (fun _ ↦ weak_id _)
    (arrow_limit T (ComposableArrows.mk₁ g)) ((Functor.const Δ).obj B)).mpr (h B)

end Arrow

section Prefix
open SimplexCategory
local notation "row" => Higher.ordinalSum.obj
local notation "ι₁" => Higher.firstBlock
local notation "ι₂" => Higher.secondBlock

@[reassoc] private lemma keep (p : Δ) {i j : Δ} (g : i ⟶ j) :
    ι₁ p i ≫ (row p).map g = ι₁ p j := by
  simpa only [ordinalSum.map_id, NatTrans.id_app, Category.id_comp] using
    firstBlock_map (𝟙 p) g

@[reassoc] private lemma move (p : Δ) {i j : Δ} (g : i ⟶ j) :
    ι₂ p i ≫ (row p).map g = g ≫ ι₂ p j := by
  simpa only [ordinalSum.map_id, NatTrans.id_app, Category.id_comp] using
    secondBlock_map (𝟙 p) g

private def front (p : Δ) : (Functor.const Δ).obj p ⟶ row p where
  app := ι₁ p
  naturality _ _ f := (Category.id_comp _).trans (keep p f).symm

private def tail (p : Δ) : 𝟭 Δ ⟶ row p where
  app := ι₂ p
  naturality _ _ f := (move p f).symm

-- Collapse the added vertex to the last vertex of the fixed prefix.
private def collapse (p : Δ) : (row p).obj ⦋0⦌ ⟶ p :=
  Hom.mk { toFun i := ⟨min p.len i.val, by omega⟩
           monotone' := fun _ _ hij ↦ min_le_min_left p.len (Fin.le_def.mp hij) }

-- In p + ([0] + j), identify the middle vertex with the last vertex of p.
private def glue (p j : Δ) : (row p).obj ((row ⦋0⦌).obj j) ⟶ (row p).obj j :=
  Hom.mk {
    toFun i := ⟨if i.val ≤ p.len then i.val else i.val - 1, by
      have hi := i.isLt
      simp only [ordinalSum_obj, len_mk] at hi ⊢
      split <;> omega⟩
    monotone' := by
      intro i k hik
      simp only [Fin.le_def] at hik ⊢
      split <;> split <;> omega }

private lemma val_comp {a b c : Δ} (f : a ⟶ b) (g : b ⟶ c) (i) :
    (f ≫ g).toOrderHom i = g.toOrderHom (f.toOrderHom i) := rfl

private lemma prefix_collapse (p : Δ) : ι₁ p ⦋0⦌ ≫ collapse p = 𝟙 _ := by
  apply Hom.ext
  ext i
  change min p.len ((ι₁ p ⦋0⦌).toOrderHom i).val = i.val
  rw [firstBlock_val, min_eq_right (Nat.le_of_lt_succ i.isLt)]

private lemma glue_val (p j : Δ) (i) :
    ((glue p j).toOrderHom i).val = if i.val ≤ p.len then i.val else i.val - 1 := rfl

private lemma glue_prefix (p j : Δ) :
    ι₁ p _ ≫ glue p j = ι₁ p j := by
  apply Hom.ext
  ext i
  simp only [val_comp, glue_val, firstBlock_val,
    ite_eq_left (Nat.le_of_lt_succ i.isLt)]

@[reassoc] private lemma glue_vertex (p j : Δ) :
    ι₁ ⦋0⦌ j ≫ ι₂ p _ ≫ glue p j = ι₂ p ⦋0⦌ ≫ collapse p ≫ ι₁ p j := by
  apply Hom.ext_zero_left
  apply Fin.ext
  simp only [val_comp, glue_val, firstBlock_val, secondBlock_val,
    Fin.val_zero, add_zero, Nat.not_succ_le_self, ↓reduceIte, Nat.add_sub_cancel]
  change p.len = min p.len ((ι₂ p ⦋0⦌).toOrderHom 0).val
  rw [secondBlock_val, min_eq_left (by omega)]

@[reassoc] private lemma glue_tail (p j : Δ) :
    ι₂ ⦋0⦌ j ≫ ι₂ p _ ≫ glue p j = ι₂ p j := by
  apply Hom.ext
  ext i
  simp only [val_comp, glue_val, secondBlock_val]
  split <;> omega

private lemma glue_natural (p : Δ) {i j : Δ} (g : i ⟶ j) :
    (row p).map ((row ⦋0⦌).map g) ≫ glue p j = glue p i ≫ (row p).map g := by
  apply ordinalSum_hom_ext
  · rw [keep_assoc, ← Category.assoc, glue_prefix, glue_prefix, keep]
  · apply ordinalSum_hom_ext
    · rw [move_assoc, keep_assoc, glue_vertex, glue_vertex_assoc, keep]
    · rw [move_assoc, move_assoc, glue_tail, glue_tail_assoc, move]

private lemma map_tail_glue (p j : Δ) :
    (row p).map (ι₂ ⦋0⦌ j) ≫ glue p j = 𝟙 _ := by
  apply ordinalSum_hom_ext
  · rw [keep_assoc, glue_prefix, Category.comp_id]
  · rw [move_assoc, glue_tail, Category.comp_id]

private lemma map_prefix_glue (p j : Δ) :
    (row p).map (ι₁ ⦋0⦌ j) ≫ glue p j = collapse p ≫ ι₁ p j := by
  apply ordinalSum_hom_ext
  · rw [keep_assoc, glue_prefix, ← Category.assoc, prefix_collapse, Category.id_comp]
  · rw [move_assoc, glue_vertex]

end Prefix

local notation "K" => SimplexCategory × SimplexCategory

section Joint

-- Append the same simplex at both places of a pair.
private def appendBoth : K ⥤ Δ ⥤ K where
  obj p := (ordinalSum.obj p.1).prod' (ordinalSum.obj p.2)
  map f := NatTrans.prod' (ordinalSum.map f.1) (ordinalSum.map f.2)
  map_id p := NatTrans.ext (funext fun j ↦ _root_.Prod.ext
    (NatTrans.congr_app (ordinalSum.map_id p.1) j)
    (NatTrans.congr_app (ordinalSum.map_id p.2) j))
  map_comp f g := NatTrans.ext (funext fun j ↦ _root_.Prod.ext
    (NatTrans.congr_app (ordinalSum.map_comp f.1 g.1) j)
    (NatTrans.congr_app (ordinalSum.map_comp f.2 g.2) j))

private def fromPair : Functor.const Δ ⟶ appendBoth where
  app p := NatTrans.prod' (front p.1) (front p.2)
  naturality p q f := by
    have e {a b : Δ} (u : a ⟶ b) (j : Δ) :
        u ≫ firstBlock b j = firstBlock a j ≫ (ordinalSum.map u).app j := by
      simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
        (firstBlock_map u (𝟙 j)).symm
    exact NatTrans.ext (funext fun j ↦ _root_.Prod.ext (e f.1 j) (e f.2 j))

private def fromDiag : (Functor.const K).obj (Functor.diag Δ) ⟶ appendBoth where
  app p := NatTrans.prod' (tail p.1) (tail p.2)
  naturality p q f := by
    have e {a b : Δ} (u : a ⟶ b) (j : Δ) :
        𝟙 j ≫ secondBlock b j = secondBlock a j ≫ (ordinalSum.map u).app j := by
      simpa only [CategoryTheory.Functor.map_id, Category.comp_id] using
        (secondBlock_map u (𝟙 j)).symm
    exact NatTrans.ext (funext fun j ↦ _root_.Prod.ext (e f.1 j) (e f.2 j))

end Joint

section Reindex

variable {C J L : Type*} [Category* C] [Category* J] [Category* L]
  (P : MorphismProperty C) {B : C} {X Y : J ⥤ C}

private def restrictCone (u : L ⥤ J)
    (f : V[P,J].Q.obj ((Functor.const J).obj B) ⟶ V[P,J].Q.obj X) :
    V[P,L].Q.obj ((Functor.const L).obj B) ⟶ V[P,L].Q.obj (u ⋙ X) :=
  push ((Functor.whiskeringLeft _ _ _).obj u) (W := V[P,J]) (V := V[P,L])
    (fun _ _ _ h i ↦ h (u.obj i)) f

private lemma restrict_natural {u v : L ⥤ J} (a : u ⟶ v)
    (f : V[P,J].Q.obj ((Functor.const J).obj B) ⟶ V[P,J].Q.obj X) :
    restrictCone P u f ≫ V[P,L].Q.map (Functor.whiskerRight a X) = restrictCone P v f := by
  let t := (Functor.whiskeringLeft _ _ C).map a
  have e : t.app ((Functor.const J).obj B) = 𝟙 ((Functor.const L).obj B) := rfl
  have h := push_nat (W := V[P,J]) (V := V[P,L])
    (fun _ _ _ g i ↦ g (u.obj i)) (fun _ _ _ g i ↦ g (v.obj i)) t f
  erw [e, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private lemma restrict_post (u : L ⥤ J)
    (f : V[P,J].Q.obj ((Functor.const J).obj B) ⟶ V[P,J].Q.obj X) (g : X ⟶ Y) :
    restrictCone P u (f ≫ V[P,J].Q.map g) =
      restrictCone P u f ≫ V[P,L].Q.map (Functor.whiskerLeft u g) := by
  unfold restrictCone
  erw [push_comp, push_map]
  rfl

private lemma restrict_id (f : V[P,J].Q.obj ((Functor.const J).obj B) ⟶ V[P,J].Q.obj X) :
    restrictCone P (𝟭 J) f = f := push_identity _ f

end Reindex

section Contraction

variable {C : Type*} [Category* C] (P : MorphismProperty C)

private def project (p : K) : zeroSimplex ⋙ appendBoth.obj p ⟶ (Functor.const Δ).obj p :=
  (Functor.constComp Δ ⦋0⦌ (appendBoth.obj p)).hom ≫
    (Functor.const Δ).map (X := (appendBoth.obj p).obj ⦋0⦌) (collapse p.1, collapse p.2)

private def merge (p : K) : ordinalSum.obj ⦋0⦌ ⋙ appendBoth.obj p ⟶ appendBoth.obj p where
  app j := (glue p.1 j, glue p.2 j)
  naturality _ _ f := _root_.Prod.ext (glue_natural _ f) (glue_natural _ f)

-- At each fixed pair the shifted diagram retracts to the original one in two ways.
private lemma retract_pair (p : K) :
    Functor.whiskerLeft zeroSimplex (fromPair.app p) ≫ project p = 𝟙 ((Functor.const Δ).obj p) ∧
    Functor.whiskerRight (tail ⦋0⦌) (appendBoth.obj p) ≫ merge p = 𝟙 _ ∧
    Functor.whiskerRight (front ⦋0⦌) (appendBoth.obj p) ≫ merge p = project p ≫ fromPair.app p := by
  have ep (j : Δ) : (project p).app j = (collapse p.1, collapse p.2) := Category.id_comp _
  refine ⟨NatTrans.ext (funext fun j ↦ ?_), NatTrans.ext (funext fun j ↦ ?_),
    NatTrans.ext (funext fun j ↦ ?_)⟩
  · rw [NatTrans.comp_app, ep]
    exact _root_.Prod.ext (prefix_collapse _) (prefix_collapse _)
  · exact _root_.Prod.ext (map_tail_glue _ j) (map_tail_glue _ j)
  · rw [NatTrans.comp_app, NatTrans.comp_app, ep]
    exact _root_.Prod.ext (map_prefix_glue _ j) (map_prefix_glue _ j)

-- An inverse on coherent cones evaluates at [0] and applies the projection.
-- Its right inverse law follows by restricting to the two blocks of [0] + j.
private lemma contraction (p : K) (F : K ⥤ C) :
    ConeEquivalence P (Functor.whiskerRight (fromPair.app p) F) := by
  obtain ⟨h₁, h₂, h₃⟩ := retract_pair p
  let X := (Functor.const Δ).obj p ⋙ F
  let Y := appendBoth.obj p ⋙ F
  let a := Functor.whiskerRight (fromPair.app p) F
  let b := Functor.whiskerRight (project p) F
  let r := Functor.whiskerRight (merge p) F
  have e₁ : Functor.whiskerLeft zeroSimplex a ≫ b = 𝟙 X := by
    ext j : 2
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (NatTrans.congr_app h₁ j)).trans (F.map_id _))
  have e₂ : Functor.whiskerRight (tail ⦋0⦌) Y ≫ r = 𝟙 Y := by
    ext j : 2
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (NatTrans.congr_app h₂ j)).trans (F.map_id _))
  have e₃ : Functor.whiskerRight (front ⦋0⦌) Y ≫ r = b ≫ a := by
    ext j : 2
    exact (F.map_comp _ _).symm.trans
      ((congrArg F.map (NatTrans.congr_app h₃ j)).trans (F.map_comp _ _))
  have et : Functor.whiskerRight terminate X = 𝟙 X := NatTrans.ext (funext fun _ ↦ F.map_id _)
  intro B
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f ↦ restrictCone P zeroSimplex f ≫ V[P,Δ].Q.map b, fun f ↦ ?_, fun f ↦ ?_⟩
  · have h := restrict_natural P terminate f
    erw [restrict_id, et, CategoryTheory.Functor.map_id, Category.comp_id] at h
    dsimp only
    erw [restrict_post, Category.assoc, ← Functor.map_comp, e₁, CategoryTheory.Functor.map_id,
      Category.comp_id]
    exact h.symm
  · have h := (restrict_natural P (front ⦋0⦌) f).trans (restrict_natural P (tail ⦋0⦌) f).symm
    erw [restrict_id] at h
    dsimp only
    erw [Category.assoc, ← Functor.map_comp, ← e₃, Functor.map_comp, ← Category.assoc,
      h, Category.assoc, ← Functor.map_comp, e₂, CategoryTheory.Functor.map_id, Category.comp_id]

end Contraction

section JointRestriction

variable {C : Type*} [Category* C] (P : MorphismProperty C)
  {L : Type*} [Category* L] {B : C} {X : L ⥤ C}

private def reindex (C : Type*) [Category* C] (u : K ⥤ Δ ⥤ L) :
    (L ⥤ C) ⥤ Δ ⥤ K ⥤ C :=
  Functor.whiskeringRight Δ L C ⋙ (Functor.whiskeringLeft _ _ _).obj u ⋙ flipFunctor _ _ _

private def reindexMap {u v : K ⥤ Δ ⥤ L} (a : u ⟶ v) :
    reindex C u ⟶ reindex C v :=
  Functor.whiskerLeft (Functor.whiskeringRight Δ L C)
    (Functor.whiskerRight ((Functor.whiskeringLeft _ _ _).map a) (flipFunctor _ _ _))

private def along (u : K ⥤ Δ ⥤ L)
    (f : V[P,L].Q.obj ((Functor.const L).obj B) ⟶ V[P,L].Q.obj X) :
    V[V[P,K],Δ].Q.obj ((Functor.const Δ).obj ((Functor.const K).obj B)) ⟶
    V[V[P,K],Δ].Q.obj ((reindex C u).obj X) :=
  push (reindex C u) (W := V[P,L]) (V := V[V[P,K],Δ]) (fun _ _ _ h j p ↦ h ((u.obj p).obj j)) f

private lemma along_nat {u v : K ⥤ Δ ⥤ L} (a : u ⟶ v)
    (f : V[P,L].Q.obj ((Functor.const L).obj B) ⟶ V[P,L].Q.obj X) :
    along P u f ≫ V[V[P,K],Δ].Q.map ((reindexMap a).app X) = along P v f := by
  have h := push_nat (W := V[P,L]) (V := V[V[P,K],Δ])
    (fun _ _ _ h j p ↦ h ((u.obj p).obj j)) (fun _ _ _ h j p ↦ h ((v.obj p).obj j))
    (reindexMap a) f
  have e : (reindexMap a).app ((Functor.const L).obj B) =
      𝟙 ((Functor.const Δ).obj ((Functor.const K).obj B)) := rfl
  erw [e, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private lemma along_left_inverse {X : K ⥤ C}
    (f : V[P,K].Q.obj ((Functor.const K).obj B) ⟶ V[P,K].Q.obj X) :
    push ((evaluation Δ (K ⥤ C)).obj ⦋0⦌) (W := V[V[P,K],Δ]) (V := V[P,K])
      (fun _ _ _ h ↦ h ⦋0⦌) (along P (Functor.const Δ) f) = f := by
  unfold along
  erw [push_push]
  exact push_identity V[P,K] f

private lemma along_diag {X : K ⥤ C}
    (f : V[P,K].Q.obj ((Functor.const K).obj B) ⟶ V[P,K].Q.obj X) :
    along P ((Functor.const K).obj (Functor.diag Δ)) f =
      along P ((Functor.const K).obj (𝟭 Δ)) (restrictCone P (Functor.diag Δ) f) := by
  unfold along restrictCone
  erw [push_push]
  rfl

-- Only injectivity is required on the target. After appending a common simplex
-- the maps agree by naturality along the tail. Cancel the front by contraction.
private lemma diagonal_injective {M : DiscreteModel} (T : Totalization M)
    (F : K ⥤ CommAlgCat.{0} Sh) (B : IAlgebra) :
    Function.Injective (fun f : V[Weak,K].Q.obj ((Functor.const K).obj B) ⟶
      V[Weak,K].Q.obj (F ⋙ M.embed) ↦ restrictCone (Weak) (Functor.diag Δ) f) := by
  let X := F ⋙ M.embed
  have h : ConeEquivalence V[Weak,K] ((reindexMap fromPair).app X) := by
    let a := Functor.whiskerRight fromPair ((Functor.whiskeringRight Δ K _).obj F)
    exact family_cone_equivalence T a (fun p ↦ contraction (Weak) p X)
  intro f g e
  have eq : along (Weak) (Functor.const Δ) f = along (Weak) (Functor.const Δ) g := by
    apply (h ((Functor.const K).obj B)).injective
    dsimp only
    dsimp only at e
    erw [along_nat, along_nat, ← along_nat (Weak) fromDiag, ← along_nat (Weak) fromDiag g,
      along_diag, along_diag, e]
  rw [← along_left_inverse (Weak) f, ← along_left_inverse (Weak) g, eq]

end JointRestriction

section Double

variable {C : Type*} [Category* C] (P : MorphismProperty C) {B : C}
local notation "π₁" => CategoryTheory.Prod.fst Δ Δ
local notation "δΔ" => Functor.diag Δ

-- For a diagram pulled back along the first projection, that projection
-- inverts diagonal restriction. Both endofunctors project to (p, [0]).
private lemma first_coordinate (X : Δ ⥤ C) :
    Function.Bijective (fun f : V[P,K].Q.obj ((Functor.const K).obj B) ⟶
      V[P,K].Q.obj ((π₁) ⋙ X) ↦ restrictCone P (δΔ) f) := by
  let s := (π₁).prod' ((Functor.const K).obj (⦋0⦌ : Δ))
  let t : 𝟭 (K) ⟶ s := NatTrans.prod' (𝟙 (π₁))
    (Functor.whiskerLeft (CategoryTheory.Prod.snd Δ Δ) terminate)
  let u : (π₁) ⋙ (δΔ) ⟶ s := NatTrans.prod' (𝟙 (π₁)) (Functor.whiskerLeft (π₁) terminate)
  have ht : Functor.whiskerRight t ((π₁) ⋙ X) = 𝟙 ((π₁) ⋙ X) :=
    NatTrans.ext (funext fun p ↦ X.map_id p.1)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨restrictCone P (π₁) (X := X), fun f ↦ ?_, fun f ↦ ?_⟩
  · have h := (restrict_natural P u f).trans (restrict_natural P t f).symm
    erw [ht, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id,
      restrict_id] at h
    dsimp only [restrictCone] at h ⊢
    erw [push_push]
    exact h
  · dsimp only [restrictCone]
    erw [push_push]
    exact push_identity V[P,Δ] f

-- Given a cone on Y, restrict to the diagonal, lift uniquely there and
-- extend back along the first projection. Injectivity on Y verifies the lift.
private lemma post_of_diagonal {X Y : K ⥤ C} (a : X ⟶ Y)
    (hx : ∃ Z : Δ ⥤ C, X = (π₁) ⋙ Z)
    (hy : ∀ B : C, Function.Injective (fun f :
      V[P,K].Q.obj ((Functor.const K).obj B) ⟶ V[P,K].Q.obj Y ↦ restrictCone P (δΔ) f))
    (h : ConeEquivalence P (Functor.whiskerLeft (δΔ) a)) : ConeEquivalence P a := by
  obtain ⟨Z, rfl⟩ := hx
  intro B
  have b := (h B).comp (first_coordinate P Z (B := B))
  constructor
  · intro f g e
    apply b.injective
    dsimp only at e
    dsimp only [Function.comp_def]
    rw [← restrict_post, ← restrict_post, e]
  · intro g
    obtain ⟨f, hf⟩ := b.surjective (restrictCone P (δΔ) g)
    refine ⟨f, hy B ?_⟩
    dsimp only
    rw [restrict_post]
    exact hf

private lemma double_post {X Y : Δ ⥤ Δ ⥤ C} (a : X ⟶ Y)
    (h : ConeEquivalence P (Functor.uncurry.map a)) (B : C) :
    Function.Bijective (fun f : V[V[P,Δ],Δ].Q.obj ((Functor.const Δ).obj ((Functor.const Δ).obj B)) ⟶
      V[V[P,Δ],Δ].Q.obj X ↦ f ≫ V[V[P,Δ],Δ].Q.map a) := by
  let A := (Functor.const Δ).obj ((Functor.const Δ).obj B)
  let e : (K ⥤ C) ≌ (Δ ⥤ Δ ⥤ C) := Functor.currying.symm
  have b := push_equivalence (W := V[P,K]) (V := V[V[P,Δ],Δ]) e
    (fun _ _ _ hf i j ↦ hf (i, j)) (fun _ _ _ hf i ↦ hf i.1 i.2) A
  have hc : Functor.uncurry.obj A = (Functor.const K).obj B := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro i j f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  have t : Function.Bijective (fun f :
      V[P,K].Q.obj (Functor.uncurry.obj A) ⟶ V[P,K].Q.obj (Functor.uncurry.obj X) ↦
        f ≫ V[P,K].Q.map (Functor.uncurry.map a)) := by
    rw [hc]
    exact h B
  apply (Function.Bijective.of_comp_iff' (b Y) _).mp
  refine Eq.mp (congrArg Function.Bijective (show _ = _ from ?_)) (t.comp (b X))
  funext f
  dsimp only [Function.comp_def]
  erw [push_comp, push_map]
  rfl

end Double

section Comparison

private lemma cone_square {C J : Type*} [Category* C] [Category* J] (P : MorphismProperty C)
    {X Y X' Y' : J ⥤ C} (a : X ⟶ Y) (b : X' ⟶ Y') (i : X ≅ X') (j : Y ≅ Y')
    (e : a ≫ j.hom = i.hom ≫ b) (hb : ConeEquivalence P b) : ConeEquivalence P a := by
  intro B
  apply (Function.Bijective.of_comp_iff' (V[P,J].Q.mapIso j).homToEquiv.bijective _).mp
  have h := (hb B).comp (V[P,J].Q.mapIso i).homToEquiv.bijective
  simpa only [Function.comp_def, Iso.homToEquiv_apply, Functor.mapIso_hom, Category.assoc,
    ← Functor.map_comp, e] using h

variable {M : DiscreteModel}
  {A : Δ ⥤ CommAlgCat.{0} Sh} {F : Δ ⥤ Δ ⥤ CommAlgCat.{0} Sh}

local notation "diag" => Functor.diag Δ

-- After the flip, the two orders of the diagonal factors agree by naturality.
-- The component identity identifies the restricted arrow with the given d.
private lemma diagonal_post (T : Totalization M)
    (g : (Functor.const Δ).obj A ⟶ F) (d : A ⟶ (diag) ⋙ Functor.uncurry.obj F)
    (hd : ∀ i, (g.app i).app i = d.app i) (h : QuasiIso (normalizeMap d)) :
    ConeEquivalence weakEquivalences
      (Functor.whiskerLeft (diag) (Functor.uncurry.map ((family M).map g))) := by
  let i : (diag) ⋙ Functor.uncurry.obj ((family M).obj ((Functor.const Δ).obj A)) ≅
      A ⋙ M.embed :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro a b u
      change (M.embed.map (A.map u) ≫ M.embed.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ M.embed.map (A.map u)
      rw [M.embed.map_id, Category.comp_id, Category.comp_id, Category.id_comp])
  let j : (diag) ⋙ Functor.uncurry.obj ((family M).obj F) ≅
      ((diag) ⋙ Functor.uncurry.obj F) ⋙ M.embed :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro a b u
      change (M.embed.map ((F.obj a).map u) ≫ M.embed.map ((F.map u).app b)) ≫ 𝟙 _ =
        𝟙 _ ≫ M.embed.map ((F.map u).app a ≫ (F.obj b).map u)
      rw [Category.comp_id, Category.id_comp, ← M.embed.map_comp, (F.map u).naturality])
  refine cone_square _ _ _ i j ?_ (single_post T d h)
  ext a : 2
  change M.embed.map ((g.app a).app a) ≫ 𝟙 _ = 𝟙 _ ≫ M.embed.map (d.app a)
  rw [Category.comp_id, Category.id_comp, hd]

private lemma augmentation_post (T : Totalization M) (g : (Functor.const Δ).obj A ⟶ F)
    (d : A ⟶ (diag) ⋙ Functor.uncurry.obj F)
    (hd : ∀ i, (g.app i).app i = d.app i) (h : QuasiIso (normalizeMap d)) :
    ConeEquivalence weakEquivalences (Functor.whiskerRight g T.total) := by
  apply family_post T g
  apply double_post
  refine post_of_diagonal _ _ ?_ ?_ (diagonal_post T g d hd h)
  · refine ⟨A ⋙ M.embed, CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_⟩
    intro a b u
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    change M.embed.map (A.map u.1) ≫ M.embed.map (𝟙 _) = M.embed.map (A.map u.1)
    rw [M.embed.map_id, Category.comp_id]
  · have e : Functor.uncurry.obj ((family M).obj F) = Functor.uncurry.obj F.flip ⋙ M.embed := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro a b u
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (M.embed.map_comp _ _).symm
    rw [e]
    exact diagonal_injective T _

end Comparison
end ConeComparison

/-- Paper: Theorem I.3.2.1.4, p. 84. If the normalized diagonal augmentation is a
quasi-isomorphism, the specified affine augmentation after algebra totalization
represents coherent cones in the localization of cosimplicial algebras. -/
public theorem affineAugmentation_isHomotopyLimitCone {M : DiscreteModel} (T : Totalization M)
    (A : smoothRings.FullSubcategory) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (h : QuasiIso (normalizeMap (diagonalAugmentation A U))) :
    IsHomotopyLimitCone weakEquivalences
      ((Functor.constComp SimplexCategory (common A) T.total).inv ≫
        Functor.whiskerRight (affineAugmentation A U) T.total) := by
  have b := augmentation_post T (affineAugmentation A U) (diagonalAugmentation A U)
    (fun _ ↦ rfl) h
  apply limit_of_post
  intro B
  let e := (diagramEquivalences weakEquivalences SimplexCategory).Q.mapIso
    (Functor.constComp SimplexCategory (common A) T.total).symm
  simpa only [e, Function.comp_def, Iso.homToEquiv_apply, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc] using (b B).comp e.homToEquiv.bijective

/-- Paper: Theorem I.3.2.1.4, p. 84. The algebra hyperdescent conclusion with the
normalized comparison as an explicit hypothesis. The cone has the prescribed
pullback on each affine component. -/
public theorem algebra_hyperdescent_of_diagonal_quasiIso {M : DiscreteModel} (T : Totalization M)
    (A : smoothRings.FullSubcategory) (U : AffineHypercover (Scheme.Spec.obj (op A.obj)))
    (h : QuasiIso (normalizeMap (diagonalAugmentation A U))) :
    let D := U.U.rightOp ⋙ onFamilies commonFunctor
    ∃ aug : (Functor.const SimplexCategory).obj (common A) ⟶ D,
      (∀ (a : SimplexCategory) (i : (U.U.obj (op a)).I),
        let V := U.U.obj (op a)
        let inc := Sigma.ι (fun j => (smoothRings.ι.op ⋙ Scheme.Spec).obj (V.obj j)) i
        ∃ f : A ⟶ (V.obj i).unop, Scheme.Spec.map f.hom.op = inc ≫ U.augmentation.app (op a) ∧
          aug.app a ≫ Pi.π (fun j => common (V.obj j).unop) i = commonMap f) ∧
      IsHomotopyLimitCone weakEquivalences
        ((Functor.constComp SimplexCategory (common A) T.total).inv ≫ Functor.whiskerRight aug T.total) :=
  ⟨affineAugmentation A U, affineAugmentation_component A U,
    affineAugmentation_isHomotopyLimitCone T A U h⟩

end Masullo.ADII.Descent
