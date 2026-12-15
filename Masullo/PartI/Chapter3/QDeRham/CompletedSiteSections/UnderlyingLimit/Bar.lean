module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Bar
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineOpenLimit.Families

/-!
# Algebra limits over categories with parallel arrows

ADII v1, Theorem 8.2.1, p. 18, lines 1142–1149. To compare with derived
module limits we need a presentation by one cosimplicial algebra. We
adapt the localized chain argument of Sec8d_AffineOpenLimit_Bar to all
small categories and use the large-hom bar of Sec8d_PrecisionLimit_Bar.

The cut between two blocks remembers the actual edge in the string.
Moving either end of the edge uses functoriality of that string. Only
the map from its last vertex to the terminal base is unique. In
particular this works for the simplex operators of the finite diagram.

For each test algebra we form a map from coherent cones on the given
diagram to coherent cones on its cosimplicial replacement. Restricting
the latter to the bar over each chart recovers the original cone via
the extra codegeneracy. Injectivity of this restriction follows by
cutting strings at the boundary of an ordinal sum and using the
second-block comparison of Sec8d_AffineOpenLimit_Families.
-/

noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.ChainLimit
open CategoryTheory Limits Opposite Masullo.ADII.Affine Descent
open Coherent Precision.Bar Site.OpenLimit
open Descent.AffineBar (Index)
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation:max "V[" W "," J "]" => diagramEquivalences W J

private def zeroSimplex : Δ ⥤ Δ := (Functor.const Δ).obj (⦋0⦌ : Δ)

private def terminate : 𝟭 Δ ⟶ zeroSimplex where
  app j := SimplexCategory.isTerminalZero.from j
  naturality _ _ _ := SimplexCategory.isTerminalZero.hom_ext _ _

section Localization
open Localization.Construction

variable {C J : Type*} [Category* C] [Category* J] {P : MorphismProperty C}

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

end Localization

section Pull

variable {C J K : Type*} [Category* C] [Category* J] [Category* K]
  (W : MorphismProperty C) {X Y : J ⥤ C} {B : C}

private def pull (u : K ⥤ J) (f : V[W,J].Q.obj X ⟶ V[W,J].Q.obj Y) :
    V[W,K].Q.obj (u ⋙ X) ⟶ V[W,K].Q.obj (u ⋙ Y) :=
  push ((Functor.whiskeringLeft _ _ _).obj u) (W := V[W,J]) (V := V[W,K])
    (fun _ _ _ hf j ↦ hf (u.obj j)) f

private lemma pull_nat {u v : K ⥤ J} (a : u ⟶ v)
    (f : V[W,J].Q.obj ((Functor.const J).obj B) ⟶ V[W,J].Q.obj Y) :
    pull W u f ≫ V[W,K].Q.map (Functor.whiskerRight a Y) = pull W v f := by
  have h := push_nat (W := V[W,J]) (V := V[W,K])
    (fun _ _ _ hf j ↦ hf (u.obj j)) (fun _ _ _ hf j ↦ hf (v.obj j))
    ((Functor.whiskeringLeft _ _ C).map a) f
  have e : ((Functor.whiskeringLeft _ _ C).map a).app ((Functor.const J).obj B) =
      𝟙 ((Functor.const K).obj B) := rfl
  erw [e, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private lemma pull_post (u : K ⥤ J) (f : V[W,J].Q.obj X ⟶ V[W,J].Q.obj Y)
    {Z : J ⥤ C} (g : Y ⟶ Z) :
    pull W u (f ≫ V[W,J].Q.map g) = pull W u f ≫ V[W,K].Q.map (Functor.whiskerLeft u g) := by
  unfold pull
  erw [push_comp, push_map]
  rfl

private lemma pull_id (f : V[W,J].Q.obj X ⟶ V[W,J].Q.obj Y) : pull W (𝟭 J) f = f :=
  push_identity _ f

end Pull

section Constant
variable {C : Type*} [Category* C]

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

end Constant

section Shift
open SimplexCategory

private def raise {a b : Δ} (f : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  mkHom {
    toFun := Fin.lastCases (Fin.last _) (fun i => (f.toOrderHom i).castSucc)
    monotone' := by
      intro i j h
      cases j using Fin.lastCases
      · simp only [Fin.lastCases_last]
        exact Fin.le_last _
      · cases i using Fin.lastCases
        · exact False.elim ((Fin.castSucc_lt_last _).not_ge h)
        · simp only [Fin.lastCases_castSucc]
          exact Fin.castSucc_le_castSucc_iff.mpr
            (f.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp h)) }

private theorem raise_last {a b : Δ} (f : a ⟶ b) :
    (raise f).toOrderHom (Fin.last _) = Fin.last _ :=
  by
    change Fin.lastCases (motive := fun _ : Fin (a.len + 2) => Fin (b.len + 2))
      (Fin.last _) (fun i => (f.toOrderHom i).castSucc) (Fin.last _) = _
    rw [Fin.lastCases_last]

private theorem raise_cast {a b : Δ} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    (raise f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc :=
  by
    change Fin.lastCases (motive := fun _ : Fin (a.len + 2) => Fin (b.len + 2))
      (Fin.last _) (fun i => (f.toOrderHom i).castSucc) i.castSucc = _
    rw [Fin.lastCases_castSucc]

private def shift : Δ ⥤ Δ where
  obj a := ⦋a.len + 1⦌
  map f := raise f
  map_id a := by
    ext i : 3
    cases i using Fin.lastCases
    · exact raise_last _
    · exact raise_cast _ _
  map_comp {a b c} f g := by
    ext i : 3
    change (raise (f ≫ g)).toOrderHom i = (raise g).toOrderHom ((raise f).toOrderHom i)
    cases i using Fin.lastCases
    · rw [raise_last, raise_last, raise_last]
    · rw [raise_cast, raise_cast, raise_cast]; rfl

private def after : 𝟭 Δ ⟶ shift where
  app a := δ (Fin.last _)
  naturality a b f := by
    rw [← AffineBar.Index.incl_eq, ← AffineBar.Index.incl_eq]
    ext i : 3
    exact (raise_cast f i).symm

private def before : (Functor.const Δ).obj ⦋0⦌ ⟶ shift where
  app a := SimplexCategory.const _ _ (Fin.last _)
  naturality a b f := by
    ext i : 3
    exact (raise_last f).symm

variable {C : Type*} [Category* C] (W : MorphismProperty C)

-- The last vertex retracts the augmentation. Pull a coherent cone back
-- along both inclusions into the shifted ordinal to prove the other inverse.
private lemma contract {A : C} {X : Δ ⥤ C} (a : (Functor.const Δ).obj A ⟶ X)
    (b : X.obj ⦋0⦌ ⟶ A) (r : shift ⋙ X ⟶ X)
    (hab : a.app ⦋0⦌ ≫ b = 𝟙 A)
    (hd : ∀ j, X.map (after.app j) ≫ r.app j = 𝟙 _)
    (he : ∀ j, X.map (before.app j) ≫ r.app j = b ≫ a.app j) :
    ConeEquivalence W a := by
  let p : zeroSimplex ⋙ X ⟶ (Functor.const Δ).obj A :=
    { app := fun _ ↦ b
      naturality := fun _ _ _ ↦ by
        change X.map (𝟙 _) ≫ b = b ≫ 𝟙 _
        rw [X.map_id, Category.id_comp, Category.comp_id] }
  have h₁ : Functor.whiskerLeft zeroSimplex a ≫ p = 𝟙 ((Functor.const Δ).obj A) :=
    NatTrans.ext (funext fun _ ↦ hab)
  have h₂ : Functor.whiskerRight after X ≫ r = 𝟙 X := NatTrans.ext (funext hd)
  have h₃ : Functor.whiskerRight before X ≫ r = p ≫ a := NatTrans.ext (funext he)
  intro B
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f ↦ pull W zeroSimplex f ≫ V[W,Δ].Q.map p, fun f ↦ ?_, fun f ↦ ?_⟩
  · have h := pull_nat W terminate f
    have e : Functor.whiskerRight terminate ((Functor.const Δ).obj A) =
        𝟙 ((Functor.const Δ).obj A) := rfl
    erw [e, CategoryTheory.Functor.map_id, Category.comp_id, pull_id] at h
    dsimp only
    erw [pull_post, Category.assoc, ← Functor.map_comp, h₁, CategoryTheory.Functor.map_id,
      Category.comp_id, ← h]
  · dsimp only
    have k := (pull_nat W before f).trans (pull_nat W after f).symm
    erw [Category.assoc, ← Functor.map_comp, ← h₃, Functor.map_comp, ← Category.assoc, k,
      Category.assoc, ← Functor.map_comp, h₂, CategoryTheory.Functor.map_id, Category.comp_id,
      pull_id]

end Shift

section Local

variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) [U.Full] [U.Faithful] (F : Jᵒᵖ ⥤ IAlgebra) (X : J)

private theorem appending : ConeEquivalence weakEquivalences ((augmentation U F).app (op X)) := by
  let R := (bar U F).obj (op (U.obj X))
  let r : shift ⋙ R ⟶ R :=
    { app := fun j => extra U F X j.len
      naturality := fun a b f => map_comp_extra U F X f (raise f)
        (after.naturality f).symm (raise_last f) }
  apply contract _ _ (retraction U F X) r (augmentation_retraction U F X) (fun j =>
    last_comp_extra U F X j.len)
  intro j
  let f := SimplexCategory.const ⦋0⦌ j 0
  have e : before.app j = before.app ⦋0⦌ ≫ shift.map f :=
    ((Category.id_comp _).symm.trans (before.naturality f))
  have e₀ : before.app ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
    ext i : 3
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  have h : ((augmentation U F).app (op X)).app ⦋0⦌ ≫ R.map f =
      ((augmentation U F).app (op X)).app j :=
    (((augmentation U F).app (op X)).naturality f).symm.trans (Category.id_comp _)
  change R.map _ ≫ r.app j = _
  rw [e, R.map_comp, Category.assoc]
  erw [r.naturality f, ← Category.assoc, e₀, first_comp_extra, Category.assoc, h]

end Local

local notation "Weak" => weakEquivalences
local notation "A" => IAlgebra
local notation "VΔ" => diagramEquivalences weakEquivalences Δ
local notation "V₂" => diagramEquivalences (VΔ) Δ
local notation "K(" J ")" => Functor.obj (Functor.whiskeringRight Δ A (J ⥤ A)) (Functor.const J)

section Simultaneous

variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) (Y : D)
local notation "VJ" => diagramEquivalences weakEquivalences Jᵒᵖ
local notation "VΔJ" => diagramEquivalences (VJ) Δ

private def global : (Jᵒᵖ ⥤ A) ⥤ Δ ⥤ A :=
  barFunctor U A ⋙ (evaluation _ _).obj (op Y)

private def localBars : (Jᵒᵖ ⥤ A) ⥤ Δ ⥤ Jᵒᵖ ⥤ A :=
  barFunctor U A ⋙ (Functor.whiskeringLeft _ _ _).obj U.op ⋙ flipFunctor _ _ _

private lemma global_rel : (VJ) ≤ (VΔ).inverseImage (global U Y) :=
  fun _ _ f hf a => weakEquivalences_piMap (fun s : Index U Y a =>
    f.app (op (s.chain.obj 0))) (fun _ => hf _)

private lemma local_rel : (VJ) ≤ (VΔJ).inverseImage (localBars U) :=
  fun _ _ f hf a j => global_rel U (U.obj j.unop) f hf a

private def replicateCone : Functor.const Δ ⟶ Functor.const Jᵒᵖ ⋙ global U Y where
  app B := {
    app := fun a => Pi.lift (f := coeff ((Functor.const Jᵒᵖ).obj B)) fun _ : Index U Y a => 𝟙 B
    naturality := by
      intro a b f
      apply hom_ext
      intro s
      erw [Functor.const_obj_map, Category.id_comp, Pi.lift_comp_π, Category.assoc,
        map_π, Pi.lift_comp_π_assoc, Functor.const_obj_map, Category.id_comp] }
  naturality B B' f := by
    refine NatTrans.ext (funext fun a => ?_)
    apply hom_ext
    intro s
    erw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Pi.lift_comp_π,
      Category.assoc, barMap_π, Pi.lift_comp_π_assoc, Category.id_comp, Category.comp_id]
    rfl

private def restrictBars (t : IsTerminal Y) : global U Y ⋙ K(Jᵒᵖ) ⟶ localBars U where
  app F := {
    app := fun a => {
      app := fun j => ((bar U F).map (t.from (U.obj j.unop)).op).app a
      naturality := by
        intro i j f
        change 𝟙 _ ≫ _ = _ ≫ ((bar U F).map (U.map f.unop).op).app a
        erw [Category.id_comp, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, t.hom_ext
          (U.map f.unop ≫ t.from _ ) (t.from _)] }
    naturality := fun _ _ g => NatTrans.ext (funext fun j =>
      ((bar U F).map (t.from (U.obj j.unop)).op).naturality g) }
  naturality F G f := by
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun j => ?_))
    exact NatTrans.congr_app ((barMap U f).naturality (t.from (U.obj j.unop)).op).symm a

variable [U.Full] [U.Faithful]

private def augment : Functor.const Δ ⟶ localBars U where
  app F := (flipFunctor _ _ _).map (augmentation U F)
  naturality F G f := by
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun j => ?_))
    apply hom_ext
    intro s
    change (f.app j ≫ ((augmentation U G).app j).app a) ≫ _ =
      (((augmentation U F).app j).app a ≫ ((barMap U f).app (op (U.obj j.unop))).app a) ≫ _
    erw [Category.assoc, augmentation_π, Category.assoc, barMap_π, augmentation_π_assoc]
    exact (f.naturality _).symm

private theorem comparison_unit (B : A) (t : IsTerminal Y) :
    (K(Jᵒᵖ)).map ((replicateCone U Y).app B) ≫ (restrictBars U Y t).app ((Functor.const Jᵒᵖ).obj B) =
      (augment U).app ((Functor.const Jᵒᵖ).obj B) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun j => ?_))
  apply hom_ext
  intro s
  let F := (Functor.const Jᵒᵖ).obj B
  change (((replicateCone U Y).app B).app a ≫
    ((bar U F).map (t.from (U.obj j.unop)).op).app a) ≫ π F s =
    ((augmentation U F).app j).app a ≫ π F s
  erw [Category.assoc, pullback_π, Pi.lift_comp_π, augmentation_π]
  rfl

end Simultaneous

section Cut
variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  {U : J ⥤ D} {Y : D} (F : Jᵒᵖ ⥤ A)
  {a b c d i j : Δ}
local notation "R" => Functor.obj (localBars U) F
local notation "B" => Functor.obj (global U Y) F
local notation "S" => (R) ⋙ global U Y

-- Given a split chain, the last vertex of the prefix maps to the first
-- vertex of the suffix. Thus the prefix is an index over this latter chart.
private def headPart (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (h : u.toOrderHom (Fin.last _) ≤ v.toOrderHom 0) :
    Index U (U.obj ((s.restrict v).chain.obj 0)) a :=
  ⟨(s.restrict u).chain, U.map (s.chain.map (homOfLE h))⟩

private def cut (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (h : u.toOrderHom (Fin.last _) ≤ v.toOrderHom 0) :
    (((localBars U).obj F ⋙ global U Y).obj a).obj b ⟶ F.obj (op (s.chain.obj 0)) :=
  π ((R).obj a) (s.restrict v) ≫ π F (headPart s u v h) ≫ F.map (s.first u).op

private lemma prefix_left (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (f : i ⟶ a) (h k) :
    (headPart s u v h).restrict f = headPart s (f ≫ u) v k := by
  simp only [headPart, AffineBar.Index.restrict, Functor.comp_map, ← Functor.map_comp]
  rfl

private lemma prefix_right (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (g : j ⟶ b) (h k) :
    (headPart s u v h).post (U.map ((s.restrict v).first g)) = headPart s u (g ≫ v) k := by
  simp only [headPart, AffineBar.Index.post, AffineBar.Index.first, AffineBar.Index.restrict,
    Functor.comp_map, ← Functor.map_comp]
  rfl

private lemma cut_left (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (f : i ⟶ a) (h k) :
    (((R) ⋙ global U Y).map f).app b ≫ cut F s u v h =
      cut F s (f ≫ u) v k := by
  unfold cut
  erw [barMap_π_assoc, map_π_assoc, ← F.map_comp, ← op_comp, ← AffineBar.Index.first_comp]
  have e := Pi.π_comp_eqToHom (coeff F) (prefix_left s u v f h k)
  erw [eqToHom_refl, Category.comp_id] at e
  unfold π
  erw [e]
  rfl

private lemma cut_right (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (g : j ⟶ b) (h k) :
    ((((R) ⋙ global U Y).obj a).map g) ≫ cut F s u v h =
      cut F s u (g ≫ v) k := by
  unfold cut
  erw [map_π_assoc, pullback_π_assoc]
  have e := Pi.π_comp_eqToHom (coeff F) (prefix_right s u v g h k)
  erw [eqToHom_refl, Category.comp_id] at e
  have d := Pi.π_comp_eqToHom (coeff ((R).obj a)) (s.restrict_comp g v)
  erw [eqToHom_refl, Category.comp_id] at d
  unfold π
  erw [e, d]
  rfl

private lemma cut_map (s : Index U Y d) (u : a ⟶ c) (v : b ⟶ c)
    (f : c ⟶ d) (h k) :
    cut F (s.restrict f) u v h ≫ F.map (s.first f).op =
      cut F s (u ≫ f) (v ≫ f) k := by
  have e : headPart (s.restrict f) u v h = headPart s (u ≫ f) (v ≫ f) k :=
    rfl
  have p := Pi.π_comp_eqToHom (coeff F) e
  erw [eqToHom_refl, Category.comp_id] at p
  have q := Pi.π_comp_eqToHom (coeff ((R).obj a)) (s.restrict_comp v f)
  erw [eqToHom_refl, Category.comp_id] at q
  unfold cut
  erw [Category.assoc, Category.assoc, ← F.map_comp, ← op_comp, ← AffineBar.Index.first_comp]
  unfold π
  erw [p, q]
  rfl

private theorem partition (a b : Δ) :
    (firstBlock a b).toOrderHom (Fin.last _) ≤ (secondBlock a b).toOrderHom 0 := by
  rw [Fin.le_def, firstBlock_val, secondBlock_val, Fin.val_last, Fin.val_zero]
  omega

private def joined : (Δ ⥤ A) ⥤ Δ ⥤ Δ ⥤ A :=
  Functor.whiskeringRight Δ Δ A ⋙ (Functor.whiskeringLeft _ _ _).obj ordinalSum

private lemma block₁ (f : a ⟶ i) (b : Δ) :
    firstBlock a b ≫ (ordinalSum.map f).app b = f ≫ firstBlock i b := by
  simpa only [(ordinalSum.obj i).map_id, Category.comp_id] using firstBlock_map f (𝟙 b)

private lemma block₂ (f : a ⟶ i) (b : Δ) :
    secondBlock a b ≫ (ordinalSum.map f).app b = secondBlock i b := by
  simpa only [(ordinalSum.obj i).map_id, Category.comp_id, Category.id_comp] using
    secondBlock_map f (𝟙 b)

private lemma block₃ (a : Δ) (g : b ⟶ j) :
    firstBlock a b ≫ (ordinalSum.obj a).map g = firstBlock a j := by
  simpa only [ordinalSum.map_id, NatTrans.id_app, Category.id_comp] using firstBlock_map (𝟙 a) g

private lemma block₄ (a : Δ) (g : b ⟶ j) :
    secondBlock a b ≫ (ordinalSum.obj a).map g = g ≫ secondBlock a j := by
  simpa only [ordinalSum.map_id, NatTrans.id_app, Category.id_comp] using secondBlock_map (𝟙 a) g

private def atCut (a b : Δ) :
    ((S).obj a).obj b ⟶ ((joined.obj (B)).obj a).obj b :=
  Pi.lift (f := coeff F) fun s => cut F s _ _ (partition a b)

private lemma atCut_π (s : Index U Y ((ordinalSum.obj a).obj b)) :
    atCut (U := U) (Y := Y) F a b ≫ π F s = cut F s _ _ (partition a b) :=
  Pi.lift_comp_π _ _

private lemma cut_horizontal (f : a ⟶ i) (b : Δ) :
    ((S).map f).app b ≫ atCut F i b =
      atCut (U := U) (Y := Y) F a b ≫ (B).map ((ordinalSum.map f).app b) := by
  apply hom_ext
  intro s
  have h : (f ≫ firstBlock i b).toOrderHom (Fin.last _) ≤ (secondBlock i b).toOrderHom 0 :=
    ((firstBlock i b).toOrderHom.monotone (Fin.le_last _)).trans (partition i b)
  have k : (firstBlock a b ≫ (ordinalSum.map f).app b).toOrderHom (Fin.last _) ≤
      (secondBlock a b ≫ (ordinalSum.map f).app b).toOrderHom 0 := by
    rw [block₁, block₂]; exact h
  erw [Category.assoc, atCut_π, Category.assoc, map_π, ← Category.assoc (atCut F a b), atCut_π,
    cut_left F s _ _ f _ h, cut_map F s _ _ _ _ k]
  simp only [block₁, block₂]

private lemma cut_vertical (a : Δ) (g : b ⟶ j) :
    ((S).obj a).map g ≫ atCut F a j =
      atCut (U := U) (Y := Y) F a b ≫ (B).map ((ordinalSum.obj a).map g) := by
  apply hom_ext
  intro s
  have h : (firstBlock a j).toOrderHom (Fin.last _) ≤ (g ≫ secondBlock a j).toOrderHom 0 :=
    (partition a j).trans ((secondBlock a j).toOrderHom.monotone (Fin.zero_le _))
  have k : (firstBlock a b ≫ (ordinalSum.obj a).map g).toOrderHom (Fin.last _) ≤
      (secondBlock a b ≫ (ordinalSum.obj a).map g).toOrderHom 0 := by
    rw [block₃, block₄]; exact h
  erw [Category.assoc, atCut_π, Category.assoc, map_π, ← Category.assoc (atCut F a b), atCut_π,
    cut_right F s _ _ g _ h, cut_map F s _ _ _ _ k]
  simp only [block₃, block₄]

private def splitChains : (S) ⟶ joined.obj (B) where
  app a := { app := atCut F a, naturality := fun _ _ g => cut_vertical F a g }
  naturality _ _ f := NatTrans.ext (funext fun b => cut_horizontal F f b)

end Cut

section Blocks
private def leftBlock : K(Δ) ⟶ joined where
  app X := {
    app := frontRow X
    naturality := by
      intro a b f
      ext j : 2
      change X.map f ≫ (frontRow X b).app j =
        (frontRow X a).app j ≫ X.map ((ordinalSum.map f).app j)
      rw [frontRow_app, frontRow_app, ← X.map_comp, ← X.map_comp, block₁] }
  naturality X Y f := by
    ext i j : 3
    change f.app i ≫ (frontRow Y i).app j = (frontRow X i).app j ≫ _
    rw [frontRow_app, frontRow_app]
    exact (f.naturality (firstBlock i j)).symm

private def rightInclusion (a : Δ) : 𝟭 Δ ⟶ ordinalSum.obj a where
  app b := secondBlock a b
  naturality _ _ g := (block₄ a g).symm

private def rightBlock : Functor.const Δ ⟶ joined where
  app X := {
    app := fun a => Functor.whiskerRight (rightInclusion a) X
    naturality := by
      intro a b f
      ext j : 2
      change 𝟙 _ ≫ X.map (secondBlock b j) =
        X.map (secondBlock a j) ≫ X.map ((ordinalSum.map f).app j)
      rw [Category.id_comp, ← X.map_comp, block₂] }
  naturality _ _ f := NatTrans.ext (funext fun i => NatTrans.ext (funext fun j =>
    (f.naturality (secondBlock i j)).symm))

private lemma joined_rel : (VΔ) ≤ (V₂).inverseImage joined :=
  fun _ _ _ hf i j => hf ((ordinalSum.obj i).obj j)

private lemma right_inj (M : DiscreteModel) (X : Δ ⥤ A) (Z : A) :
    Function.Injective (fun f : (VΔ).Q.obj ((Functor.const Δ).obj Z) ⟶ (VΔ).Q.obj X =>
      constant (VΔ) Δ f ≫ (V₂).Q.map (rightBlock.app X)) := by
  have h : ConeEquivalence (VΔ) (rightBlock.app X) := by
    apply family M
    intro j
    have e : ((flipFunctor _ _ _).map (rightBlock.app X)).app j = backColumn X j := by
      ext i : 2
      rw [backColumn_app]
      rfl
    rw [e]
    exact back M _ _
  exact ((h ((Functor.const Δ).obj Z)).comp (constant_bijective (VΔ) _ X)).injective

-- On a cone the two block inclusions have the same effect: they
-- agree on the constant source, and both inclusions are natural.
private lemma left_inj (M : DiscreteModel) (X : Δ ⥤ A) (Z : A) :
    Function.Injective (fun f : (VΔ).Q.obj ((Functor.const Δ).obj Z) ⟶ (VΔ).Q.obj X =>
      push (K(Δ)) (W := VΔ) (V := V₂) (fun _ _ _ h i _ => h i) f ≫
        (V₂).Q.map (leftBlock.app X)) := by
  have e (f : (VΔ).Q.obj ((Functor.const Δ).obj Z) ⟶ (VΔ).Q.obj X) :
      push (K(Δ)) (W := VΔ) (V := V₂) (fun _ _ _ h i _ => h i) f ≫
        (V₂).Q.map (leftBlock.app X) =
      constant (VΔ) Δ f ≫ (V₂).Q.map (rightBlock.app X) := by
    unfold constant
    erw [push_nat _ joined_rel leftBlock f, push_nat _ joined_rel rightBlock f]
    have h : leftBlock.app ((Functor.const Δ).obj Z) =
        rightBlock.app ((Functor.const Δ).obj Z) := by
      ext i j : 3
      change (frontRow ((Functor.const Δ).obj Z) i).app j = _
      rw [frontRow_app]
      rfl
    rw [h]
  rw [funext e]
  exact right_inj M X Z

end Blocks

section Comparison
variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) (Y : D) (t : IsTerminal Y)
local notation "VJ" => diagramEquivalences weakEquivalences Jᵒᵖ
local notation "VΔJ" => diagramEquivalences (VJ) Δ
local notation "S" => Functor.obj (Functor.whiskeringRight Δ (Jᵒᵖ ⥤ A) _) (global U Y)

private def repeatFamily : K(Δ) ⟶ K(Jᵒᵖ) ⋙ (S) :=
  (Functor.whiskeringRight Δ _ _).map (replicateCone U Y)

private lemma relK (J : Type) [SmallCategory J] :
    (VΔ) ≤ V[V[Weak,J],Δ].inverseImage (K(J)) :=
  fun _ _ _ h i _ => h i

private lemma relS : (VΔJ) ≤ (V₂).inverseImage (S) :=
  fun _ _ f hf i => global_rel U Y (f.app i) (hf i)

variable (F : Jᵒᵖ ⥤ A)
local notation "B" => Functor.obj (global U Y) F

-- Restrict the global bar at the first vertex of the suffix, then
-- project to its prefix. This is precisely the first-block operator.
private lemma split_eq :
    (repeatFamily U Y).app (B) ≫ (S).map ((restrictBars U Y t).app F) ≫
      splitChains (U := U) (Y := Y) F = leftBlock.app (B) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  apply hom_ext
  intro s
  let u := firstBlock a b
  let v := secondBlock a b
  let r := headPart s u v (partition a b)
  have h : r.post (t.from _) = s.restrict u :=
    congrArg (AffineBar.Index.mk _) (t.hom_ext _ _)
  have p := Pi.π_comp_eqToHom (coeff F) h
  erw [eqToHom_refl, Category.comp_id] at p
  change ((((replicateCone U Y).app ((B).obj a)).app b) ≫
    (((barMap U (((restrictBars U Y t).app F).app a)).app (op Y)).app b ≫
      atCut F a b)) ≫ π F s = (frontRow (B) a).app b ≫ π F s
  erw [Category.assoc, Category.assoc, atCut_π, frontRow_app, map_π]
  unfold cut
  erw [barMap_π_assoc, Pi.lift_comp_π_assoc, Category.id_comp]
  change ((bar U F).map (t.from _).op).app a ≫ π F r ≫ F.map (s.first u).op = _
  erw [pullback_π_assoc]
  unfold π
  erw [p]
  rfl

private def restrictCone {Z : A}
    (f : (VΔ).Q.obj ((Functor.const Δ).obj Z) ⟶ (VΔ).Q.obj (B)) :
    (VΔJ).Q.obj ((Functor.const Δ).obj ((Functor.const Jᵒᵖ).obj Z)) ⟶
      (VΔJ).Q.obj ((localBars U).obj F) :=
  push (K(Jᵒᵖ)) (relK Jᵒᵖ) f ≫ (VΔJ).Q.map ((restrictBars U Y t).app F)

private lemma recover {Z : A}
    (f : (VΔ).Q.obj ((Functor.const Δ).obj Z) ⟶ (VΔ).Q.obj (B)) :
    (V₂).Q.map ((repeatFamily U Y).app ((Functor.const Δ).obj Z)) ≫
      push (S) (relS U Y) (restrictCone U Y t F f) ≫ (V₂).Q.map (splitChains (U := U) (Y := Y) F) =
      push (K(Δ)) (relK Δ) f ≫ (V₂).Q.map (leftBlock.app (B)) := by
  unfold restrictCone
  erw [push_comp, push_map, push_push, Category.assoc, ← Category.assoc,
    ← push_nat (relK Δ) _ (repeatFamily U Y) f, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, split_eq]

private lemma restrict_injective (M : DiscreteModel) (Z : A) :
    Function.Injective (restrictCone U Y t F (Z := Z)) := by
  intro f g h
  apply left_inj M (B) Z
  exact (recover U Y t F f).symm.trans ((congrArg (fun x =>
    (V₂).Q.map ((repeatFamily U Y).app ((Functor.const Δ).obj Z)) ≫
      push (S) (relS U Y) x ≫ (V₂).Q.map (splitChains (U := U) (Y := Y) F)) h).trans
        (recover U Y t F g))

private def alongBar {Z : A}
    (f : (VJ).Q.obj ((Functor.const Jᵒᵖ).obj Z) ⟶ (VJ).Q.obj F) :
    (VΔ).Q.obj ((Functor.const Δ).obj Z) ⟶ (VΔ).Q.obj (B) :=
  (VΔ).Q.map ((replicateCone U Y).app Z) ≫ push (global U Y) (global_rel U Y) f

variable [U.Full] [U.Faithful]

private lemma commute {Z : A}
    (f : (VJ).Q.obj ((Functor.const Jᵒᵖ).obj Z) ⟶ (VJ).Q.obj F) :
    restrictCone U Y t F (alongBar U Y F f) =
      constant (VJ) Δ f ≫ (VΔJ).Q.map ((augment U).app F) := by
  unfold restrictCone alongBar constant
  erw [push_comp, push_map, push_push, Category.assoc,
    push_nat _ (local_rel U) (restrictBars U Y t) f, ← Category.assoc, ← Functor.map_comp,
    comparison_unit, push_nat _ (local_rel U) (augment U) f]

include t in
private lemma bar_bijective (M : DiscreteModel) (Z : A) :
    Function.Bijective (alongBar U Y F (Z := Z)) := by
  have h : ConeEquivalence (VJ) ((augment U).app F) :=
    family M _ (fun j => appending U F j.unop)
  have l := (h ((Functor.const Jᵒᵖ).obj Z)).comp (constant_bijective (VJ) _ F)
  have k : Function.Bijective (restrictCone U Y t F ∘ alongBar U Y F (Z := Z)) := by
    rw [show restrictCone U Y t F ∘ alongBar U Y F (Z := Z) = _ from funext
      (fun f => commute U Y t F f)]
    exact l
  refine ⟨fun _ _ e => k.injective (congrArg (restrictCone U Y t F) e), fun f => ?_⟩
  obtain ⟨g, hg⟩ := k.surjective (restrictCone U Y t F f)
  exact ⟨g, restrict_injective U Y t F M Z hg⟩

private lemma alongBar_natural {Z Z' : A} (u : (Weak).Q.obj Z' ⟶ (Weak).Q.obj Z)
    (f : (VJ).Q.obj ((Functor.const Jᵒᵖ).obj Z) ⟶ (VJ).Q.obj F) :
    alongBar U Y F (constant (Weak) Jᵒᵖ u ≫ f) =
      constant (Weak) Δ u ≫ alongBar U Y F f := by
  unfold alongBar constant
  erw [push_comp, push_push, ← Category.assoc, ← push_nat
    (show (Weak) ≤ (VΔ).inverseImage (Functor.const Δ) from fun _ _ _ h _ => h)
    _ (replicateCone U Y) u,
    Category.assoc]

include t in
/-- Paper: Complete Theorem I.3.2.1.4, p. 84. For any diagram of ℐ-algebras, computing
its homotopy limit is equivalent to taking the simplex limit of the
products over strings. The fully faithful functor can simply adjoin a
terminal object. No thinness of the diagram category is required. -/
public theorem limit_iff_replacement (Z : IAlgebra) :
    IsHomotopyLimit weakEquivalences F Z ↔
      IsHomotopyLimit weakEquivalences ((bar U F).obj (op Y)) Z := by
  obtain ⟨M⟩ := exists_discreteModel
  rw [limit_iff, limit_iff]
  let e (X : A) := Equiv.ofBijective _ (bar_bijective U Y t F M X)
  refine (e Z).exists_congr (fun c => forall_congr' (fun X => ?_))
  rw [← Function.Bijective.of_comp_iff' (e X).bijective]
  simp only [Function.comp_def, e, Equiv.ofBijective_apply, alongBar_natural]
  rfl

end Comparison

end Masullo.ADII.Higher.IAlgebra.ChainLimit
