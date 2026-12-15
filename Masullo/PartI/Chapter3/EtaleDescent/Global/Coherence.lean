module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! Maps between fixed objects in localizations, with strict source and target
for changes of diagram category.

For the walking arrow, the left adjoints to evaluation send a tester
`B` to the identity arrow and the arrow from the initial object to `B`.
Precomposition with the comparison between these two testers is thus
postcomposition with the arrow being tested. Apply this on both sides
of the representing bijection to obtain `arrow_limit_iff`. -/

noncomputable section

namespace Masullo.ADII.Descent.Coherent
open CategoryTheory Higher.IAlgebra Localization.Construction

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  {W : MorphismProperty A} {V : MorphismProperty B} {U : MorphismProperty C}
  {X Y Z : A}

/-- The action of a relative functor on morphisms of the localization,
transported to the images of the original objects. -/
public def push (F : A ⥤ B) (h : W ≤ V.inverseImage F)
    (f : W.Q.obj X ⟶ W.Q.obj Y) : V.Q.obj (F.obj X) ⟶ V.Q.obj (F.obj Y) :=
  let hF : W.IsInvertedBy (F ⋙ V.Q) := fun _ _ g hg ↦ V.Q_inverts _ (h g hg)
  let e := eqToIso (fac _ hF)
  (e.app X).inv ≫ (lift _ hF).map f ≫ (e.app Y).hom

/-- Changing the endpoints by the canonical isomorphisms preserves bijectivity. -/
public lemma push_iff (F : A ⥤ B) (h : W ≤ V.inverseImage F)
    (X Y : A) (i : W.IsInvertedBy (F ⋙ V.Q)) :
    Function.Bijective (fun f : W.Q.obj X ⟶ W.Q.obj Y ↦ push F h f) ↔
    Function.Bijective (fun f : W.Q.obj X ⟶ W.Q.obj Y ↦ (lift _ i).map f) := by
  let e := eqToIso (fac _ i)
  exact Function.Bijective.of_comp_iff'
    (Iso.homCongr (e.app X) (e.app Y)).bijective _

private lemma push_id (F : A ⥤ B) (h : W ≤ V.inverseImage F) (X : A) :
    push F h (𝟙 (W.Q.obj X)) = 𝟙 _ := by
  unfold push
  dsimp only
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

/-- The action on localized morphisms preserves composition. -/
public lemma push_comp (F : A ⥤ B) (h : W ≤ V.inverseImage F)
    (f : W.Q.obj X ⟶ W.Q.obj Y) (g : W.Q.obj Y ⟶ W.Q.obj Z) :
    push F h (f ≫ g) = push F h f ≫ push F h g := by
  simp only [push, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- On strict arrows the action is given by the original functor. -/
public lemma push_map (F : A ⥤ B) (h : W ≤ V.inverseImage F) (f : X ⟶ Y) :
    push F h (W.Q.map f) = V.Q.map (F.map f) := by
  have hF : W.IsInvertedBy (F ⋙ V.Q) := fun _ _ g hg ↦ V.Q_inverts _ (h g hg)
  let e := eqToIso (fac _ hF)
  change (e.app X).inv ≫ (W.Q ⋙ lift _ hF).map f ≫ (e.app Y).hom = _
  rw [Iso.app_hom, e.hom.naturality, Iso.app_inv, Iso.inv_hom_id_app_assoc]
  rfl

-- The induction criterion keeps both legs of the comparison strictly indexed.
private lemma natural {L R : A ⥤ C}
    (l : ∀ {X Y : A}, (W.Q.obj X ⟶ W.Q.obj Y) → (L.obj X ⟶ L.obj Y))
    (r : ∀ {X Y : A}, (W.Q.obj X ⟶ W.Q.obj Y) → (R.obj X ⟶ R.obj Y))
    (li : ∀ X, l (𝟙 (W.Q.obj X)) = 𝟙 _) (ri : ∀ X, r (𝟙 (W.Q.obj X)) = 𝟙 _)
    (lc : ∀ {X Y Z} (f : W.Q.obj X ⟶ W.Q.obj Y) (g : W.Q.obj Y ⟶ W.Q.obj Z),
      l (f ≫ g) = l f ≫ l g)
    (rc : ∀ {X Y Z} (f : W.Q.obj X ⟶ W.Q.obj Y) (g : W.Q.obj Y ⟶ W.Q.obj Z),
      r (f ≫ g) = r f ≫ r g)
    (lm : ∀ {X Y} (f : X ⟶ Y), l (W.Q.map f) = L.map f)
    (rm : ∀ {X Y} (f : X ⟶ Y), r (W.Q.map f) = R.map f)
    (a : L ⟶ R) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    l f ≫ a.app Y = a.app X ≫ r f := by
  induction f using hom_induction_fixed_source with
  | id => rw [li, ri, Category.id_comp, Category.comp_id]
  | comp_map g f h => rw [lc, rc, lm, rm, Category.assoc, a.naturality, ← Category.assoc, h,
      Category.assoc]
  | comp_wInv g hg f h =>
    have e : l (wInv g hg) ≫ a.app _ = a.app _ ≫ r (wInv g hg) := by
      have hl : l (wInv g hg) ≫ l (W.Q.map g) = 𝟙 _ := by
        rw [← lc, ← wIso_hom g hg, wInv, Iso.inv_hom_id, li]
      have hr : r (W.Q.map g) ≫ r (wInv g hg) = 𝟙 _ := by
        rw [← rc, ← wIso_hom g hg, wInv, Iso.hom_inv_id, ri]
      rw [lm] at hl
      rw [rm] at hr
      calc
        _ = l (wInv g hg) ≫ a.app _ ≫ R.map g ≫ r (wInv g hg) := by rw [hr, Category.comp_id]
        _ = _ := by rw [← a.naturality_assoc, ← Category.assoc, hl, Category.id_comp]
    rw [lc, rc, Category.assoc, e, ← Category.assoc, h, Category.assoc]

/-- Naturality for a strict transformation remains valid on localized morphisms. -/
public lemma push_nat {F G : A ⥤ B} (h : W ≤ V.inverseImage F) (k : W ≤ V.inverseImage G)
    (a : F ⟶ G) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    push F h f ≫ V.Q.map (a.app Y) = V.Q.map (a.app X) ≫ push G k f :=
  natural (L := F ⋙ V.Q) (R := G ⋙ V.Q) (push F h) (push G k)
    (push_id F h) (push_id G k) (push_comp F h) (push_comp G k)
    (push_map F h) (push_map G k) (Functor.whiskerRight a _) f

/-- Successive changes of diagram category act by their composite. -/
public lemma push_push (F : A ⥤ B) (G : B ⥤ C) (h : W ≤ V.inverseImage F)
    (k : V ≤ U.inverseImage G) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    push G k (push F h f) = push (F ⋙ G) (W := W) (V := U) (fun _ _ u hu ↦ k _ (h u hu)) f := by
  let q : W ≤ U.inverseImage (F ⋙ G) := fun _ _ u hu ↦ k _ (h u hu)
  let D := (F ⋙ G) ⋙ U.Q
  have t := natural (L := D) (R := D) (fun x ↦ push G k (push F h x)) (push (F ⋙ G) q)
    (fun X ↦ by rw [push_id, push_id]; rfl) (push_id _ q)
    (fun f g ↦ by rw [push_comp, push_comp]) (push_comp _ q)
    (fun g ↦ by rw [push_map, push_map]; rfl) (push_map _ q) (𝟙 _) f
  simpa only [NatTrans.id_app, Category.comp_id, Category.id_comp] using t

/-- The identity functor leaves every localized morphism fixed. -/
public lemma push_identity (W : MorphismProperty A) (f : W.Q.obj X ⟶ W.Q.obj Y) :
    push (𝟭 A) (W := W) (V := W) (fun _ _ _ u ↦ u) f = f := by
  have q : W ≤ W.inverseImage (𝟭 A) := fun _ _ _ u ↦ u
  have t := natural (L := W.Q) (R := W.Q) (push _ q) (fun x ↦ x)
    (push_id _ q) (fun _ ↦ rfl) (push_comp _ q) (fun _ _ ↦ rfl)
    (push_map _ q) (fun _ ↦ rfl) (𝟙 _) f
  simpa only [NatTrans.id_app, Category.comp_id, Category.id_comp] using t

end

section

variable {A B : Type*} [Category* A] [Category* B]
  {W : MorphismProperty A} {V : MorphismProperty B}

/-- When a tester is in the image of a fully faithful left adjoint,
applying the right adjoint still computes its maps after localization. -/
private lemma push_bijective {L : A ⥤ B} {R : B ⥤ A}
    (l : W ≤ V.inverseImage L) (r : V ≤ W.inverseImage R) (adj : L ⊣ R)
    (X : A) [IsIso (adj.unit.app X)] (Y : B) :
    Function.Bijective (fun f : V.Q.obj (L.obj X) ⟶ V.Q.obj Y ↦ push R r f) := by
  have t : adj.counit.app (L.obj X) = inv (L.map (adj.unit.app X)) :=
    IsIso.eq_inv_of_hom_inv_id (adj.left_triangle_components X)
  constructor
  · intro f g h
    have e (k : V.Q.obj (L.obj X) ⟶ V.Q.obj Y) :
        push L l (push R r k) ≫ V.Q.map (adj.counit.app Y) =
          V.Q.map (adj.counit.app (L.obj X)) ≫ k := by
      erw [push_push, push_nat (show V ≤ V.inverseImage (R ⋙ L) from fun _ _ g hg ↦ l _ (r g hg))
        (show V ≤ V.inverseImage (𝟭 _) from fun _ _ _ h ↦ h)
        adj.counit, push_identity]
    have : IsIso (adj.counit.app (L.obj X)) := t.symm ▸ inferInstanceAs
      (IsIso (inv (L.map (adj.unit.app X))))
    dsimp only at h
    rw [← cancel_epi (V.Q.map (adj.counit.app (L.obj X))), ← e, ← e, h]
  · intro f
    refine ⟨V.Q.map (L.map (adj.unit.app X)) ≫ push L l f ≫ V.Q.map (adj.counit.app Y), ?_⟩
    have u : R.map (L.map (adj.unit.app X)) = adj.unit.app (R.obj (L.obj X)) := by
      rw [← cancel_epi (adj.unit.app X)]
      exact (adj.unit.naturality (adj.unit.app X)).symm
    have v := push_nat (show W ≤ W.inverseImage (𝟭 _) from fun _ _ _ h ↦ h)
      (show W ≤ W.inverseImage (L ⋙ R) from fun _ _ g h ↦ r _ (l g h)) adj.unit f
    rw [push_identity] at v
    dsimp only
    rw [push_comp, push_comp, push_map, push_map, u, push_push, ← Category.assoc,
      ← v, Category.assoc, ← W.Q.map_comp, adj.right_triangle_components]
    erw [W.Q.map_id, Category.comp_id]

end

section

variable {A : Type*} [Category* A] {W : MorphismProperty A}

/-- Testing by an arrow before and after taking a represented limit. -/
private lemma precomp_iff {J : Type*} [Category* J] {D : J ⥤ A} {Z : A}
    (h : IsHomotopyLimit W D Z) {X Y : A} (a : X ⟶ Y) :
    Function.Bijective (fun f : W.Q.obj Y ⟶ W.Q.obj Z ↦ W.Q.map a ≫ f) ↔
      Function.Bijective (fun f : (diagramEquivalences W J).Q.obj ((Functor.const J).obj Y) ⟶
        (diagramEquivalences W J).Q.obj D ↦
        (diagramEquivalences W J).Q.map ((Functor.const J).map a) ≫ f) := by
  obtain ⟨c, hc⟩ := h
  let V := diagramEquivalences W J
  let e : W.Q ⋙ derivedConst W J ≅ Functor.const J ⋙ V.Q :=
    eqToIso (fac _ (const_inverts W J))
  let b (X : A) := (Iso.homCongr (e.app X) (Iso.refl (V.Q.obj D))).bijective.comp (hc X)
  erw [← Function.Bijective.of_comp_iff' (b X), ← Function.Bijective.of_comp_iff _ (b Y)]
  have n : e.inv.app X ≫ (derivedConst W J).map (W.Q.map a) =
      V.Q.map ((Functor.const J).map a) ≫ e.inv.app Y := (e.inv.naturality a).symm
  simp only [Function.comp_def, Iso.homCongr_apply, Iso.app_inv, Iso.refl_hom, Category.comp_id,
    Functor.map_comp, Category.assoc, reassoc_of% n]
  rfl

end

section Arrows
open Limits ComposableArrows
local notation "I" => Fin 2
private def u : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

section

variable {A : Type*} [Category* A] {O : A} (o : IsInitial O)

private def init : A ⥤ I ⥤ A where
  obj X := mk₁ (o.to X)
  map f := homMk₁ (𝟙 O) f (o.hom_ext _ _)
  map_id _ := hom_ext₁ rfl rfl
  map_comp _ _ := hom_ext₁ (Category.id_comp _).symm rfl

private def sourceAdj (A : Type*) [Category* A] :
    Functor.const I ⊣ (evaluation I A).obj 0 where
  unit := 𝟙 (𝟭 A)
  counit :=
    { app := fun Y ↦ homMk₁ (𝟙 _) (Y.map u) ((Category.id_comp _).trans (Category.id_comp _).symm)
      naturality := fun _ _ f ↦ hom_ext₁
        ((Category.comp_id (f.app 0)).trans (Category.id_comp _).symm)
        (f.naturality u).symm }
  left_triangle_components _ := hom_ext₁ (Category.id_comp _) (Category.id_comp _)
  right_triangle_components _ := Category.id_comp _

private def targetAdj : init o ⊣ (evaluation I A).obj 1 where
  unit := 𝟙 (𝟭 A)
  counit :=
    { app := fun _ ↦ homMk₁ (o.to _) (𝟙 _) (o.hom_ext _ _)
      naturality := fun _ _ f ↦ hom_ext₁ (o.hom_ext _ _)
        ((Category.comp_id (f.app 1)).trans (Category.id_comp _).symm) }
  left_triangle_components _ := hom_ext₁ (o.hom_ext _ _) (Category.id_comp _)
  right_triangle_components _ := Category.id_comp _

private def comparison (X : A) : (init o).obj X ⟶ (Functor.const I).obj X :=
  homMk₁ (o.to X) (𝟙 X) (o.hom_ext _ _)

private def step (A : Type*) [Category* A] :
    (evaluation I A).obj 0 ⟶ (evaluation I A).obj 1 where
  app X := X.map u
  naturality _ _ f := (f.naturality u).symm

end

section
variable {A B : Type*} [Category* A] [Category* B]
  {W : MorphismProperty A} {V : MorphismProperty B}

private lemma eval_iff {R S : B ⥤ A} (r : V ≤ W.inverseImage R)
    (s : V ≤ W.inverseImage S) (a : R ⟶ S) {X Y Z : B} (i : X ⟶ Y)
    (e : S.obj X ≅ R.obj Y) (h : S.map i = e.hom ≫ a.app Y)
    (hR : Function.Bijective (fun f : V.Q.obj Y ⟶ V.Q.obj Z ↦ push R r f))
    (hS : Function.Bijective (fun f : V.Q.obj X ⟶ V.Q.obj Z ↦ push S s f)) :
    Function.Bijective (fun f : V.Q.obj Y ⟶ V.Q.obj Z ↦ V.Q.map i ≫ f) ↔
    Function.Bijective (fun f : W.Q.obj (R.obj Y) ⟶ W.Q.obj (R.obj Z) ↦
      f ≫ W.Q.map (a.app Z)) := by
  let b := (Iso.homCongr (W.Q.mapIso e).symm (Iso.refl (W.Q.obj (S.obj Z)))).bijective
  rw [← Function.Bijective.of_comp_iff' hS, ← Function.Bijective.of_comp_iff _ hR,
    ← Function.Bijective.of_comp_iff' b]
  simp only [Function.comp_def, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Functor.mapIso_hom, Category.comp_id, push_comp, push_map, h, Functor.map_comp,
    Category.assoc, push_nat r s a]

private lemma eval_iso {R : B ⥤ A} (r : V ≤ W.inverseImage R)
    {X X' Z : B} (e : X ≅ X')
    (hR : Function.Bijective (fun f : V.Q.obj X ⟶ V.Q.obj Z ↦ push R r f)) :
    Function.Bijective (fun f : V.Q.obj X' ⟶ V.Q.obj Z ↦ push R r f) := by
  have b := (Iso.homCongr (W.Q.mapIso (R.mapIso e)) (Iso.refl _)).bijective.comp
    (hR.comp (Iso.homCongr (V.Q.mapIso e).symm (Iso.refl _)).bijective)
  simpa only [Function.comp_def, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.comp_id, push_comp, push_map,
    ← Category.assoc, ← W.Q.map_comp, ← R.map_comp, Iso.inv_hom_id, R.map_id, W.Q.map_id,
    Category.id_comp] using b

/-- A relative equivalence induces bijections on maps of the localization. -/
public theorem push_equivalence (e : A ≌ B) (l : W ≤ V.inverseImage e.functor)
    (r : V ≤ W.inverseImage e.inverse) (X Y : B) :
    Function.Bijective (fun f : V.Q.obj X ⟶ V.Q.obj Y ↦ push e.inverse r f) :=
  eval_iso r (e.counitIso.app X) (push_bijective l r e.toAdjunction (e.inverse.obj X) Y)

end

section
variable {A J : Type*} [Category* A] [Category* J]
  (W : MorphismProperty A) {O : A} (o : IsInitial O)
local notation "VI" => diagramEquivalences W I
local notation "R" => diagramEquivalences W J
local notation "U" => diagramEquivalences (VI) J

private lemma ev_rel (i : I) : (VI) ≤ W.inverseImage ((evaluation I A).obj i) :=
  fun _ _ _ hf ↦ hf i

private lemma init_rel (ho : W (𝟙 O)) : W ≤ (VI).inverseImage (init o) := by
  intro X Y f hf i
  fin_cases i
  · exact ho
  · exact hf

private lemma arrow_iff (ho : W (𝟙 O)) (D : I ⥤ A) (B : A) :
    Function.Bijective (fun f : (VI).Q.obj ((Functor.const I).obj B) ⟶ (VI).Q.obj D ↦
      (VI).Q.map (comparison o B) ≫ f) ↔
    Function.Bijective (fun f : W.Q.obj B ⟶ W.Q.obj (D.obj 0) ↦ f ≫ W.Q.map (D.map u)) := by
  have : IsIso ((sourceAdj A).unit.app B) := inferInstanceAs (IsIso (𝟙 B))
  have : IsIso ((targetAdj o).unit.app B) := inferInstanceAs (IsIso (𝟙 B))
  exact eval_iff (ev_rel W 0) (ev_rel W 1) (step A) (comparison o B) (Iso.refl B)
    (Category.id_comp _).symm
    (push_bijective (W := W) (V := VI) (L := Functor.const I) (fun _ _ _ h _ ↦ h) (ev_rel W 0) (sourceAdj A) B D)
    (push_bijective (init_rel W o ho) (ev_rel W 1) (targetAdj o) B D)

private lemma ev_diagram (D : J ⥤ I ⥤ A) (B : A) {L : A ⥤ I ⥤ A} {i : I}
    (l : W ≤ (VI).inverseImage L) (adj : L ⊣ (evaluation I A).obj i)
    [IsIso (adj.unit.app B)] :
    Function.Bijective (fun f : (U).Q.obj ((Functor.const J).obj (L.obj B)) ⟶ (U).Q.obj D ↦
      push ((Functor.whiskeringRight J _ _).obj ((evaluation I A).obj i)) (W := U) (V := R)
        (fun _ _ _ h j ↦ h j i) f) := by
  have : IsIso ((adj.whiskerRight J).unit.app ((Functor.const J).obj B)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    rw [Adjunction.whiskerRight_unit_app_app]
    exact inferInstanceAs (IsIso (adj.unit.app B))
  exact eval_iso _ (Functor.constComp J B L)
    (push_bijective (W := R) (V := U) (L := (Functor.whiskeringRight J _ _).obj L)
      (fun _ _ f hf j ↦ l (f.app j) (hf j))
      (fun _ _ _ h j ↦ h j i) (adj.whiskerRight J) ((Functor.const J).obj B) D)

private lemma diagram_iff (ho : W (𝟙 O)) (D : J ⥤ I ⥤ A) (B : A) :
    Function.Bijective (fun f : (U).Q.obj
      ((Functor.const J).obj ((Functor.const I).obj B)) ⟶ (U).Q.obj D ↦
      (U).Q.map ((Functor.const J).map (comparison o B)) ≫ f) ↔
    Function.Bijective (fun f : (R).Q.obj ((Functor.const J).obj B) ⟶ (R).Q.obj (D.flip.obj 0) ↦
      f ≫ (R).Q.map (D.flip.map u)) := by
  have : IsIso ((sourceAdj A).unit.app B) := inferInstanceAs (IsIso (𝟙 B))
  have : IsIso ((targetAdj o).unit.app B) := inferInstanceAs (IsIso (𝟙 B))
  let v := (Functor.whiskeringRight J _ _).map (step A)
  exact eval_iff (W := R) (V := U) (fun _ _ _ h j ↦ h j 0) (fun _ _ _ h j ↦ h j 1)
    v ((Functor.const J).map (comparison o B)) (Iso.refl _)
    (by ext j : 2; exact (Category.id_comp (𝟙 B)).symm)
    (ev_diagram W D B (L := Functor.const I) (fun _ _ _ h _ ↦ h) (sourceAdj A))
    (ev_diagram W D B (init_rel W o ho) (targetAdj o))

/-- A homotopy limit over the walking arrow parameter compares the effect
of a map of diagrams on coherent cones with postcomposition by the
corresponding map on the representing objects. -/
public theorem arrow_limit_iff (o : IsInitial O) (ho : W (𝟙 O)) {D : J ⥤ I ⥤ A} {Z : I ⥤ A}
    (h : IsHomotopyLimit (VI) D Z) (B : A) :
    Function.Bijective (fun f : W.Q.obj B ⟶ W.Q.obj (Z.obj 0) ↦
      f ≫ W.Q.map (Z.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) ↔
    Function.Bijective (fun f : (R).Q.obj ((Functor.const J).obj B) ⟶ (R).Q.obj (D.flip.obj 0) ↦
      f ≫ (R).Q.map (D.flip.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) :=
  (arrow_iff W o ho Z B).symm.trans ((precomp_iff h (comparison o B)).trans
    (diagram_iff W o ho D B))

end
end Arrows
end Masullo.ADII.Descent.Coherent
