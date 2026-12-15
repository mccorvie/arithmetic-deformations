module

public import Masullo.PartI.Chapter1.TaylorModel.Totalization.Functoriality
public import Mathlib.CategoryTheory.Functor.Currying
import Masullo.PartI.Chapter3.EtaleDescent.Global.Fubini
import Mathlib.Order.Fin.Basic

/-! Diagonal restriction for bicosimplicial algebra diagrams, using
the ordinal sum and the walking arrow comparison.

For a fixed pair `(p,q)`, the inclusions of the first blocks give an
augmentation from `X(p,q)` to `j ↦ X(p+j,q+j)`, with `+` denoting ordinal
sum. Collapse an extra vertex onto the last vertex of each prefix.
This gives the inverse on coherent cones pointwise. The family theorem
makes the first-block map bijective also when `(p,q)` varies.

The second blocks give a map from cones over the diagonal to cones
over this same family. Inverting the first-block map then produces
the desired extension of a diagonal cone. For `p = q` the two block
maps agree on cones by naturality, proving that restriction recovers
the original cone. -/

noncomputable section
namespace Masullo.ADII.Descent
open CategoryTheory Higher Higher.IAlgebra Coherent
open scoped Simplicial
local notation "D" => SimplexCategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation:max "V[" W "," J "]" => diagramEquivalences W J

section Pull

variable {C J K L : Type*} [Category* C] [Category* J] [Category* K] [Category* L]
  (W : MorphismProperty C) {X Y : J ⥤ C} {B : C}

private def pull (u : K ⥤ J) (f : V[W,J].Q.obj X ⟶ V[W,J].Q.obj Y) :
    V[W,K].Q.obj (u ⋙ X) ⟶ V[W,K].Q.obj (u ⋙ Y) :=
  push ((Functor.whiskeringLeft _ _ _).obj u) (W := V[W,J]) (V := V[W,K])
    (fun _ _ _ hf j ↦ hf (u.obj j)) f

private lemma pull_comp (u : K ⥤ J) (v : L ⥤ K) (f : V[W,J].Q.obj X ⟶ V[W,J].Q.obj Y) :
    pull W v (pull W u f) = pull W (v ⋙ u) f := by
  unfold pull
  erw [push_push]
  rfl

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

private lemma pull_snd (X : J ⥤ C) (B : C) :
    Function.Bijective (fun f : V[W,J].Q.obj ((Functor.const J).obj B) ⟶ V[W,J].Q.obj X ↦
      pull W (CategoryTheory.Prod.snd D J) f) := by
  let s := ((Functor.const J).obj (⦋0⦌ : D)).prod' (𝟭 J)
  let p := CategoryTheory.Prod.snd D J
  let t : 𝟭 (D × J) ⟶ p ⋙ s :=
    { app := fun a ↦ (SimplexCategory.isTerminalZero.from a.1, 𝟙 a.2)
      naturality := fun a b f ↦ _root_.Prod.ext (SimplexCategory.isTerminalZero.hom_ext _ _)
        ((Category.comp_id f.2).trans (Category.id_comp _).symm) }
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f ↦ pull W s f, fun f ↦ ?_, fun f ↦ ?_⟩
  · exact (pull_comp W p s f).trans (pull_id W f)
  · have e : Functor.whiskerRight t (p ⋙ X) = 𝟙 (p ⋙ X) := by
      ext a : 2
      exact X.map_id a.2
    have h := pull_nat W t f
    erw [e, CategoryTheory.Functor.map_id, Category.comp_id, pull_id] at h
    exact (pull_comp W s p f).trans h.symm

end Pull

-- We use the length convention making the two blocks definitionally
-- a Fin (m + n), so equations can be checked on the inclusions.
namespace SimplexSum
open CategoryTheory SimplexCategory
open scoped Simplicial

/-- Concatenate two nonempty finite ordinals. -/
private def sum (a b : D) : D := ⦋a.len + 1 + b.len⦌

/-- Inclusion of the first block. -/
private def left (a b : D) : a ⟶ sum a b :=
  mkHom (Fin.castAddOrderEmb (b.len + 1)).toOrderHom

/-- Inclusion of the second block. -/
private def right (a b : D) : b ⟶ sum a b :=
  mkHom (Fin.natAddOrderEmb (a.len + 1)).toOrderHom

private lemma ext {a b c : D} {f g : sum a b ⟶ c}
    (hl : left a b ≫ f = left a b ≫ g) (hr : right a b ≫ f = right a b ≫ g) : f = g := by
  ext i : 3
  change Fin ((a.len + 1) + (b.len + 1)) at i
  cases i using Fin.addCases with
  | left i => exact congrArg (fun k : a ⟶ c ↦ k.toOrderHom i) hl
  | right i => exact congrArg (fun k : b ⟶ c ↦ k.toOrderHom i) hr

private def append {a b c : D} (f : a ⟶ c) (g : b ⟶ c)
    (h : ∀ i j, f.toOrderHom i ≤ g.toOrderHom j) : sum a b ⟶ c :=
  mkHom (show Fin ((a.len + 1) + (b.len + 1)) →o Fin (c.len + 1) from
    { toFun := Fin.addCases (motive := fun _ ↦ Fin (c.len + 1)) f.toOrderHom g.toOrderHom
      monotone' := by
        intro i j hij
        cases i using Fin.addCases <;> cases j using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right]
        · exact f.toOrderHom.monotone hij
        · exact h _ _
        · simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hij
          omega
        · exact g.toOrderHom.monotone (by simpa using hij) })

private lemma left_append {a b c : D} (f : a ⟶ c) (g : b ⟶ c) (h) :
    left a b ≫ append f g h = f := by
  ext i : 3
  exact Fin.addCases_left (motive := fun _ ↦ Fin (c.len + 1)) (left := f.toOrderHom) (right := g.toOrderHom) i

private lemma right_append {a b c : D} (f : a ⟶ c) (g : b ⟶ c) (h) :
    right a b ≫ append f g h = g := by
  ext i : 3
  exact Fin.addCases_right (motive := fun _ ↦ Fin (c.len + 1)) (left := f.toOrderHom) (right := g.toOrderHom) i

private lemma sep (a b : D) (i j) :
    (left a b).toOrderHom i ≤ (right a b).toOrderHom j := by
  change i.val ≤ a.len + 1 + j.val
  omega

/-- Act separately on both blocks. -/
private def block {a b c d : D} (f : a ⟶ b) (g : c ⟶ d) : sum a c ⟶ sum b d :=
  append (f ≫ left b d) (g ≫ right b d) (fun _ _ ↦ sep b d _ _)

@[reassoc] private lemma left_block {a b c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    left a c ≫ block f g = f ≫ left b d := left_append _ _ _

@[reassoc] private lemma right_block {a b c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    right a c ≫ block f g = g ≫ right b d := right_append _ _ _

private lemma block_id (a b : D) : block (𝟙 a) (𝟙 b) = 𝟙 _ := by
  apply ext
  · rw [left_block, Category.id_comp, Category.comp_id]
  · rw [right_block, Category.id_comp, Category.comp_id]

private lemma block_comp {a b c d e f : D} (u : a ⟶ b) (v : b ⟶ c) (w : d ⟶ e) (z : e ⟶ f) :
    block (u ≫ v) (w ≫ z) = block u w ≫ block v z := by
  apply ext
  · rw [left_block, left_block_assoc, left_block, Category.assoc]
  · rw [right_block, right_block_assoc, right_block, Category.assoc]

/-- Adjoin a single new vertex on the left. -/
private def shift : D ⥤ D where
  obj := sum ⦋0⦌
  map f := block (𝟙 _) f
  map_id _ := block_id _ _
  map_comp f g := by rw [← block_comp, Category.id_comp]

/-- Include an ordinal after the new vertex. -/
private def after : 𝟭 D ⟶ shift where
  app := right ⦋0⦌
  naturality _ _ f := (right_block _ f).symm

/-- Include the new vertex. -/
private def before : (Functor.const D).obj ⦋0⦌ ⟶ shift where
  app := left ⦋0⦌
  naturality _ _ f := (left_block _ f).symm

private def last (p : D) : ⦋0⦌ ⟶ p := SimplexCategory.const _ _ (Fin.last _)

/-- Collapse the rightmost point of the ordinal enlarged by one vertex. -/
private def collapse (p : D) : sum p ⦋0⦌ ⟶ p :=
  append (𝟙 p) (last p) (fun i _ ↦ Fin.le_last i)

private lemma left_collapse (p : D) : left p ⦋0⦌ ≫ collapse p = 𝟙 p := left_append _ _ _

private def joinTail (p j : D) : sum ⦋0⦌ j ⟶ sum p j :=
  block (last p) (𝟙 j)

/-- Identify the new vertex with the last vertex of the fixed prefix. -/
private def retract (p j : D) : sum p (shift.obj j) ⟶ sum p j :=
  append (left p j) (joinTail p j) (by
    intro i k
    change Fin ((0 + 1) + (j.len + 1)) at k
    cases k using Fin.addCases with
    | left k =>
      change _ ≤ (left ⦋0⦌ j ≫ block (last p) (𝟙 j)).toOrderHom k
      rw [left_block]
      exact (left p j).toOrderHom.monotone (Fin.le_last _)
    | right k =>
      change _ ≤ (right ⦋0⦌ j ≫ block (last p) (𝟙 j)).toOrderHom k
      rw [right_block, Category.id_comp]
      exact sep p j _ _)

private lemma left_retract (p j : D) : left p _ ≫ retract p j = left p j :=
  left_append _ _ _

private lemma right_retract (p j : D) : right p _ ≫ retract p j = block (last p) (𝟙 j) :=
  right_append _ _ _

private lemma after_retract (p j : D) :
    block (𝟙 p) (after.app j) ≫ retract p j = 𝟙 _ := by
  apply ext
  · rw [left_block_assoc, left_retract, Category.id_comp, Category.comp_id]
    rfl
  · change right _ _ ≫ block (𝟙 p) (right ⦋0⦌ j) ≫ retract p j = _
    erw [right_block_assoc, right_retract, right_block, Category.id_comp]

private lemma before_retract (p j : D) :
    block (𝟙 p) (before.app j) ≫ retract p j = collapse p ≫ left p j := by
  apply ext
  · erw [left_block_assoc, left_retract, ← Category.assoc, left_collapse, Category.id_comp]
  · change right _ _ ≫ block (𝟙 p) (left ⦋0⦌ j) ≫ retract p j = _
    erw [right_block_assoc, right_retract, left_block, ← Category.assoc]
    erw [show right p _ ≫ collapse p = last p from right_append _ _ _]

private lemma retract_nat (p : D) {i j : D} (f : i ⟶ j) :
    block (𝟙 p) (shift.map f) ≫ retract p j = retract p i ≫ block (𝟙 p) f := by
  apply ext
  · rw [left_block_assoc, left_retract, ← Category.assoc, left_retract, left_block]
  · rw [right_block_assoc, right_retract, ← Category.assoc, right_retract]
    change block (𝟙 _) f ≫ _ = _
    erw [← block_comp, ← block_comp, Category.id_comp, Category.comp_id]

end SimplexSum

section Contraction
open SimplexSum

variable {C : Type*} [Category* C] (W : MorphismProperty C)

private lemma contract {A : C} {X : D ⥤ C} (a : (Functor.const D).obj A ⟶ X)
    (b : X.obj ⦋0⦌ ⟶ A) (r : SimplexSum.shift ⋙ X ⟶ X)
    (hab : a.app ⦋0⦌ ≫ b = 𝟙 A)
    (hd : ∀ j, X.map (SimplexSum.after.app j) ≫ r.app j = 𝟙 _)
    (he : ∀ j, X.map (SimplexSum.before.app j) ≫ r.app j = b ≫ a.app j) :
    ConeEquivalence W a := by
  let z := (Functor.const D).obj ⦋0⦌
  let t : 𝟭 D ⟶ z :=
    { app := fun j ↦ SimplexCategory.isTerminalZero.from j
      naturality := fun _ _ _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _ }
  let p : z ⋙ X ⟶ (Functor.const D).obj A :=
    { app := fun _ ↦ b
      naturality := fun _ _ _ ↦ by
        change X.map (𝟙 _) ≫ b = b ≫ 𝟙 _
        rw [X.map_id, Category.id_comp, Category.comp_id] }
  have h₁ : Functor.whiskerLeft z a ≫ p = 𝟙 ((Functor.const D).obj A) :=
    NatTrans.ext (funext fun _ ↦ hab)
  have h₂ : Functor.whiskerRight SimplexSum.after X ≫ r = 𝟙 X := NatTrans.ext (funext hd)
  have h₃ : Functor.whiskerRight SimplexSum.before X ≫ r = p ≫ a := NatTrans.ext (funext he)
  intro B
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f ↦ pull W z f ≫ V[W,D].Q.map p, fun f ↦ ?_, fun f ↦ ?_⟩
  · have h := pull_nat W t f
    have e : Functor.whiskerRight t ((Functor.const D).obj A) = 𝟙 ((Functor.const D).obj A) := rfl
    erw [e, CategoryTheory.Functor.map_id, Category.comp_id, pull_id] at h
    dsimp only
    erw [pull_post, Category.assoc, ← Functor.map_comp, h₁, CategoryTheory.Functor.map_id,
      Category.comp_id, ← h]
  · dsimp only
    have k := (pull_nat W SimplexSum.before f).trans (pull_nat W SimplexSum.after f).symm
    erw [Category.assoc, ← Functor.map_comp, ← h₃, Functor.map_comp, ← Category.assoc, k,
      Category.assoc, ← Functor.map_comp, h₂, CategoryTheory.Functor.map_id, Category.comp_id,
      pull_id]

private def extend (p : D × D) : D ⥤ D × D where
  obj j := (SimplexSum.sum p.1 j, SimplexSum.sum p.2 j)
  map f := (block (𝟙 _) f, block (𝟙 _) f)
  map_id _ := _root_.Prod.ext (block_id _ _) (block_id _ _)
  map_comp f g := _root_.Prod.ext
    (by change block (𝟙 _) (f ≫ g) = block _ f ≫ block _ g; rw [← block_comp, Category.id_comp])
    (by change block (𝟙 _) (f ≫ g) = block _ f ≫ block _ g; rw [← block_comp, Category.id_comp])

private def extendMap (p : D × D) (F : D × D ⥤ C) :
    (Functor.const D).obj (F.obj p) ⟶ extend p ⋙ F where
  app j := F.map (left p.1 j, left p.2 j)
  naturality i j f := by
    erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← F.map_comp]
    exact congrArg F.map (_root_.Prod.ext
      ((left_block (𝟙 _) f).trans (Category.id_comp _)).symm
      ((left_block (𝟙 _) f).trans (Category.id_comp _)).symm)

private lemma extend_equivalence (p : D × D) (F : D × D ⥤ C) :
    ConeEquivalence W (extendMap p F) := by
  let r : SimplexSum.shift ⋙ extend p ⟶ extend p :=
    { app := fun j ↦ (retract p.1 j, retract p.2 j)
      naturality := fun _ _ f ↦ _root_.Prod.ext (retract_nat _ f) (retract_nat _ f) }
  apply contract W _ (F.map (collapse p.1, collapse p.2)) (Functor.whiskerRight r F)
  · erw [extendMap, ← F.map_comp, ← F.map_id p]
    exact congrArg F.map (_root_.Prod.ext (left_collapse p.1) (left_collapse p.2))
  · intro j
    erw [Functor.comp_map, Functor.whiskerRight_app, ← F.map_comp, ← F.map_id]
    exact congrArg F.map (_root_.Prod.ext (after_retract _ _) (after_retract _ _))
  · intro j
    simp only [Functor.comp_map, Functor.whiskerRight_app, extendMap, ← F.map_comp]
    exact congrArg F.map (_root_.Prod.ext (before_retract _ _) (before_retract _ _))

end Contraction

section Families
open SimplexSum
local notation "Weak" => weakEquivalences
local notation "fstD" => CategoryTheory.Prod.fst
local notation "sndD" => CategoryTheory.Prod.snd

private lemma uncurry_cones {C K J : Type*} [Category* C] [Category* K] [Category* J]
    (W : MorphismProperty C) {X Y : K × J ⥤ C} (g : X ⟶ Y)
    (h : ConeEquivalence V[W,J] (Functor.curry.map g)) : ConeEquivalence W g := by
  intro B
  let e : (K ⥤ J ⥤ C) ≌ (K × J ⥤ C) := Functor.currying
  have b := push_equivalence (W := V[V[W,J],K]) (V := V[W,K × J]) e
    (fun _ _ _ hf j ↦ hf j.1 j.2) (fun _ _ _ hf i j ↦ hf (i,j))
    ((Functor.const (K × J)).obj B)
  have t := (h ((Functor.const J).obj B)).comp (b X)
  apply (Function.Bijective.of_comp_iff' (b Y) _).mp
  refine Eq.mp (congrArg Function.Bijective (show _ = _ from ?_)) t
  funext f
  dsimp only [Function.comp_def]
  erw [push_comp, push_map]
  rfl

private lemma cone_iso {C K : Type*} [Category* C] [Category* K]
    (W : MorphismProperty C) {X Y Z : K ⥤ C} (e : X ≅ Y) (f : Y ⟶ Z)
    (h : ConeEquivalence W (e.hom ≫ f)) : ConeEquivalence W f := by
  intro B
  apply (Function.Bijective.of_comp_iff _
    (V[W,K].Q.mapIso e).homToEquiv.bijective).mp
  simpa only [Function.comp_def, Iso.homToEquiv_apply, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] using h B

variable {J : Type} [SmallCategory J]

private def join (u : J ⥤ D × D) : D × J ⥤ D × D where
  obj a := (extend (u.obj a.2)).obj a.1
  map {a b} f := (block (u.map f.2).1 f.1, block (u.map f.2).2 f.1)
  map_id a := by
    change (block (u.map (𝟙 a.2)).1 (𝟙 a.1), block (u.map (𝟙 a.2)).2 (𝟙 a.1)) = _
    rw [u.map_id]
    exact _root_.Prod.ext (block_id _ _) (block_id _ _)
  map_comp {a b c} f g := by
    change (block (u.map (f.2 ≫ g.2)).1 (f.1 ≫ g.1),
      block (u.map (f.2 ≫ g.2)).2 (f.1 ≫ g.1)) = _
    rw [u.map_comp]
    exact _root_.Prod.ext (block_comp _ _ _ _) (block_comp _ _ _ _)

private def enter (u : J ⥤ D × D) : sndD D J ⋙ u ⟶ join u where
  app _ := (left _ _, left _ _)
  naturality _ _ _ := _root_.Prod.ext (left_block _ _).symm (left_block _ _).symm

private def enterRight (u : J ⥤ D × D) : fstD D J ⋙ Functor.diag D ⟶ join u where
  app _ := (right _ _, right _ _)
  naturality _ _ _ := _root_.Prod.ext (right_block _ _).symm (right_block _ _).symm

private lemma join_cones {M : DiscreteModel} (T : Totalization M)
    (u : J ⥤ D × D) (X : D × D ⥤ CommAlgCat.{0} Sh) :
    ConeEquivalence (Weak) (Functor.whiskerRight (enter u) (X ⋙ M.embed)) := by
  let g := Functor.whiskerRight (enter u) X
  let f := (flipFunctor _ _ _).map (Functor.curry.map g)
  apply uncurry_cones
  apply family_cone_equivalence T f
  intro j
  let F := X ⋙ M.embed
  let v : D ⥤ D × D := CategoryTheory.Prod.sectL D j ⋙ join u
  have hv : v = extend (u.obj j) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b k
    change (block (u.map (𝟙 j)).1 k, block (u.map (𝟙 j)).2 k) = _
    erw [u.map_id, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  let e := (Functor.constComp D j (u ⋙ F)).symm
  apply cone_iso (Weak) e
  have c := extend_equivalence (Weak) (u.obj j) F
  let y : (Functor.const D).obj (F.obj (u.obj j)) ⟶ v ⋙ F :=
    e.hom ≫ Functor.whiskerRight (f.app j) M.embed
  have h : y ≫ Functor.whiskerRight (eqToHom hv) F = extendMap _ F := by
    ext a : 2
    rw [NatTrans.comp_app, Functor.whiskerRight_app, eqToHom_app]
    erw [eqToHom_refl, F.map_id, Category.comp_id]
    exact Category.id_comp _
  intro B
  have t := c B
  rw [← h, Functor.map_comp] at t
  apply (Function.Bijective.of_comp_iff'
    (V[Weak,D].Q.mapIso (Functor.isoWhiskerRight (eqToIso hv) F)).homToEquiv.bijective _).mp
  change Function.Bijective (fun t : V[Weak,D].Q.obj ((Functor.const D).obj B) ⟶ _ ↦
    (t ≫ V[Weak,D].Q.map y) ≫ V[Weak,D].Q.map (Functor.whiskerRight (eqToHom hv) F))
  simpa only [Category.assoc] using t

private def leftCone {C : Type*} [Category* C] (W : MorphismProperty C)
    (X : D × D ⥤ C) (u : J ⥤ D × D) {B : C}
    (f : V[W,J].Q.obj ((Functor.const J).obj B) ⟶ V[W,J].Q.obj (u ⋙ X)) :
    V[W,D × J].Q.obj ((Functor.const (D × J)).obj B) ⟶ V[W,D × J].Q.obj (join u ⋙ X) :=
  pull W (sndD D J) f ≫ V[W,D × J].Q.map (Functor.whiskerRight (enter u) X)

private def rightCone {C : Type*} [Category* C] (W : MorphismProperty C)
    (X : D × D ⥤ C) (u : J ⥤ D × D) {B : C}
    (f : V[W,D].Q.obj ((Functor.const D).obj B) ⟶ V[W,D].Q.obj (Functor.diag D ⋙ X)) :
    V[W,D × J].Q.obj ((Functor.const (D × J)).obj B) ⟶ V[W,D × J].Q.obj (join u ⋙ X) :=
  pull W (fstD D J) f ≫ V[W,D × J].Q.map (Functor.whiskerRight (enterRight u) X)

private lemma leftCone_bijective {M : DiscreteModel} (T : Totalization M)
    (X : D × D ⥤ CommAlgCat.{0} Sh) (u : J ⥤ D × D) (B : IAlgebra) :
    Function.Bijective (leftCone (Weak) (X ⋙ M.embed) u (B := B)) :=
  (join_cones T u X B).comp (pull_snd (Weak) (u ⋙ X ⋙ M.embed) B)

local notation "d" => Functor.diag D
local notation "ii" => 𝟭 (D × D)

variable {C : Type*} [Category* C] (W : MorphismProperty C) (X : D × D ⥤ C) {B : C}

private lemma leftCone_id (f : V[W,D × D].Q.obj ((Functor.const _).obj B) ⟶ V[W,D × D].Q.obj X) :
    leftCone W X (ii) f = rightCone W X (ii) (pull W (d) f) := by
  unfold leftCone rightCone
  erw [pull_comp, pull_nat W (enterRight (ii))]
  exact pull_nat W (enter (ii)) f

private lemma leftCone_diag (g : V[W,D].Q.obj ((Functor.const _).obj B) ⟶ V[W,D].Q.obj ((d) ⋙ X)) :
    leftCone W X (d) g = rightCone W X (d) g := by
  let z := join (d) ⋙ fstD D D
  let l : sndD D D ⟶ z := { app := fun _ ↦ left _ _
                            naturality := fun _ _ _ ↦ (left_block _ _).symm }
  let r : fstD D D ⟶ z := { app := fun _ ↦ right _ _
                            naturality := fun _ _ _ ↦ (right_block _ _).symm }
  exact (pull_nat W l g).trans (pull_nat W r g).symm

private lemma compare_cones
    (f : V[W,D × D].Q.obj ((Functor.const _).obj B) ⟶ V[W,D × D].Q.obj X)
    (g : V[W,D].Q.obj ((Functor.const _).obj B) ⟶ V[W,D].Q.obj ((d) ⋙ X))
    (h : leftCone W X (ii) f = rightCone W X (ii) g) :
    leftCone W X (d) (pull W (d) f) = leftCone W X (d) g := by
  rw [leftCone_diag W X g]
  let k := (𝟭 D).prod (d)
  have t := congrArg (fun m ↦ pull W k m) h
  dsimp only [leftCone, rightCone] at t ⊢
  erw [pull_post, pull_post, pull_comp, pull_comp] at t
  erw [pull_comp]
  exact t

private lemma diag_bijective {M : DiscreteModel} (T : Totalization M)
    (F : D × D ⥤ CommAlgCat.{0} Sh) (B : IAlgebra) :
    Function.Bijective (fun f : V[Weak,D × D].Q.obj ((Functor.const _).obj B) ⟶
      V[Weak,D × D].Q.obj (F ⋙ M.embed) ↦ pull (Weak) (d) f) := by
  have b := leftCone_bijective T F (ii) B
  let G := F ⋙ M.embed
  constructor
  · intro x y e
    apply b.injective
    dsimp only at e
    rw [leftCone_id, leftCone_id, e]
  · intro g
    obtain ⟨f, hf⟩ := b.surjective (rightCone (Weak) G (ii) g)
    exact ⟨f, (leftCone_bijective T F (d) B).injective (compare_cones (Weak) G f g hf)⟩

end Families

section Diagonal
local notation "Weak" => weakEquivalences

private lemma strict_to_curried {C : Type*} [Category* C] (W : MorphismProperty C)
    (X : D ⥤ D ⥤ C)
    (h : ∀ B : C, Function.Bijective (fun f :
      V[W,D × D].Q.obj ((Functor.const _).obj B) ⟶ V[W,D × D].Q.obj (Functor.uncurry.obj X) ↦
        pull W (Functor.diag D) f)) : DiagonalRestrictionBijective W X := by
  apply diagonal_of_push
  intro B
  let A := (Functor.const D).obj ((Functor.const D).obj B)
  have e : Functor.uncurry.obj A = (Functor.const _).obj B := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  let E : (D × D ⥤ C) ≌ (D ⥤ D ⥤ C) := Functor.currying.symm
  have hu := push_equivalence (W := V[W,D × D]) (V := V[V[W,D],D]) E
    (fun _ _ _ hf i j ↦ hf (i,j)) (fun _ _ _ hf i ↦ hf i.1 i.2) A X
  have hk : Function.Bijective (fun f :
      V[W,D × D].Q.obj (Functor.uncurry.obj A) ⟶ V[W,D × D].Q.obj (Functor.uncurry.obj X) ↦
        pull W (Functor.diag D) f) := by
    rw [e]
    exact h B
  refine Eq.mp (congrArg Function.Bijective (show _ = _ from ?_)) (hk.comp hu)
  funext f
  dsimp only [Function.comp_def, pull]
  erw [push_push]
  rfl

/-- Paper: Theorem I.3.2.1.4, p. 84. The diagonal computes the iterated
homotopy limit of any bicosimplicial discrete algebra. The universal
properties are taken in localizations of whole diagram categories. -/
public theorem totalization_diagonal_limit {M : DiscreteModel} (T : Totalization M)
    (F : D ⥤ D ⥤ CommAlgCat.{0} Sh) :
    IsHomotopyLimit weakEquivalences (F ⋙ T.total)
      (T.total.obj (Functor.diag _ ⋙ Functor.uncurry.obj F)) := by
  apply iterated_limit_of_diagonal_restriction T F
  apply strict_to_curried
  intro B
  have e : Functor.uncurry.obj (F ⋙ (Functor.whiskeringRight _ _ _).obj M.embed).flip =
      Functor.uncurry.obj F.flip ⋙ M.embed := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro a b u
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (M.embed.map_comp _ _).symm
  rw [e]
  exact diag_bijective T (Functor.uncurry.obj F.flip) B

end Diagonal
end Masullo.ADII.Descent
