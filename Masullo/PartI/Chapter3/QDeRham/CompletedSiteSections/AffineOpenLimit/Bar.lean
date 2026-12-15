module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.BarAffine
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.AffineOpenLimit.Families
import Masullo.PartI.Chapter1.TaylorModel.Totalization.Products
import Masullo.PartI.Chapter3.EtaleDescent.Global.Restriction
import Masullo.PartI.Chapter3.EtaleDescent.Products.NormalizedProducts

/-!
# Coherent cones over a basis

ADII v1, Theorem 8.2.1, p. 18. Comparing a diagram on affine opens
with its cosimplicial replacement requires cones in the localization
of diagrams. Appending the identity contracts the replacement locally.
Splitting a chain into two blocks detects equality of global cones.

For a test algebra Z we use two operations in localized diagram categories.

* `alongBar` takes products of a cone from Z, preceded by the diagonal
  map repeating Z at every chain.
* `restrictCone` pulls a cone over the global bar back to the family
  of bars over individual basis elements.

Their composite is the simultaneous augmentation, which induces a
bijection by contraction. To see that the second operation is injective,
`recover` reads off a global chain by restricting over the first element
of its suffix and projecting to the prefix. This gives the map induced
by the first block inclusion. On a cone this agrees with the second
block inclusion, where the ordinal sum comparison applies.
-/

noncomputable section
namespace Masullo.ADII.Site.OpenLimit
open CategoryTheory Limits Opposite Masullo.ADII.Affine Higher Higher.IAlgebra Descent
open Coherent AffineBar
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation:max "V[" W "," J "]" => diagramEquivalences W J

private def zeroSimplex : Δ ⥤ Δ := (Functor.const Δ).obj (⦋0⦌ : Δ)

private def terminate : 𝟭 Δ ⟶ zeroSimplex where
  app j := SimplexCategory.isTerminalZero.from j
  naturality _ _ _ := SimplexCategory.isTerminalZero.hom_ext _ _

section Replacement

-- The chart index and its contraction are those of Sec7g_AffineBar.
-- Products here must also allow large morphism types (integral algebras).
variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D]
  {E : Type*} [Category* E] [HasProducts.{0} E]
  (U : C ⥤ D) (F : Cᵒᵖ ⥤ E)
variable {Y Z W : D} {a b : SimplexCategory}

private def coeff {U : C ⥤ D} (s : Index U Y a) : E := F.obj (op (s.chain.obj 0))

private def atBase (Y : D) : SimplexCategory ⥤ E where
  obj a := ∏ᶜ (coeff F : Index U Y a → E)
  map θ := Pi.lift fun s => Pi.π (coeff F) (s.restrict θ) ≫ F.map (s.first θ).op
  map_id a := by
    apply Pi.hom_ext
    intro s
    erw [Pi.lift_comp_π, Index.first_id, op_id, F.map_id, Category.id_comp]
    exact Pi.π_comp_eqToHom (coeff F) (s.restrict_id)
  map_comp θ φ := by
    apply Pi.hom_ext
    intro s
    erw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      Index.first_comp, op_comp, Functor.map_comp, Category.assoc]
    have h := Pi.π_comp_eqToHom (coeff F) (s.restrict_comp θ φ)
    erw [eqToHom_refl, Category.comp_id] at h
    erw [h]
    rfl

private def pullback (f : Y ⟶ Z) : atBase U F Z ⟶ atBase U F Y where
  app a := Pi.lift fun s => Pi.π (coeff F) (s.post f)
  naturality a b θ := by
    apply Pi.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc]
    dsimp only [atBase]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    have h := Pi.π_comp_eqToHom (coeff F) (s.restrict_post θ f)
    erw [eqToHom_refl, Category.comp_id] at h
    erw [h]
    rfl

private def bar : Dᵒᵖ ⥤ SimplexCategory ⥤ E where
  obj Y := atBase U F Y.unop
  map f := pullback U F f.unop
  map_id Y := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Pi.hom_ext
    intro s
    erw [NatTrans.id_app, Category.id_comp]
    dsimp only [pullback]
    erw [Pi.lift_comp_π]
    have h := Pi.π_comp_eqToHom (coeff F) s.post_id
    erw [eqToHom_refl, Category.comp_id] at h
    exact h
  map_comp f g := by
    refine NatTrans.ext (funext fun a => ?_)
    apply Pi.hom_ext
    intro s
    erw [NatTrans.comp_app, Category.assoc]
    dsimp only [pullback]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
    have h := Pi.π_comp_eqToHom (coeff F) (s.post_comp g.unop f.unop)
    erw [eqToHom_refl, Category.comp_id] at h
    exact h

private def π {U : C ⥤ D} (s : Index U Y a) :
    ((bar U F).obj (op Y)).obj a ⟶ F.obj (op (s.chain.obj 0)) :=
  Pi.π (coeff F) s

private theorem hom_ext {U : C ⥤ D} {F : Cᵒᵖ ⥤ E} {P : E}
    {f g : P ⟶ ((bar U F).obj (op Y)).obj a}
    (h : ∀ s : Index U Y a, f ≫ π F s = g ≫ π F s) : f = g :=
  Pi.hom_ext f g h

@[reassoc] private theorem map_π {U : C ⥤ D} (θ : a ⟶ b) (s : Index U Y b) :
    ((bar U F).obj (op Y)).map θ ≫ π F s =
      π F (s.restrict θ) ≫ F.map (s.first θ).op :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y b =>
    Pi.π (coeff F) (i.restrict θ) ≫ F.map (i.first θ).op) s

@[reassoc] private theorem pullback_π {U : C ⥤ D} (f : Y ⟶ Z) (s : Index U Y a) :
    ((bar U F).map f.op).app a ≫ π F s = π F (s.post f) :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U Y a => Pi.π (coeff F) (i.post f)) s

section Augmentation

variable [U.Full] [U.Faithful]

private def augmentationAt (X : C) :
    (Functor.const SimplexCategory).obj (F.obj (op X)) ⟶ (bar U F).obj (op (U.obj X)) where
  app a := Pi.lift fun s : Index U (U.obj X) a => F.map (U.preimage s.base).op
  naturality a b θ := by
    apply hom_ext
    intro s
    erw [Functor.const_obj_map, Category.id_comp, Category.assoc, map_π]
    dsimp only [π]
    erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc, ← F.map_comp, ← op_comp]
    erw [← s.first_base θ, Functor.preimage_comp, Functor.preimage_map]

private def augmentation :
    F ⋙ Functor.const SimplexCategory ⟶ U.op ⋙ bar U F where
  app X := augmentationAt U F X.unop
  naturality X X' f := by
    refine NatTrans.ext (funext fun a => ?_)
    dsimp only [Functor.comp_map, NatTrans.comp_app, Functor.const_map_app, Functor.op_map]
    apply hom_ext
    intro s
    rw [Category.assoc, Category.assoc, pullback_π]
    dsimp only [π, augmentationAt]
    erw [Pi.lift_comp_π, Pi.lift_comp_π, ← F.map_comp]
    erw [Index.base_post, Functor.preimage_comp s.base (U.map f.unop),
      Functor.preimage_map f.unop, op_comp]
    rfl

@[reassoc] private theorem augmentation_π (X : C) (s : Index U (U.obj X) a) :
    ((augmentation U F).app (op X)).app a ≫ π F s = F.map (U.preimage s.base).op :=
  Pi.lift_comp_π (f := coeff F) (fun i : Index U (U.obj X) a =>
    F.map (U.preimage i.base).op) s

end Augmentation

open SimplexCategory

@[reassoc] private theorem last_map_π {n : ℕ} (s : Index U Y ⦋n + 1⦌) :
    ((bar U F).obj (op Y)).map (δ (Fin.last (n + 1))) ≫ π F s =
      π F (s.restrict (Index.incl n)) := by
  rw [← Index.incl_eq, map_π]
  have h : s.first (Index.incl n) = 𝟙 (s.chain.obj 0) := s.chain.map_id _
  erw [h, op_id, F.map_id, Category.comp_id]

section Contraction

variable (X : C) {m n : ℕ}

local notation "B" => Functor.obj (bar U F) (op (Functor.obj U X))

private def retraction : (B).obj ⦋0⦌ ⟶ F.obj (op X) :=
  π F (Index.point U X)

variable [U.Full] [U.Faithful]

private theorem augmentation_retraction :
    ((augmentation U F).app (op X)).app ⦋0⦌ ≫ retraction U F X = 𝟙 (F.obj (op X)) := by
  unfold retraction
  erw [augmentation_π]
  change F.map (U.preimage (U.map (𝟙 X) ≫ 𝟙 _)).op = _
  rw [Category.comp_id, Functor.preimage_map, op_id, F.map_id]

private def extra (n : ℕ) : (B).obj ⦋n + 1⦌ ⟶ (B).obj ⦋n⦌ :=
  Pi.lift fun s : Index U (U.obj X) ⦋n⦌ =>
    π F s.append ≫ eqToHom (congrArg (coeff F : Index U (U.obj X) ⦋n⦌ → E) s.append_incl)

private theorem extra_π_append (s : Index U (U.obj X) ⦋n⦌) :
    extra U F X n ≫ π F s = π F s.append ≫
      eqToHom (congrArg (coeff F : Index U (U.obj X) ⦋n⦌ → E) s.append_incl) := by
  dsimp only [extra, π]
  erw [Pi.lift_comp_π]

@[reassoc] private theorem extra_π (s : Index U (U.obj X) ⦋n + 1⦌) (hs : s.EndsAtId) :
    extra U F X n ≫ π F (s.restrict (Index.incl n)) = π F s := by
  have h : (s.restrict (Index.incl n)).append = s := by
    rw [Index.incl_eq, hs.restrict_append]
  rw [extra_π_append]
  exact Pi.π_comp_eqToHom (coeff F) h

section

private theorem hom_ext_terminal {P : E} {f g : P ⟶ (B).obj ⦋n⦌}
    (h : ∀ s : Index U (U.obj X) ⦋n + 1⦌, s.EndsAtId →
      f ≫ π F (s.restrict (Index.incl n)) = g ≫ π F (s.restrict (Index.incl n))) :
    f = g := by
  apply hom_ext
  intro r
  exact r.append_incl ▸ h _ r.append_endsAtId

end

private theorem last_comp_extra (n : ℕ) :
    (B).map (δ (Fin.last (n + 1))) ≫ extra U F X n = 𝟙 _ := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, extra_π U F X s hs, last_map_π, Category.id_comp]

private theorem map_comp_extra (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : ⦋m + 1⦌ ⟶ ⦋n + 1⦌)
    (h : δ (Fin.last (m + 1)) ≫ φ = θ ≫ δ (Fin.last (n + 1)))
    (e : φ.toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1)) :
    (B).map φ ≫ extra U F X n = extra U F X m ≫ (B).map θ := by
  apply hom_ext_terminal
  intro s hs
  erw [Category.assoc, extra_π U F X s hs, Category.assoc, ← last_map_π U F s,
    ← (B).map_comp_assoc, ← h, (B).map_comp_assoc, map_π, last_map_π_assoc,
    extra_π_assoc U F X _ (hs.restrict φ e)]
  rfl

private theorem first_comp_extra :
    (B).map (δ (0 : Fin 2)) ≫ extra U F X 0 =
      retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ := by
  apply hom_ext_terminal
  intro s hs
  have h := (hs.restrict (δ (0 : Fin 2)) rfl).eq_point
  have hn (i : Fin 2) :
      ((augmentation U F).app (op X)).app ⦋0⦌ ≫ (B).map (δ i) =
        ((augmentation U F).app (op X)).app ⦋1⦌ := by
    exact (CategoryTheory.NatTrans.naturality ((augmentation U F).app (op X)) (δ i)).symm.trans
      (Category.id_comp _)
  erw [Category.assoc, extra_π U F X s hs, Category.assoc, ← last_map_π U F s,
    ← Category.assoc (((augmentation U F).app (op X)).app ⦋0⦌), hn, ← hn 0, Category.assoc,
    map_π]
  have hp (i : Index U (U.obj X) ⦋0⦌) (hi : i = Index.point U X) :
      retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ ≫ π F i = π F i := by
    subst i
    change retraction U F X ≫ ((augmentation U F).app (op X)).app ⦋0⦌ ≫ retraction U F X =
      retraction U F X
    erw [augmentation_retraction, Category.comp_id]
  erw [← Category.assoc (((augmentation U F).app (op X)).app ⦋0⦌), ← Category.assoc, hp _ h]
  rfl

end Contraction
end Replacement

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

end Localization

section Pull

variable {C J K L : Type*} [Category* C] [Category* J] [Category* K] [Category* L]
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

private lemma contract {A : C} {X : Δ ⥤ C} (a : (Functor.const Δ).obj A ⟶ X)
    (b : X.obj ⦋0⦌ ⟶ A) (r : shift ⋙ X ⟶ X)
    (hab : a.app ⦋0⦌ ≫ b = 𝟙 A)
    (hd : ∀ j, X.map (after.app j) ≫ r.app j = 𝟙 _)
    (he : ∀ j, X.map (before.app j) ≫ r.app j = b ≫ a.app j) :
    ConeEquivalence W a := by
  let z := (Functor.const Δ).obj ⦋0⦌
  let t : 𝟭 Δ ⟶ z :=
    { app := fun j ↦ SimplexCategory.isTerminalZero.from j
      naturality := fun _ _ _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _ }
  let p : z ⋙ X ⟶ (Functor.const Δ).obj A :=
    { app := fun _ ↦ b
      naturality := fun _ _ _ ↦ by
        change X.map (𝟙 _) ≫ b = b ≫ 𝟙 _
        rw [X.map_id, Category.id_comp, Category.comp_id] }
  have h₁ : Functor.whiskerLeft z a ≫ p = 𝟙 ((Functor.const Δ).obj A) :=
    NatTrans.ext (funext fun _ ↦ hab)
  have h₂ : Functor.whiskerRight after X ≫ r = 𝟙 X := NatTrans.ext (funext hd)
  have h₃ : Functor.whiskerRight before X ≫ r = p ≫ a := NatTrans.ext (funext he)
  intro B
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f ↦ pull W z f ≫ V[W,Δ].Q.map p, fun f ↦ ?_, fun f ↦ ?_⟩
  · have h := pull_nat W t f
    have e : Functor.whiskerRight t ((Functor.const Δ).obj A) = 𝟙 ((Functor.const Δ).obj A) := rfl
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

section Change
variable {C : Type} [SmallCategory C] {D : Type 1} [Category.{0} D] (U : C ⥤ D)
  {E : Type*} [Category* E] [HasProducts.{0} E] {F G : Cᵒᵖ ⥤ E}

private def barMap (τ : F ⟶ G) : bar U F ⟶ bar U G where
  app Y :=
    { app a := Limits.Pi.map (f := coeff F) (g := coeff G)
        (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
      naturality := by
        intro a b θ
        apply hom_ext
        intro s
        erw [Category.assoc, Pi.map_π, ← Category.assoc, map_π, Category.assoc,
          τ.naturality, Category.assoc, map_π, Pi.map_π_assoc]
        rfl }
  naturality Y Z f := by
    refine NatTrans.ext (funext fun a => ?_)
    apply hom_ext
    intro s
    dsimp only [NatTrans.comp_app]
    erw [Category.assoc, Pi.map_π, ← Category.assoc, pullback_π, Category.assoc,
      pullback_π, Pi.map_π]
    rfl

@[reassoc] private theorem barMap_π (τ : F ⟶ G) {Y : D} {a : Δ} (s : Index U Y a) :
    ((barMap U τ).app (op Y)).app a ≫ π G s = π F s ≫ τ.app (op (s.chain.obj 0)) :=
  Pi.map_π (f := coeff F) (g := coeff G) (fun i => τ.app (op (i.chain.obj 0))) s

private def barFunctor (E : Type*) [Category* E] [HasProducts.{0} E] :
    (Cᵒᵖ ⥤ E) ⥤ Dᵒᵖ ⥤ Δ ⥤ E where
  obj := bar U
  map := barMap U
  map_id F := by
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
    exact Limits.Pi.map_id (f := (coeff F : Index U Y.unop a → E))
  map_comp {F G H} τ σ := by
    refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun a => ?_))
    exact (Limits.Pi.map_comp_map (f := coeff F) (g := coeff G) (h := coeff H)
      (fun s : Index U Y.unop a => τ.app (op (s.chain.obj 0)))
      (fun s => σ.app (op (s.chain.obj 0)))).symm

end Change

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

variable [Quiver.IsThin D] [Quiver.IsThin J]

private lemma prefix_left (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (f : i ⟶ a) (h k) :
    (headPart s u v h).restrict f = headPart s (f ≫ u) v k := by
  dsimp only [headPart, AffineBar.Index.restrict]
  exact congrArg (AffineBar.Index.mk _) (Subsingleton.elim _ _)

private lemma prefix_right (s : Index U Y c) (u : a ⟶ c) (v : b ⟶ c)
    (g : j ⟶ b) (h k) :
    (headPart s u v h).post (U.map ((s.restrict v).first g)) = headPart s u (g ≫ v) k :=
  congrArg (AffineBar.Index.mk _) (Subsingleton.elim _ _)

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
    congrArg (AffineBar.Index.mk _) (Subsingleton.elim _ _)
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
  simpa only [(ordinalSum.obj i).map_id, Category.comp_id, Category.id_comp] using secondBlock_map f (𝟙 b)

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

variable [Quiver.IsThin D] [Quiver.IsThin J] (F : Jᵒᵖ ⥤ A)
local notation "B" => Functor.obj (global U Y) F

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
    congrArg (AffineBar.Index.mk _) (Subsingleton.elim _ _)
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
private lemma bar_limit (M : DiscreteModel) {Z : A} (h : IsHomotopyLimit (Weak) (B) Z) :
    IsHomotopyLimit (Weak) F Z := by
  obtain ⟨c, hc⟩ := limit_iff.mp h
  obtain ⟨f, hf⟩ := (bar_bijective U Y t F M Z).surjective c
  refine limit_iff.mpr ⟨f, fun X => ?_⟩
  apply (Function.Bijective.of_comp_iff' (bar_bijective U Y t F M X) _).mp
  simp only [Function.comp_def, alongBar_natural, hf]
  exact hc X

end Comparison

section Application
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Cos" => (SimplexCategory ⥤ CommAlgCat Sh : Type 1)

variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) (Y : D) {M : DiscreteModel} (T : Totalization M) (F : Jᵒᵖ ⥤ Cos)

private def productMap :
    (AffineBar.bar U F).obj (op Y) ⋙ T.total ⟶ (global U Y).obj (F ⋙ T.total) where
  app a := piComparison T.total (AffineBar.coeff F : Index U Y a → Cos)
  naturality a b θ := by
    apply hom_ext
    intro s
    erw [Category.assoc, piComparison_comp_π, ← T.total.map_comp, AffineBar.map_π,
      T.total.map_comp, Category.assoc, map_π, ← Category.assoc, piComparison_comp_π]
    rfl

private lemma products_weak : V[Weak,Δ] (productMap U Y T F) := by
  intro a
  let I := Index U Y a
  have := normalization_preservesProducts I (fun Z i => normalizeMap_apply_val (Pi.π Z i))
  exact T.weakEquivalences_product_lift (AffineBar.coeff F : I → Cos)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. For a fully faithful basis in a poset of
opens with terminal open Y, totalizing the diagonal of the chain diagram
computes the algebra homotopy limit on the basis. The cone is transported
from the simplex cone by taking restrictions to chains over each basis
element and inverting the simultaneous affine augmentation. -/
public theorem limit_of_chains [Quiver.IsThin D] [Quiver.IsThin J] [U.Full] [U.Faithful]
    (t : IsTerminal Y) :
    IsHomotopyLimit (Weak) (F ⋙ T.total)
      (T.total.obj ((AffineBar.diagonal U F).obj (op Y))) := by
  apply bar_limit U Y t _ M
  obtain ⟨c, hc⟩ := totalization_diagonal_limit T ((AffineBar.bar U F).obj (op Y))
  let e := (VΔ).Q.map (productMap U Y T F)
  have : IsIso e := (VΔ).Q_inverts _ (products_weak U Y T F)
  refine ⟨c ≫ e, fun X => ?_⟩
  simpa only [Function.comp_def, Iso.homToEquiv_apply, asIso_hom, Category.assoc] using!
    (asIso e).homToEquiv.bijective.comp (hc X)

end Application
end Masullo.ADII.Site.OpenLimit
