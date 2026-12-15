module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Coherence
import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FilteredRestriction
import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Functor.Currying

/-! Coherent cones for a specific comparison in the presence of a functorial
resolution. The criterion only requires a weak comparison on the input in
question. We use it with the cosimplicial replacement of an inverse system. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra.Precision

open CategoryTheory Descent.Coherent Localization.Construction

variable {C J K : Type*} [Category* C] [Category* J] [Category* K]
  (W : MorphismProperty C)

local notation "VV" => diagramEquivalences W J
local notation "KK" => Functor.const J

-- Use strict endpoints as in the cone calculation of Sec7i_AlgebraCone.
private def constant (P : MorphismProperty C) (J : Type*) [Category* J]
    {X Y : C} (f : P.Q.obj X ⟶ P.Q.obj Y) :
    (diagramEquivalences P J).Q.obj ((Functor.const J).obj X) ⟶
      (diagramEquivalences P J).Q.obj ((Functor.const J).obj Y) :=
  push (Functor.const J) (W := P) (V := (diagramEquivalences P J)) (fun _ _ _ h _ ↦ h) f

private def constIso (P : MorphismProperty C) (J : Type*) [Category* J] :
    P.Q ⋙ derivedConst P J ≅ Functor.const J ⋙ (diagramEquivalences P J).Q :=
  eqToIso (fac _ (const_inverts P J))

-- Relate the strict endpoints used by push to those in IsHomotopyLimit.
private lemma constant_fac {P : MorphismProperty C} {J : Type*} [Category* J] {X Y : C}
    (f : P.Q.obj X ⟶ P.Q.obj Y) :
    (constIso P J).hom.app X ≫ constant P J f =
      (derivedConst P J).map f ≫ (constIso P J).hom.app Y := by
  unfold constant
  have step {A B : C} (g : A ⟶ B) :
      (constIso P J).hom.app A ≫ (diagramEquivalences P J).Q.map ((Functor.const J).map g) =
        (derivedConst P J).map (P.Q.map g) ≫ (constIso P J).hom.app B :=
    ((constIso P J).hom.naturality g).symm
  induction f using hom_induction_fixed_source with
  | id =>
    erw [← P.Q.map_id X, push_map, step]
  | comp_map g f h =>
    erw [push_comp, push_map, ← Category.assoc, h, Category.assoc, step, Functor.map_comp,
      Category.assoc]
  | comp_wInv g hg f h =>
    have : IsIso ((diagramEquivalences P J).Q.map ((Functor.const J).map g)) :=
      (diagramEquivalences P J).Q_inverts _ (fun _ ↦ hg)
    apply (cancel_mono ((diagramEquivalences P J).Q.map ((Functor.const J).map g))).mp
    erw [Category.assoc, Category.assoc, step, ← Category.assoc _ _ ((constIso P J).hom.app _),
      ← Functor.map_comp]
    erw [← push_map (Functor.const J) (W := P) (V := (diagramEquivalences P J)) (fun _ _ _ h _ ↦ h),
      ← push_comp, Category.assoc, ← wIso_hom g hg, wInv, Iso.inv_hom_id, Category.comp_id]
    exact h

/-- The formulation of the universal property with strict endpoints for
the localized action of the constant functor. -/
theorem cone_iff {A : C} {X : J ⥤ C} (c : (KK).obj A ⟶ X) :
    IsHomotopyLimitCone W c ↔
      ∀ B, Function.Bijective (fun f : W.Q.obj B ⟶ W.Q.obj A =>
        push KK (W := W) (V := VV) (fun _ _ _ h _ => h) f ≫ (VV).Q.map c) := by
  let e : W.Q ⋙ derivedConst W J ≅ KK ⋙ (VV).Q := eqToIso (fac _ (const_inverts W J))
  apply forall_congr'
  intro B
  have he : e.hom.app A = eqToHom (Functor.congr_obj (fac _ (const_inverts W J)) A) :=
    eqToHom_app (fac _ (const_inverts W J)) A
  erw [← he, ← Function.Bijective.of_comp_iff'
    ((e.app B).symm.homFromEquiv (Z := (VV).Q.obj X)).bijective]
  change _ ↔ Function.Bijective (fun f : W.Q.obj B ⟶ W.Q.obj A =>
    (constIso W J).hom.app B ≫ constant W J f ≫ (VV).Q.map c)
  simp only [reassoc_of% constant_fac]
  rfl

section Resolution

/-- A functorial resolution equipped with a cone on the resolved diagram
tests the localized universal property by two weak equivalences. -/
theorem criterion (T : (J ⥤ C) ⥤ C) (P : (J ⥤ C) ⥤ J ⥤ C)
    (u : 𝟭 C ⟶ KK ⋙ T) (l : T ⋙ KK ⟶ P) (r : 𝟭 (J ⥤ C) ⟶ P)
    {A : C} {X : J ⥤ C} (c : (KK).obj A ⟶ X)
    (hT : VV ≤ W.inverseImage T) (hP : VV ≤ (VV).inverseImage P)
    (hu : ∀ B, (KK).map (u.app B) ≫ l.app ((KK).obj B) = r.app ((KK).obj B))
    (hr : VV (r.app X)) (hc : W (u.app A ≫ T.map c)) :
    IsHomotopyLimitCone W c := by
  apply (cone_iff W c).mpr
  intro B
  let k : W ≤ (VV).inverseImage KK := fun _ _ _ h _ => h
  let d := W.Q.map (u.app A ≫ T.map c)
  have hd : IsIso d := W.Q_inverts _ hc
  let v (g : (VV).Q.obj ((KK).obj B) ⟶ (VV).Q.obj X) :=
    W.Q.map (u.app B) ≫ push T hT g
  have left (f : W.Q.obj B ⟶ W.Q.obj A) :
      v (push KK k f ≫ (VV).Q.map c) = f ≫ d := by
    have h := push_nat (F := 𝟭 C) (G := KK ⋙ T) (W := W) (V := W) (fun _ _ _ a => a)
      (fun _ _ g hg => hT _ (k g hg)) u f
    rw [push_identity] at h
    unfold v d
    erw [push_comp, push_map, push_push, ← Category.assoc, ← h,
      Category.assoc, W.Q.map_comp]
  have right (g : (VV).Q.obj ((KK).obj B) ⟶ (VV).Q.obj X) :
      push KK k (v g) ≫ (VV).Q.map (l.app X) = g ≫ (VV).Q.map (r.app X) := by
    have h := push_nat (F := 𝟭 (J ⥤ C)) (W := VV) (V := VV) (fun _ _ _ a => a) hP r g
    rw [push_identity] at h
    unfold v
    erw [push_comp, push_map, push_push, Category.assoc,
      push_nat (F := T ⋙ KK) (W := VV) (fun _ _ f hf => k (T.map f) (hT f hf)) hP l g,
      ← Category.assoc, ← (VV).Q.map_comp, hu, ← h]
  have hi : Function.Injective v := by
    have := (VV).Q_inverts _ hr
    intro g h he
    apply (cancel_mono ((VV).Q.map (r.app X))).mp
    rw [← right, ← right, he]
  apply (Function.Bijective.of_comp_iff' (show Function.Bijective v from
    ⟨hi, fun y => by
      obtain ⟨f, hf⟩ := (asIso d).homToEquiv.surjective y
      exact ⟨_, (left f).trans hf⟩⟩) _).mp
  rw [Function.comp_def, funext left]
  exact (asIso d).homToEquiv.bijective

end Resolution

/-- Test a strict cone after functorial resolution. The comparison to the
resolved object must be weak, and the resolution must be weak on the input.
The result applies in a diagram category with arbitrary parameters. -/
theorem resolve_family (T : (J ⥤ C) ⥤ C) (P : (J ⥤ C) ⥤ J ⥤ C)
    (u : 𝟭 C ⟶ KK ⋙ T) (l : T ⋙ KK ⟶ P) (r : 𝟭 (J ⥤ C) ⟶ P)
    (hT : VV ≤ W.inverseImage T) (hP : VV ≤ (VV).inverseImage P)
    (hu : ∀ B, (KK).map (u.app B) ≫ l.app ((KK).obj B) = r.app ((KK).obj B))
    {A : K ⥤ C} {X : J ⥤ K ⥤ C} (c : (KK).obj A ⟶ X)
    (hr : ∀ i, VV (r.app (X.flip.obj i)))
    (hc : ∀ i, W (u.app (A.obj i) ≫ T.map (Functor.whiskerRight c ((evaluation K C).obj i)))) :
    IsHomotopyLimitCone (diagramEquivalences W K) c := by
  let S := flipFunctor J K C ⋙ (Functor.whiskeringRight K _ _).obj T
  let R := flipFunctor J K C ⋙ (Functor.whiskeringRight K _ _).obj P ⋙ flipFunctor K J C
  let a : 𝟭 (K ⥤ C) ⟶ KK ⋙ S := (Functor.whiskeringRight K _ _).map u
  let b : S ⋙ KK ⟶ R := Functor.whiskerRight
    (Functor.whiskerLeft (flipFunctor J K C) ((Functor.whiskeringRight K _ _).map l))
    (flipFunctor K J C)
  let d : 𝟭 _ ⟶ R := Functor.whiskerRight
    (Functor.whiskerLeft (flipFunctor J K C) ((Functor.whiskeringRight K _ _).map r))
    (flipFunctor K J C)
  refine criterion (diagramEquivalences W K) S R a b d c ?_ ?_ ?_ ?_ hc
  · exact fun _ _ f hf i => hT (((flipFunctor J K C).map f).app i) (fun j => hf j i)
  · exact fun _ _ f hf j i => hP (((flipFunctor J K C).map f).app i) (fun j => hf j i) j
  · intro B
    exact NatTrans.ext (funext fun j => NatTrans.ext (funext fun i =>
      congr_app (hu (B.obj i)) j))
  · exact fun j i => hr i j

section Restrict

open FilteredRestriction

/-- Restriction along a left adjoint reflects the localized universal
property of a specified strict cone, including in families of diagrams. -/
theorem of_restriction {I L : Type} [SmallCategory I] [SmallCategory L]
    {a : I ⥤ L} {b : L ⥤ I} (adj : a ⊣ b) {X : L ⥤ C} {A : C}
    (c : (Functor.const L).obj A ⟶ X)
    (h : IsHomotopyLimitCone W (Functor.whiskerLeft a c)) : IsHomotopyLimitCone W c := by
  apply (cone_iff W c).mpr
  intro B
  let R := (Functor.whiskeringLeft I L C).obj a
  let V₁ := diagramEquivalences W I
  let V₂ := diagramEquivalences W L
  let k : V₂ ≤ V₁.inverseImage R := fun _ _ _ h i => h (a.obj i)
  let t := (Functor.const L).obj B
  have : IsIso ((adj.whiskerLeft (C := C)).counit.app t) := by
    have e : (adj.whiskerLeft (C := C)).counit.app t = 𝟙 t := by
      refine NatTrans.ext (funext fun i => ?_)
      exact (Category.id_comp _).trans (Category.id_comp _)
    exact ⟨𝟙 t, (Category.comp_id _).trans e, (Category.id_comp _).trans e⟩
  have hb := (push_iff R k t X (restriction_inverts a W)).mpr
    (localized_map_bijective (adj.whiskerLeft (C := C)) V₁ V₂ (restriction_inverts b W)
      (restriction_inverts a W) t X)
  apply (Function.Bijective.of_comp_iff' hb _).mp
  rw [Function.comp_def]
  have he (f : W.Q.obj B ⟶ W.Q.obj A) :
      push R k (push (Functor.const L) (W := W) (V := V₂) (fun _ _ _ h _ => h) f ≫ V₂.Q.map c) =
        push (Functor.const I) (W := W) (V := V₁) (fun _ _ _ h _ => h) f ≫
          V₁.Q.map (Functor.whiskerLeft a c) := by
    erw [push_comp, push_map, push_push]
    rfl
  erw [funext he]
  exact (cone_iff W _).mp h B

end Restrict

section Products

private theorem limit_iff {X : J ⥤ C} {A : C} :
    IsHomotopyLimit W X A ↔
    ∃ c : (VV).Q.obj ((KK).obj A) ⟶ (VV).Q.obj X,
      ∀ B : C, Function.Bijective (fun f : W.Q.obj B ⟶ W.Q.obj A ↦ constant W J f ≫ c) := by
  let e := constIso W J
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.inv.app A ≫ c, fun B ↦ ?_⟩
    erw [← Function.Bijective.of_comp_iff'
      ((e.app B).symm.homFromEquiv (Z := (VV).Q.obj X)).bijective]
    simpa only [Function.comp_def, Iso.homFromEquiv_apply, Iso.symm_inv, Iso.app_hom,
      e, reassoc_of% constant_fac, Iso.hom_inv_id_app_assoc] using hc B
  · rintro ⟨c, hc⟩
    refine ⟨e.hom.app A ≫ c, fun B ↦ ?_⟩
    simpa only [Function.comp_def, Iso.homFromEquiv_apply, Iso.symm_inv, Iso.app_hom,
      e, reassoc_of% constant_fac] using
      ((e.app B).symm.homFromEquiv (Z := (VV).Q.obj X)).bijective.comp (hc B)

/-- Compute a homotopy limit on a product by first taking the limit in
the second variable in the localized category of diagrams on the first.
No global existence of derived right Kan extensions is required. -/
theorem product_limit_iff (X : J × K ⥤ C) {B : J ⥤ C}
    (h : IsHomotopyLimit (VV) (Functor.curry.obj X).flip B) (A : C) :
    IsHomotopyLimit W X A ↔ IsHomotopyLimit W B A := by
  obtain ⟨p, hp⟩ := (limit_iff _).mp h
  let e : (K ⥤ J ⥤ C) ≌ (J × K ⥤ C) := Functor.flipping.trans Functor.currying
  let U := diagramEquivalences W (J × K)
  let V := diagramEquivalences (VV) K
  let l : V ≤ U.inverseImage e.functor := fun _ _ _ hf i => hf i.2 i.1
  let r : U ≤ V.inverseImage e.inverse := fun _ _ _ hf k j => hf (j, k)
  let turn (Z : C) (f : U.Q.obj ((Functor.const (J × K)).obj Z) ⟶ U.Q.obj X) :=
    push e.inverse r f
  have bi (Z : C) : Function.Bijective (turn Z) := push_equivalence e l r _ _
  have compare (c : U.Q.obj ((Functor.const (J × K)).obj A) ⟶ U.Q.obj X)
      (d : (VV).Q.obj ((KK).obj A) ⟶ (VV).Q.obj B)
      (hcd : turn A c = constant (VV) K d ≫ p) (Z : C) :
      Function.Bijective (fun f : W.Q.obj Z ⟶ W.Q.obj A => constant W (J × K) f ≫ c) ↔
        Function.Bijective (fun f : W.Q.obj Z ⟶ W.Q.obj A => constant W J f ≫ d) := by
    refine (Function.Bijective.of_comp_iff' (bi Z) _).symm.trans
      (Iff.trans ?_ (Function.Bijective.of_comp_iff' (hp ((KK).obj Z)) _))
    apply iff_of_eq
    apply congrArg Function.Bijective
    funext f
    change turn Z (constant W (J × K) f ≫ c) = constant (VV) K (constant W J f ≫ d) ≫ p
    unfold turn constant at hcd ⊢
    erw [push_comp, hcd, push_comp, Category.assoc, push_push, push_push]
    rfl
  rw [limit_iff, limit_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, hd⟩ := (hp ((KK).obj A)).surjective (turn A c)
    exact ⟨d, fun Z => (compare c d hd.symm Z).mp (hc Z)⟩
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc⟩ := (bi A).surjective (constant (VV) K d ≫ p)
    exact ⟨c, fun Z => (compare c d hc Z).mpr (hd Z)⟩

end Products
end Masullo.ADII.Higher.IAlgebra.Precision
