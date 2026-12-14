module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
For the finite-level inclusions of ADIV §5.3, restriction must preserve injectives
at the universe of module sheaves. We prove this for a full inclusion whose
essential image is a sieve. Extension by zero is first performed on presheaves.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory Opposite PresheafOfModules

universe u

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (i : D ⥤ C)

/-- Every arrow to an object of the subsite has source in its essential image. -/
@[expose] def SieveImage : Prop :=
  ∀ ⦃X : C⦄ ⦃Y : D⦄, (X ⟶ i.obj Y) → ∃ Z, Nonempty (X ≅ i.obj Z)

section Extension

private def Supported (X : Cᵒᵖ) := ∃ Y, Nonempty (X ≅ i.op.obj Y)

private theorem atImage (Y : Dᵒᵖ) : Supported i (i.op.obj Y) := ⟨Y, ⟨Iso.refl _⟩⟩

private theorem forward (hi : SieveImage i) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (h : Supported i X) : Supported i Y := by
  obtain ⟨Z, ⟨e⟩⟩ := h
  obtain ⟨W, ⟨w⟩⟩ := hi (f.unop ≫ e.inv.unop)
  exact ⟨op W, ⟨w.symm.op⟩⟩

variable {i}

private def rep {X : Cᵒᵖ} (h : Supported i X) : Dᵒᵖ := Classical.choose h

private def repIso {X : Cᵒᵖ} (h : Supported i X) : X ≅ i.op.obj (rep h) :=
  Classical.choice (Classical.choose_spec h)

variable [i.Full] [i.Faithful]

private def arrow {X Y : Cᵒᵖ} (f : X ⟶ Y) (h : Supported i X) (k : Supported i Y) :
    rep h ⟶ rep k :=
  i.op.preimage ((repIso h).inv ≫ f ≫ (repIso k).hom)

private theorem mapArrow {X Y : Cᵒᵖ} (f : X ⟶ Y) (h : Supported i X) (k : Supported i Y) :
    i.op.map (arrow f h k) = (repIso h).inv ≫ f ≫ (repIso k).hom :=
  i.op.map_preimage _

variable {R : Cᵒᵖ ⥤ RingCat.{u}} (M : PresheafOfModules.{u+1} (i.op ⋙ R))

private def act {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : M.obj X) : M.obj Y := M.map f x

private theorem act_comp {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : M.obj X) :
    act M (f ≫ g) x = act M g (act M f x) := M.map_comp_apply f g x

private theorem act_smul {X Y : Dᵒᵖ} (f : X ⟶ Y) (a : R.obj (i.op.obj X)) (x : M.obj X) :
    act M f (a • x) = R.map (i.op.map f) a • act M f x := M.map_smul f a x

private def valueAt (X : Cᵒᵖ) (h : Supported i X) : ModuleCat.{u+1} (R.obj X) :=
  (ModuleCat.restrictScalars (R.map (repIso h).hom).hom).obj (M.obj (rep h))

private def pieces (X : Cᵒᵖ) : ModuleCat.{u+1} (R.obj X) :=
  ModuleCat.of (R.obj X) (∀ h : PLift (Supported i X), valueAt M X h.down)

private def readAt {X : Cᵒᵖ} (x : pieces M X) (h : Supported i X) : M.obj (rep h) := x ⟨h⟩

open Classical in
private def moveFun {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : pieces M X)
    (k : Supported i Y) : M.obj (rep k) :=
  if h : Supported i X then act M (arrow f h k) (readAt M x h) else 0

private def move {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    pieces M X ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (pieces M Y) :=
  ModuleCat.ofHom (X := pieces M X)
    (Y := (ModuleCat.restrictScalars (R.map f).hom).obj (pieces M Y))
    { toFun := fun x k => moveFun M f x k.down
      map_add' := by
        intro x y
        funext ⟨k⟩
        change moveFun M f (x+y) k = moveFun M f x k + moveFun M f y k
        unfold moveFun
        by_cases h : Supported i X
        · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
          exact map_add (M.map (arrow f h k)).hom (readAt M x h) (readAt M y h)
        · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, zero_add]
      map_smul' := by
        intro a x
        funext ⟨k⟩
        change moveFun M f (a • x) k = R.map (repIso k).hom (R.map f a) • moveFun M f x k
        unfold moveFun
        by_cases h : Supported i X
        · rw [dite_eq_left h, dite_eq_left h]
          have hx : readAt M (a • x) h = R.map (repIso h).hom a • readAt M x h := rfl
          rw [hx, act_smul]
          refine congrArg (fun r : R.obj (i.op.obj (rep k)) => r • _) ?_
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, mapArrow,
            Iso.hom_inv_id_assoc, Functor.map_comp, ConcreteCategory.comp_apply]
        · rw [dite_eq_right h, dite_eq_right h, smul_zero] }

private theorem move_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : pieces M X)
    (h : Supported i X) (k : Supported i Y) :
    move M f x ⟨k⟩ = act M (arrow f h k) (readAt M x h) := by
  change moveFun M f x k = _
  unfold moveFun
  rw [dite_eq_left h]

private def extend (hi : SieveImage i) : PresheafOfModules.{u+1} R where
  obj := pieces M
  map f := move M f
  map_id X := by
    ext x
    funext ⟨h⟩
    rw [move_apply M _ _ h]
    have e : arrow (𝟙 X) h h = 𝟙 _ := i.op.map_injective (by
      rw [mapArrow, Category.id_comp, Iso.inv_hom_id, i.op.map_id])
    rw [e]
    exact (M.presheaf ⋙ forget _).map_id_apply _ _
  map_comp {X Y Z} f g := by
    ext x
    funext ⟨k⟩
    change move M (f ≫ g) x ⟨k⟩ = move M g (move M f x) ⟨k⟩
    by_cases h : Supported i X
    · have l := forward i hi f h
      refine (move_apply M _ _ h _).trans (Eq.trans ?_ (move_apply M g (move M f x) l k).symm)
      have e : arrow (f ≫ g) h k = arrow f h l ≫ arrow g l k := by
        apply i.op.map_injective
        rw [i.op.map_comp, mapArrow, mapArrow, mapArrow]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [e]
      refine (act_comp M (arrow f h l) (arrow g l k) _).trans ?_
      exact congrArg (act M (arrow g l k)) (move_apply M f x h l).symm
    · have hx : x = 0 := funext fun l => (h l.down).elim
      rw [hx, map_zero, map_zero]
      exact congrArg (fun z : pieces M Z => z ⟨k⟩) (map_zero (move M g).hom).symm

private def fromImage (Y : Dᵒᵖ) : Y ⟶ rep (atImage i Y) :=
  i.op.preimage (repIso (atImage i Y)).hom

private lemma mapFromImage (Y : Dᵒᵖ) :
    i.op.map (fromImage (i := i) Y) = (repIso (atImage i Y)).hom := i.op.map_preimage _

private def unit (hi : SieveImage i) : M ⟶ (pushforward₀ i R).obj (extend M hi) where
  app Y := ModuleCat.ofHom (X := M.obj Y)
    (Y := ((pushforward₀ i R).obj (extend M hi)).obj Y)
    { toFun := fun x _ => act M (fromImage Y) x
      map_add' := fun x y => funext fun _ => map_add (M.map (fromImage Y)).hom x y
      map_smul' := by
        intro a x
        funext ⟨h⟩
        exact (act_smul M (fromImage Y) a x).trans (by rw [mapFromImage]; rfl) }
  naturality {X Y} f := by
    ext x
    funext ⟨k⟩
    have e : f ≫ fromImage Y = fromImage X ≫ arrow (i.op.map f) (atImage i X) k := by
      apply i.op.map_injective
      rw [i.op.map_comp, i.op.map_comp, mapFromImage, mapFromImage, mapArrow, Iso.hom_inv_id_assoc]
    let y : pieces M (i.op.obj X) := fun _ => act M (fromImage X) x
    refine (act_comp M f (fromImage Y) x).symm.trans ?_
    rw [e, act_comp]
    exact (move_apply M (i.op.map f) y (atImage i X) k).symm

private theorem unit_mono (hi : SieveImage i) : Mono (unit M hi) := by
  apply mono_of_injective
  intro X a b h
  have ha : act M (fromImage X) a = act M (fromImage X) b :=
    congrArg (fun z : pieces M (i.op.obj X) => z ⟨atImage i X⟩) h
  have : IsIso (i.op.map (fromImage (i := i) X)) := by rw [mapFromImage]; infer_instance
  have : IsIso (fromImage (i := i) X) := isIso_of_reflects_iso _ i.op
  exact ((M.presheaf ⋙ forget _).mapIso (asIso (fromImage X))).toEquiv.injective ha

variable {M} {N : PresheafOfModules.{u+1} R} (g : M ⟶ (pushforward₀ i R).obj N)

private def transport {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : N.obj X) : N.obj Y := N.map f x

private theorem transport_comp {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (k : Y ⟶ Z) (x : N.obj X) :
    transport (N := N) (f ≫ k) x = transport k (transport f x) := N.map_comp_apply f k x

open Classical in
private def send (X : Cᵒᵖ) (x : pieces M X) : N.obj X :=
  if h : Supported i X then
    transport (N := N) (repIso h).inv (g.app (rep h) (readAt M x h)) else 0

private theorem send_apply {X : Cᵒᵖ} (x : pieces M X) (h : Supported i X) :
    send g X x = transport (N := N) (repIso h).inv (g.app (rep h) (readAt M x h)) := by
  unfold send
  rw [dite_eq_left h]

private lemma smul_transport {X : Cᵒᵖ} (h : Supported i X) (a : R.obj X)
    (x : M.obj (rep h)) :
    transport (N := N) (repIso h).inv (g.app (rep h) (R.map (repIso h).hom a • x)) =
      a • transport (N := N) (repIso h).inv (g.app (rep h) x) := by
  rw [map_smul]
  exact (N.map_smul (repIso h).inv (R.map (repIso h).hom a) (g.app (rep h) x)).trans (by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.hom_inv_id, R.map_id]
    rfl)

private def sendApp (X : Cᵒᵖ) : pieces M X ⟶ N.obj X :=
  ModuleCat.ofHom (X := pieces M X) (Y := N.obj X)
    { toFun := send g X
      map_add' := by
        intro x y
        by_cases h : Supported i X
        · rw [send_apply g _ h, send_apply g _ h, send_apply g _ h]
          have e : readAt M (x+y) h = readAt M x h + readAt M y h := rfl
          rw [e, map_add]
          exact map_add (N.map (repIso h).inv).hom _ _
        · unfold send
          rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, zero_add]
      map_smul' := by
        intro a x
        by_cases h : Supported i X
        · rw [send_apply g _ h, send_apply g _ h]
          exact smul_transport g h a (readAt M x h)
        · unfold send
          rw [dite_eq_right h, dite_eq_right h, smul_zero] }

private theorem send_natural {X Y : Cᵒᵖ} (f : X ⟶ Y) (h : Supported i X)
    (k : Supported i Y) (x : pieces M X) :
    send g Y (move M f x) = transport (N := N) f (send g X x) := by
  erw [send_apply g _ k, send_apply g _ h]
  have e : g.app (rep k) (readAt M (move M f x) k) =
      transport (N := N) (i.op.map (arrow f h k)) (g.app (rep h) (readAt M x h)) :=
    (congrArg (g.app (rep k)) (move_apply M f x h k)).trans
      (naturality_apply g (arrow f h k) (readAt M x h))
  erw [e, ← transport_comp, ← transport_comp, mapArrow, Category.assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def desc (hi : SieveImage i) : extend M hi ⟶ N where
  app X := sendApp g X
  naturality {X Y} f := by
    ext x
    by_cases h : Supported i X
    · exact send_natural g f h (forward i hi f h) x
    · have hx : x = 0 := funext fun l => (h l.down).elim
      rw [hx, map_zero, map_zero]

private theorem desc_mono (hi : SieveImage i) [Mono g] : Mono (desc g hi) := by
  apply mono_of_injective
  intro X a b e
  funext ⟨h⟩
  change send g X a = send g X b at e
  erw [send_apply g _ h, send_apply g _ h] at e
  exact injective_of_mono g (rep h)
    (((N.presheaf ⋙ forget _).mapIso (repIso h).symm).toEquiv.injective e)

private theorem unit_desc (hi : SieveImage i) :
    unit M hi ≫ (pushforward₀ i R).map (desc g hi) = g := by
  ext X x
  let y : pieces M (i.op.obj X) := fun _ => act M (fromImage X) x
  refine (send_apply g y (atImage i X)).trans ?_
  have e : g.app (rep (atImage i X)) (readAt M y (atImage i X)) =
      transport (N := N) (i.op.map (fromImage X)) (g.app X x) :=
    naturality_apply g (fromImage X) x
  erw [e, ← transport_comp, mapFromImage, Iso.hom_inv_id]
  exact (N.presheaf ⋙ forget _).map_id_apply _ _

end Extension

section Injectivity

variable [i.Full] [i.Faithful]

private theorem extend_map {R : Cᵒᵖ ⥤ RingCat.{u}} (hi : SieveImage i)
    (N : PresheafOfModules.{u+1} R) [Injective N]
    {M : PresheafOfModules.{u+1} (i.op ⋙ R)} (P : PresheafOfModules.{u+1} R)
    (g : M ⟶ (pushforward₀ i R).obj N) (f : M ⟶ (pushforward₀ i R).obj P) [Mono f] :
    ∃ a : P ⟶ N, f ≫ (pushforward₀ i R).map a = g := by
  have := desc_mono f hi
  obtain ⟨a, ha⟩ := Injective.factors (desc g hi) (desc f hi)
  refine ⟨a, ?_⟩
  rw [← unit_desc f hi, Category.assoc, ← Functor.map_comp, ha, unit_desc]

private theorem restrict_injective {R : Cᵒᵖ ⥤ RingCat.{u}} (hi : SieveImage i)
    (N : PresheafOfModules.{u+1} R) [Injective N] :
    Injective ((pushforward₀ i R).obj N) where
  factors {M L} g f _ := by
    have := unit_mono L hi
    obtain ⟨a, ha⟩ := extend_map i hi N (extend L hi) g (f ≫ unit L hi)
    exact ⟨unit L hi ≫ (pushforward₀ i R).map a, (Category.assoc _ _ _).symm.trans ha⟩

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [i.IsContinuous K J] {R : Sheaf J RingCat.{u}} (N : SheafOfModules.{u+1} R)

private theorem val_injective [Injective N] : Injective N.val :=
  (sheafificationAdjunction.{u+1} (𝟙 R.obj)).map_injective N inferInstance

/-- Restriction to a full sieve takes injective module sheaves to injectives. -/
theorem injective_restrict (hi : SieveImage i) [Injective N] :
    Injective ((SheafOfModules.pushforward.{u+1} (F := i)
      (𝟙 ((i.sheafPushforwardContinuous RingCat K J).obj R))).obj N) := by
  apply (sheafificationAdjunction.{u+1}
    (𝟙 ((i.sheafPushforwardContinuous RingCat K J).obj R).obj)).injective_of_map_injective
  have := val_injective N
  exact restrict_injective i hi N.val

open Stacks.SheafOfModules in
/-- Every section over the sieve extends to a global section of an injective module.
The generator of the unit is lifted to the universe of the module sections. -/
theorem sections_extend (hi : SieveImage i) [Injective N]
    (s : ((SheafOfModules.pushforward.{u+1} (F := i)
      (𝟙 ((i.sheafPushforwardContinuous RingCat K J).obj R))).obj N).sections) :
    ∃ t : N.sections, ∀ X : Dᵒᵖ, t.val (i.op.obj X) = s.val X := by
  have := val_injective N
  let P := (uliftUnit.{u+1} R).val
  let g : (pushforward₀ i R.obj).obj P ⟶ (pushforward₀ i R.obj).obj N.val :=
    (uliftUnitHom.{u+1} s).val
  obtain ⟨a, ha⟩ := extend_map i hi N.val P g (𝟙 _)
  rw [Category.id_comp] at ha
  refine ⟨uliftUnitSection.{u+1} (M := N) ⟨a⟩, fun X => ?_⟩
  refine (congrArg (fun b => b.app X (ULift.up (1 : R.obj.obj (i.op.obj X)))) ha).trans ?_
  exact one_smul (R.obj.obj (i.op.obj X)) (show N.val.obj (i.op.obj X) from s.val X)

end Injectivity

end Masullo.ADIV.PrimeComparison.CrystallineTower
