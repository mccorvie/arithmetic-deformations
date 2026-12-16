module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeResult
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.RingTheory.RingHomProperties

/-! Auxiliary descent lemmas for Complete II.3.8.4.1, p. 211. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeUnder
universe u v

open CategoryTheory Limits Generic ArcHigher
attribute [local instance] AffineCris.cochainSigns

section Comparison
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [HasColimits C] [HasColimits D] (B : C ⥤ D) (a : Arrow C)

private def comparison : (Arrow.mk (B.map a.hom)).cechConerve ⟶ a.cechConerve ⋙ B where
  app n := WidePushout.desc (arrows := fun _ : Fin (n.len + 1) => B.map a.hom)
    (B.map (WidePushout.head (fun _ : Fin (n.len + 1) => a.hom)))
    (fun j => B.map (WidePushout.ι (fun _ => a.hom) j))
    (fun j => by erw [← B.map_comp, WidePushout.arrow_ι (fun _ => a.hom) j])
  naturality n m k := by
    apply WidePushout.hom_ext (fun _ : Fin (n.len + 1) => B.map a.hom)
    · intro j
      simp only [Arrow.cechConerve_map, Arrow.mk_hom, Functor.comp_map]
      erw [WidePushout.ι_desc_assoc, WidePushout.ι_desc, WidePushout.ι_desc_assoc,
        ← B.map_comp, WidePushout.ι_desc]
    · simp only [Arrow.cechConerve_map, Arrow.mk_hom, Functor.comp_map]
      erw [WidePushout.head_desc_assoc, WidePushout.head_desc, WidePushout.head_desc_assoc,
        ← B.map_comp, WidePushout.head_desc]

variable [∀ n : ℕ, PreservesColimitsOfShape (WidePushoutShape (Fin n)) B]

private theorem comparison_iso (n : SimplexCategory) : IsIso ((comparison B a).app n) := by
  let f := fun _ : Fin (n.len + 1) => a.hom
  let g := fun _ : Fin (n.len + 1) => B.map a.hom
  let q : widePushout _ _ g ⟶ B.obj (widePushout _ _ f) := (comparison B a).app n
  have qt : WidePushout.head g ≫ q = B.map (WidePushout.head f) :=
    WidePushout.head_desc g _ _ _
  have qj (j) : WidePushout.ι g j ≫ q = B.map (WidePushout.ι f j) :=
    WidePushout.ι_desc g _ _ _ j
  let K := WidePushoutShape.wideSpan _ _ f
  let c : Cocone (K ⋙ B) := WidePushoutShape.mkCocone (WidePushout.head g)
    (WidePushout.ι g) (WidePushout.arrow_ι g)
  let h := isColimitOfPreserves B (colimit.isColimit K)
  let r := h.desc c
  have rt : B.map (WidePushout.head f) ≫ r = WidePushout.head g := h.fac c none
  have rj (j) : B.map (WidePushout.ι f j) ≫ r = WidePushout.ι g j := h.fac c (some j)
  refine ⟨r, ?_, ?_⟩
  · change q ≫ r = 𝟙 (widePushout _ _ g)
    apply WidePushout.hom_ext g
    · intro j
      rw [← Category.assoc, qj, rj, Category.comp_id]
    · rw [← Category.assoc, qt, rt, Category.comp_id]
  · change r ≫ q = 𝟙 (B.obj (widePushout _ _ f))
    apply h.hom_ext
    rintro (_ | j)
    · change B.map (WidePushout.head f) ≫ r ≫ q = _ ≫ 𝟙 _
      rw [← Category.assoc, rt, qt, Category.comp_id]
      rfl
    · change B.map (WidePushout.ι f j) ≫ r ≫ q = _ ≫ 𝟙 _
      rw [← Category.assoc, rj, qj, Category.comp_id]
      rfl

/-- Čech descent transfers along any functor preserving finite wide pushouts. -/
public theorem of_preserves {F : D ⥤ CochainComplex AddCommGrpCat.{v} ℕ}
    (h : Descends F (Arrow.mk (B.map a.hom))) : Descends (B ⋙ F) a := by
  let b := Arrow.mk (B.map a.hom)
  let g := Functor.whiskerRight (comparison B a) F
  have (n : SimplexCategory) : IsIso ((comparison B a).app n) :=
    comparison_iso B a n
  have : IsIso (comparison B a) := NatIso.isIso_of_isIso_app _
  have hw : aug F b ≫ g =
      (Functor.const SimplexCategory).map (𝟙 (F.obj (B.obj a.left))) ≫ aug (B ⋙ F) a := by
    apply NatTrans.ext
    funext n
    have e : b.augmentedCechConerve.hom.app n ≫ (comparison B a).app n =
        B.map (a.augmentedCechConerve.hom.app n) :=
      WidePushout.head_desc (fun _ : Fin (n.len + 1) => B.map a.hom) _ _ _
    exact ((F.map_comp _ _).symm.trans (congrArg F.map e)).trans (Category.id_comp _).symm
  have hs := totalAugmentation_naturality (aug F b) (aug (B ⋙ F) a)
    (𝟙 (F.obj (B.obj a.left))) g hw
  erw [Category.id_comp] at hs
  unfold Descends
  rw [← hs]
  have : QuasiIso (totalAugmentation (aug F b)) := h
  infer_instance

end Comparison

/-- Descent on commutative rings for all valuation covers. -/
@[expose] public def DescentAll (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    Prop := ∀ a : Arrow CommRingCat.{u}, a.hom.hom.IsVCover → Descends F a

/-- Restriction of a functor satisfying valuation descent to algebras over a ring. -/
public theorem forget (B : CommRingCat.{u})
    {F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ} (h : DescentAll F) :
    ValuativeDetection.VDescent (Under.forget B ⋙ F) := by
  intro R S a ha
  exact of_preserves (Under.forget B) (Arrow.mk a) (h _ ha)

/-- A natural transformation from the identity with pushout squares makes its
target preserve connected colimits. The pushout over each leg of a colimiting
cocone gives a candidate descent map, and connectedness identifies them. -/
public theorem preserves_connected {C : Type (u+1)} [Category.{u} C]
    (U : C ⥤ C) (i : 𝟭 C ⟶ U)
    (hi : ∀ {R S : C} (a : R ⟶ S), IsPushout (i.app R) a (U.map a) (i.app S))
    (J : Type*) [Category* J] [IsConnected J] : PreservesColimitsOfShape J U := by
  refine ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩
  have lift (s : Cocone (K ⋙ U)) :
      ∃! m : U.obj c.pt ⟶ s.pt, ∀ j, U.map (c.ι.app j) ≫ m = s.ι.app j := by
    let t : Cocone K := (Cocone.precompose (Functor.whiskerLeft K i)).obj s
    let l := hc.desc t
    have hl (j) : c.ι.app j ≫ l = i.app (K.obj j) ≫ s.ι.app j := hc.fac t j
    let d (j : J) : U.obj c.pt ⟶ s.pt := (hi (c.ι.app j)).desc (s.ι.app j) l (hl j).symm
    have hd (j) : U.map (c.ι.app j) ≫ d j = s.ι.app j := (hi _).inl_desc _ _ _
    have he (j) : i.app c.pt ≫ d j = l := (hi (c.ι.app j)).inr_desc _ _ _
    have step (j k : J) (f : j ⟶ k) : d j = d k := by
      apply (hi (c.ι.app j)).hom_ext
      · rw [hd, ← c.w f, U.map_comp, Category.assoc, hd]
        exact (s.w f).symm
      · exact (he j).trans (he k).symm
    obtain ⟨m, hm⟩ := constant_of_preserves_morphisms' d step
    have hm' (j) : U.map (c.ι.app j) ≫ m = s.ι.app j := (hm j) ▸ hd j
    refine ⟨m, hm', fun y hy => ?_⟩
    apply (hi (c.ι.app (Classical.arbitrary J))).hom_ext
    · rw [hy, hm']
    · apply hc.hom_ext
      intro j
      erw [← (hi (c.ι.app j)).w_assoc, ← (hi (c.ι.app j)).w_assoc, hy, hm']
  exact ⟨{ desc := fun s => (lift s).choose
           fac := fun s => (lift s).choose_spec.1
           uniq := fun s m hm => (lift s).choose_spec.2 m hm }⟩

/-- Valuation descent over a base ring survives precomposition by base change. -/
public theorem base {B : CommRingCat.{u}} (U : Under B ⥤ Under B) (i : 𝟭 (Under B) ⟶ U)
    (hi : ∀ {R S : Under B} (a : R ⟶ S),
      IsPushout (i.app R).right a.right (U.map a).right (i.app S).right)
    {F : Under B ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (h : ValuativeDetection.VDescent F) : ValuativeDetection.VDescent (U ⋙ F) := by
  intro R S a ha
  have hu {X Y : Under B} (f : X ⟶ Y) : IsPushout (i.app X) f (U.map f) (i.app Y) :=
    IsPushout.of_map (Under.forget B) (i.naturality f).symm (hi f)
  have (n : ℕ) : PreservesColimitsOfShape (WidePushoutShape (Fin n)) U :=
    preserves_connected U i hu _
  have hb : (U.map a).right.hom.IsVCover :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.IsVCover.isStableUnderBaseChange).of_isPushout (hi a) ha
  exact of_preserves U (Arrow.mk a) (h _ _ _ hb)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeUnder
