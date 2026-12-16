module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryReduction

/-! Complete II.3.8.4.1, p. 211. Ordinary arc descent after a change of
rings given by a natural transformation with pushout squares. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcCechBase
universe u

open CategoryTheory Limits Generic ArcHigher
attribute [local instance] AffineCris.cochainSigns

section Comparison
variable {C : Type (u+1)} [Category.{u} C] [HasColimits C]
    (B : C ⥤ C) (a : Arrow C)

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

private theorem comparison_iso (i : 𝟭 C ⟶ B)
    (hi : ∀ {R S : C} (f : R ⟶ S), IsPushout (i.app R) f (B.map f) (i.app S))
    (n : SimplexCategory) : IsIso ((comparison B a).app n) := by
  let f := fun _ : Fin (n.len + 1) => a.hom
  let g := fun _ : Fin (n.len + 1) => B.map a.hom
  let s := WidePushout.head f
  let t := WidePushout.head g
  let q : widePushout _ _ g ⟶ B.obj (widePushout _ _ f) := (comparison B a).app n
  have qt : t ≫ q = B.map s := WidePushout.head_desc g _ _ _
  have qj (j) : WidePushout.ι g j ≫ q = B.map (WidePushout.ι f j) :=
    WidePushout.ι_desc g _ _ _ j
  have w (j) : f j ≫ i.app a.right ≫ WidePushout.ι g j = i.app a.left ≫ t := by
    rw [← Category.assoc, ← (hi (f j)).w, Category.assoc]
    exact congrArg (i.app a.left ≫ ·) (WidePushout.arrow_ι g j)
  let l := WidePushout.desc (arrows := f) (i.app a.left ≫ t)
    (fun j => i.app a.right ≫ WidePushout.ι g j) w
  have ls : s ≫ l = i.app a.left ≫ t := WidePushout.head_desc f _ _ _
  have lj (j) : WidePushout.ι f j ≫ l = i.app a.right ≫ WidePushout.ι g j :=
    WidePushout.ι_desc f _ _ _ j
  let r := (hi s).desc t l ls.symm
  have rt : B.map s ≫ r = t := (hi s).inl_desc _ _ _
  have rl : i.app _ ≫ r = l := (hi s).inr_desc _ _ _
  refine ⟨r, ?_, ?_⟩
  · change q ≫ r = 𝟙 (widePushout _ _ g)
    apply WidePushout.hom_ext g
    · intro j
      rw [← Category.assoc, qj, Category.comp_id]
      apply (hi a.hom).hom_ext
      · rw [← Category.assoc, ← B.map_comp, WidePushout.arrow_ι f j]
        exact rt.trans (WidePushout.arrow_ι g j).symm
      · rw [← Category.assoc, (hi (WidePushout.ι f j)).w, Category.assoc, rl, lj]
    · change t ≫ q ≫ r = _
      rw [← Category.assoc, qt, rt, Category.comp_id]
  · change r ≫ q = 𝟙 (B.obj (widePushout _ _ f))
    apply (hi s).hom_ext
    · rw [← Category.assoc, rt, qt, Category.comp_id]
    · rw [← Category.assoc, rl, Category.comp_id]
      apply WidePushout.hom_ext f
      · intro j
        rw [← Category.assoc, lj, Category.assoc, qj, (hi (WidePushout.ι f j)).w]
      · change s ≫ l ≫ q = _
        rw [← Category.assoc, ls, Category.assoc, qt, (hi s).w]

end Comparison

/-- Ordinary arc descent survives precomposition by base change. -/
public theorem ordinary (B : CommRingCat.{u} ⥤ CommRingCat.{u}) (i : 𝟭 _ ⟶ B)
    (hi : ∀ {R S : CommRingCat.{u}} (a : R ⟶ S),
      IsPushout (i.app R) a (B.map a) (i.app S))
    {F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (h : ArcOrdinary.Ordinary F) : ArcOrdinary.Ordinary (B ⋙ F) := by
  intro a ha
  have hb : (B.map a.hom).hom.IsArcCover :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.IsArcCover.isStableUnderBaseChange).of_isPushout (hi a.hom) ha
  let b := Arrow.mk (B.map a.hom)
  let g := Functor.whiskerRight (comparison B a) F
  have (n : SimplexCategory) : IsIso ((comparison B a).app n) :=
    comparison_iso B a i hi n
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
  have : QuasiIso (totalAugmentation (aug F b)) := h b hb
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcCechBase
