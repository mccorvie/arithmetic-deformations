module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras

/-! A criterion for totalization by a functorial resolution. The two legs of the cone
are strict maps of diagrams before localization. The proof also works with parameters,
since the hypotheses on those maps can be checked objectwise. -/

public section
noncomputable section
namespace Masullo.ADII.Higher.IAlgebra

open CategoryTheory

section Resolution

/-- A natural counit detects maps out of constants if it is invertible there.
After applying the right functor, full faithfulness of the composite gives all maps. -/
private theorem bijective_of_counit {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (e : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ⟶ 𝟭 D)
    (A : C) (X : D) (hA : IsIso (ε.app (F.obj A))) (hX : IsIso (G.map (ε.app X))) :
    Function.Bijective (fun f : A ⟶ G.obj X => F.map f ≫ ε.app X) := by
  have inj : Function.Injective (fun g : F.obj A ⟶ X => G.map g) := by
    intro g k h
    apply (cancel_epi (ε.app (F.obj A))).mp
    change G.map g = G.map k at h
    have hg := ε.naturality g
    have hk := ε.naturality k
    rw [Functor.comp_map, h] at hg
    exact hg.symm.trans hk
  have ff := (Functor.FullyFaithful.ofFullyFaithful (𝟭 C)).ofIso e
  have bij : Function.Bijective (fun f : A ⟶ G.obj X => G.map (F.map f ≫ ε.app X)) := by
    simpa only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      asIso_hom, Functor.comp_map, Functor.map_comp] using
      (Iso.homCongr (Iso.refl _) (asIso (G.map (ε.app X)))).bijective.comp
        (ff.map_bijective A (G.obj X))
  refine ⟨fun _ _ h => bij.injective (congrArg G.map h), fun g => ?_⟩
  obtain ⟨f, hf⟩ := bij.surjective (G.map g)
  exact ⟨f, inj hf⟩

variable {C D : Type*} [Category* C] [Category* D]
  (W : MorphismProperty C) (V : MorphismProperty D)
  (K : C ⥤ D) (T : D ⥤ C)
  (F : W.Localization ⥤ V.Localization) (G : V.Localization ⥤ W.Localization)
  (a : W.Q ⋙ F ≅ K ⋙ V.Q) (b : V.Q ⋙ G ≅ T ⋙ W.Q)

include a b in
private theorem localized_unit (η : 𝟭 C ⟶ K ⋙ T) (hη : ∀ A, W (η.app A)) :
    Nonempty (𝟭 W.Localization ≅ F ⋙ G) := by
  have : ∀ A, IsIso ((Functor.whiskerRight η W.Q).app A) :=
    fun A => W.Q_inverts _ (hη A)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight η W.Q)
  let i : W.Q ⋙ F ⋙ G ≅ (K ⋙ T) ⋙ W.Q :=
    Functor.isoWhiskerRight a G ≪≫ Functor.isoWhiskerLeft K b
  exact ⟨(Localization.fullyFaithfulWhiskeringLeft W.Q W _).preimageIso
    (asIso (Functor.whiskerRight η W.Q) ≪≫ i.symm)⟩

include a b in
private theorem localized_counit (P : D ⥤ D) (l : T ⋙ K ⟶ P) (r : 𝟭 D ⟶ P)
    (hr : ∀ X, V (r.app X)) (hl : ∀ A, V (l.app (K.obj A)))
    (ht : ∀ X, W (T.map (l.app X))) :
    ∃ ε : G ⋙ F ⟶ 𝟭 V.Localization, (∀ A, IsIso (ε.app (F.obj (W.Q.obj A)))) ∧
      ∀ X, IsIso (G.map (ε.app (V.Q.obj X))) := by
  have : ∀ X, IsIso ((Functor.whiskerRight r V.Q).app X) :=
    fun X => V.Q_inverts _ (hr X)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight r V.Q)
  let i : V.Q ⋙ G ⋙ F ≅ (T ⋙ K) ⋙ V.Q :=
    Functor.isoWhiskerRight b F ≪≫ Functor.isoWhiskerLeft T a
  let j := asIso (Functor.whiskerRight r V.Q)
  let p : V.Q ⋙ G ⋙ F ⟶ V.Q ⋙ 𝟭 _ := i.hom ≫ Functor.whiskerRight l V.Q ≫ j.inv
  let L := Localization.fullyFaithfulWhiskeringLeft V.Q V V.Localization
  let ε : G ⋙ F ⟶ 𝟭 V.Localization := L.preimage p
  have he (X : D) : ε.app (V.Q.obj X) = i.hom.app X ≫ V.Q.map (l.app X) ≫ j.inv.app X :=
    NatTrans.congr_app (L.map_preimage p) X
  refine ⟨ε, fun A => ?_, fun X => ?_⟩
  · have hu : IsIso (ε.app (V.Q.obj (K.obj A))) := by
      rw [he]
      have := V.Q_inverts _ (hl A)
      infer_instance
    have hn := ε.naturality (a.hom.app A)
    rw [Functor.id_map] at hn
    change IsIso (ε.app ((K ⋙ V.Q).obj A)) at hu
    have : IsIso (ε.app ((W.Q ⋙ F).obj A) ≫ a.hom.app A) := by
      rw [← hn]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_right (ε.app ((W.Q ⋙ F).obj A)) (a.hom.app A)
  · rw [he, Functor.map_comp, Functor.map_comp]
    have hu : IsIso ((V.Q ⋙ G).map (l.app X)) :=
      (NatIso.isIso_map_iff b _).mpr (W.Q_inverts _ (ht X))
    rw [Functor.comp_map] at hu
    infer_instance

private theorem limit_of_resolution {C I : Type*} [Category* C] [Category* I]
    (W : MorphismProperty C) (T : (I ⥤ C) ⥤ C)
    (hT : ∀ {X Y} (f : X ⟶ Y), diagramEquivalences W I f → W (T.map f))
    (η : 𝟭 C ⟶ Functor.const I ⋙ T) (hη : ∀ A, W (η.app A))
    (P : (I ⥤ C) ⥤ I ⥤ C) (l : T ⋙ Functor.const I ⟶ P) (r : 𝟭 _ ⟶ P)
    (hr : ∀ X, diagramEquivalences W I (r.app X))
    (hl : ∀ A, diagramEquivalences W I (l.app ((Functor.const I).obj A)))
    (ht : ∀ X, W (T.map (l.app X))) (X : I ⥤ C) :
    IsHomotopyLimit W X (T.obj X) := by
  let V := diagramEquivalences W I
  let K : C ⥤ I ⥤ C := Functor.const I
  let F := derivedConst W I
  have invT : V.IsInvertedBy (T ⋙ W.Q) := fun _ _ f hf => W.Q_inverts _ (hT f hf)
  let G := Localization.Construction.lift _ invT
  let a : W.Q ⋙ F ≅ K ⋙ V.Q := eqToIso (Localization.Construction.fac _ (const_inverts W I))
  let b : V.Q ⋙ G ≅ T ⋙ W.Q := eqToIso (Localization.Construction.fac _ invT)
  obtain ⟨e⟩ := localized_unit W V K T F G a b η hη
  obtain ⟨ε, hε, hG⟩ := localized_counit W V K T F G a b P l r hr hl ht
  refine ⟨F.map (b.inv.app X) ≫ ε.app (V.Q.obj X), fun A => ?_⟩
  have h := (bijective_of_counit F G e ε (W.Q.obj A) (V.Q.obj X) (hε A) (hG X)).comp
    (Iso.homCongr (Iso.refl _) (b.app X).symm).bijective
  simp only [Function.comp_def, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.symm_hom, Iso.app_inv, Functor.map_comp, Category.assoc] at h
  exact h

/-- A functorial cospan from the constant diagram on the total to the input diagram
computes coherent limits for all families. Its right leg must be weak, the left leg
must be weak on constants and become weak after totalizing. The unit on constants
and preservation of weak equivalences are tested before localization as well. -/
theorem limit_family_of_resolution {C I : Type*} [Category* C] [Category* I]
    (W : MorphismProperty C) (T : (I ⥤ C) ⥤ C)
    (hT : ∀ {X Y} (f : X ⟶ Y), diagramEquivalences W I f → W (T.map f))
    (η : 𝟭 C ⟶ Functor.const I ⋙ T) (hη : ∀ A, W (η.app A))
    (P : (I ⥤ C) ⥤ I ⥤ C) (l : T ⋙ Functor.const I ⟶ P) (r : 𝟭 _ ⟶ P)
    (hr : ∀ X, diagramEquivalences W I (r.app X))
    (hl : ∀ A, diagramEquivalences W I (l.app ((Functor.const I).obj A)))
    (ht : ∀ X, W (T.map (l.app X))) {J : Type*} [Category* J] (X : J ⥤ I ⥤ C) :
    IsHomotopyLimit (diagramEquivalences W J) X.flip (X ⋙ T) := by
  let S := flipFunctor I J C ⋙ (Functor.whiskeringRight J _ _).obj T
  let R := flipFunctor I J C ⋙ (Functor.whiskeringRight J _ _).obj P ⋙ flipFunctor J I C
  let u : 𝟭 (J ⥤ C) ⟶ Functor.const I ⋙ S := (Functor.whiskeringRight J _ _).map η
  let p : S ⋙ Functor.const I ⟶ R := Functor.whiskerRight
    (Functor.whiskerLeft (flipFunctor I J C) ((Functor.whiskeringRight J _ _).map l))
    (flipFunctor J I C)
  let q : 𝟭 _ ⟶ R := Functor.whiskerRight
    (Functor.whiskerLeft (flipFunctor I J C) ((Functor.whiskeringRight J _ _).map r))
    (flipFunctor J I C)
  refine limit_of_resolution (diagramEquivalences W J) S ?_ u ?_ R p q ?_ ?_ ?_ X.flip
  · exact fun f hf j => hT (((flipFunctor I J C).map f).app j) (fun i => hf i j)
  · exact fun A j => hη (A.obj j)
  · exact fun Y i j => hr (Y.flip.obj j) i
  · exact fun A i j => hl (A.obj j) i
  · exact fun Y j => ht (Y.flip.obj j)

end Resolution

end Masullo.ADII.Higher.IAlgebra
