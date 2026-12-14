module

public import Masullo.ArithmeticDeformations.II.Sec7d

/-! ADII v1, §7.3, Theorem 7.3.1, p. 16 (`thm:descent`, TeX lines 926–947).

For a disjoint union of affines the paper uses the product of the algebra values.
Here we prove the categorical criterion for using a strict limit of any shape.
We localize the whole diagram category at objectwise weak equivalences and
identify the localized adjunction's counit with the image of the given cone. -/

public section
namespace Masullo.ADII.Higher.IAlgebra

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]

section Counit

/-- For any right adjoint to the constant diagram functor, its counit represents
coherent cones as soon as the right adjoint descends to the localizations. -/
private theorem isHomotopyLimitCone_counit (W : MorphismProperty C)
    {G : (J ⥤ C) ⥤ C} (adj : Functor.const J ⊣ G)
    (hG : (diagramEquivalences W J).IsInvertedBy (G ⋙ W.Q)) (D : J ⥤ C) :
    IsHomotopyLimitCone W (adj.counit.app D) := by
  let V := diagramEquivalences W J
  let F' := derivedConst W J
  let fac : W.Q ⋙ F' = Functor.const J ⋙ V.Q := Localization.Construction.fac _ _
  let G' := Localization.Construction.lift (G ⋙ W.Q) hG
  let sqF : CatCommSq (Functor.const J) W.Q V.Q F' := ⟨(eqToIso fac).symm⟩
  let sqG : CatCommSq G V.Q W.Q G' := ⟨(eqToIso (Localization.Construction.fac _ hG)).symm⟩
  let adj' := adj.localization W.Q W V.Q V F' G'
  let e : W.Q.obj (G.obj D) ≅ G'.obj (V.Q.obj D) := sqG.iso.app D
  -- Postcompose the test map with e.hom before applying the inverse adjunction
  -- bijection. The localized counit then cancels this factor with e.inv.
  intro B
  have key (f : W.Q.obj B ⟶ W.Q.obj (G.obj D)) :
      F'.map f ≫ eqToHom (Functor.congr_obj fac (G.obj D)) ≫ V.Q.map (adj.counit.app D) =
        (adj'.homEquiv (W.Q.obj B) (V.Q.obj D)).symm (f ≫ e.hom) := by
    have hc : adj'.counit.app (V.Q.obj D) =
        F'.map e.inv ≫ sqF.iso.inv.app (G.obj D) ≫ V.Q.map (adj.counit.app D) :=
      adj.localization_counit_app W.Q W V.Q V F' G' D
    have he : sqF.iso.inv.app (G.obj D) = eqToHom (Functor.congr_obj fac (G.obj D)) :=
      eqToHom_app fac _
    rw [Adjunction.homEquiv_counit, hc, he, ← F'.map_comp_assoc, Category.assoc,
      e.hom_inv_id, Category.comp_id]
  rw [funext key]
  exact (adj'.homEquiv _ _).symm.bijective.comp e.homToEquiv.bijective

end Counit

/-- Precomposing a cone with a map inverted by localization preserves and
reflects the universal property for coherent cones. -/
theorem IsHomotopyLimitCone.precompose_iff {W : MorphismProperty C} {D : J ⥤ C}
    {A A' : C} (c : (Functor.const J).obj A ⟶ D) (f : A' ⟶ A) (hf : IsIso (W.Q.map f)) :
    IsHomotopyLimitCone W ((Functor.const J).map f ≫ c) ↔ IsHomotopyLimitCone W c := by
  let V := diagramEquivalences W J
  let F' := derivedConst W J
  let fac : W.Q ⋙ F' = Functor.const J ⋙ V.Q := Localization.Construction.fac _ _
  apply forall_congr'
  intro B
  have key (g : W.Q.obj B ⟶ W.Q.obj A') :
      F'.map g ≫ eqToHom (Functor.congr_obj fac A') ≫ V.Q.map ((Functor.const J).map f ≫ c) =
        F'.map (g ≫ W.Q.map f) ≫ eqToHom (Functor.congr_obj fac A) ≫ V.Q.map c := by
    rw [V.Q.map_comp, F'.map_comp, Category.assoc, ← eqToHom_app fac A, ← eqToHom_app fac A']
    exact congrArg (F'.map g ≫ ·) ((eqToHom fac).naturality_assoc f (V.Q.map c)).symm
  rw [funext key]
  exact Function.Bijective.of_comp_iff
    (fun g : W.Q.obj B ⟶ W.Q.obj A =>
      F'.map g ≫ eqToHom (Functor.congr_obj fac A) ≫ V.Q.map c)
    (asIso (W.Q.map f)).homToEquiv.bijective

/-- Transfer the universal property to a specified cone whose legs factor
through a weak equivalence to the given cone point. -/
theorem IsHomotopyLimitCone.of_weakEquivalence {W : MorphismProperty C} {D : J ⥤ C}
    {A A' : C} {c : (Functor.const J).obj A ⟶ D} {c' : (Functor.const J).obj A' ⟶ D}
    (hc : IsHomotopyLimitCone W c) (f : A' ⟶ A) (hf : W f)
    (h : ∀ j, f ≫ c.app j = c'.app j) : IsHomotopyLimitCone W c' := by
  have he : (Functor.const J).map f ≫ c = c' := NatTrans.ext (funext h)
  rw [← he]
  exact (precompose_iff c f (W.Q_inverts f hf)).mpr hc

section Limits

variable [HasLimitsOfShape J C]

/-- Paper: Theorem 7.3.1, p. 16. If the strict limit functor preserves
objectwise weak equivalences, the actual projections of every limiting cone
represent coherent cones after localization. -/
theorem IsHomotopyLimitCone.of_isLimit (W : MorphismProperty C)
    (hlim : diagramEquivalences W J ≤ W.inverseImage lim)
    {D : J ⥤ C} {s : Cone D} (hs : IsLimit s) : IsHomotopyLimitCone W s.π := by
  have hG : (diagramEquivalences W J).IsInvertedBy (lim ⋙ W.Q) :=
    fun _ _ f hf => W.Q_inverts _ (hlim f hf)
  have hc : IsHomotopyLimitCone W (limit.cone D).π :=
    isHomotopyLimitCone_counit W constLimAdj hG D
  let e := hs.conePointUniqueUpToIso (limit.isLimit D)
  have he : (Functor.const J).map e.hom ≫ (limit.cone D).π = s.π :=
    NatTrans.ext (funext (limit.conePointUniqueUpToIso_hom_comp hs))
  rw [← he]
  exact (precompose_iff (W := W) (limit.cone D).π e.hom inferInstance).mpr hc

/-- Paper: Theorem 7.3.1, p. 16. If strict limits preserve objectwise weak
equivalences, a cone computes the homotopy limit whenever its comparison
to the chosen strict limit is a weak equivalence. -/
theorem IsHomotopyLimitCone.of_limit_lift (W : MorphismProperty C)
    (hlim : diagramEquivalences W J ≤ W.inverseImage lim)
    {D : J ⥤ C} {A : C} {c : (Functor.const J).obj A ⟶ D}
    (hc : W (limit.lift D ⟨A, c⟩)) : IsHomotopyLimitCone W c :=
  (of_isLimit W hlim (limit.isLimit D)).of_weakEquivalence _ hc (limit.lift_π _)

end Limits

end Masullo.ADII.Higher.IAlgebra
