module

public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
import Masullo.PartI.Chapter3.FrameChange.Coherence
import Masullo.PartI.Chapter3.FrameChange.CrystalBridge_Imports
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! Complete I.3.5.6.1, p. 110. Transport of the change of frame and
its composition isomorphisms to the framed site. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze

open CategoryTheory MonoidalCategory
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "hIdeal(" A ")" => Ideal.span {algebraMap S A h}
local notation "hat(" A ")" => AdicCompletion (hIdeal(A)) A
local notation "Ah(" R ")" => hat(S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (hIdeal(Ah(R))) ^ m
local notation "Bm(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1) : ℕ)) : Am(R, m))
local notation "Bt(" R "," m ")" => Localization.Away (((Nat.factorial (m + 1 + 1) : ℕ)) : Am(R, m))

variable {d : ℕ} {R : Type} [CommRing R]

section Sec9iBraidedInverse

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse of a braided monoidal equivalence is braided. -/
private theorem sec9i_inverse_braided {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    (e : C ≌ D) [e.functor.Braided] : Nonempty e.inverse.Braided := by
  let := e.inverseMonoidal
  refine ⟨{ toMonoidal := e.inverseMonoidal, braided := fun X Y => ?_ }⟩
  apply e.functor.map_injective
  rw [← cancel_mono (e.counitIso.hom.app (Y ⊗ X))]
  have hnat : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom := e.counitIso.hom.naturality (β_ X Y).hom
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hnat,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Functor.map_braiding,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    BraidedCategory.braiding_naturality]

end Sec9iBraidedInverse

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, in the framed description. For two étale frames `x, y` of `R` there is a canonical
change of frame (`CanonicalFrameChange`), and its transport
`F.toSiteFrame.Connection ≌ F'.toSiteFrame.Connection` is braided monoidal for some tensor
structures on both sides. (Every `Site.Frame` is some `F.toSiteFrame`, by
`toSiteFrame_surjective`.) -/
theorem exists_siteFrameChange {d' : ℕ} (F : ZFrame d R) (F' : ZFrame d' R) :
    ∃ (Φ : CanonicalFrameChange F F') (T : Site.Frame.TensorStructure F.toSiteFrame)
      (T' : Site.Frame.TensorStructure F'.toSiteFrame),
      letI := T.monoidal
      letI := T.symmetric
      letI := T'.monoidal
      letI := T'.symmetric
      Nonempty Φ.toSite.functor.Braided := by
  obtain ⟨Φ⟩ := exists_frameChange F F'
  obtain ⟨T, -⟩ := exists_toSite_braided F
  obtain ⟨T', -⟩ := exists_toSite_braided F'
  refine ⟨Φ, T, T', ?_⟩
  let := T.monoidal
  let := T.symmetric
  let := T'.monoidal
  let := T'.symmetric
  obtain ⟨b⟩ := toSite_braided F T
  obtain ⟨b'⟩ := toSite_braided F' T'
  let := b
  let := b'
  obtain ⟨bi⟩ := sec9i_inverse_braided (toSiteEquiv F)
  let := bi
  let := Φ.braided
  exact ⟨inferInstanceAs
    ((toSiteEquiv F).inverse ⋙ Φ.equiv.functor ⋙ (toSiteEquiv F').functor).Braided⟩

section Sec9iCocycle

variable {C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category C₄] [Category D₁] [Category D₂] [Category D₃] [Category D₄]

/-- Conjugating a composition isomorphism of functors by equivalences. -/
private def sec9i_conjIso (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃)
    {P₁₂ : C₁ ⥤ C₂} {P₂₃ : C₂ ⥤ C₃} {P₁₃ : C₁ ⥤ C₃} (c : P₁₂ ⋙ P₂₃ ≅ P₁₃) :
    (E₁.inverse ⋙ P₁₂ ⋙ E₂.functor) ⋙ (E₂.inverse ⋙ P₂₃ ⋙ E₃.functor) ≅
      E₁.inverse ⋙ P₁₃ ⋙ E₃.functor :=
  NatIso.ofComponents
    (fun X => E₃.functor.mapIso
      (P₂₃.mapIso (E₂.unitIso.symm.app (P₁₂.obj (E₁.inverse.obj X))) ≪≫
        c.app (E₁.inverse.obj X)))
    (fun {X Y} f => by
      show E₃.functor.map (P₂₃.map (E₂.inverse.map (E₂.functor.map
            (P₁₂.map (E₁.inverse.map f))))) ≫
          E₃.functor.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj Y))) ≫
            c.hom.app (E₁.inverse.obj Y)) =
        E₃.functor.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
            c.hom.app (E₁.inverse.obj X)) ≫
          E₃.functor.map (P₁₃.map (E₁.inverse.map f))
      have h1 : E₂.inverse.map (E₂.functor.map (P₁₂.map (E₁.inverse.map f))) ≫
            E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj Y)) =
          E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X)) ≫ P₁₂.map (E₁.inverse.map f) :=
        E₂.unitIso.inv.naturality (P₁₂.map (E₁.inverse.map f))
      have h2 : P₂₃.map (P₁₂.map (E₁.inverse.map f)) ≫ c.hom.app (E₁.inverse.obj Y) =
          c.hom.app (E₁.inverse.obj X) ≫ P₁₃.map (E₁.inverse.map f) :=
        c.hom.naturality (E₁.inverse.map f)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
      refine congrArg E₃.functor.map ?_
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h1,
        CategoryTheory.Functor.map_comp, Category.assoc, h2, Category.assoc])

/-- The conjugated composition isomorphisms inherit the cocycle identity. -/
private theorem sec9i_conjIso_cocycle (E₁ : C₁ ≌ D₁) (E₂ : C₂ ≌ D₂) (E₃ : C₃ ≌ D₃)
    (E₄ : C₄ ≌ D₄) {P₁₂ : C₁ ⥤ C₂} {P₂₃ : C₂ ⥤ C₃} {P₃₄ : C₃ ⥤ C₄} {P₁₃ : C₁ ⥤ C₃}
    {P₂₄ : C₂ ⥤ C₄} {P₁₄ : C₁ ⥤ C₄} (c₁₂₃ : P₁₂ ⋙ P₂₃ ≅ P₁₃) (c₁₃₄ : P₁₃ ⋙ P₃₄ ≅ P₁₄)
    (c₂₃₄ : P₂₃ ⋙ P₃₄ ≅ P₂₄) (c₁₂₄ : P₁₂ ⋙ P₂₄ ≅ P₁₄)
    (hc : ∀ Y, P₃₄.map (c₁₂₃.hom.app Y) ≫ c₁₃₄.hom.app Y =
      c₂₃₄.hom.app (P₁₂.obj Y) ≫ c₁₂₄.hom.app Y) (X : D₁) :
    (E₃.inverse ⋙ P₃₄ ⋙ E₄.functor).map ((sec9i_conjIso E₁ E₂ E₃ c₁₂₃).hom.app X) ≫
        (sec9i_conjIso E₁ E₃ E₄ c₁₃₄).hom.app X =
      (sec9i_conjIso E₂ E₃ E₄ c₂₃₄).hom.app ((E₁.inverse ⋙ P₁₂ ⋙ E₂.functor).obj X) ≫
        (sec9i_conjIso E₁ E₂ E₄ c₁₂₄).hom.app X := by
  show E₄.functor.map (P₃₄.map (E₃.inverse.map (E₃.functor.map
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X))))) ≫
      E₄.functor.map (P₃₄.map (E₃.unitIso.inv.app (P₁₃.obj (E₁.inverse.obj X))) ≫
        c₁₃₄.hom.app (E₁.inverse.obj X)) =
    E₄.functor.map (P₃₄.map (E₃.unitIso.inv.app (P₂₃.obj (E₂.inverse.obj (E₂.functor.obj
          (P₁₂.obj (E₁.inverse.obj X)))))) ≫
        c₂₃₄.hom.app (E₂.inverse.obj (E₂.functor.obj (P₁₂.obj (E₁.inverse.obj X))))) ≫
      E₄.functor.map (P₂₄.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
        c₁₂₄.hom.app (E₁.inverse.obj X))
  have h3 : E₃.inverse.map (E₃.functor.map
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X))) ≫
        E₃.unitIso.inv.app (P₁₃.obj (E₁.inverse.obj X)) =
      E₃.unitIso.inv.app (P₂₃.obj (E₂.inverse.obj (E₂.functor.obj
          (P₁₂.obj (E₁.inverse.obj X))))) ≫
        (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₃.hom.app (E₁.inverse.obj X)) :=
    E₃.unitIso.inv.naturality _
  have h4 : c₂₃₄.hom.app (E₂.inverse.obj (E₂.functor.obj (P₁₂.obj (E₁.inverse.obj X)))) ≫
        P₂₄.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) ≫
          c₁₂₄.hom.app (E₁.inverse.obj X) =
      P₃₄.map (P₂₃.map (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X)))) ≫
        c₂₃₄.hom.app (P₁₂.obj (E₁.inverse.obj X)) ≫ c₁₂₄.hom.app (E₁.inverse.obj X) :=
    (c₂₃₄.hom.naturality_assoc (E₂.unitIso.inv.app (P₁₂.obj (E₁.inverse.obj X))) _).symm
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  refine congrArg E₄.functor.map ?_
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h3]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hc, h4]

end Sec9iCocycle

/-- Paper: Complete Theorem I.3.5.6.1, p. 110, in the framed description. For three frames
the transported canonical equivalences have natural composition isomorphisms
`c : Φ_{yz} ∘ Φ_{xy} ≅ Φ_{xz}` satisfying the associativity condition for four frames. -/
theorem exists_siteFrameChange_cocycle (R : Type) [CommRing R] :
    ∃ (Φ : ∀ {d₁ d₂ : ℕ} (G₁ : ZFrame d₁ R) (G₂ : ZFrame d₂ R), CanonicalFrameChange G₁ G₂)
      (c : ∀ {d₁ d₂ d₃ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R),
        (Φ F₁ F₂).toSite.functor ⋙ (Φ F₂ F₃).toSite.functor ≅ (Φ F₁ F₃).toSite.functor),
      ∀ {d₁ d₂ d₃ d₄ : ℕ} (F₁ : ZFrame d₁ R) (F₂ : ZFrame d₂ R) (F₃ : ZFrame d₃ R)
        (F₄ : ZFrame d₄ R) (X : F₁.toSiteFrame.Connection),
        ((Φ F₃ F₄).toSite.functor.map ((c F₁ F₂ F₃).hom.app X) ≫ (c F₁ F₃ F₄).hom.app X :
          (Φ F₃ F₄).toSite.functor.obj
              ((Φ F₂ F₃).toSite.functor.obj ((Φ F₁ F₂).toSite.functor.obj X)) ⟶
            (Φ F₁ F₄).toSite.functor.obj X) =
          ((c F₂ F₃ F₄).hom.app ((Φ F₁ F₂).toSite.functor.obj X) ≫ (c F₁ F₂ F₄).hom.app X :
            (Φ F₃ F₄).toSite.functor.obj
                ((Φ F₂ F₃).toSite.functor.obj ((Φ F₁ F₂).toSite.functor.obj X)) ⟶
              (Φ F₁ F₄).toSite.functor.obj X) := by
  obtain ⟨Φ, c, -, -, -, hc⟩ := exists_frameChange_cocycle R
  exact ⟨@Φ, fun F₁ F₂ F₃ =>
      sec9i_conjIso (toSiteEquiv F₁) (toSiteEquiv F₂) (toSiteEquiv F₃) (c F₁ F₂ F₃),
    fun F₁ F₂ F₃ F₄ X =>
      sec9i_conjIso_cocycle (toSiteEquiv F₁) (toSiteEquiv F₂) (toSiteEquiv F₃) (toSiteEquiv F₄)
        (c F₁ F₂ F₃) (c F₁ F₃ F₄) (c F₂ F₃ F₄) (c F₁ F₂ F₄) (fun Y => hc F₁ F₂ F₃ F₄ Y) X⟩

end Masullo.ADII.Scholze
