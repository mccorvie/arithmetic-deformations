module

public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.AB
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.LeftKanExtensionExactness
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Adjunction.Evaluation

/-! Complete, Part II, Chapter 3.

ADIV v1, §4.2.2. A criterion for retaining injectives on a chart fibre. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open CategoryTheory CategoryTheory.Limits Opposite
universe u v

section
variable {C : Type u} [SmallCategory C] {D : Type v} [Category.{u} D]
    (F : C ⥤ D) (A : Type u) [CommRing A]

private theorem injective_of_exact
    (he : ∀ Z : D, HasExactColimitsOfShape (StructuredArrow Z F)ᵒᵖ (ModuleCat.{u} A))
    (M : Dᵒᵖ ⥤ ModuleCat.{u} A) [Injective M] : Injective (F.op ⋙ M) := by
  let E := ModuleCat.{u} A
  have : PreservesFiniteLimits (F.op.lan (H := E)) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{u}
    intro I _ _
    apply preservesLimitsOfShape_of_evaluation _ I
    intro Y
    have : HasExactColimitsOfShape (CostructuredArrow F.op Y) E :=
      HasExactColimitsOfShape.of_domain_equivalence _ (structuredArrowOpEquivalence F Y.unop)
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColimit E F.op Y).symm
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (F.op.lanAdjunction E)
  exact ((Functor.whiskeringLeft _ _ E).obj F.op).injective_obj M

/-- For a diagram of opens it suffices to factor pairs of arrows with a
common composite. Each component of the indexing category for left Kan
extension is then filtered. -/
public theorem injective_on_opens [Quiver.IsThin C]
    (h : ∀ {U V W : C} (i : U ⟶ W) (j : V ⟶ W) {Z : D}
      (a : Z ⟶ F.obj U) (b : Z ⟶ F.obj V), a ≫ F.map i = b ≫ F.map j →
      ∃ (P : C) (l : P ⟶ U) (r : P ⟶ V) (c : Z ⟶ F.obj P),
        c ≫ F.map l = a ∧ c ≫ F.map r = b)
    (M : Dᵒᵖ ⥤ ModuleCat.{u} A) [Injective M] : Injective (F.op ⋙ M) := by
  let E := ModuleCat.{u} A
  have he (Z : D) : HasExactColimitsOfShape (StructuredArrow Z F)ᵒᵖ E := by
    apply Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer
    · intro w x y f g
      obtain ⟨P, l, r, c, hl, hr⟩ := h f.unop.right g.unop.right x.unop.hom y.unop.hom
        ((StructuredArrow.w f.unop).trans (StructuredArrow.w g.unop).symm)
      refine ⟨op (StructuredArrow.mk c), (StructuredArrow.homMk l hl).op,
        (StructuredArrow.homMk r hr).op, ?_⟩
      apply Quiver.Hom.unop_inj
      exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
    · intro x y f g
      refine ⟨y, 𝟙 _, Quiver.Hom.unop_inj ?_⟩
      exact StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  exact injective_of_exact F A he M

/-- Exactness of left Kan extension for a fully faithful inclusion whose
essential image admits joint refinements of spans and equalizers as seen
from each object of the ambient category. -/
public theorem injective_on_image [F.Full] [F.Faithful]
    (h : ∀ {U V W : D}, F.essImage U → F.essImage V → F.essImage W →
      ∀ (i : U ⟶ W) (j : V ⟶ W) {Z : D} (a : Z ⟶ U) (b : Z ⟶ V), a ≫ i = b ≫ j →
      ∃ (P : D) (_ : F.essImage P) (l : P ⟶ U) (r : P ⟶ V) (c : Z ⟶ P),
        l ≫ i = r ≫ j ∧ c ≫ l = a ∧ c ≫ r = b)
    (k : ∀ {U V : D}, F.essImage U → F.essImage V →
      ∀ (i j : U ⟶ V) {Z : D} (a : Z ⟶ U), a ≫ i = a ≫ j →
      ∃ (P : D) (_ : F.essImage P) (l : P ⟶ U) (c : Z ⟶ P),
        l ≫ i = l ≫ j ∧ c ≫ l = a)
    (M : Dᵒᵖ ⥤ ModuleCat.{u} A) [Injective M] : Injective (F.op ⋙ M) := by
  let E := ModuleCat.{u} A
  have he (Z : D) : HasExactColimitsOfShape (StructuredArrow Z F)ᵒᵖ E := by
    apply Stacks.Sites.LowerShriek.hasExactColimitsOfShape_of_span_and_coequalizer
    · intro w x y f g
      obtain ⟨P, ⟨p, ⟨e⟩⟩, l, r, c, hlr, hl, hr⟩ := h (F.obj_mem_essImage _)
        (F.obj_mem_essImage _) (F.obj_mem_essImage _) (F.map f.unop.right) (F.map g.unop.right)
        x.unop.hom y.unop.hom ((StructuredArrow.w f.unop).trans (StructuredArrow.w g.unop).symm)
      have h₁ : (c ≫ e.inv) ≫ F.map (F.preimage (e.hom ≫ l)) = x.unop.hom := by
        rw [F.map_preimage, Category.assoc, e.inv_hom_id_assoc, hl]
      have h₂ : (c ≫ e.inv) ≫ F.map (F.preimage (e.hom ≫ r)) = y.unop.hom := by
        rw [F.map_preimage, Category.assoc, e.inv_hom_id_assoc, hr]
      refine ⟨op (StructuredArrow.mk (c ≫ e.inv)), (StructuredArrow.homMk _ h₁).op,
        (StructuredArrow.homMk _ h₂).op, Quiver.Hom.unop_inj ?_⟩
      apply StructuredArrow.hom_ext
      apply F.map_injective
      change F.map (F.preimage (e.hom ≫ l) ≫ f.unop.right) =
        F.map (F.preimage (e.hom ≫ r) ≫ g.unop.right)
      rw [F.map_comp, F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, hlr, Category.assoc]
    · intro x y f g
      obtain ⟨P, ⟨p, ⟨e⟩⟩, l, c, heq, hl⟩ := k (F.obj_mem_essImage _) (F.obj_mem_essImage _)
        (F.map f.unop.right) (F.map g.unop.right) y.unop.hom
        ((StructuredArrow.w f.unop).trans (StructuredArrow.w g.unop).symm)
      have h₁ : (c ≫ e.inv) ≫ F.map (F.preimage (e.hom ≫ l)) = y.unop.hom := by
        rw [F.map_preimage, Category.assoc, e.inv_hom_id_assoc, hl]
      refine ⟨op (StructuredArrow.mk (c ≫ e.inv)), (StructuredArrow.homMk _ h₁).op,
        Quiver.Hom.unop_inj ?_⟩
      apply StructuredArrow.hom_ext
      apply F.map_injective
      change F.map (F.preimage (e.hom ≫ l) ≫ f.unop.right) =
        F.map (F.preimage (e.hom ≫ l) ≫ g.unop.right)
      rw [F.map_comp, F.map_comp, F.map_preimage, Category.assoc, heq, Category.assoc]
  exact injective_of_exact F A he M

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests
