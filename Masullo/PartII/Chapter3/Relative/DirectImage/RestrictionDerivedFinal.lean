module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedLimit
public import Mathlib.CategoryTheory.Limits.Final

/-! Complete, Part II, Chapter 3.

ADIV v1 §4.2.2. Restriction for a base admitting an empty generating set. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section
variable {C D : Type*} [Category* C] [Category* D]

private theorem final_of_contraction (H : C ⥤ D) [H.Full]
    (h : ∀ w : D, ∃ (Z : D) (_ : H.essImage Z) (i : w ⟶ Z),
      ∀ (s : C) (f : w ⟶ H.obj s), ∃ (Y : D) (_ : H.essImage Y) (p : Z ⟶ Y)
        (q : H.obj s ⟶ Y), i ≫ p = f ≫ q) :
    H.Final := by
  constructor
  intro w
  obtain ⟨Z, ⟨z, ⟨e⟩⟩, i, hi⟩ := h w
  let a : StructuredArrow w H := StructuredArrow.mk (i ≫ e.inv)
  have ha (b : StructuredArrow w H) : Zigzag a b := by
    obtain ⟨Y, ⟨y, ⟨k⟩⟩, p, q, hp⟩ := hi b.right b.hom
    let c : StructuredArrow w H := StructuredArrow.mk (b.hom ≫ q ≫ k.inv)
    have h₁ : a.hom ≫ H.map (H.preimage (e.hom ≫ p ≫ k.inv)) = c.hom := by
      change (i ≫ e.inv) ≫ _ = b.hom ≫ q ≫ k.inv
      rw [H.map_preimage, Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, hp, Category.assoc]
    have h₂ : b.hom ≫ H.map (H.preimage (q ≫ k.inv)) = c.hom := by
      rw [H.map_preimage]
      rfl
    exact Zigzag.of_hom_inv (j₂ := c) (StructuredArrow.homMk _ h₁) (StructuredArrow.homMk _ h₂)
  have : Nonempty (StructuredArrow w H) := ⟨a⟩
  exact zigzag_isConnected fun b c => (ha b).symm.trans (ha c)

end

section
variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}


private def base_chart (P : SmoothChart g) [IsIso P.point] (h : P.chart.V = ∅)
    (s : SmoothChart g) : SmoothChart.Arrow g P s where
  map := s.point ≫ inv P.point
  over := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  lands := by rw [P.whole]; exact le_top
  members _ hx := False.elim (Finset.notMem_empty _ (h ▸ hx))

private def at_base (P : SmoothChart g) (w : SmoothOpen g N) : SmoothOpen g N :=
  ⟨P, w.a, w.m, w.r, ⊤⟩

private theorem to_base (T : SmoothSite g N) (P : SmoothChart g)
    [IsIso P.point] (h : P.chart.V = ∅) (w : SmoothOpen g N) :
    letI := T.category
    ∃ i : w ⟶ at_base P w, T.simplex i = 𝟙 w.a := by
  let := T.category
  obtain ⟨i, _, hi⟩ := (T.arrows (s := w) (t := at_base P w) (base_chart P h w.chart)
    (𝟙 w.a) le_rfl le_rfl le_top).exists
  exact ⟨i, hi⟩

private theorem base_ext (T : SmoothSite g N) (P : SmoothChart g) [IsIso P.point]
    {w s : SmoothOpen g N} :
    letI := T.category
    ∀ i j : w ⟶ at_base P s, T.simplex i = T.simplex j → i = j := by
  let := T.category
  intro i j h
  have e : T.charts i = T.charts j := by
    have he : (T.charts i).map = (T.charts j).map := (cancel_mono P.point).mp
      ((T.charts i).over.trans (T.charts j).over.symm)
    generalize T.charts i = a, T.charts j = b at he ⊢
    cases a
    cases b
    cases he
    rfl
  exact (T.arrows (s := w) (t := at_base P s) _ _ _ _ (T.carries j)).unique ⟨e, h⟩ ⟨rfl, rfl⟩

/-- When the base itself has a chart with no generators, there is a
contraction even before passing to derived sections. The test over the base
must retain the simplex and both precisions of the test it receives. -/
public theorem restriction_final [Smooth g] (T : SmoothSite g N) (P : SmoothChart g)
    [IsIso P.point] (h : P.chart.V = ∅) :
    letI := T.category
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full],
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) → H.Final := by
  let := T.category
  intro H hf him
  have he (w : SmoothOpen g N) : H.essImage (at_base P w) :=
    (him _).mpr (inferInstanceAs (IsOpenImmersion P.point))
  apply final_of_contraction
  intro w
  obtain ⟨i, hi⟩ := to_base T P h w
  refine ⟨_, he w, i, ?_⟩
  intro s f
  obtain ⟨j, hj⟩ := to_base T P h (H.obj s)
  obtain ⟨p, _, hp⟩ := (T.arrows (s := at_base P w) (t := at_base P (H.obj s))
    (base_chart P h P) (T.simplex (s := w) (t := H.obj s) f)
    (T.precision f).1 (T.precision f).2 le_top).exists
  refine ⟨_, he (H.obj s), p, j, base_ext T P _ _ ?_⟩
  erw [(T.compose _ _).2, (T.compose _ _).2, hi, hj, hp, Category.comp_id]

end

section
variable {A : Type u} [CommRing A] {C : Type u} [SmallCategory C]
    {D : Type (u+1)} [Category.{u} D] {Q : GrothendieckTopology D} (H : C ⥤ D)
    [HasZeroObject (Sheaf Q (ModuleCat.{u} A))]
    {X : Sheaf Q (ModuleCat.{u} A)} (I : InjectiveResolution X)
    (K : CochainComplex (ModuleCat.{u} A) ℕ)
    (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)

/-- Finality suffices for the comparison of the original cones to be a
degreewise isomorphism. -/
public theorem restrictionLimit_isIso [H.Final]
    (hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
    (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom) :
    IsIso (restrictionLimit H I K η hd) := by
  have h (n : ℕ) : IsIso ((restrictionLimit H I K η hd).f n) := by
    let c := Cone.mk (K.X n) (η n)
    exact ((limit.isLimit (H.op ⋙ (I.cocomplex.X n).obj)).nonempty_isLimit_iff_isIso_lift
      (t := c.whisker H.op)).mp ⟨(Functor.Initial.isLimitWhiskerEquiv H.op c).symm (hη n).some⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end
end Masullo.ADIV.RelativeDiagonal.SmoothTests
