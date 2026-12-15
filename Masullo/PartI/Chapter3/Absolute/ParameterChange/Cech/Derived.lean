module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.Cech.Last
public import Masullo.PartI.Chapter3.Absolute.ParameterChange.JacksonAction
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! Proposition I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Complete I.3.5.2.2, p. 101 (`1:prop:s2-ops`).
Extension by zero, localization of the integral Čech square, and assembly
along the actual framed equivalence of Theorem I.3.2.4.1. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.QPowerCech
open CategoryTheory HomologicalComplex Masullo.ADII.Affine
open scoped Simplicial TensorProduct
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "red(" B ")" => B ⧸ Ideal.span {algebraMap S B h}
attribute [local instance] HasDerivedCategory.standard

section Extension

variable {X Y : CochainComplex (ModuleCat.{0} Sh) ℕ} {b : ℤ}
local notation "σ" => ModuleCat.restrictScalars (qPow b)
local notation "R" => Functor.mapHomologicalComplex σ (ComplexShape.up ℕ)
local notation "Rz" => Functor.mapHomologicalComplex σ (ComplexShape.up ℤ)

/-- Extend a nonnegative q-power action by zero, transporting the scalar
restriction to the target of the extension. -/
def extended (a : X ⟶ (R).obj X) : X.extend upN ⟶ (Rz).obj (X.extend upN) :=
  extendMap a upN ≫ (mapHomologicalComplexExtendIso σ X upN).hom

/-- Components of the extension through the canonical isomorphisms. -/
theorem extended_apply (a : X ⟶ (R).obj X) (n : ℕ) (x : X.X n) :
    let i := X.extendXIso upN (i := n) (i' := (n : ℤ)) rfl
    i.hom ((extended a).f (n : ℤ) (i.inv x)) = a.f n x := by
  intro i
  have h : (upN).f n = (n : ℤ) := rfl
  rw [extended, extendMap_mapHomologicalComplexExtendIso_f σ X a upN h]
  change i.hom (i.inv (a.f n (i.hom (i.inv x)))) = _
  erw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

private theorem extend_square (f : X ⟶ Y) (u : X ⟶ (R).obj X) (v : Y ⟶ (R).obj Y)
    (h : f ≫ v = u ≫ (R).map f) :
    extendMap f upN ≫ extended v = extended u ≫ (Rz).map (extendMap f upN) := by
  let e := mapHomologicalComplexExtendIso σ X upN
  let d := mapHomologicalComplexExtendIso σ Y upN
  have hn : (Rz).map (extendMap f upN) ≫ d.inv = e.inv ≫ extendMap ((R).map f) upN :=
    mapHomologicalComplexExtendIso_inv_naturality σ X f upN
  apply (cancel_mono d.inv).mp
  change extendMap f upN ≫ (extendMap v upN ≫ d.hom) ≫ d.inv =
    (extendMap u upN ≫ e.hom) ≫ (Rz).map (extendMap f upN) ≫ d.inv
  rw [hn, Category.assoc, Category.assoc, d.hom_inv_id, Category.comp_id, e.hom_inv_id_assoc,
    ← extendMap_comp, h, extendMap_comp]

private theorem localize_square {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D)
    (T : C ⥤ C) (W : D ⥤ D) (η : T ⋙ Q ⟶ Q ⋙ W)
    {K L : C} (f : K ⟶ L) (g : K ⟶ T.obj K) (a : L ⟶ T.obj L)
    (he : f ≫ a = g ≫ T.map f) :
    Q.map f ≫ Q.map a ≫ η.app L = (Q.map g ≫ η.app K) ≫ W.map (Q.map f) := by
  have hn : Q.map (T.map f) ≫ η.app L = η.app K ≫ W.map (Q.map f) := η.naturality f
  rw [← Category.assoc, ← Q.map_comp, he, Q.map_comp, Category.assoc, hn, Category.assoc]

/-- The derived action uses the inverse factor isomorphism as in §I.3.5.2. -/
@[expose] def derived (a : X ⟶ (R).obj X) :
    (Qh).obj X ⟶ (σ).mapDerivedCategory.obj ((Qh).obj X) :=
  DerivedCategory.Q.map (extended a) ≫ (σ).mapDerivedCategoryFactors.inv.app (X.extend upN)

/-- Localization preserves the semilinear square including the scalar comparison. -/
theorem derived_square (f : X ⟶ Y) (u : X ⟶ (R).obj X) (v : Y ⟶ (R).obj Y)
    (h : f ≫ v = u ≫ (R).map f) :
    (Qh).map f ≫ derived v = derived u ≫ (σ).mapDerivedCategory.map ((Qh).map f) :=
  localize_square DerivedCategory.Q (Rz) (σ).mapDerivedCategory
    (σ).mapDerivedCategoryFactors.inv _ _ _ (extend_square f u v h)

/-- Paper: Proposition I.3.5.2.2, p. 101. The derived square on the last
arrow of (I.3.2.4.1) for the common q-power operation and every finite lift. -/
theorem derived_lastArrow {l : ℕ} {B : Type} [CommRing B] [Algebra S B] (U : ToricPresentation l B)
    (A : SmoothZ) (φ : red(B) ≃+* A.obj) (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj)) :
    (Qh).map (lastArrow U A φ) ≫ derived (commonAction (action b h₀) A hb) =
      derived (cechAction U A φ b h₀ hb) ≫ (σ).mapDerivedCategory.map ((Qh).map (lastArrow U A φ)) :=
  derived_square _ _ _ (lastArrow_square U A φ b h₀ hb)

/-- Paper: Proposition I.3.5.2.2, p. 101. The full coefficient specification of
the extended common action in the framed assertion. -/
theorem extended_common (F : QPowerAction b) (A : SmoothZ) (hb : IsUnit (b : A.obj))
    (n : ℕ) (x : (cochains.obj A).X n) :
    let i := (cochains.obj A).extendXIso upN (i := n) (i' := (n : ℤ)) rfl
    (i.hom ((extended (commonAction F A hb)).f (n : ℤ) (i.inv x))).val = F.s A hb ⦋n⦌ x.val := by
  intro i
  exact (congrArg Subtype.val (extended_apply (commonAction F A hb) n x)).trans
    (commonAction_apply F A hb n x)

end Extension

section Framed

private theorem zigzag {D : Type*} [Category* D] (W : D ⥤ D) {L T N C : D}
    (f : L ⟶ T) (i : N ⟶ T) (l : N ⟶ C) (m : T ⟶ C) (e : L ⟶ C)
    (a : L ⟶ W.obj L) (t : T ⟶ W.obj T) (n : N ⟶ W.obj N) (c : C ⟶ W.obj C)
    (hi : IsIso i) (hmi : i ≫ m = l) (he : e = f ≫ m)
    (hf : f ≫ t = a ≫ W.map f) (hin : i ≫ t = n ≫ W.map i) (hl : l ≫ c = n ≫ W.map l) :
    a ≫ W.map e = e ≫ c := by
  have hm : t ≫ W.map m = m ≫ c := by
    apply (cancel_epi i).mp
    rw [← Category.assoc, hin, Category.assoc, ← W.map_comp, hmi, ← hl, ← Category.assoc, hmi]
  rw [he, W.map_comp, ← Category.assoc, ← hf, Category.assoc, hm, Category.assoc]

variable (A : SmoothZ) {d k : ℕ} (b : ℤ)
local notation "B" => S ⊗[ℤ] A.obj
local notation "σ" => ModuleCat.restrictScalars (qPow b)
local notation "R" => Functor.mapHomologicalComplex σ (ComplexShape.up ℕ)

/-- Paper: Proposition I.3.5.2.2, p. 101. It suffices to intertwine the two
incoming arrows to the affine total, composing the framed section with η.
The inverse of ι is used only after passage to the derived category. -/
theorem framedEquiv_of_total (h₀ : b ≠ 0) (hb : IsUnit (b : A.obj))
    (P : FramedPresentation d k B)
    (hc : ∀ i, ∃ a : A.obj, P.g (MvPolynomial.X i) = 1 ⊗ₜ a)
    (t : (Hh).obj P.presentation.affineTotal ⟶ (R).obj ((Hh).obj P.presentation.affineTotal))
    (hη : ((Hh).map P.comparison ≫ (Hh).map P.presentation.eta) ≫ t =
      JacksonAction.cochain A b hb P hc ≫ (R).map ((Hh).map P.comparison ≫ (Hh).map P.presentation.eta))
    (hι : (Hh).map P.presentation.iota ≫ t =
      cechAction P.presentation A (fiberEquiv A) b h₀ hb ≫ (R).map ((Hh).map P.presentation.iota)) :
    derived (JacksonAction.cochain A b hb P hc) ≫
        (σ).mapDerivedCategory.map (framedEquiv P A (fiberEquiv A)).hom =
      (framedEquiv P A (fiberEquiv A)).hom ≫ derived (commonAction (action b h₀) A hb) := by
  obtain ⟨m, hm, he⟩ := framedEquiv_spec P A (fiberEquiv A)
  have hi : IsIso ((Qh).map ((Hh).map P.presentation.iota)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr P.presentation.quasiIso_iota_completedBase)
  refine zigzag (σ).mapDerivedCategory _ _ _ m _ _ _ _ _ hi hm ?_
    (derived_square _ _ _ hη) (derived_square _ _ _ hι)
    (derived_lastArrow P.presentation A (fiberEquiv A) h₀ hb)
  rw [Functor.map_comp, Category.assoc]
  exact he

end Framed

end Masullo.ADII.Scholze.QPowerCech
