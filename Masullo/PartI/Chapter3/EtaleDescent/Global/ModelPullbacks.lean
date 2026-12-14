module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Core

/-! Theorem I.3.2.1.4, p. 84. Passage from a global algebra
model to the prescribed derived pullbacks for all covered morphisms. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Higher Higher.IAlgebra
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

variable {M : DiscreteModel} {T : Totalization M} (G : GlobalModel T)

/-- The two spans of weak equivalences give a single natural
comparison over every map of augmented covers. -/
theorem model_cover_comparison :
    Nonempty (baseScheme.op ⋙ G.value ⋙ underlying ⋙ DerivedCategory.Q ≅
      coverDiagram ⋙ normalization ⋙ (Qh)) := by
  obtain ⟨W, l, r, hl, hr⟩ := G.on_covers
  obtain ⟨P, a, b, ha, hb⟩ := T.comparison
  let Q := DerivedCategory.Q (C := ModuleCat Sh)
  let H := underlying ⋙ Q
  have hL : IsIso (Functor.whiskerRight l H) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hl Y)
  have hR : IsIso (Functor.whiskerRight r H) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr Y)
  have hA : IsIso (Functor.whiskerRight a Q) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha Y)
  have hB : IsIso (Functor.whiskerRight b Q) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    intro Y
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hb Y)
  let e := asIso (Functor.whiskerRight l H) ≪≫ (asIso (Functor.whiskerRight r H)).symm
  let d := asIso (Functor.whiskerRight a Q) ≪≫ (asIso (Functor.whiskerRight b Q)).symm
  exact ⟨e ≪≫ Functor.isoWhiskerLeft coverDiagram d⟩

/-- Paper: Theorem I.3.2.1.4, p. 84. Derived pullbacks follow from any
multiplicative global model with the stated natural comparisons. -/
theorem global_pullbacks_of_model (G : GlobalModel T) :
    ∃ (F : smoothSchemes.FullSubcategoryᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Sh))
      (_ : ∀ Y : smoothSchemes.FullSubcategory, F.obj (op Y) ≅ etaleSections Y cochains)
      (e : ∀ (Y : smoothSchemes.FullSubcategory) (U : AffineHypercover Y.obj),
        F.obj (op Y) ≅ (Qh).obj (sections U)),
      ∀ {Y Z : smoothSchemes.FullSubcategory} (f : Y ⟶ Z)
        (U : AffineHypercover Y.obj) (V : AffineHypercover Z.obj) (g : U.U ⟶ V.U),
        Functor.whiskerRight g realizeFamily ≫ V.augmentation =
          U.augmentation ≫ (SimplicialObject.const Scheme).map f.hom →
        F.map f.op ≫ (e Y U).hom = (e Z V).hom ≫ (Qh).map (normalizeMap (diagonalMap g)) := by
  obtain ⟨e⟩ := model_cover_comparison G
  refine ⟨G.value ⋙ underlying ⋙ DerivedCategory.Q, fun Y => (G.sections_iso Y).some,
    fun Y U => e.app (op ⟨Y, U⟩), ?_⟩
  intro Y Z f U V g h
  let φ : (⟨Y, U⟩ : Covered) ⟶ ⟨Z, V⟩ := ⟨f, g, h⟩
  exact e.hom.naturality φ.op

end Masullo.ADII.Descent
