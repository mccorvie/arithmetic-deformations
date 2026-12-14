module

public import Masullo.PartI.Chapter3.EtaleDescent.Sheaves.Core
import Masullo.PartI.Chapter3.EtaleDescent.Global.Global
import Masullo.PartI.Chapter3.EtaleDescent.Global.ModelPullbacks

/-! Theorem I.3.2.1.4, p. 84. Pullbacks on the chosen derived sections.

These results concern étale descent for the Taylor-completed model
over Ŝ. Identifying this model with both sites and the derived Habiro
tower of Theorem I.3.2.1.4 requires additional comparisons. -/

public section
noncomputable section
namespace Masullo.ADII.Descent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII.Affine Higher
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
attribute [local instance] HasDerivedCategory.standard

/-- Paper: Theorem I.3.2.1.4, p. 84. Derived sections admit pullbacks for
arbitrary maps. The functor is computed on every affine hypercover, and
every map of hypercovers over a scheme map gives its actual derived pullback. -/
theorem global_pullbacks :
    ∃ (G : smoothSchemes.FullSubcategoryᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Sh))
      (_ : ∀ Y : smoothSchemes.FullSubcategory, G.obj (op Y) ≅ etaleSections Y cochains)
      (e : ∀ (Y : smoothSchemes.FullSubcategory) (U : AffineHypercover Y.obj),
        G.obj (op Y) ≅ (Qh).obj (sections U)),
      ∀ {Y Z : smoothSchemes.FullSubcategory} (f : Y ⟶ Z)
        (U : AffineHypercover Y.obj) (V : AffineHypercover Z.obj) (g : U.U ⟶ V.U),
        Functor.whiskerRight g realizeFamily ≫ V.augmentation =
          U.augmentation ≫ (SimplicialObject.const Scheme).map f.hom →
        G.map f.op ≫ (e Y U).hom = (e Z V).hom ≫ (Qh).map (normalizeMap (diagonalMap g)) := by
  obtain ⟨M⟩ := exists_discreteModel
  obtain ⟨T⟩ := exists_totalization M
  obtain ⟨G⟩ := globalization T
  exact global_pullbacks_of_model G

end Masullo.ADII.Descent
