module

public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedComparison
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Factor
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Totals
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, pp. 23–24. Change of affine generators on
smooth tests, and the resulting restriction comparison for affine Y.
Compare Complete II.3.5.1.2, p. 187. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The arrow of reduced totals on the
chosen resolution is invertible for every change of generators over
an isomorphism of affine test schemes. -/
public theorem generator_change (hc : G.IsICrystalline) (T : SmoothSite g N) :
    letI := T.category
    letI := charts g
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    ∀ {X Y : SmoothChart g} (a : X ⟶ Y), IsIso (SmoothChart.Arrow.map a) →
      IsIso (F.map ((totals T I).asFunctor.map a)) := by
  let := T.category
  let := charts g
  intro z O I F X W a ha
  obtain ⟨D, b, h, i, k, hi, hk, e⟩ := factor_generators a ha
  have h₁ : IsIso (F.map ((totals T I).asFunctor.map i)) := by
    have eq : i = (Substitution.enlargement X.smooth X.whole b h :
        SmoothChart.Arrow g X ⟨X.test, X.point, X.smooth, D, b⟩) := arrow_ext hi
    rw [eq]
    exact enlargement_totals T X.smooth X.whole b h hc I
  rw [← e, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On an affine smooth base, the actual
restriction of the fixed limiting cones is an isomorphism after derived
reduction. This is the affine case before descent on the base. -/
public theorem affine_restriction_after_reduction [Smooth g] [IsAffine Y] (hc : G.IsICrystalline)
    (T : SmoothSite g N) :
    letI := T.category
    ∀ (H : PrismaticOpen N g ⥤ SmoothOpen g N) [H.Full] [H.Faithful]
      [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O)
      (K : CochainComplex (ModuleCat.{u} A) ℕ)
      (η : ∀ n, (Functor.const _).obj (K.X n) ⟶ (I.cocomplex.X n).obj)
      (_hη : ∀ n, Nonempty (IsLimit (Cone.mk (K.X n) (η n))))
      (hd : ∀ n m, (Functor.const _).map (K.d n m) ≫ η m = η n ≫ (I.cocomplex.d n m).hom),
      (∀ s, H.essImage s ↔ IsOpenImmersion s.chart.point) →
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    IsIso (F.map (restrictionLimit H I K η hd)) := by
  let := T.category
  let := charts g
  intro H hf hi z O I K η hη hd him
  exact (restriction_on_totals T H I K η hη hd him).2 inferInstance (generator_change hc T I)

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
