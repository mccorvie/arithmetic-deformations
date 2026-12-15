module

public import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Arrow
public import Masullo.PartII.Chapter3.Relative.DirectImage.RestrictionDerivedAffine
import Masullo.PartII.Chapter3.Relative.DirectImage.GeneratorChange.Families
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine
import Masullo.PartII.Chapter3.Completed.SiteSections_Imports

/-! Complete, Part II, Chapter 3.

ADIV v1, Theorem 4.2.2, p. 23. Enlargement on the actual totals
of the chosen resolution on the smooth site. -/

noncomputable section
namespace Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Substitution
attribute [local instance] HasDerivedCategory.standard fibreLimit_zero charts
universe u
local notation "Δ" => SimplexCategory
local notation "Prec" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Orders" => Δ × Prec

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {Y Z : Scheme.{u}}
    {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G}
    (T : SmoothSite g N) {x : Z ⟶ Y} {C D : DiagonalChart (x ≫ g)}

private theorem fixed_map (s : Smooth (x ≫ g)) (c : C.U = ⊤) {i j : Δ} {p q : Prec} (θ : i ⟶ j) (d : p ⟶ q) :
    letI := s
    let X : SmoothChart g := ⟨Z, x, s, C, c⟩
    ∀ z : (finite T).obj (X, i, p),
      (coordinates T X j q).hom
          (((Functor.curry.obj (finite T)).obj X).map (X := (i, p)) (Y := (j, q)) (θ, d) z) =
        DiagonalChart.coefficientMap N C.refines_refl θ (leOfHom d).1 (leOfHom d).2
          ((coordinates T X i p).hom z) := by
  intro X z
  exact enlargement_map T s c c C.refines_refl θ d z

private theorem surjective (s : Smooth (x ≫ g)) (c : C.U = ⊤) (i : Δ) {p q : Prec} (d : p ⟶ q) :
    let X : SmoothChart g := ⟨Z, x, s, C, c⟩
    Function.Surjective (((Functor.curry.obj (finite T)).obj X).map
      (X := (i, p)) (Y := (i, q)) (𝟙 i, d)) := by
  let := s
  intro X y
  obtain ⟨z, hz⟩ := CoefficientReduction.precision_surjective N C i
    (leOfHom d).1 (leOfHom d).2 ((coordinates T X i q).hom y)
  refine ⟨(coordinates T X i p).inv z, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (coordinates T X i q).hom).injective
  refine (fixed_map T s c (𝟙 i) d _).trans ?_
  erw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  exact hz

private theorem finite_change (s : Smooth (x ≫ g)) (c : C.U = ⊤) (b : D.U = ⊤)
    (h : C.Refines D) (hc : G.IsICrystalline)
    (J : InjectiveResolution (finite T)) :
    let X : SmoothChart g := ⟨Z, x, s, C, c⟩
    let W : SmoothChart g := ⟨Z, x, s, D, b⟩
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    IsIso (F.map (((((fibreLimit (SmoothChart g) (Orders) A).mapHomologicalComplex _).obj
      J.cocomplex).asFunctor).map (X := X) (Y := W) (enlargement s c b h))) := by
  let := s
  intro X W F
  let a : X ⟶ W := enlargement s c b h
  obtain ⟨e, e', he⟩ := families N C h ((Functor.curry.obj (finite T)).map a)
    (coordinates T X) (coordinates T W) (fixed_map T s c) (fixed_map T s b)
    (fun i p => enlargement_map T s c b h (𝟙 i) (𝟙 p))
  exact precision_change N hc h (by rw [b]; exact le_top) J a e e'
    (surjective T s c) (surjective T s b) he

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Adding generators on a fixed affine
smooth test induces an isomorphism on the reduced totals of any chosen
injective resolution of the module sheaf. -/
public theorem enlargement_totals (s : Smooth (x ≫ g)) (c : C.U = ⊤) (b : D.U = ⊤)
    (h : C.Refines D) (hc : G.IsICrystalline) :
    letI := T.category
    ∀ [HasZeroObject (Sheaf T.topology (ModuleCat.{u} A))],
    let O : Sheaf T.topology (ModuleCat.{u} A) := ⟨_, modules T⟩
    ∀ (I : InjectiveResolution O),
    let X : SmoothChart g := ⟨Z, x, s, C, c⟩
    let W : SmoothChart g := ⟨Z, x, s, D, b⟩
    let F := (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ⋙ derivedReduction G
    IsIso (F.map ((totals T I).asFunctor.map (X := X) (Y := W) (enlargement s c b h))) := by
  let := T.category
  intro z O I X W F
  obtain ⟨J, hJ⟩ := whole_resolution T I
  have hi := finite_change T s c b h hc J
  rw [hJ] at hi
  exact hi

end Masullo.ADIV.RelativeDiagonal.SmoothTests.ChartDiagram
