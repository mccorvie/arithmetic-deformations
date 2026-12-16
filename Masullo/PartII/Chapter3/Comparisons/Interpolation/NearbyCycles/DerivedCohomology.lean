module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Sections
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete II.3.8.4.1. Cohomology of the derived value used for étale
coefficients, naturally in the coefficient sheaf. -/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles

open CategoryTheory Category Limits PrimeComparison.EtaleCoefficients

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive]

private theorem paste {A : Type*} [Category* A] {X₁ X₂ X₃ Y₁ Y₂ Y₃ : A}
    {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : Y₁ ⟶ Y₂} {d : Y₂ ⟶ Y₃}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {h : X₃ ⟶ Y₃}
    (s : f ≫ c = a ≫ g) (t : g ≫ d = b ≫ h) :
    f ≫ c ≫ d = (a ≫ b) ≫ h := by
  rw [← assoc, s, assoc, t, assoc]

private theorem inverse_square {A : Type*} [Category* A] {X Y Z W : A}
    {i : X ≅ Y} {j : Z ≅ W} {f : X ⟶ Z} {g : Y ⟶ W}
    (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
  rw [← cancel_epi i.hom, ← assoc, ← h, assoc, Iso.hom_inv_id, comp_id, Iso.hom_inv_id_assoc]

local notation "ε" => ComplexShape.embeddingUpNat
local notation "H(" n ")" => DerivedCategory.homologyFunctor D (n : ℤ)

private def cohomologyComponent {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (H(n)).obj ((derivedValue G).obj X) ≅ (G.rightDerived n).obj X :=
  ((H(n)).mapIso (resolutionIso G I)).symm ≪≫
  (DerivedCategory.homologyFunctorFactors D (n : ℤ)).app _ ≪≫
  (((G.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso ε (j := n) rfl) ≪≫
  (I.isoRightDerivedObj G n).symm

private theorem cohomology_naturality {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    (H(n)).map ((derivedValue G).map f) ≫ (cohomologyComponent G J n).hom =
      (cohomologyComponent G I n).hom ≫ (G.rightDerived n).map f := by
  let φ : InjectiveResolution.Hom I J f :=
    ⟨InjectiveResolution.desc f J I, congrArg (fun a => a.f 0)
      (InjectiveResolution.desc_commutes f J I)⟩
  let g := (G.mapHomologicalComplex (.up ℕ)).map φ.hom
  have h := congrArg (H(n)).map (resolutionIso_naturality G φ)
  rw [Functor.map_comp, Functor.map_comp] at h
  have h₀ := inverse_square (i := (H(n)).mapIso (resolutionIso G I))
    (j := (H(n)).mapIso (resolutionIso G J)) h
  have h₁ := (DerivedCategory.homologyFunctorFactors D (n : ℤ)).hom.naturality
    (HomologicalComplex.extendMap g ε)
  have h₂ := HomologicalComplex.extendHomologyIso_hom_naturality g ε (j := n) rfl
  have h₃ := (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ.hom
    (InjectiveResolution.desc_commutes_zero f J I) G n).symm
  exact paste h₀ (paste h₁ (paste h₂ h₃))

/-- The usual right derived functors compute the cohomology of the exact
derived-category model in the comparison, with functoriality in all maps. -/
public def derivedValueCohomology (n : ℕ) :
    derivedValue G ⋙ H(n) ≅ G.rightDerived n :=
  NatIso.ofComponents (fun X => cohomologyComponent G (InjectiveResolution.of X) n)
    (fun {X Y} f => cohomology_naturality G f (InjectiveResolution.of X) (InjectiveResolution.of Y) n)

end Masullo.ADIV.Interpolation.NearbyCycles
